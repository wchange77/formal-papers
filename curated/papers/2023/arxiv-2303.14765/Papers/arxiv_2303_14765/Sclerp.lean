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

public import Papers.arxiv_2303_14765.Screw
public import PaperLib.Geometry.Sphere.Slerp

/-!
# Dual-Quaternion Polar Form, Real Powers, ScLERP, and Linear Blending

This module formalizes dual-angle trigonometry, unit dual-vectors, the dual-quaternion polar
representation, real powers of unit dual quaternions, Screw Linear Interpolation (ScLERP) together
with its specialization to classical spherical linear interpolation `Metric.slerp` on `S³` and
Euclidean linear interpolation on pure translations, Dual-Quaternion Linear Blending (DLB), and a
concrete off-origin helical ScLERP benchmark under standard Lean axioms.

## Main declarations

* `dualAngle`, `dualCos`, `dualSin`, `dualVec`, `dualPolarForm`: dual angles `θ + ε d`,
  first-order dual trigonometry (`dualSin_sq_add_dualCos_sq`, `dualCos_add`, `dualSin_add`),
  dual-vector embedding characterized by `dualVec_sq_eq_neg_one_iff` and
  `mem_unitary_dualVec_iff`, and the dual polar form
  `\cos(\hat{\theta}/2) + \hat{v}\sin(\hat{\theta}/2)` matching `screwToDualQuat`
  (`screwToDualQuat_eq_dualPolarForm`, `eq_dualPolarForm_canonicalScrew`) and multiplying
  additively along a shared screw axis (`dualPolarForm_mul`).
* `ScrewParams.scale`, `unitDualQuatPow`: real powers of arbitrary unit dual quaternions via
  scaled canonical screw parameters, satisfying Equation (7)
  (`val_unitDualQuatPow_eq_dualPolarForm`) and the one-parameter subgroup laws
  (`unitDualQuatPow_zero`, `unitDualQuatPow_one`, `unitDualQuatPow_add`, `unitDualQuatPow_neg`,
  `unitDualQuatPow_sub`, `unitDualQuatPow_zpow`, `unitDualQuatPow_rigidDualQuat_one`).
* `sclerp`, `quatToSphere`: Screw Linear Interpolation `ζA * (ζA⁻¹ * ζB)^t`, with endpoint,
  idempotence, left rigid-frame equivariance (`sclerp_mul_left`), constant screw-velocity step law
  (`sclerp_step`), reversal symmetry (`sclerp_symm`), pure-translation specialization
  (`sclerp_pure_translation`), and exact agreement on pure rotations with `Metric.slerp`
  (`primalPart_slerp_pure_rotation_eq_slerp`, `slerp_pure_rotation_of_inner_pos`).
* `dualQuatLinearComb`, `dualNumberInv`, `dlb`: normalized Dual-Quaternion Linear Blending, with
  rigidity / unit-dual-quaternion preservation (`dlb_mem_unitary`, `dlb_mem_unitary_of_inner_pos`,
  `isometry_transformPoint_dlb`), endpoint identities, and midpoint agreement with ScLERP
  (`dlb_half_eq_sclerp_half`).
* `sclerp_helical_midpoint_benchmark`: concrete off-origin `90°` helical ScLERP midpoint benchmark.

## Source correspondence

Formalized from `paper.tex` (`arXiv:2303.14765v1`), Section 2.2:

* "Dual-Quaternion Power" (`\label{eq:dqpow}` and real-power display): `dualAngle`, `dualCos`,
  `dualSin`, `dualVec`, `dualPolarForm`, `screwToDualQuat_eq_dualPolarForm`,
  `eq_dualPolarForm_canonicalScrew`, `dualPolarForm_mul`, `ScrewParams.scale`,
  `unitDualQuatPow`, `val_unitDualQuatPow_eq_dualPolarForm`, `unitDualQuatPow_zero`,
  `unitDualQuatPow_one`, `unitDualQuatPow_add`, `unitDualQuatPow_neg`, `unitDualQuatPow_sub`,
  `unitDualQuatPow_natCast`, `unitDualQuatPow_zpow`, `unitDualQuatPow_rigidDualQuat_one`.
* "Dual-Quaternion Screw Linear Interpolation (ScLERP)" and Dual-Quaternion Linear Blending (DLB):
  `sclerp`, `sclerp_zero`, `sclerp_one`, `sclerp_self`, `sclerp_mul_left`, `sclerp_step`,
  `sclerp_symm`, `sclerp_pure_translation`, `quatToSphere`, `dualPart_sclerp_pure_rotation`,
  `primalPart_slerp_pure_rotation_eq_slerp`, `sclerp_pure_rotation_eq_rigidDualQuat`,
  `slerp_pure_rotation_of_inner_pos`, `dualQuatLinearComb`, `dualNumberInv`, `dlb`,
  `dlb_mem_unitary`, `dlb_mem_unitary_of_inner_pos`, `dlb_zero`, `dlb_one`, `dlb_self`,
  `isometry_transformPoint_dlb`, `dlb_half_eq_sclerp_half`, `sclerp_helical_midpoint_benchmark`.

## Formalization Notes

None.
-/

public section

open TrivSqZeroExt DualNumber
open scoped InnerProductSpace Matrix Quaternion

namespace Papers.arxiv_2303_14765

/-! ### 1. Dual-Angle Trigonometry, Unit Dual-Vectors, and Dual Polar Form -/

section DualTrigonometryAndPolar

/-- Dual angle `θ + ε d` in `ℝ[ε]` formed from rotation angle `θ` and axial pitch `d`. -/
noncomputable def dualAngle (theta d : ℝ) : ℝ[ε] :=
  TrivSqZeroExt.inl theta + TrivSqZeroExt.inr d

/-- Explicit definition of `dualAngle`. -/
theorem dualAngle_def (theta d : ℝ) :
    dualAngle theta d = TrivSqZeroExt.inl theta + TrivSqZeroExt.inr d := by
  rfl

/-- Primal part of `dualAngle theta d` is `theta`. -/
@[simp, grind =]
theorem fst_dualAngle (theta d : ℝ) : (dualAngle theta d).fst = theta := by
  rw [dualAngle_def, fst_add, fst_inl, fst_inr, add_zero]

/-- Dual part of `dualAngle theta d` is `d`. -/
@[simp, grind =]
theorem snd_dualAngle (theta d : ℝ) : (dualAngle theta d).snd = d := by
  rw [dualAngle_def, snd_add, snd_inl, snd_inr, zero_add]

/-- Zero dual angle `dualAngle 0 0 = 0`. -/
@[simp, grind =]
theorem dualAngle_zero : dualAngle 0 0 = 0 := by
  ext <;> simp

/-- Additivity of `dualAngle`. -/
@[simp, grind =]
theorem dualAngle_add (theta₁ d₁ theta₂ d₂ : ℝ) :
    dualAngle theta₁ d₁ + dualAngle theta₂ d₂ = dualAngle (theta₁ + theta₂) (d₁ + d₂) := by
  ext <;> simp

/-- Negation of `dualAngle`. -/
@[simp, grind =]
theorem dualAngle_neg (theta d : ℝ) :
    -dualAngle theta d = dualAngle (-theta) (-d) := by
  ext <;> simp

/-- Subtraction of `dualAngle`. -/
@[simp, grind =]
theorem dualAngle_sub (theta₁ d₁ theta₂ d₂ : ℝ) :
    dualAngle theta₁ d₁ - dualAngle theta₂ d₂ = dualAngle (theta₁ - theta₂) (d₁ - d₂) := by
  ext <;> simp

/-- Real scalar multiplication on `dualAngle`. -/
@[simp, grind =]
theorem smul_dualAngle (t theta d : ℝ) :
    t • dualAngle theta d = dualAngle (t * theta) (t * d) := by
  ext <;> simp

/-- Dual cosine `cos(a + ε b) = cos(a) - ε b sin(a)` on `ℝ[ε]`. -/
noncomputable def dualCos (z : ℝ[ε]) : ℝ[ε] :=
  TrivSqZeroExt.inl (Real.cos z.fst) - TrivSqZeroExt.inr (z.snd * Real.sin z.fst)

/-- Explicit definition of `dualCos`. -/
theorem dualCos_def (z : ℝ[ε]) :
    dualCos z =
      TrivSqZeroExt.inl (Real.cos z.fst) - TrivSqZeroExt.inr (z.snd * Real.sin z.fst) := by
  rfl

/-- Primal part of `dualCos z` is `Real.cos z.fst`. -/
@[simp, grind =]
theorem fst_dualCos (z : ℝ[ε]) : (dualCos z).fst = Real.cos z.fst := by
  rw [dualCos_def, fst_sub, fst_inl, fst_inr, sub_zero]

/-- Dual part of `dualCos z` is `-(z.snd * Real.sin z.fst)`. -/
@[simp, grind =]
theorem snd_dualCos (z : ℝ[ε]) : (dualCos z).snd = -(z.snd * Real.sin z.fst) := by
  rw [dualCos_def, snd_sub, snd_inl, snd_inr, zero_sub]

/-- Dual sine `sin(a + ε b) = sin(a) + ε b cos(a)` on `ℝ[ε]`. -/
noncomputable def dualSin (z : ℝ[ε]) : ℝ[ε] :=
  TrivSqZeroExt.inl (Real.sin z.fst) + TrivSqZeroExt.inr (z.snd * Real.cos z.fst)

/-- Explicit definition of `dualSin`. -/
theorem dualSin_def (z : ℝ[ε]) :
    dualSin z =
      TrivSqZeroExt.inl (Real.sin z.fst) + TrivSqZeroExt.inr (z.snd * Real.cos z.fst) := by
  rfl

/-- Primal part of `dualSin z` is `Real.sin z.fst`. -/
@[simp, grind =]
theorem fst_dualSin (z : ℝ[ε]) : (dualSin z).fst = Real.sin z.fst := by
  rw [dualSin_def, fst_add, fst_inl, fst_inr, add_zero]

/-- Dual part of `dualSin z` is `z.snd * Real.cos z.fst`. -/
@[simp, grind =]
theorem snd_dualSin (z : ℝ[ε]) : (dualSin z).snd = z.snd * Real.cos z.fst := by
  rw [dualSin_def, snd_add, snd_inl, snd_inr, zero_add]

/-- Dual cosine at `0` equals `1`. -/
@[simp, grind =]
theorem dualCos_zero : dualCos 0 = 1 := by
  ext <;> simp

/-- Dual sine at `0` equals `0`. -/
@[simp, grind =]
theorem dualSin_zero : dualSin 0 = 0 := by
  ext <;> simp

/-- Dual cosine is even: `dualCos (-z) = dualCos z`. -/
@[simp, grind =]
theorem dualCos_neg (z : ℝ[ε]) : dualCos (-z) = dualCos z := by
  ext <;> simp

/-- Dual sine is odd: `dualSin (-z) = -dualSin z`. -/
@[simp, grind =]
theorem dualSin_neg (z : ℝ[ε]) : dualSin (-z) = -dualSin z := by
  ext <;> simp

/-- Dual Pythagorean identity: `dualSin z ^ 2 + dualCos z ^ 2 = 1` for all `z : ℝ[ε]`. -/
theorem dualSin_sq_add_dualCos_sq (z : ℝ[ε]) :
    dualSin z ^ 2 + dualCos z ^ 2 = 1 := by
  ext
  · simp only [fst_add, fst_pow, fst_dualSin, fst_dualCos, fst_one, Real.sin_sq_add_cos_sq]
  · simp [sq]
    ring

/-- Dual cosine angle-addition formula:
`dualCos (z + w) = dualCos z * dualCos w - dualSin z * dualSin w`. -/
theorem dualCos_add (z w : ℝ[ε]) :
    dualCos (z + w) = dualCos z * dualCos w - dualSin z * dualSin w := by
  ext
  · simp [Real.cos_add]
  · simp [Real.sin_add]
    ring

/-- Dual sine angle-addition formula:
`dualSin (z + w) = dualSin z * dualCos w + dualCos z * dualSin w`. -/
theorem dualSin_add (z w : ℝ[ε]) :
    dualSin (z + w) = dualSin z * dualCos w + dualCos z * dualSin w := by
  ext
  · simp [Real.sin_add]
  · simp [Real.cos_add]
    ring

/-- Dual cosine angle-subtraction formula. -/
theorem dualCos_sub (z w : ℝ[ε]) :
    dualCos (z - w) = dualCos z * dualCos w + dualSin z * dualSin w := by
  rw [sub_eq_add_neg, dualCos_add, dualCos_neg, dualSin_neg, mul_neg, sub_neg_eq_add]

/-- Dual sine angle-subtraction formula. -/
theorem dualSin_sub (z w : ℝ[ε]) :
    dualSin (z - w) = dualSin z * dualCos w - dualCos z * dualSin w := by
  rw [sub_eq_add_neg, dualSin_add, dualCos_neg, dualSin_neg, mul_neg, ← sub_eq_add_neg]

/-- Embed a pair of 3D vectors `(l, m)` as a pure dual vector `l + ε m` in `ℍ[ℝ[ε]]`. -/
noncomputable def dualVec (l m : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ[ε]] :=
  dualQuatMk (Quaternion.ofVec l) (Quaternion.ofVec m)

/-- Explicit definition of `dualVec`. -/
theorem dualVec_def (l m : EuclideanSpace ℝ (Fin 3)) :
    dualVec l m = dualQuatMk (Quaternion.ofVec l) (Quaternion.ofVec m) := by
  rfl

/-- Primal part of `dualVec l m` is `Quaternion.ofVec l`. -/
@[simp, grind =]
theorem primalPart_dualVec (l m : EuclideanSpace ℝ (Fin 3)) :
    primalPart (dualVec l m) = Quaternion.ofVec l := by
  rw [dualVec_def, primalPart_dualQuatMk]

/-- Dual part of `dualVec l m` is `Quaternion.ofVec m`. -/
@[simp, grind =]
theorem dualPart_dualVec (l m : EuclideanSpace ℝ (Fin 3)) :
    dualPart (dualVec l m) = Quaternion.ofVec m := by
  rw [dualVec_def, dualPart_dualQuatMk]

private lemma neg_ofVec (v : EuclideanSpace ℝ (Fin 3)) :
    -Quaternion.ofVec v = Quaternion.ofVec (-v) := by
  rw [← neg_one_smul ℝ (Quaternion.ofVec v), ← Quaternion.ofVec_smul, neg_one_smul]

/-- Negation of `dualVec l m`. -/
@[simp, grind =]
theorem neg_dualVec (l m : EuclideanSpace ℝ (Fin 3)) :
    -dualVec l m = dualVec (-l) (-m) := by
  apply dualQuatMk_ext
  · rw [primalPart_neg, primalPart_dualVec, primalPart_dualVec, neg_ofVec]
  · rw [dualPart_neg, dualPart_dualVec, dualPart_dualVec, neg_ofVec]

/-- Quaternion conjugate of a pure dual vector `dualVec l m` is `-dualVec l m`. -/
@[simp, grind =]
theorem star_dualVec (l m : EuclideanSpace ℝ (Fin 3)) :
    star (dualVec l m) = -dualVec l m := by
  rw [dualVec_def, star_dualQuatMk, Quaternion.star_ofVec, Quaternion.star_ofVec,
    ← neg_dualQuatMk]

/-- Square characterization of unit dual-vectors: `dualVec l m ^ 2 = -1` if and only if
`(l, m)` are normalized Plücker line coordinates (`IsUnitPluckerLine l m`). -/
theorem dualVec_sq_eq_neg_one_iff (l m : EuclideanSpace ℝ (Fin 3)) :
    dualVec l m ^ 2 = -1 ↔ IsUnitPluckerLine l m := by
  have hdual :
      Quaternion.ofVec l * Quaternion.ofVec m + Quaternion.ofVec m * Quaternion.ofVec l =
        Quaternion.mkVec (-2 * ⟪l, m⟫_ℝ) 0 := by
    rw [ofVec_mul_ofVec_cross3, ofVec_mul_ofVec_cross3, cross3_anticomm m l, real_inner_comm m l,
      quat_add_mkVec, add_neg_cancel]
    congr 1
    ring
  have hone : (-1 : ℍ[ℝ[ε]]) = dualQuatMk (Quaternion.mkVec (-1) 0) (Quaternion.mkVec 0 0) := by
    apply dualQuatMk_ext
    · rw [primalPart_neg, primalPart_one, primalPart_dualQuatMk, quat_one_eq_mkVec,
        ← neg_one_smul ℝ, quat_smul_mkVec, mul_one, smul_zero]
    · rw [dualPart_neg, dualPart_one, neg_zero, dualPart_dualQuatMk, quat_zero_eq_mkVec]
  rw [sq, dualVec_def, dualQuatMk_mul, ofVec_mul_ofVec_cross3, cross3_self, hdual, hone,
    dualQuatMk_inj, Quaternion.mkVec_inj, Quaternion.mkVec_inj, isUnitPluckerLine_iff,
    real_inner_self_eq_norm_sq]
  constructor
  · rintro ⟨⟨hl, _⟩, hm, _⟩
    have hnorm_sq : ‖l‖ ^ 2 = 1 := by linarith
    have hnorm : ‖l‖ = 1 := by nlinarith [norm_nonneg l]
    exact ⟨hnorm, by linarith⟩
  · rintro ⟨hnorm, hm⟩
    refine ⟨⟨?_, rfl⟩, ⟨?_, rfl⟩⟩
    · rw [hnorm]; norm_num
    · rw [hm]; norm_num

/-- A dual vector `dualVec l m` belongs to `unitary ℍ[ℝ[ε]]` if and only if
`IsUnitPluckerLine l m`. -/
theorem mem_unitary_dualVec_iff (l m : EuclideanSpace ℝ (Fin 3)) :
    dualVec l m ∈ unitary ℍ[ℝ[ε]] ↔ IsUnitPluckerLine l m := by
  rw [mem_unitary_dualQuat_iff, primalPart_dualVec, dualPart_dualVec,
    Quaternion.ofVec_def, Quaternion.ofVec_def, quat_norm_mkVec, quat_inner_mkVec,
    isUnitPluckerLine_iff, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg l),
    mul_zero, zero_add]

/-- Dual polar form `cos(θ̂/2) + sin(θ̂/2) • v̂` on `ℝ[ε]` and `ℍ[ℝ[ε]]`. -/
noncomputable def dualPolarForm (θhat : ℝ[ε]) (vhat : ℍ[ℝ[ε]]) : ℍ[ℝ[ε]] :=
  (dualCos ((1 / 2 : ℝ) • θhat) : ℍ[ℝ[ε]]) + dualSin ((1 / 2 : ℝ) • θhat) • vhat

/-- Explicit definition of `dualPolarForm`. -/
theorem dualPolarForm_def (θhat : ℝ[ε]) (vhat : ℍ[ℝ[ε]]) :
    dualPolarForm θhat vhat =
      (dualCos ((1 / 2 : ℝ) • θhat) : ℍ[ℝ[ε]]) + dualSin ((1 / 2 : ℝ) • θhat) • vhat := by
  rfl

private lemma dualNumber_coe_mul_eq_smul (z : ℝ[ε]) (q : ℍ[ℝ[ε]]) :
    (z : ℍ[ℝ[ε]]) * q = z • q := by
  rw [Algebra.smul_def]
  rfl

private lemma mul_dualNumber_coe_eq_smul (z : ℝ[ε]) (q : ℍ[ℝ[ε]]) :
    q * (z : ℍ[ℝ[ε]]) = z • q := by
  rw [← dualNumber_coe_mul_eq_smul]
  apply dualQuatMk_ext <;>
    simp only [primalPart_mul, dualPart_mul, primalPart_coe_dualNumber,
      dualPart_coe_dualNumber] <;>
    ext <;> simp <;> ring

private lemma coe_dualNumber_one : ((1 : ℝ[ε]) : ℍ[ℝ[ε]]) = 1 := by
  apply dualQuatMk_ext <;> simp

private lemma coe_dualNumber_add (a b : ℝ[ε]) :
    ((a + b : ℝ[ε]) : ℍ[ℝ[ε]]) = (a : ℍ[ℝ[ε]]) + (b : ℍ[ℝ[ε]]) := by
  apply dualQuatMk_ext <;> simp

private lemma coe_dualNumber_sub (a b : ℝ[ε]) :
    ((a - b : ℝ[ε]) : ℍ[ℝ[ε]]) = (a : ℍ[ℝ[ε]]) - (b : ℍ[ℝ[ε]]) := by
  apply dualQuatMk_ext <;> simp

private lemma coe_dualNumber_mul (a b : ℝ[ε]) :
    ((a * b : ℝ[ε]) : ℍ[ℝ[ε]]) = (a : ℍ[ℝ[ε]]) * (b : ℍ[ℝ[ε]]) := by
  apply dualQuatMk_ext <;> simp

private lemma coe_dualNumber_smul_real (r : ℝ) (a : ℝ[ε]) :
    ((r • a : ℝ[ε]) : ℍ[ℝ[ε]]) = r • (a : ℍ[ℝ[ε]]) := by
  apply dualQuatMk_ext <;> simp

private lemma coe_real_eq_mkVec (r : ℝ) : (r : ℍ[ℝ]) = Quaternion.mkVec r 0 := by
  ext <;> simp

/-- Right-factor convention `cos(θ̂/2) + v̂ * sin(θ̂/2)` agrees with `dualPolarForm` because `ℝ[ε]`
is central in `ℍ[ℝ[ε]]`. -/
theorem dualPolarForm_eq_mul_right (θhat : ℝ[ε]) (vhat : ℍ[ℝ[ε]]) :
    dualPolarForm θhat vhat =
      (dualCos ((1 / 2 : ℝ) • θhat) : ℍ[ℝ[ε]]) +
        vhat * (dualSin ((1 / 2 : ℝ) • θhat) : ℍ[ℝ[ε]]) := by
  rw [dualPolarForm_def, mul_dualNumber_coe_eq_smul]

/-- Dual polar form at `θhat = 0` equals `1`. -/
@[simp, grind =]
theorem dualPolarForm_zero (vhat : ℍ[ℝ[ε]]) : dualPolarForm 0 vhat = 1 := by
  rw [dualPolarForm_def, smul_zero, dualCos_zero, dualSin_zero, zero_smul, add_zero,
    coe_dualNumber_one]

/-- Primal part of `dualPolarForm θhat (dualVec l m)`. -/
theorem primalPart_dualPolarForm (θhat : ℝ[ε]) (l m : EuclideanSpace ℝ (Fin 3)) :
    primalPart (dualPolarForm θhat (dualVec l m)) =
      Quaternion.mkVec (Real.cos (θhat.fst / 2)) (Real.sin (θhat.fst / 2) • l) := by
  rw [dualPolarForm_def, primalPart_add, primalPart_coe_dualNumber,
    primalPart_dualNumber_smul, primalPart_dualVec, fst_dualCos, fst_dualSin, fst_smul,
    smul_eq_mul, show (1 / 2 : ℝ) * θhat.fst = θhat.fst / 2 by ring, coe_real_eq_mkVec,
    Quaternion.ofVec_def, quat_smul_mkVec, mul_zero, quat_add_mkVec, add_zero, zero_add]

/-- Dual part of `dualPolarForm θhat (dualVec l m)`. -/
theorem dualPart_dualPolarForm (θhat : ℝ[ε]) (l m : EuclideanSpace ℝ (Fin 3)) :
    dualPart (dualPolarForm θhat (dualVec l m)) =
      Quaternion.mkVec (-(θhat.snd / 2) * Real.sin (θhat.fst / 2))
        (Real.sin (θhat.fst / 2) • m + ((θhat.snd / 2) * Real.cos (θhat.fst / 2)) • l) := by
  rw [dualPolarForm_def, dualPart_add, dualPart_coe_dualNumber, dualPart_dualNumber_smul,
    dualPart_dualVec, primalPart_dualVec, snd_dualCos, fst_dualSin, snd_dualSin, fst_smul,
    snd_smul, smul_eq_mul, smul_eq_mul,
    show (1 / 2 : ℝ) * θhat.fst = θhat.fst / 2 by ring,
    show (1 / 2 : ℝ) * θhat.snd = θhat.snd / 2 by ring,
    coe_real_eq_mkVec, Quaternion.ofVec_def, Quaternion.ofVec_def, quat_smul_mkVec,
    quat_smul_mkVec, mul_zero, mul_zero, quat_add_mkVec, quat_add_mkVec, add_zero, add_zero,
    zero_add]
  congr 1
  ring

/-- Exact equivalence between the screw-parameter conversion `screwToDualQuat s` and the dual
polar form `cos(θ̂/2) + v̂ sin(θ̂/2)` for every `s : ScrewParams`. -/
theorem screwToDualQuat_eq_dualPolarForm (s : ScrewParams) :
    screwToDualQuat s =
      dualPolarForm (dualAngle s.theta s.pitch) (dualVec s.dir s.moment) := by
  apply dualQuatMk_ext
  · rw [primalPart_screwToDualQuat, primalPart_dualPolarForm, fst_dualAngle]
  · rw [dualPart_screwToDualQuat, dualPart_dualPolarForm, fst_dualAngle, snd_dualAngle]

/-- Every unit dual quaternion `ζ : unitary ℍ[ℝ[ε]]` admits the dual polar representation
`ζ.val = cos(θ̂/2) + v̂ sin(θ̂/2)` via `canonicalScrew ζ`. -/
theorem eq_dualPolarForm_canonicalScrew (ζ : unitary ℍ[ℝ[ε]]) :
    ζ.val =
      dualPolarForm (dualAngle (canonicalScrew ζ).theta (canonicalScrew ζ).pitch)
        (dualVec (canonicalScrew ζ).dir (canonicalScrew ζ).moment) := by
  rw [← screwToDualQuat_eq_dualPolarForm, screwToDualQuat_canonicalScrew]

/-- Multiplication of dual polar forms sharing a normalized Plücker axis `(l, m)` adds the dual
angles: `dualPolarForm θhat₁ (dualVec l m) * dualPolarForm θhat₂ (dualVec l m) =
dualPolarForm (θhat₁ + θhat₂) (dualVec l m)`. -/
theorem dualPolarForm_mul {l m : EuclideanSpace ℝ (Fin 3)} (hlm : IsUnitPluckerLine l m)
    (θhat₁ θhat₂ : ℝ[ε]) :
    dualPolarForm θhat₁ (dualVec l m) * dualPolarForm θhat₂ (dualVec l m) =
      dualPolarForm (θhat₁ + θhat₂) (dualVec l m) := by
  set z₁ := (1 / 2 : ℝ) • θhat₁
  set z₂ := (1 / 2 : ℝ) • θhat₂
  set v := dualVec l m
  have hv2 : v ^ 2 = -1 := (dualVec_sq_eq_neg_one_iff l m).mpr hlm
  have hsum : (1 / 2 : ℝ) • (θhat₁ + θhat₂) = z₁ + z₂ := smul_add (1 / 2 : ℝ) θhat₁ θhat₂
  rw [dualPolarForm_def, dualPolarForm_def, dualPolarForm_def, hsum, dualCos_add, dualSin_add]
  have hmul_vv :
      (dualSin z₁ • v) * (dualSin z₂ • v) =
        -((dualSin z₁ * dualSin z₂ : ℝ[ε]) : ℍ[ℝ[ε]]) := by
    rw [smul_mul_smul_comm, ← sq, hv2, smul_neg, Algebra.smul_def, mul_one]
    rfl
  rw [mul_add, add_mul, add_mul, hmul_vv]
  have h1 :
      ((dualCos z₁ : ℍ[ℝ[ε]]) * (dualCos z₂ : ℍ[ℝ[ε]])) =
        ((dualCos z₁ * dualCos z₂ : ℝ[ε]) : ℍ[ℝ[ε]]) :=
    (coe_dualNumber_mul _ _).symm
  have h2 :
      (dualCos z₁ : ℍ[ℝ[ε]]) * (dualSin z₂ • v) = (dualCos z₁ * dualSin z₂) • v := by
    rw [dualNumber_coe_mul_eq_smul, smul_smul]
  have h3 :
      (dualSin z₁ • v) * (dualCos z₂ : ℍ[ℝ[ε]]) = (dualSin z₁ * dualCos z₂) • v := by
    rw [mul_dualNumber_coe_eq_smul, smul_smul, mul_comm]
  rw [h1, h2, h3, coe_dualNumber_sub, add_smul]
  abel

/-- Any dual polar form along a normalized Plücker axis `(l, m)` lies on Study's quadric
`unitary ℍ[ℝ[ε]]`. -/
theorem dualPolarForm_mem_unitary {l m : EuclideanSpace ℝ (Fin 3)} (hlm : IsUnitPluckerLine l m)
    (θhat : ℝ[ε]) :
    dualPolarForm θhat (dualVec l m) ∈ unitary ℍ[ℝ[ε]] := by
  let s : ScrewParams := ⟨θhat.fst, θhat.snd, l, m⟩
  have hs : s.IsNormalized := (ScrewParams.isNormalized_iff s).mpr hlm
  have heq : dualAngle s.theta s.pitch = θhat := by ext <;> simp [s]
  have h := screwToDualQuat_mem_unitary hs
  rwa [screwToDualQuat_eq_dualPolarForm, heq] at h

end DualTrigonometryAndPolar

/-! ### 2. Real Power of a Unit Dual-Quaternion -/

section UnitDualQuatPower

/-- Scale the rotation angle and pitch of screw parameters `s` by `t : ℝ` while fixing the Plücker
axis `(s.dir, s.moment)`. -/
noncomputable def ScrewParams.scale (t : ℝ) (s : ScrewParams) : ScrewParams :=
  ⟨t * s.theta, t * s.pitch, s.dir, s.moment⟩

/-- Explicit definition of `ScrewParams.scale`. -/
theorem ScrewParams.scale_def (t : ℝ) (s : ScrewParams) :
    s.scale t = ⟨t * s.theta, t * s.pitch, s.dir, s.moment⟩ := by
  rfl

/-- Scaled rotation angle `(s.scale t).theta = t * s.theta`. -/
@[simp, grind =]
theorem ScrewParams.theta_scale (t : ℝ) (s : ScrewParams) :
    (s.scale t).theta = t * s.theta := by
  rfl

/-- Scaled axial pitch `(s.scale t).pitch = t * s.pitch`. -/
@[simp, grind =]
theorem ScrewParams.pitch_scale (t : ℝ) (s : ScrewParams) :
    (s.scale t).pitch = t * s.pitch := by
  rfl

/-- Direction vector is invariant under `ScrewParams.scale`. -/
@[simp, grind =]
theorem ScrewParams.dir_scale (t : ℝ) (s : ScrewParams) :
    (s.scale t).dir = s.dir := by
  rfl

/-- Moment vector is invariant under `ScrewParams.scale`. -/
@[simp, grind =]
theorem ScrewParams.moment_scale (t : ℝ) (s : ScrewParams) :
    (s.scale t).moment = s.moment := by
  rfl

/-- Scaling by `1` leaves `s : ScrewParams` unchanged. -/
@[simp, grind =]
theorem ScrewParams.scale_one (s : ScrewParams) : s.scale 1 = s := by
  ext <;> simp

/-- Iterated scaling of screw parameters multiplies exponents. -/
theorem ScrewParams.scale_mul (a b : ℝ) (s : ScrewParams) :
    (s.scale a).scale b = s.scale (b * a) := by
  ext <;> simp [mul_assoc]

/-- Scaling screw parameters preserves `ScrewParams.IsNormalized`. -/
theorem ScrewParams.IsNormalized.scale {s : ScrewParams} (hs : s.IsNormalized) (t : ℝ) :
    (s.scale t).IsNormalized := by
  rw [ScrewParams.isNormalized_iff, ScrewParams.dir_scale, ScrewParams.moment_scale]
  exact (ScrewParams.isNormalized_iff s).mp hs

/-- Real power `ζ ^ t` of a unit dual quaternion `ζ : unitary ℍ[ℝ[ε]]`, defined by scaling the
angle and pitch of `canonicalScrew ζ` by `t : ℝ`. -/
noncomputable def unitDualQuatPow (ζ : unitary ℍ[ℝ[ε]]) (t : ℝ) : unitary ℍ[ℝ[ε]] :=
  screwToUnitaryDualQuat ((canonicalScrew ζ).scale t) ((isNormalized_canonicalScrew ζ).scale t)

/-- Explicit definition of `unitDualQuatPow`. -/
theorem unitDualQuatPow_def (ζ : unitary ℍ[ℝ[ε]]) (t : ℝ) :
    unitDualQuatPow ζ t =
      screwToUnitaryDualQuat ((canonicalScrew ζ).scale t)
        ((isNormalized_canonicalScrew ζ).scale t) := by
  rfl

/-- Polar-form representation of `unitDualQuatPow ζ t`:
`ζ ^ t = cos(t θ̂ / 2) + v̂ sin(t θ̂ / 2)` for every `ζ : unitary ℍ[ℝ[ε]]` and `t : ℝ`. -/
theorem val_unitDualQuatPow_eq_dualPolarForm (ζ : unitary ℍ[ℝ[ε]]) (t : ℝ) :
    (unitDualQuatPow ζ t).val =
      dualPolarForm (t • dualAngle (canonicalScrew ζ).theta (canonicalScrew ζ).pitch)
        (dualVec (canonicalScrew ζ).dir (canonicalScrew ζ).moment) := by
  rw [unitDualQuatPow_def, val_screwToUnitaryDualQuat, screwToDualQuat_eq_dualPolarForm,
    ScrewParams.theta_scale, ScrewParams.pitch_scale, ScrewParams.dir_scale,
    ScrewParams.moment_scale, smul_dualAngle]

/-- On principal rotational screw parameters, `unitDualQuatPow` scales the screw parameters
directly by `t`. -/
theorem unitDualQuatPow_screwToUnitaryDualQuat {s : ScrewParams} (hs : s.IsPrincipalRotational)
    (t : ℝ) :
    unitDualQuatPow (screwToUnitaryDualQuat s hs.isNormalized) t =
      screwToUnitaryDualQuat (s.scale t) (hs.isNormalized.scale t) := by
  apply Subtype.ext
  rw [unitDualQuatPow_def, val_screwToUnitaryDualQuat, val_screwToUnitaryDualQuat,
    canonicalScrew_screwToUnitaryDualQuat hs]

/-- Zeroth power of any unit dual quaternion equals `1`. -/
@[simp, grind =]
theorem unitDualQuatPow_zero (ζ : unitary ℍ[ℝ[ε]]) :
    unitDualQuatPow ζ 0 = 1 := by
  apply Subtype.ext
  rw [val_unitDualQuatPow_eq_dualPolarForm, zero_smul, dualPolarForm_zero, OneMemClass.coe_one]

/-- First power of any unit dual quaternion equals itself. -/
@[simp, grind =]
theorem unitDualQuatPow_one (ζ : unitary ℍ[ℝ[ε]]) :
    unitDualQuatPow ζ 1 = ζ := by
  apply Subtype.ext
  rw [unitDualQuatPow_def, val_screwToUnitaryDualQuat, ScrewParams.scale_one,
    screwToDualQuat_canonicalScrew]

/-- Every real power of the identity `1 : unitary ℍ[ℝ[ε]]` equals `1`. -/
@[simp, grind =]
theorem unitDualQuatPow_one_base (t : ℝ) :
    unitDualQuatPow (1 : unitary ℍ[ℝ[ε]]) t = 1 := by
  apply Subtype.ext
  rw [val_unitDualQuatPow_eq_dualPolarForm, canonicalScrew_one, dualAngle_zero, smul_zero,
    dualPolarForm_zero, OneMemClass.coe_one]

/-- Additive exponent law for real powers of a unit dual quaternion:
`unitDualQuatPow ζ (s + t) = unitDualQuatPow ζ s * unitDualQuatPow ζ t`. -/
theorem unitDualQuatPow_add (ζ : unitary ℍ[ℝ[ε]]) (s t : ℝ) :
    unitDualQuatPow ζ (s + t) = unitDualQuatPow ζ s * unitDualQuatPow ζ t := by
  apply Subtype.ext
  change (unitDualQuatPow ζ (s + t)).val = (unitDualQuatPow ζ s).val * (unitDualQuatPow ζ t).val
  rw [val_unitDualQuatPow_eq_dualPolarForm, val_unitDualQuatPow_eq_dualPolarForm,
    val_unitDualQuatPow_eq_dualPolarForm, add_smul,
    dualPolarForm_mul ((ScrewParams.isNormalized_iff _).mp (isNormalized_canonicalScrew ζ))]

/-- Negated exponent gives the multiplicative inverse:
`unitDualQuatPow ζ (-t) = (unitDualQuatPow ζ t)⁻¹`. -/
theorem unitDualQuatPow_neg (ζ : unitary ℍ[ℝ[ε]]) (t : ℝ) :
    unitDualQuatPow ζ (-t) = (unitDualQuatPow ζ t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← unitDualQuatPow_add, neg_add_cancel, unitDualQuatPow_zero]

/-- Difference of exponents in `unitDualQuatPow`. -/
theorem unitDualQuatPow_sub (ζ : unitary ℍ[ℝ[ε]]) (s t : ℝ) :
    unitDualQuatPow ζ (s - t) = unitDualQuatPow ζ s * (unitDualQuatPow ζ t)⁻¹ := by
  rw [sub_eq_add_neg, unitDualQuatPow_add, unitDualQuatPow_neg]

/-- Natural-number powers agree with `unitDualQuatPow` at cast `ℕ`. -/
theorem unitDualQuatPow_natCast (ζ : unitary ℍ[ℝ[ε]]) (n : ℕ) :
    unitDualQuatPow ζ (n : ℝ) = ζ ^ n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, unitDualQuatPow_zero, pow_zero]
  | succ n ih =>
    rw [Nat.cast_succ, unitDualQuatPow_add, ih, unitDualQuatPow_one, pow_succ]

/-- Integer powers agree with `unitDualQuatPow` at cast `ℤ`. -/
theorem unitDualQuatPow_zpow (ζ : unitary ℍ[ℝ[ε]]) (n : ℤ) :
    unitDualQuatPow ζ (n : ℝ) = ζ ^ n := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, unitDualQuatPow_natCast, zpow_natCast]
  | negSucc m =>
    rw [Int.cast_negSucc, unitDualQuatPow_neg, zpow_negSucc, unitDualQuatPow_natCast]

/-- Pure-translation power scales the translation vector linearly by `t`:
`unitDualQuatPow (rigidDualQuat 1 v) t = rigidDualQuat 1 (t • v)`. -/
theorem unitDualQuatPow_rigidDualQuat_one (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    unitDualQuatPow (rigidDualQuat 1 v) t = rigidDualQuat 1 (t • v) := by
  have hcan := canonicalScrew_rigidDualQuat_one v
  have hvr : (primalPart (rigidDualQuat 1 v).val).vecPart = 0 := by
    rw [primalPart_rigidDualQuat, OneMemClass.coe_one, Quaternion.vecPart_one]
  have hdir :
      ‖v‖ • (canonicalScrew (rigidDualQuat 1 v)).dir = v := by
    rw [canonicalScrew_def, ite_eq_right_iff.mpr (fun h ↦ absurd hvr h)]
    dsimp only
    rw [translationVec_rigidDualQuat]
    split_ifs with hv
    · rw [hv, norm_zero, zero_smul]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  apply Subtype.ext
  apply dualQuatMk_ext
  · rw [unitDualQuatPow_def, val_screwToUnitaryDualQuat, primalPart_screwToDualQuat,
      ScrewParams.theta_scale, hcan.1, mul_zero, zero_div, Real.cos_zero, Real.sin_zero,
      zero_smul, primalPart_rigidDualQuat, OneMemClass.coe_one, quat_one_eq_mkVec]
  · rw [unitDualQuatPow_def, val_screwToUnitaryDualQuat, dualPart_screwToDualQuat,
      ScrewParams.theta_scale, ScrewParams.pitch_scale, ScrewParams.dir_scale,
      ScrewParams.moment_scale, hcan.1, hcan.2.1, hcan.2.2, mul_zero, zero_div, Real.sin_zero,
      Real.cos_zero, zero_smul, zero_add, mul_one, dualPart_rigidDualQuat,
      OneMemClass.coe_one, mul_one, Quaternion.ofVec_def, Quaternion.mkVec_smul, mul_zero]
    apply Quaternion.mkVec_inj.mpr
    refine ⟨by ring, ?_⟩
    rw [show t * ‖v‖ / 2 = ((1 / 2 : ℝ) * t) * ‖v‖ by ring, ← smul_smul, hdir, smul_smul]

end UnitDualQuatPower

/-! ### 3. Screw Linear Interpolation (`ScLERP`) and Specialization to `Metric.slerp` -/

section ScLERP

/-- Screw Linear Interpolation (`ScLERP`) between unit dual quaternions `ζA` and `ζB` at parameter
`t : ℝ`: `ζA * unitDualQuatPow (ζA⁻¹ * ζB) t`. -/
noncomputable def sclerp (ζA ζB : unitary ℍ[ℝ[ε]]) (t : ℝ) : unitary ℍ[ℝ[ε]] :=
  ζA * unitDualQuatPow (ζA⁻¹ * ζB) t

/-- Explicit definition of `sclerp`. -/
theorem sclerp_def (ζA ζB : unitary ℍ[ℝ[ε]]) (t : ℝ) :
    sclerp ζA ζB t = ζA * unitDualQuatPow (ζA⁻¹ * ζB) t := by
  rfl

/-- Left endpoint identity: `sclerp ζA ζB 0 = ζA`. -/
@[simp, grind =]
theorem sclerp_zero (ζA ζB : unitary ℍ[ℝ[ε]]) :
    sclerp ζA ζB 0 = ζA := by
  rw [sclerp_def, unitDualQuatPow_zero, mul_one]

/-- Right endpoint identity: `sclerp ζA ζB 1 = ζB`. -/
@[simp, grind =]
theorem sclerp_one (ζA ζB : unitary ℍ[ℝ[ε]]) :
    sclerp ζA ζB 1 = ζB := by
  rw [sclerp_def, unitDualQuatPow_one, mul_inv_cancel_left]

/-- Idempotence of ScLERP: `sclerp ζ ζ t = ζ` for all `t : ℝ`. -/
@[simp, grind =]
theorem sclerp_self (ζ : unitary ℍ[ℝ[ε]]) (t : ℝ) :
    sclerp ζ ζ t = ζ := by
  rw [sclerp_def, inv_mul_cancel, unitDualQuatPow_one_base, mul_one]

/-- Left rigid-frame equivariance (coordinate-frame independence):
`sclerp (γ * ζA) (γ * ζB) t = γ * sclerp ζA ζB t`. -/
theorem sclerp_mul_left (γ ζA ζB : unitary ℍ[ℝ[ε]]) (t : ℝ) :
    sclerp (γ * ζA) (γ * ζB) t = γ * sclerp ζA ζB t := by
  rw [sclerp_def, sclerp_def, mul_inv_rev, mul_assoc ζA⁻¹ γ⁻¹ (γ * ζB),
    ← mul_assoc γ⁻¹ γ ζB, inv_mul_cancel, one_mul, mul_assoc]

/-- Constant screw-velocity / subdivision step law:
`(sclerp ζA ζB s)⁻¹ * sclerp ζA ζB (s + t) = unitDualQuatPow (ζA⁻¹ * ζB) t`. -/
theorem sclerp_step (ζA ζB : unitary ℍ[ℝ[ε]]) (s t : ℝ) :
    (sclerp ζA ζB s)⁻¹ * sclerp ζA ζB (s + t) = unitDualQuatPow (ζA⁻¹ * ζB) t := by
  rw [sclerp_def, sclerp_def, mul_inv_rev, unitDualQuatPow_add, mul_assoc,
    ← mul_assoc ζA⁻¹ ζA _, inv_mul_cancel, one_mul, ← mul_assoc, inv_mul_cancel, one_mul]

/-- ScLERP from `1` to a principal rotational screw unit dual quaternion scales the screw
parameters linearly by `t`. -/
theorem sclerp_one_left_screw {s : ScrewParams} (hs : s.IsPrincipalRotational) (t : ℝ) :
    sclerp 1 (screwToUnitaryDualQuat s hs.isNormalized) t =
      screwToUnitaryDualQuat (s.scale t) (hs.isNormalized.scale t) := by
  rw [sclerp_def, inv_one, one_mul, one_mul, unitDualQuatPow_screwToUnitaryDualQuat hs t]

/-- Mozzi–Chasles action of a principal screw power
`unitDualQuatPow (screwToUnitaryDualQuat s _) t`: rotates offsets about `s.dir` by `t * s.theta`
and translates along the axis by `t * s.pitch`. -/
theorem transformPoint_unitDualQuatPow {s : ScrewParams} (hs : s.IsPrincipalRotational)
    {p₀ : EuclideanSpace ℝ (Fin 3)} (hp₀ : pluckerMoment p₀ s.dir = s.moment)
    (u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    transformPoint (unitDualQuatPow (screwToUnitaryDualQuat s hs.isNormalized) t) (p₀ + u) =
      p₀ + (t * s.pitch) • s.dir +
        Quaternion.rotateVec (Quaternion.axisAngleQuat s.dir (t * s.theta / 2)) u := by
  rw [unitDualQuatPow_screwToUnitaryDualQuat hs t]
  have hp₀' : pluckerMoment p₀ (s.scale t).dir = (s.scale t).moment := hp₀
  simpa [ScrewParams.scale_def] using
    transformPoint_screwToUnitaryDualQuat (s.scale t) (hs.isNormalized.scale t) hp₀' u

private lemma inv_rigidDualQuat (q : unitary ℍ[ℝ]) (t : EuclideanSpace ℝ (Fin 3)) :
    (rigidDualQuat q t)⁻¹ = rigidDualQuat q⁻¹ (-Quaternion.rotateVec q⁻¹.val t) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [rigidDualQuat_mul, inv_mul_cancel, neg_add_cancel, rigidDualQuat_one_zero]

private lemma rotateVec_zero (q : ℍ[ℝ]) : Quaternion.rotateVec q 0 = 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) = (0 : ℝ) • 0 := (zero_smul ℝ _).symm
  conv_lhs => rw [h0]
  rw [Quaternion.rotateVec_smul, zero_smul]

private lemma star_primal_mul_eq_inner (q₁ q₂ : ℍ[ℝ]) :
    (star q₁ * q₂).re = ⟪q₁, q₂⟫_ℝ := by
  rw [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, quat_inner_eq_coords]
  ring

private lemma unitDualQuatPow_inv_of_primalPart_ne_neg_one {u : unitary ℍ[ℝ[ε]]}
    (hu : primalPart u.val ≠ -1) (t : ℝ) :
    unitDualQuatPow u⁻¹ t = (unitDualQuatPow u t)⁻¹ := by
  by_cases hvr : (primalPart u.val).vecPart ≠ 0
  · have hvr_inv : (primalPart (u⁻¹).val).vecPart ≠ 0 := by
      rw [val_inv_unitary_dualQuat, primalPart_star, Quaternion.vecPart_star]
      exact neg_ne_zero.mpr hvr
    have hcan := canonicalScrew_eq_dualQuatToScrew hvr
    have hcan_inv := canonicalScrew_eq_dualQuatToScrew hvr_inv
    have htheta : (canonicalScrew u⁻¹).theta = (canonicalScrew u).theta := by
      rw [hcan, hcan_inv, theta_dualQuatToScrew, theta_dualQuatToScrew, val_inv_unitary_dualQuat,
        primalPart_star, Quaternion.re_star]
    have hpitch : (canonicalScrew u⁻¹).pitch = (canonicalScrew u).pitch := by
      rw [hcan, hcan_inv, pitch_dualQuatToScrew, pitch_dualQuatToScrew, val_inv_unitary_dualQuat,
        dualPart_star, primalPart_star, Quaternion.re_star, Quaternion.vecPart_star, norm_neg]
    have hdir : (canonicalScrew u⁻¹).dir = -(canonicalScrew u).dir := by
      rw [hcan, hcan_inv, dir_dualQuatToScrew, dir_dualQuatToScrew, val_inv_unitary_dualQuat,
        primalPart_star, Quaternion.vecPart_star, norm_neg, smul_neg]
    have hmom : (canonicalScrew u⁻¹).moment = -(canonicalScrew u).moment := by
      rw [hcan, hcan_inv, moment_dualQuatToScrew, moment_dualQuatToScrew,
        ← hcan, ← hcan_inv, hpitch, hdir, val_inv_unitary_dualQuat, dualPart_star,
        primalPart_star, Quaternion.vecPart_star, Quaternion.re_star, norm_neg, smul_neg,
        sub_neg_eq_add, Quaternion.vecPart_star, ← smul_neg, neg_sub, sub_eq_add_neg, add_comm]
    apply Subtype.ext
    rw [← unitDualQuatPow_neg, val_unitDualQuatPow_eq_dualPolarForm,
      val_unitDualQuatPow_eq_dualPolarForm, htheta, hpitch, hdir, hmom, ← neg_dualVec]
    set θhat := dualAngle (canonicalScrew u).theta (canonicalScrew u).pitch
    set vhat := dualVec (canonicalScrew u).dir (canonicalScrew u).moment
    rw [dualPolarForm_def, dualPolarForm_def, smul_neg, neg_smul, smul_neg, dualCos_neg,
      dualSin_neg, neg_smul]
  · push Not at hvr
    have hp1 : primalPart u.val = 1 :=
      (vecPart_primalPart_eq_zero_iff u).mp hvr |>.resolve_right hu
    have hueq : u = rigidDualQuat 1 (translationVec u) := by
      apply Subtype.ext
      apply dualQuatMk_ext
      · rw [primalPart_rigidDualQuat, OneMemClass.coe_one, hp1]
      · rw [dualPart_rigidDualQuat, OneMemClass.coe_one, mul_one,
          dualPart_eq_half_translationVec_mul_primalPart, hp1, mul_one]
    have huinv : u⁻¹ = rigidDualQuat 1 (-translationVec u) := by
      conv_lhs => rw [hueq, inv_rigidDualQuat, inv_one, OneMemClass.coe_one,
        Quaternion.rotateVec_one]
    conv_lhs => rw [huinv]
    conv_rhs => rw [hueq]
    rw [unitDualQuatPow_rigidDualQuat_one, unitDualQuatPow_rigidDualQuat_one,
      inv_rigidDualQuat, inv_one, OneMemClass.coe_one, Quaternion.rotateVec_one, smul_neg]

/-- Reversal symmetry of ScLERP: `sclerp ζA ζB (1 - t) = sclerp ζB ζA t` whenever the primal
parts of `ζA` and `ζB` are non-antipodal (`primalPart ζA.val ≠ -primalPart ζB.val`). -/
theorem sclerp_symm {ζA ζB : unitary ℍ[ℝ[ε]]}
    (h : primalPart ζA.val ≠ -primalPart ζB.val) (t : ℝ) :
    sclerp ζA ζB (1 - t) = sclerp ζB ζA t := by
  have hu : primalPart (ζA⁻¹ * ζB).val ≠ -1 := by
    intro heq
    have hm : (ζA⁻¹ * ζB).val = (ζA⁻¹).val * ζB.val := rfl
    rw [hm, primalPart_mul, val_inv_unitary_dualQuat, primalPart_star] at heq
    have hmul := congrArg (primalPart ζA.val * ·) heq
    rw [← mul_assoc, Unitary.mul_star_self_of_mem (primalPart_mem_unitary ζA), one_mul,
      mul_neg, mul_one] at hmul
    exact h (neg_eq_iff_eq_neg.mp hmul.symm)
  have hinv : (ζA⁻¹ * ζB)⁻¹ = ζB⁻¹ * ζA := by
    rw [mul_inv_rev, inv_inv]
  rw [sclerp_def, sclerp_def, sub_eq_add_neg, unitDualQuatPow_add, unitDualQuatPow_one,
    ← mul_assoc, mul_inv_cancel_left, unitDualQuatPow_neg, ← hinv,
    unitDualQuatPow_inv_of_primalPart_ne_neg_one hu t]

/-- Pure-translation specialization of ScLERP reduces to Euclidean linear interpolation:
`sclerp (rigidDualQuat 1 vA) (rigidDualQuat 1 vB) t = rigidDualQuat 1 (vA + t • (vB - vA))`. -/
theorem sclerp_pure_translation (vA vB : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    sclerp (rigidDualQuat 1 vA) (rigidDualQuat 1 vB) t =
      rigidDualQuat 1 (vA + t • (vB - vA)) := by
  rw [sclerp_def, inv_rigidDualQuat, inv_one, OneMemClass.coe_one, Quaternion.rotateVec_one,
    rigidDualQuat_mul, OneMemClass.coe_one, mul_one, Quaternion.rotateVec_one, neg_add_eq_sub,
    unitDualQuatPow_rigidDualQuat_one, rigidDualQuat_mul, OneMemClass.coe_one, one_mul,
    Quaternion.rotateVec_one]

/-- Embed a unit real quaternion `q : unitary ℍ[ℝ]` on the unit sphere
`Metric.sphere (0 : ℍ[ℝ]) 1`. -/
noncomputable def quatToSphere (q : unitary ℍ[ℝ]) : Metric.sphere (0 : ℍ[ℝ]) 1 :=
  ⟨q.val, mem_sphere_zero_iff_norm.mpr (norm_unitary_quat q)⟩

/-- Explicit definition of `quatToSphere`. -/
theorem quatToSphere_def (q : unitary ℍ[ℝ]) :
    quatToSphere q = ⟨q.val, mem_sphere_zero_iff_norm.mpr (norm_unitary_quat q)⟩ := by
  rfl

/-- Underlying quaternion of `quatToSphere q` is `q.val`. -/
@[simp, grind =]
theorem coe_quatToSphere (q : unitary ℍ[ℝ]) : (quatToSphere q : ℍ[ℝ]) = q.val := by
  rfl

/-- Injectivity of `quatToSphere`. -/
theorem quatToSphere_inj {q₁ q₂ : unitary ℍ[ℝ]} :
    quatToSphere q₁ = quatToSphere q₂ ↔ q₁ = q₂ := by
  rw [Subtype.ext_iff, coe_quatToSphere, coe_quatToSphere, Subtype.ext_iff]

/-- Negation commutes with `quatToSphere`. -/
@[simp, grind =]
theorem quatToSphere_neg (q : unitary ℍ[ℝ]) :
    quatToSphere (-q) = -quatToSphere q := by
  apply Subtype.ext
  rw [coe_quatToSphere, coe_neg_sphere, coe_quatToSphere, Unitary.coe_neg]

private lemma canonicalScrew_rigidDualQuat_zero_pitch_moment (u : unitary ℍ[ℝ]) :
    (canonicalScrew (rigidDualQuat u 0)).pitch = 0 ∧
      (canonicalScrew (rigidDualQuat u 0)).moment = 0 := by
  have hdual : dualPart (rigidDualQuat u 0).val = 0 := by
    rw [dualPart_rigidDualQuat, Quaternion.ofVec_zero, zero_mul, smul_zero]
  by_cases hvr : (primalPart (rigidDualQuat u 0).val).vecPart ≠ 0
  · rw [canonicalScrew_eq_dualQuatToScrew hvr]
    refine ⟨?_, ?_⟩
    · rw [pitch_dualQuatToScrew, hdual, QuaternionAlgebra.re_zero, mul_zero, zero_mul]
    · rw [moment_dualQuatToScrew, hdual, Quaternion.vecPart_zero, pitch_dualQuatToScrew, hdual,
        QuaternionAlgebra.re_zero, mul_zero, zero_mul, zero_mul, zero_div, zero_smul, sub_zero,
        smul_zero]
  · push Not at hvr
    rw [canonicalScrew_def, ite_eq_right_iff.mpr (fun h ↦ absurd hvr h)]
    dsimp only
    rw [translationVec_rigidDualQuat, norm_zero]
    exact ⟨rfl, rfl⟩

/-- Pure-rotation invariance of ScLERP: interpolating between two pure-rotation dual quaternions
`rigidDualQuat qA 0` and `rigidDualQuat qB 0` keeps the dual part identically `0` for all `t`. -/
theorem dualPart_sclerp_pure_rotation (qA qB : unitary ℍ[ℝ]) (t : ℝ) :
    dualPart (sclerp (rigidDualQuat qA 0) (rigidDualQuat qB 0) t).val = 0 := by
  have hinv : (rigidDualQuat qA 0)⁻¹ * rigidDualQuat qB 0 = rigidDualQuat (qA⁻¹ * qB) 0 := by
    rw [inv_rigidDualQuat, rotateVec_zero, neg_zero, rigidDualQuat_mul, zero_add, rotateVec_zero]
  have hpm := canonicalScrew_rigidDualQuat_zero_pitch_moment (qA⁻¹ * qB)
  have hpow_dual :
      dualPart (unitDualQuatPow (rigidDualQuat (qA⁻¹ * qB) 0) t).val = 0 := by
    rw [unitDualQuatPow_def, val_screwToUnitaryDualQuat, dualPart_screwToDualQuat,
      ScrewParams.pitch_scale, ScrewParams.moment_scale, hpm.1, hpm.2, mul_zero, zero_div,
      neg_zero, zero_mul, zero_mul, smul_zero, zero_smul, add_zero, quat_zero_eq_mkVec]
  have hs :
      (sclerp (rigidDualQuat qA 0) (rigidDualQuat qB 0) t).val =
        (rigidDualQuat qA 0).val * (unitDualQuatPow (rigidDualQuat (qA⁻¹ * qB) 0) t).val := by
    rw [sclerp_def, hinv]
    rfl
  rw [hs, dualPart_mul, hpow_dual, mul_zero, zero_add, dualPart_rigidDualQuat,
    Quaternion.ofVec_zero, zero_mul, smul_zero, zero_mul]

/-- Pure-rotation specialization of ScLERP to classical `Metric.slerp` on `S³ ⊂ ℍ[ℝ]`:
for any non-antipodal unit quaternions `qA, qB : unitary ℍ[ℝ]` (`qA.val ≠ -qB.val`) and any
`t : ℝ`, the primal part of `sclerp (rigidDualQuat qA 0) (rigidDualQuat qB 0) t` equals
`(Metric.slerp (quatToSphere qA) (quatToSphere qB) t : ℍ[ℝ])`. -/
theorem primalPart_slerp_pure_rotation_eq_slerp {qA qB : unitary ℍ[ℝ]}
    (hq : qA.val ≠ -qB.val) (t : ℝ) :
    primalPart (sclerp (rigidDualQuat qA 0) (rigidDualQuat qB 0) t).val =
      (Metric.slerp (quatToSphere qA) (quatToSphere qB) t : ℍ[ℝ]) := by
  have hneg : quatToSphere qA ≠ -quatToSphere qB := by
    intro h
    apply hq
    have := congrArg Subtype.val h
    simpa [coe_quatToSphere, coe_neg_sphere] using this
  by_cases hAB : qA = qB
  · subst hAB
    rw [sclerp_self, primalPart_rigidDualQuat, Metric.slerp_self, coe_quatToSphere]
  · have hne : quatToSphere qA ≠ quatToSphere qB := fun h ↦ hAB (quatToSphere_inj.mp h)
    set u : unitary ℍ[ℝ] := qA⁻¹ * qB
    have hu_ne1 : u ≠ 1 := by
      intro h
      apply hAB
      have := congrArg (qA * ·) h
      simpa [u] using this.symm
    have hu_ne_neg1 : u ≠ -1 := by
      intro h
      apply hq
      have hm := congrArg (fun x : unitary ℍ[ℝ] ↦ qA.val * x.val) h
      have hval : qA.val * (qA⁻¹ * qB).val = qB.val := by
        change (qA * (qA⁻¹ * qB)).val = qB.val
        rw [mul_inv_cancel_left]
      rw [Unitary.coe_neg, OneMemClass.coe_one, mul_neg, mul_one] at hm
      exact neg_eq_iff_eq_neg.mp (hval.symm.trans hm).symm
    have hvr : (primalPart (rigidDualQuat u 0).val).vecPart ≠ 0 := by
      rw [vecPart_primalPart_ne_zero_iff, primalPart_rigidDualQuat]
      exact ⟨fun h ↦ hu_ne1 (Subtype.ext h), fun h ↦ hu_ne_neg1 (Subtype.ext h)⟩
    have hcan := canonicalScrew_eq_dualQuatToScrew hvr
    set ψ : ℝ := Real.arccos ⟪(quatToSphere qA : ℍ[ℝ]), (quatToSphere qB : ℍ[ℝ])⟫_ℝ
    have hre_u : u.val.re = ⟪(quatToSphere qA : ℍ[ℝ]), (quatToSphere qB : ℍ[ℝ])⟫_ℝ := by
      have hm : u.val = star qA.val * qB.val := rfl
      rw [hm, star_primal_mul_eq_inner, coe_quatToSphere, coe_quatToSphere]
    have hsin_pos : 0 < Real.sin ψ := Metric.sin_arccos_inner_pos_of_ne_of_ne_neg hne hneg
    have hsin_ne : Real.sin ψ ≠ 0 := hsin_pos.ne'
    have hcos_ψ : Real.cos ψ = u.val.re := by
      rw [hre_u]
      exact Real.cos_arccos (Metric.inner_unitSphere_mem_Icc _ _).1
        (Metric.inner_unitSphere_mem_Icc _ _).2
    have hnorm_u : u.val.re ^ 2 + ‖u.val.vecPart‖ ^ 2 = 1 :=
      (norm_quat_eq_one_iff u.val).mp (norm_unitary_quat u)
    have hnorm_vec : ‖u.val.vecPart‖ = Real.sin ψ := by
      rw [← hcos_ψ] at hnorm_u
      have hsq : ‖u.val.vecPart‖ ^ 2 = Real.sin ψ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq ψ]
      nlinarith [norm_nonneg u.val.vecPart, hsin_pos]
    have htheta : (canonicalScrew (rigidDualQuat u 0)).theta = 2 * ψ := by
      rw [hcan, theta_dualQuatToScrew, primalPart_rigidDualQuat, hre_u]
    have hdir : (canonicalScrew (rigidDualQuat u 0)).dir = (Real.sin ψ)⁻¹ • u.val.vecPart := by
      rw [hcan, dir_dualQuatToScrew, primalPart_rigidDualQuat, hnorm_vec]
    have hinv : (rigidDualQuat qA 0)⁻¹ * rigidDualQuat qB 0 = rigidDualQuat u 0 := by
      rw [inv_rigidDualQuat, rotateVec_zero, neg_zero, rigidDualQuat_mul, zero_add,
        rotateVec_zero]
    have hs_val :
        primalPart (sclerp (rigidDualQuat qA 0) (rigidDualQuat qB 0) t).val =
          qA.val *
            Quaternion.mkVec (Real.cos (t * ψ))
              (Real.sin (t * ψ) • (canonicalScrew (rigidDualQuat u 0)).dir) := by
      have hm :
          (sclerp (rigidDualQuat qA 0) (rigidDualQuat qB 0) t).val =
            (rigidDualQuat qA 0).val * (unitDualQuatPow (rigidDualQuat u 0) t).val := by
        rw [sclerp_def, hinv]
        rfl
      rw [hm, primalPart_mul, primalPart_rigidDualQuat, unitDualQuatPow_def,
        val_screwToUnitaryDualQuat, primalPart_screwToDualQuat, ScrewParams.theta_scale,
        ScrewParams.dir_scale, htheta, show t * (2 * ψ) / 2 = t * ψ by ring]
    have hmk :
        Quaternion.mkVec (Real.cos (t * ψ))
            (Real.sin (t * ψ) • (canonicalScrew (rigidDualQuat u 0)).dir) =
          (Real.sin ((1 - t) * ψ) / Real.sin ψ) • (1 : ℍ[ℝ]) +
            (Real.sin (t * ψ) / Real.sin ψ) • u.val := by
      conv_rhs => rw [← Quaternion.mkVec_re_vecPart u.val, quat_one_eq_mkVec, quat_smul_mkVec,
        quat_smul_mkVec, quat_add_mkVec, ← hcos_ψ]
      apply Quaternion.mkVec_inj.mpr
      refine ⟨?_, ?_⟩
      · calc Real.cos (t * ψ)
            = (Real.sin ψ * Real.cos (t * ψ)) / Real.sin ψ := by
              rw [mul_div_cancel_left₀ _ hsin_ne]
          _ = (Real.sin ((1 - t) * ψ) + Real.sin (t * ψ) * Real.cos ψ) / Real.sin ψ := by
              congr 1
              rw [show (1 - t) * ψ = ψ - t * ψ by ring, Real.sin_sub]
              ring
          _ = Real.sin ((1 - t) * ψ) / Real.sin ψ * 1 +
                Real.sin (t * ψ) / Real.sin ψ * Real.cos ψ := by
              rw [add_div, mul_one, div_mul_eq_mul_div]
      · rw [smul_zero, zero_add, hdir, smul_smul, ← div_eq_mul_inv]
    have hAB_val : qA.val * u.val = qB.val := by
      change (qA * (qA⁻¹ * qB)).val = qB.val
      rw [mul_inv_cancel_left]
    rw [hs_val, hmk, mul_add, Algebra.mul_smul_comm, mul_one, Algebra.mul_smul_comm, hAB_val,
      Metric.coe_slerp_of_ne_of_ne_neg hne hneg t]
    simp only [ψ, coe_quatToSphere]

/-- Full unitary dual-quaternion identification between pure-rotation ScLERP and `Metric.slerp`. -/
theorem sclerp_pure_rotation_eq_rigidDualQuat {qA qB : unitary ℍ[ℝ]}
    (hq : qA.val ≠ -qB.val) (t : ℝ) :
    sclerp (rigidDualQuat qA 0) (rigidDualQuat qB 0) t =
      rigidDualQuat
        ⟨(Metric.slerp (quatToSphere qA) (quatToSphere qB) t : ℍ[ℝ]),
          (mem_unitary_quat_iff _).mpr
            (mem_sphere_zero_iff_norm.mp
              (Metric.slerp (quatToSphere qA) (quatToSphere qB) t).prop)⟩
        0 := by
  apply Subtype.ext
  apply dualQuatMk_ext
  · rw [primalPart_slerp_pure_rotation_eq_slerp hq t, primalPart_rigidDualQuat]
  · rw [dualPart_sclerp_pure_rotation, dualPart_rigidDualQuat, Quaternion.ofVec_zero, zero_mul,
      smul_zero]

/-- Open-hemisphere specialization: when `0 < ⟪qA.val, qB.val⟫_ℝ`, `sclerp` on pure rotations
remains purely rotational and agrees in its primal part with `Metric.slerp` for all `t : ℝ`. -/
theorem slerp_pure_rotation_of_inner_pos {qA qB : unitary ℍ[ℝ]}
    (hpos : 0 < ⟪qA.val, qB.val⟫_ℝ) (t : ℝ) :
    primalPart (sclerp (rigidDualQuat qA 0) (rigidDualQuat qB 0) t).val =
        (Metric.slerp (quatToSphere qA) (quatToSphere qB) t : ℍ[ℝ]) ∧
      dualPart (sclerp (rigidDualQuat qA 0) (rigidDualQuat qB 0) t).val = 0 := by
  have hq : qA.val ≠ -qB.val := by
    intro h
    rw [h, inner_neg_left, real_inner_self_eq_norm_sq, norm_unitary_quat, one_pow] at hpos
    linarith
  exact ⟨primalPart_slerp_pure_rotation_eq_slerp hq t, dualPart_sclerp_pure_rotation qA qB t⟩

end ScLERP

/-! ### 4. Dual-Quaternion Linear Blending (`DLB`) and Helical ScLERP Benchmark -/

section DLBAndBenchmark

/-- Unnormalized dual-quaternion linear combination `(1 - t) • ζA + t • ζB`. -/
noncomputable def dualQuatLinearComb (ζA ζB : ℍ[ℝ[ε]]) (t : ℝ) : ℍ[ℝ[ε]] :=
  (1 - t) • ζA + t • ζB

/-- Explicit definition of `dualQuatLinearComb`. -/
theorem dualQuatLinearComb_def (ζA ζB : ℍ[ℝ[ε]]) (t : ℝ) :
    dualQuatLinearComb ζA ζB t = (1 - t) • ζA + t • ζB := by
  rfl

/-- Primal part of `dualQuatLinearComb ζA ζB t`. -/
@[simp, grind =]
theorem primalPart_dualQuatLinearComb (ζA ζB : ℍ[ℝ[ε]]) (t : ℝ) :
    primalPart (dualQuatLinearComb ζA ζB t) = (1 - t) • primalPart ζA + t • primalPart ζB := by
  rw [dualQuatLinearComb_def, primalPart_add, primalPart_smul, primalPart_smul]

/-- Dual part of `dualQuatLinearComb ζA ζB t`. -/
@[simp, grind =]
theorem dualPart_dualQuatLinearComb (ζA ζB : ℍ[ℝ[ε]]) (t : ℝ) :
    dualPart (dualQuatLinearComb ζA ζB t) = (1 - t) • dualPart ζA + t • dualPart ζB := by
  rw [dualQuatLinearComb_def, dualPart_add, dualPart_smul, dualPart_smul]

/-- Linear combination at `t = 0` equals `ζA`. -/
@[simp, grind =]
theorem dualQuatLinearComb_zero (ζA ζB : ℍ[ℝ[ε]]) :
    dualQuatLinearComb ζA ζB 0 = ζA := by
  rw [dualQuatLinearComb_def, sub_zero, one_smul, zero_smul, add_zero]

/-- Linear combination at `t = 1` equals `ζB`. -/
@[simp, grind =]
theorem dualQuatLinearComb_one (ζA ζB : ℍ[ℝ[ε]]) :
    dualQuatLinearComb ζA ζB 1 = ζB := by
  rw [dualQuatLinearComb_def, sub_self, zero_smul, zero_add, one_smul]

/-- Linear combination of identical dual quaternions is constant. -/
@[simp, grind =]
theorem dualQuatLinearComb_self (ζ : ℍ[ℝ[ε]]) (t : ℝ) :
    dualQuatLinearComb ζ ζ t = ζ := by
  rw [dualQuatLinearComb_def, ← add_smul, sub_add_cancel, one_smul]

/-- Multiplicative inverse on `ℝ[ε]` for dual numbers with nonzero scalar part:
`(a + ε b)⁻¹ = a⁻¹ - ε (b / a ^ 2)`. -/
noncomputable def dualNumberInv (z : ℝ[ε]) : ℝ[ε] :=
  TrivSqZeroExt.inl z.fst⁻¹ - TrivSqZeroExt.inr (z.snd / z.fst ^ 2)

/-- Explicit definition of `dualNumberInv`. -/
theorem dualNumberInv_def (z : ℝ[ε]) :
    dualNumberInv z = TrivSqZeroExt.inl z.fst⁻¹ - TrivSqZeroExt.inr (z.snd / z.fst ^ 2) := by
  rfl

/-- Primal part of `dualNumberInv z` is `z.fst⁻¹`. -/
@[simp, grind =]
theorem fst_dualNumberInv (z : ℝ[ε]) : (dualNumberInv z).fst = z.fst⁻¹ := by
  rw [dualNumberInv_def, fst_sub, fst_inl, fst_inr, sub_zero]

/-- Dual part of `dualNumberInv z` is `-(z.snd / z.fst ^ 2)`. -/
@[simp, grind =]
theorem snd_dualNumberInv (z : ℝ[ε]) : (dualNumberInv z).snd = -(z.snd / z.fst ^ 2) := by
  rw [dualNumberInv_def, snd_sub, snd_inl, snd_inr, zero_sub]

/-- Dual-number inverse of `1 : ℝ[ε]` is `1`. -/
@[simp, grind =]
theorem dualNumberInv_one : dualNumberInv 1 = 1 := by
  ext <;> simp

/-- Right inverse identity `z * dualNumberInv z = 1` whenever `z.fst ≠ 0`. -/
theorem mul_dualNumberInv {z : ℝ[ε]} (hz : z.fst ≠ 0) :
    z * dualNumberInv z = 1 := by
  ext
  · simp [mul_inv_cancel₀ hz]
  · simp
    field_simp [hz]
    ring

/-- Left inverse identity `dualNumberInv z * z = 1` whenever `z.fst ≠ 0`. -/
theorem dualNumberInv_mul {z : ℝ[ε]} (hz : z.fst ≠ 0) :
    dualNumberInv z * z = 1 := by
  rw [mul_comm]
  exact mul_dualNumberInv hz

/-- Normalized Dual-Quaternion Linear Blending (`DLB`) of `ζA` and `ζB` at parameter `t : ℝ`,
dividing the linear blend `(1 - t) • ζA + t • ζB` by its dual magnitude `dualNorm`. -/
noncomputable def dlb (ζA ζB : unitary ℍ[ℝ[ε]]) (t : ℝ) : ℍ[ℝ[ε]] :=
  dualNumberInv (dualNorm (dualQuatLinearComb ζA.val ζB.val t)) •
    dualQuatLinearComb ζA.val ζB.val t

/-- Explicit definition of `dlb`. -/
theorem dlb_def (ζA ζB : unitary ℍ[ℝ[ε]]) (t : ℝ) :
    dlb ζA ζB t =
      dualNumberInv (dualNorm (dualQuatLinearComb ζA.val ζB.val t)) •
        dualQuatLinearComb ζA.val ζB.val t := by
  rfl

/-- Whenever the blended primal part is nonzero, `dlb ζA ζB t` lies on Study's quadric
`unitary ℍ[ℝ[ε]]`. -/
theorem dlb_mem_unitary_of_primalPart_ne_zero {ζA ζB : unitary ℍ[ℝ[ε]]} {t : ℝ}
    (hζ : primalPart (dualQuatLinearComb ζA.val ζB.val t) ≠ 0) :
    dlb ζA ζB t ∈ unitary ℍ[ℝ[ε]] := by
  set ζ := dualQuatLinearComb ζA.val ζB.val t
  set p := primalPart ζ
  set d := dualPart ζ
  have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
  rw [dlb_def, mem_unitary_dualQuat_iff, primalPart_dualNumber_smul, dualPart_dualNumber_smul,
    fst_dualNumberInv, snd_dualNumberInv, fst_dualNorm, snd_dualNorm]
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg p)),
      inv_mul_cancel₀ hn]
  · rw [real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq p]
    field_simp [hn]
    ring

/-- For any non-antipodal primal parts `primalPart ζA.val ≠ -primalPart ζB.val` and parameter
`t ∈ [0, 1]`, the blended primal part is nonzero. -/
theorem primalPart_dualQuatLinearComb_ne_zero_of_ne_neg {ζA ζB : unitary ℍ[ℝ[ε]]} {t : ℝ}
    (h : primalPart ζA.val ≠ -primalPart ζB.val) (ht : t ∈ Set.Icc 0 1) :
    primalPart (dualQuatLinearComb ζA.val ζB.val t) ≠ 0 := by
  intro h0
  rw [primalPart_dualQuatLinearComb] at h0
  have hnorm : ‖(1 - t) • primalPart ζA.val‖ = ‖t • primalPart ζB.val‖ := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_primalPart_unitary,
    norm_primalPart_unitary, mul_one, mul_one, abs_of_nonneg (sub_nonneg.mpr ht.2),
    abs_of_nonneg ht.1] at hnorm
  have ht_half : t = 1 / 2 := by linarith
  rw [ht_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← smul_add] at h0
  have hsum : primalPart ζA.val + primalPart ζB.val = 0 :=
    (smul_eq_zero.mp h0).resolve_left (by norm_num)
  exact h (eq_neg_of_add_eq_zero_left hsum)

/-- For any unit dual quaternions with non-antipodal primal parts and `t ∈ [0, 1]`, DLB produces a
unit dual quaternion `dlb ζA ζB t ∈ unitary ℍ[ℝ[ε]]`. -/
theorem dlb_mem_unitary {ζA ζB : unitary ℍ[ℝ[ε]]} {t : ℝ}
    (h : primalPart ζA.val ≠ -primalPart ζB.val) (ht : t ∈ Set.Icc 0 1) :
    dlb ζA ζB t ∈ unitary ℍ[ℝ[ε]] :=
  dlb_mem_unitary_of_primalPart_ne_zero (primalPart_dualQuatLinearComb_ne_zero_of_ne_neg h ht)

/-- Open-hemisphere DLB normalization: whenever `0 < ⟪primalPart ζA.val, primalPart ζB.val⟫_ℝ`
and `t ∈ [0, 1]`, `dlb ζA ζB t ∈ unitary ℍ[ℝ[ε]]`. -/
theorem dlb_mem_unitary_of_inner_pos {ζA ζB : unitary ℍ[ℝ[ε]]} {t : ℝ}
    (hpos : 0 < ⟪primalPart ζA.val, primalPart ζB.val⟫_ℝ) (ht : t ∈ Set.Icc 0 1) :
    dlb ζA ζB t ∈ unitary ℍ[ℝ[ε]] := by
  have h : primalPart ζA.val ≠ -primalPart ζB.val := by
    intro heq
    rw [heq, inner_neg_left, real_inner_self_eq_norm_sq, norm_primalPart_unitary,
      one_pow] at hpos
    linarith
  exact dlb_mem_unitary h ht

/-- Every normalized DLB pose acts on `EuclideanSpace ℝ (Fin 3)` as a Euclidean `Isometry`. -/
theorem isometry_transformPoint_dlb {ζA ζB : unitary ℍ[ℝ[ε]]} {t : ℝ}
    (h : primalPart ζA.val ≠ -primalPart ζB.val) (ht : t ∈ Set.Icc 0 1) :
    Isometry (transformPoint ⟨dlb ζA ζB t, dlb_mem_unitary h ht⟩) :=
  isometry_transformPoint ⟨dlb ζA ζB t, dlb_mem_unitary h ht⟩

/-- DLB endpoint identity at `t = 0`. -/
@[simp, grind =]
theorem dlb_zero (ζA ζB : unitary ℍ[ℝ[ε]]) :
    dlb ζA ζB 0 = ζA.val := by
  rw [dlb_def, dualQuatLinearComb_zero, dualNorm_unitary, dualNumberInv_one, one_smul]

/-- DLB endpoint identity at `t = 1`. -/
@[simp, grind =]
theorem dlb_one (ζA ζB : unitary ℍ[ℝ[ε]]) :
    dlb ζA ζB 1 = ζB.val := by
  rw [dlb_def, dualQuatLinearComb_one, dualNorm_unitary, dualNumberInv_one, one_smul]

/-- DLB idempotence: blending a unit dual quaternion with itself returns `ζ.val` for all `t`. -/
@[simp, grind =]
theorem dlb_self (ζ : unitary ℍ[ℝ[ε]]) (t : ℝ) :
    dlb ζ ζ t = ζ.val := by
  rw [dlb_def, dualQuatLinearComb_self, dualNorm_unitary, dualNumberInv_one, one_smul]

private lemma dualNorm_smul_of_mem_unitary {c : ℝ[ε]} (hc : 0 < c.fst)
    {η : unitary ℍ[ℝ[ε]]} :
    dualNorm (c • η.val) = c := by
  apply TrivSqZeroExt.ext
  · rw [fst_dualNorm, primalPart_dualNumber_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc, norm_primalPart_unitary, mul_one]
  · rw [snd_dualNorm, primalPart_dualNumber_smul, dualPart_dualNumber_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos hc, norm_primalPart_unitary, mul_one,
      real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_primalPart_dualPart_unitary, real_inner_self_eq_norm_sq, norm_primalPart_unitary,
      one_pow, mul_zero, zero_add, mul_one, mul_div_cancel_left₀ _ hc.ne']

/-- Exact midpoint equivalence between DLB and ScLERP: whenever `ζA, ζB` have non-antipodal primal
parts, `dlb ζA ζB (1 / 2) = (sclerp ζA ζB (1 / 2)).val`. -/
theorem dlb_half_eq_sclerp_half {ζA ζB : unitary ℍ[ℝ[ε]]}
    (h : primalPart ζA.val ≠ -primalPart ζB.val) :
    dlb ζA ζB (1 / 2) = (sclerp ζA ζB (1 / 2)).val := by
  set u := ζA⁻¹ * ζB
  have hu : primalPart u.val ≠ -1 := by
    intro heq
    have hm : u.val = (ζA⁻¹).val * ζB.val := rfl
    rw [hm, primalPart_mul, val_inv_unitary_dualQuat, primalPart_star] at heq
    have hmul := congrArg (primalPart ζA.val * ·) heq
    rw [← mul_assoc, Unitary.mul_star_self_of_mem (primalPart_mem_unitary ζA), one_mul,
      mul_neg, mul_one] at hmul
    exact h (neg_eq_iff_eq_neg.mp hmul.symm)
  have htheta_lt : (canonicalScrew u).theta < 2 * Real.pi := by
    by_cases hvr : (primalPart u.val).vecPart ≠ 0
    · rw [canonicalScrew_eq_dualQuatToScrew hvr]
      exact (isPrincipalRotational_dualQuatToScrew hvr).theta_mem.2
    · push Not at hvr
      have hp1 : primalPart u.val = 1 :=
        (vecPart_primalPart_eq_zero_iff u).mp hvr |>.resolve_right hu
      rw [canonicalScrew_def, ite_eq_right_iff.mpr (fun h' ↦ absurd hvr h')]
      dsimp only
      have hre1 : (primalPart u.val).re = 1 := by rw [hp1, QuaternionAlgebra.re_one]
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hre1 h')]
      positivity
  set θhat := dualAngle (canonicalScrew u).theta (canonicalScrew u).pitch
  set vhat := dualVec (canonicalScrew u).dir (canonicalScrew u).moment
  set z : ℝ[ε] := (1 / 4 : ℝ) • θhat
  have hz_quarter : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • θhat) = z := by
    rw [smul_smul]
    norm_num
    rfl
  have hz_add : z + z = (1 / 2 : ℝ) • θhat := by
    rw [← two_smul ℝ z, smul_smul]
    norm_num
  have hcos_pos : 0 < (dualCos z).fst := by
    rw [fst_dualCos, fst_smul, smul_eq_mul, fst_dualAngle]
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨?_, ?_⟩
    · linarith [(theta_canonicalScrew_mem_Icc u).1, Real.pi_pos]
    · linarith
  have h1u : 1 + u.val = (2 : ℝ) • (dualCos z • (unitDualQuatPow u (1 / 2)).val) := by
    rw [eq_dualPolarForm_canonicalScrew u, val_unitDualQuatPow_eq_dualPolarForm,
      dualPolarForm_def, dualPolarForm_def, hz_quarter, ← hz_add, dualCos_add, dualSin_add]
    have hpyth : (dualSin z ^ 2 + dualCos z ^ 2 : ℝ[ε]) = 1 := dualSin_sq_add_dualCos_sq z
    have h1_coe : (1 : ℍ[ℝ[ε]]) = ((dualSin z ^ 2 + dualCos z ^ 2 : ℝ[ε]) : ℍ[ℝ[ε]]) := by
      rw [hpyth, coe_dualNumber_one]
    have hsum_cos :
        (1 : ℍ[ℝ[ε]]) + ((dualCos z * dualCos z - dualSin z * dualSin z : ℝ[ε]) : ℍ[ℝ[ε]]) =
          (2 : ℝ) • (dualCos z • (dualCos z : ℍ[ℝ[ε]])) := by
      have hring :
          dualSin z ^ 2 + dualCos z ^ 2 + (dualCos z * dualCos z - dualSin z * dualSin z) =
            (2 : ℝ) • (dualCos z * dualCos z) := by
        rw [sq, sq, two_smul]
        ring
      rw [h1_coe, ← coe_dualNumber_add, hring, coe_dualNumber_smul_real, coe_dualNumber_mul,
        dualNumber_coe_mul_eq_smul]
    have hsum_sin :
        (dualSin z * dualCos z + dualCos z * dualSin z) • vhat =
          (2 : ℝ) • (dualCos z • (dualSin z • vhat)) := by
      rw [mul_comm (dualSin z) (dualCos z), ← two_smul ℝ (dualCos z * dualSin z), smul_assoc,
        smul_smul]
    rw [← add_assoc, hsum_cos, hsum_sin, ← smul_add, ← smul_add]
  have hcomb :
      dualQuatLinearComb ζA.val ζB.val (1 / 2) =
        dualCos z • (sclerp ζA ζB (1 / 2)).val := by
    have hsmul_comm :
        ζA.val * (dualCos z • (unitDualQuatPow u (1 / 2)).val) =
          dualCos z • (ζA.val * (unitDualQuatPow u (1 / 2)).val) := by
      rw [Algebra.mul_smul_comm]
    have hmul_u : ζA.val * (1 + u.val) = ζA.val + ζB.val := by
      have hAB : ζA.val * u.val = ζB.val := by
        change (ζA * (ζA⁻¹ * ζB)).val = ζB.val
        rw [mul_inv_cancel_left]
      rw [mul_add, mul_one, hAB]
    rw [dualQuatLinearComb_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← smul_add, ← hmul_u,
      h1u, Algebra.mul_smul_comm, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
      hsmul_comm]
    rfl
  rw [dlb_def, hcomb, dualNorm_smul_of_mem_unitary hcos_pos, smul_smul,
    dualNumberInv_mul hcos_pos.ne', one_smul]

/-- Joint non-degenerate helical ScLERP and DLB benchmark: interpolating from `1` to the
off-origin `90°` helical screw motion `ζ₁` (`θ = π / 2`, pitch `4`, axis through `(1, 0, 0)` in
direction `(0, 0, 1)`) at `t = 1 / 2` yields the `45°` screw motion (`θ = π / 4`, pitch `2`) along
the same off-origin Plücker line, translating `(1, 0, 0)` to `(1, 0, 2)` while preserving all
Euclidean distances and coinciding with `dlb 1 ζ₁ (1 / 2)` on Study's quadric. -/
theorem sclerp_helical_midpoint_benchmark :
    let p0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let l : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    let m : EuclideanSpace ℝ (Fin 3) := pluckerMoment p0 l
    let s1 : ScrewParams := ⟨Real.pi / 2, 4, l, m⟩
    let sHalf : ScrewParams := ⟨Real.pi / 4, 2, l, m⟩
    ∃ hs1 : s1.IsPrincipalRotational, ∃ hsHalf : sHalf.IsPrincipalRotational,
      let ζ₁ := screwToUnitaryDualQuat s1 hs1.isNormalized
      m = WithLp.toLp 2 ![0, -1, 0] ∧
      m ≠ 0 ∧
      sclerp 1 ζ₁ (1 / 2) = screwToUnitaryDualQuat sHalf hsHalf.isNormalized ∧
      canonicalScrew (sclerp 1 ζ₁ (1 / 2)) = sHalf ∧
      transformPoint (sclerp 1 ζ₁ (1 / 2)) p0 = WithLp.toLp 2 ![1, 0, 2] ∧
      Isometry (transformPoint (sclerp 1 ζ₁ (1 / 2))) ∧
      dlb 1 ζ₁ (1 / 2) ∈ unitary ℍ[ℝ[ε]] ∧
      dlb 1 ζ₁ (1 / 2) = (sclerp 1 ζ₁ (1 / 2)).val := by
  intro p0 l m s1 sHalf
  have hl : ‖l‖ = 1 := by
    have hsq : ‖l‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp [l]
    nlinarith [norm_nonneg l]
  have hm : m = WithLp.toLp 2 ![0, -1, 0] := by
    ext i
    fin_cases i <;> simp [m, p0, l, pluckerMoment_def]
  have hm_ne : m ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
    rw [hm] at h1
    norm_num at h1
  have hunit : IsUnitPluckerLine l m := isUnitPluckerLine_pluckerMoment hl p0
  have hs1 : s1.IsPrincipalRotational := by
    rw [ScrewParams.isPrincipalRotational_iff]
    refine ⟨(ScrewParams.isNormalized_iff s1).mpr hunit, ?_, ?_⟩
    · change 0 < Real.pi / 2
      positivity
    · change Real.pi / 2 < 2 * Real.pi
      linarith [Real.pi_pos]
  have hsHalf : sHalf.IsPrincipalRotational := by
    rw [ScrewParams.isPrincipalRotational_iff]
    refine ⟨(ScrewParams.isNormalized_iff sHalf).mpr hunit, ?_, ?_⟩
    · change 0 < Real.pi / 4
      positivity
    · change Real.pi / 4 < 2 * Real.pi
      linarith [Real.pi_pos]
  have hne :
      primalPart (1 : unitary ℍ[ℝ[ε]]).val ≠
        -primalPart (screwToUnitaryDualQuat s1 hs1.isNormalized).val := by
    intro heq
    have hre := congrArg QuaternionAlgebra.re heq
    rw [OneMemClass.coe_one, primalPart_one, val_screwToUnitaryDualQuat,
      QuaternionAlgebra.re_one, QuaternionAlgebra.re_neg, re_primalPart_screwToDualQuat,
      show s1.theta / 2 = Real.pi / 4 by simp [s1]; ring, Real.cos_pi_div_four] at hre
    have hpos : 0 < √2 / 2 := by positivity
    linarith
  refine ⟨hs1, hsHalf, hm, hm_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hscale : s1.scale (1 / 2) = sHalf := by
      ext <;> simp [s1, sHalf] <;> ring
    rw [sclerp_one_left_screw hs1 (1 / 2)]
    congr 1
  · have hscale : s1.scale (1 / 2) = sHalf := by
      ext <;> simp [s1, sHalf] <;> ring
    rw [sclerp_one_left_screw hs1 (1 / 2)]
    have hcongr :
        screwToUnitaryDualQuat (s1.scale (1 / 2)) (hs1.isNormalized.scale (1 / 2)) =
          screwToUnitaryDualQuat sHalf hsHalf.isNormalized := by
      congr 1
    rw [hcongr, canonicalScrew_screwToUnitaryDualQuat hsHalf]
  · have hscale : s1.scale (1 / 2) = sHalf := by
      ext <;> simp [s1, sHalf] <;> ring
    rw [sclerp_one_left_screw hs1 (1 / 2)]
    have hcongr :
        screwToUnitaryDualQuat (s1.scale (1 / 2)) (hs1.isNormalized.scale (1 / 2)) =
          screwToUnitaryDualQuat sHalf hsHalf.isNormalized := by
      congr 1
    rw [hcongr, transformPoint_screw_axis_point sHalf hsHalf.isNormalized rfl]
    ext i
    fin_cases i <;> simp [p0, sHalf, l]
  · exact isometry_transformPoint _
  · exact dlb_mem_unitary hne ⟨by norm_num, by norm_num⟩
  · exact dlb_half_eq_sclerp_half hne

end DLBAndBenchmark

end Papers.arxiv_2303_14765
