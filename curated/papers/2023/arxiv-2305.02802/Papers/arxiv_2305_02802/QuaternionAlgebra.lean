module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Kenwright, "Dual-Quaternion
   Fourier Transform", arXiv:2305.02802 (v1), https://arxiv.org/abs/2305.02802. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.AxisAngle
public import PaperLib.Analysis.Fourier.QuaternionFourier
public import Mathlib.Algebra.Star.Unitary

/-!
# Quaternion Algebra, Exponentials, and Logarithms

This file formalizes the quaternion algebra, signal-representation, exponential, polar-form, and
logarithm background over Hamilton's real quaternions `ℍ[ℝ]` (`Quaternion ℝ`) in Lean with
standard axioms.

## Main declarations

* `IsPureQuat`, `IsUnitQuat`, `isPureQuat_iff_star_eq_neg`, `IsUnitQuat.inv_eq_star`: pure
  quaternions (`Quaternion.IsPure q`, `q.re = 0`) and unit quaternions (`q ∈ unitary ℍ[ℝ]`,
  `‖q‖ = 1`) with algebraic closure and conjugation identities.
* `quat_eq_re_add_imI_imJ_imK`, `hamilton_basis_relations`, `quatI_mul_quatJ_ne_quatJ_mul_quatI`,
  `quat_mul_not_comm`, `star_eq_re_sub_imI_imJ_imK`, `norm_quat_eq_sqrt`: Cartesian basis
  expansion, Hamilton multiplication table, non-commutativity, conjugation, and Euclidean modulus.
* `unitPureDiag`, `isPureQuat_unitPureDiag`, `isUnitQuat_unitPureDiag`, `unitPureDiag_sq`:
  canonical unit pure diagonal quaternion `(1 / √3) • (i + j + k)` satisfying `unitPureDiag ^ 2 =
  -1`.
* `quatScalarPart`, `quatVectorPart`, `quat_eq_scalarPart_add_vectorPart`,
  `quatVectorPart_eq_imI_imJ_imK`, `isPureQuat_quatVectorPart`, `star_eq_scalarPart_sub_vectorPart`:
  scalar-vector decomposition `q = s(q) + v(q)` and conjugate sign inversion.
* `pureQuatSignal`, `isPureQuat_pureQuatSignal`, `norm_pureQuatSignal`: three-channel pure
  quaternion signal `f(t) = x(t) i + y(t) j + z(t) k` for coupled three-axis Euler displacements.
* `sq_eq_neg_norm_sq_iff_isPureQuat`, `inv_norm_smul_sq_eq_neg_one_of_isPureQuat`,
  `exp_eq_cos_add_sin_div_norm_of_isPureQuat`, `isUnitQuat_exp_of_isPureQuat`,
  `tendsto_cos_add_sin_div_norm_nhds_zero`, `exp_zero_and_tendsto_cos_add_sin_div_norm`,
  `exp_quat_eq_exp_re_smul`: exact pure-quaternion characterization of `q ^ 2 = -‖q‖ ^ 2`,
  Euler's formula for pure quaternion exponentials, continuity and value `1` at `q = 0`, and the
  general quaternion exponential formula.
* `exp_coe_pi_ne_cos_add_sin_div_norm`, `exists_quat_exp_ne_cos_add_sin_div_norm`,
  `exp_one_ne_cos_add_sin_div_norm`, `exists_unitQuat_exp_ne_cos_add_sin_div_norm`: explicit
  counterexamples at `q = π` and at the unit quaternion `q = 1` showing that the unscaled
  trigonometric exponential formula requires `IsPureQuat q`.
* `exists_polar_form_of_ne_zero`, `quatLog`, `exp_quatLog`, `exists_exp_eq_of_ne_zero`,
  `quatLog_exp_of_isPureQuat_of_norm_lt_pi`, `quatLog_exp_of_norm_im_lt_pi`: polar decomposition
  and explicit logarithm right and principal-strip left inverses for nonzero quaternions.

## Source correspondence

Corresponds to `arXiv:2305.02802v1` (`paper.tex`), Section 3:
* Section 3.1 (`\label{sec:quaternions}`):
  - Cartesian form and `\label{eq:complex}`: `quat_eq_re_add_imI_imJ_imK`,
    `hamilton_basis_relations`, `quatI_mul_quatJ_ne_quatJ_mul_quatI`, `quat_mul_not_comm`.
  - Conjugate and modulus: `star_eq_re_sub_imI_imJ_imK`, `norm_quat_eq_sqrt`.
  - Pure and unit quaternions, diagonal example `(i + j + k) / √3`: `IsPureQuat`, `IsUnitQuat`,
    `unitPureDiag`, `isPureQuat_unitPureDiag`, `isUnitQuat_unitPureDiag`, `unitPureDiag_sq`.
  - Scalar and vector parts (`\label{eq:complex1}`, `\label{eq:complex2}`): `quatScalarPart`,
    `quatVectorPart`, `quat_eq_scalarPart_add_vectorPart`, `quatVectorPart_eq_imI_imJ_imK`,
    `isPureQuat_quatVectorPart`, `star_eq_scalarPart_sub_vectorPart`.
  - Three-channel pure-quaternion joint signal: `pureQuatSignal`, `isPureQuat_pureQuatSignal`,
    `norm_pureQuatSignal`.
* Section 3.2 (`\label{eq:quatlog}`):
  - Pure-quaternion exponential and `q ^ 2 = -|q| ^ 2`: `sq_eq_neg_norm_sq_iff_isPureQuat`,
    `inv_norm_smul_sq_eq_neg_one_of_isPureQuat`, `exp_eq_cos_add_sin_div_norm_of_isPureQuat`,
    `isUnitQuat_exp_of_isPureQuat`, `tendsto_cos_add_sin_div_norm_nhds_zero`,
    `exp_zero_and_tendsto_cos_add_sin_div_norm`, `exp_quat_eq_exp_re_smul`.
  - Polar decomposition and logarithms of nonzero quaternions: `exists_polar_form_of_ne_zero`,
    `quatLog`, `exp_quatLog`, `exists_exp_eq_of_ne_zero`,
    `quatLog_exp_of_isPureQuat_of_norm_lt_pi`, `quatLog_exp_of_norm_im_lt_pi`.
-/

public section

namespace Papers.arxiv_2305_02802

open Filter
open scoped Quaternion Topology

/-! ### 1. Pure and unit quaternions -/

/-- A quaternion `q : ℍ[ℝ]` is pure if its real (scalar) part vanishes (`Quaternion.IsPure q`). -/
abbrev IsPureQuat (q : ℍ[ℝ]) : Prop :=
  Quaternion.IsPure q

/-- Unfolding equation for `IsPureQuat`. -/
theorem isPureQuat_def (q : ℍ[ℝ]) : IsPureQuat q = (q.re = 0) :=
  propext Quaternion.isPure_iff

@[grind =]
theorem isPureQuat_iff {q : ℍ[ℝ]} : IsPureQuat q ↔ q.re = 0 :=
  Quaternion.isPure_iff

/-- Zero is a pure quaternion. -/
protected theorem IsPureQuat.zero : IsPureQuat 0 :=
  Quaternion.isPure_zero

/-- Pure quaternions are closed under addition. -/
protected theorem IsPureQuat.add {p q : ℍ[ℝ]} (hp : IsPureQuat p) (hq : IsPureQuat q) :
    IsPureQuat (p + q) :=
  Quaternion.IsPure.add hp hq

/-- Pure quaternions are closed under negation. -/
protected theorem IsPureQuat.neg {q : ℍ[ℝ]} (hq : IsPureQuat q) : IsPureQuat (-q) :=
  Quaternion.IsPure.neg hq

/-- Pure quaternions are closed under subtraction. -/
protected theorem IsPureQuat.sub {p q : ℍ[ℝ]} (hp : IsPureQuat p) (hq : IsPureQuat q) :
    IsPureQuat (p - q) :=
  Quaternion.IsPure.sub hp hq

/-- Pure quaternions are closed under real scalar multiplication. -/
protected theorem IsPureQuat.smul (r : ℝ) {q : ℍ[ℝ]} (hq : IsPureQuat q) :
    IsPureQuat (r • q) :=
  Quaternion.IsPure.smul r hq

/-- A quaternion is pure if and only if quaternion conjugation negates it. -/
theorem isPureQuat_iff_star_eq_neg {q : ℍ[ℝ]} : IsPureQuat q ↔ star q = -q := by
  rw [isPureQuat_iff, ← Quaternion.star_eq_neg]

/-- The imaginary basis unit `i` is a pure quaternion. -/
theorem isPureQuat_quatI : IsPureQuat Quaternion.quatI := by simp

/-- The imaginary basis unit `j` is a pure quaternion. -/
theorem isPureQuat_quatJ : IsPureQuat Quaternion.quatJ := by simp

/-- The imaginary basis unit `k` is a pure quaternion. -/
theorem isPureQuat_quatK : IsPureQuat Quaternion.quatK := by simp

/-- A quaternion `q : ℍ[ℝ]` is a unit quaternion if `q ∈ unitary ℍ[ℝ]` (`‖q‖ = 1`). -/
abbrev IsUnitQuat (q : ℍ[ℝ]) : Prop :=
  q ∈ unitary ℍ[ℝ]

/-- Characterization of unit quaternions via `Quaternion.normSq`. -/
theorem isUnitQuat_iff_normSq_eq_one {q : ℍ[ℝ]} : IsUnitQuat q ↔ Quaternion.normSq q = 1 := by
  change q ∈ unitary ℍ[ℝ] ↔ Quaternion.normSq q = 1
  rw [Unitary.mem_iff]
  have h1 : star q * q = ((Quaternion.normSq q : ℝ) : ℍ[ℝ]) := by
    ext <;> simp [Quaternion.normSq_def', sq] <;> ring
  have h2 : q * star q = ((Quaternion.normSq q : ℝ) : ℍ[ℝ]) := by
    ext <;> simp [Quaternion.normSq_def', sq] <;> ring
  rw [h1, h2, and_self]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Quaternion.coe_one]⟩
  simpa using congr_arg QuaternionAlgebra.re h

@[grind =]
theorem isUnitQuat_iff {q : ℍ[ℝ]} : IsUnitQuat q ↔ ‖q‖ = 1 := by
  rw [isUnitQuat_iff_normSq_eq_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, h, Real.sqrt_one]
  · rw [Quaternion.normSq_eq_norm_mul_self, h, mul_one]

/-- Unfolding equation for `IsUnitQuat`. -/
theorem isUnitQuat_def (q : ℍ[ℝ]) : IsUnitQuat q = (‖q‖ = 1) :=
  propext isUnitQuat_iff

/-- Every unit quaternion is nonzero. -/
protected theorem IsUnitQuat.ne_zero {q : ℍ[ℝ]} (hq : IsUnitQuat q) : q ≠ 0 := by
  intro h0
  have h1 : ‖q‖ = 1 := isUnitQuat_iff.mp hq
  simp [h0] at h1

/-- A unit quaternion has squared norm `Quaternion.normSq q = 1`. -/
protected theorem IsUnitQuat.normSq_eq_one {q : ℍ[ℝ]} (hq : IsUnitQuat q) :
    Quaternion.normSq q = 1 :=
  isUnitQuat_iff_normSq_eq_one.mp hq

/-- The multiplicative identity `1` is a unit quaternion. -/
protected theorem IsUnitQuat.one : IsUnitQuat 1 :=
  Submonoid.one_mem _

/-- Unit quaternions are closed under negation. -/
protected theorem IsUnitQuat.neg {q : ℍ[ℝ]} (hq : IsUnitQuat q) : IsUnitQuat (-q) := by
  rw [isUnitQuat_iff, norm_neg]
  exact isUnitQuat_iff.mp hq

/-- Unit quaternions are closed under multiplication. -/
protected theorem IsUnitQuat.mul {p q : ℍ[ℝ]} (hp : IsUnitQuat p) (hq : IsUnitQuat q) :
    IsUnitQuat (p * q) :=
  Submonoid.mul_mem _ hp hq

/-- Unit quaternions are closed under conjugation. -/
protected theorem IsUnitQuat.star {q : ℍ[ℝ]} (hq : IsUnitQuat q) : IsUnitQuat (star q) :=
  Unitary.star_mem hq

/-- For a unit quaternion, the multiplicative inverse coincides with the quaternion conjugate. -/
protected theorem IsUnitQuat.inv_eq_star {q : ℍ[ℝ]} (hq : IsUnitQuat q) : q⁻¹ = star q := by
  rw [Quaternion.inv_def, hq.normSq_eq_one, inv_one, one_smul]

/-- Unit quaternions are closed under multiplicative inversion. -/
protected theorem IsUnitQuat.inv {q : ℍ[ℝ]} (hq : IsUnitQuat q) : IsUnitQuat q⁻¹ := by
  rw [hq.inv_eq_star]
  exact Unitary.star_mem hq

/-- Normalizing any nonzero quaternion by its Euclidean norm produces a unit quaternion. -/
theorem isUnitQuat_inv_norm_smul {q : ℍ[ℝ]} (hq : q ≠ 0) : IsUnitQuat (‖q‖⁻¹ • q) := by
  have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  rw [isUnitQuat_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

/-! ### 2. Cartesian basis expansion, Hamilton rules, conjugate, and modulus -/

/-- Cartesian basis decomposition `q = w + x i + y j + z k` of any real quaternion. -/
theorem quat_eq_re_add_imI_imJ_imK (q : ℍ[ℝ]) :
    q =
      (q.re : ℍ[ℝ]) + q.imI • Quaternion.quatI +
        q.imJ • Quaternion.quatJ + q.imK • Quaternion.quatK := by
  ext <;> simp

/-- Hamilton's multiplication identities for the quaternion imaginary units `i`, `j`, and `k`. -/
theorem hamilton_basis_relations :
    Quaternion.quatI * Quaternion.quatJ = Quaternion.quatK ∧
      Quaternion.quatJ * Quaternion.quatK = Quaternion.quatI ∧
      Quaternion.quatK * Quaternion.quatI = Quaternion.quatJ ∧
      Quaternion.quatJ * Quaternion.quatI = -Quaternion.quatK ∧
      Quaternion.quatK * Quaternion.quatJ = -Quaternion.quatI ∧
      Quaternion.quatI * Quaternion.quatK = -Quaternion.quatJ ∧
      Quaternion.quatI ^ 2 = -1 ∧
      Quaternion.quatJ ^ 2 = -1 ∧
      Quaternion.quatK ^ 2 = -1 ∧
      Quaternion.quatI * Quaternion.quatJ * Quaternion.quatK = -1 := by
  simp [sq]

/-- Explicit non-commutativity of the basis units `i` and `j` (`i * j ≠ j * i`). -/
theorem quatI_mul_quatJ_ne_quatJ_mul_quatI :
    Quaternion.quatI * Quaternion.quatJ ≠ Quaternion.quatJ * Quaternion.quatI := by
  intro h
  have hK := congr_arg QuaternionAlgebra.imK h
  simp at hK
  linarith

/-- Quaternion multiplication on `ℍ[ℝ]` is not commutative. -/
theorem quat_mul_not_comm : ¬ ∀ p q : ℍ[ℝ], p * q = q * p := by
  push Not
  exact ⟨Quaternion.quatI, Quaternion.quatJ, quatI_mul_quatJ_ne_quatJ_mul_quatI⟩

/-- Cartesian coordinate expansion `q* = w - x i - y j - z k` of the quaternion conjugate. -/
theorem star_eq_re_sub_imI_imJ_imK (q : ℍ[ℝ]) :
    star q =
      (q.re : ℍ[ℝ]) - q.imI • Quaternion.quatI -
        q.imJ • Quaternion.quatJ - q.imK • Quaternion.quatK := by
  ext <;> simp

/-- Euclidean modulus formula `‖q‖ = √(w² + x² + y² + z²)` for a quaternion `q : ℍ[ℝ]`. -/
theorem norm_quat_eq_sqrt (q : ℍ[ℝ]) :
    ‖q‖ = Real.sqrt (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']

/-! ### 3. Diagonal unit pure quaternion benchmark -/

/-- The symmetric diagonal unit pure quaternion `(i + j + k) / √3`. -/
noncomputable def unitPureDiag : ℍ[ℝ] :=
  (1 / Real.sqrt 3 : ℝ) • (Quaternion.quatI + Quaternion.quatJ + Quaternion.quatK)

/-- Unfolding equation for `unitPureDiag`. -/
theorem unitPureDiag_def :
    unitPureDiag =
      (1 / Real.sqrt 3 : ℝ) • (Quaternion.quatI + Quaternion.quatJ + Quaternion.quatK) :=
  (rfl)

@[simp, grind =]
theorem re_unitPureDiag : unitPureDiag.re = 0 := by simp [unitPureDiag]

@[simp, grind =]
theorem imI_unitPureDiag : unitPureDiag.imI = 1 / Real.sqrt 3 := by simp [unitPureDiag]

@[simp, grind =]
theorem imJ_unitPureDiag : unitPureDiag.imJ = 1 / Real.sqrt 3 := by simp [unitPureDiag]

@[simp, grind =]
theorem imK_unitPureDiag : unitPureDiag.imK = 1 / Real.sqrt 3 := by simp [unitPureDiag]

/-- The diagonal quaternion `(i + j + k) / √3` is pure. -/
theorem isPureQuat_unitPureDiag : IsPureQuat unitPureDiag := by simp

/-- The diagonal quaternion `(i + j + k) / √3` has unit Euclidean norm. -/
theorem isUnitQuat_unitPureDiag : IsUnitQuat unitPureDiag := by
  rw [isUnitQuat_iff, norm_quat_eq_sqrt, re_unitPureDiag, imI_unitPureDiag, imJ_unitPureDiag,
    imK_unitPureDiag]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hsum :
      (0 : ℝ) ^ 2 + (1 / Real.sqrt 3) ^ 2 + (1 / Real.sqrt 3) ^ 2 + (1 / Real.sqrt 3) ^ 2 = 1 := by
    field_simp [hne]
    rw [hs]
    ring
  rw [hsum, Real.sqrt_one]

/-- Squaring `(i + j + k) / √3` yields `-1`. -/
theorem unitPureDiag_sq : unitPureDiag ^ 2 = -1 := by
  rw [Quaternion.sq_eq_neg_normSq.mpr (isPureQuat_iff.mp isPureQuat_unitPureDiag),
    isUnitQuat_unitPureDiag.normSq_eq_one, Quaternion.coe_one]

/-! ### 4. Scalar-vector decomposition and three-channel pure-quaternion signals -/

/-- Scalar part `s(q) = (q.re : ℍ[ℝ])` of a quaternion embedded in `ℍ[ℝ]`. -/
def quatScalarPart (q : ℍ[ℝ]) : ℍ[ℝ] :=
  (q.re : ℍ[ℝ])

/-- Vector (pure imaginary) part `v(q) = q.im` of a quaternion in `ℍ[ℝ]`. -/
def quatVectorPart (q : ℍ[ℝ]) : ℍ[ℝ] :=
  q.im

/-- Unfolding equation for `quatScalarPart`. -/
theorem quatScalarPart_def (q : ℍ[ℝ]) : quatScalarPart q = (q.re : ℍ[ℝ]) :=
  (rfl)

/-- Unfolding equation for `quatVectorPart`. -/
theorem quatVectorPart_def (q : ℍ[ℝ]) : quatVectorPart q = q.im :=
  (rfl)

@[simp, grind =]
theorem re_quatScalarPart (q : ℍ[ℝ]) : (quatScalarPart q).re = q.re := (rfl)

@[simp, grind =]
theorem imI_quatScalarPart (q : ℍ[ℝ]) : (quatScalarPart q).imI = 0 := (rfl)

@[simp, grind =]
theorem imJ_quatScalarPart (q : ℍ[ℝ]) : (quatScalarPart q).imJ = 0 := (rfl)

@[simp, grind =]
theorem imK_quatScalarPart (q : ℍ[ℝ]) : (quatScalarPart q).imK = 0 := (rfl)

@[simp, grind =]
theorem re_quatVectorPart (q : ℍ[ℝ]) : (quatVectorPart q).re = 0 := (rfl)

@[simp, grind =]
theorem imI_quatVectorPart (q : ℍ[ℝ]) : (quatVectorPart q).imI = q.imI := (rfl)

@[simp, grind =]
theorem imJ_quatVectorPart (q : ℍ[ℝ]) : (quatVectorPart q).imJ = q.imJ := (rfl)

@[simp, grind =]
theorem imK_quatVectorPart (q : ℍ[ℝ]) : (quatVectorPart q).imK = q.imK := (rfl)

/-- Additive decomposition `q = s(q) + v(q)` of a quaternion into scalar and vector parts. -/
theorem quat_eq_scalarPart_add_vectorPart (q : ℍ[ℝ]) :
    q = quatScalarPart q + quatVectorPart q := by
  rw [quatScalarPart_def, quatVectorPart_def, Quaternion.re_add_im]

/-- Cartesian expansion `v(q) = x i + y j + z k` of the quaternion vector part. -/
theorem quatVectorPart_eq_imI_imJ_imK (q : ℍ[ℝ]) :
    quatVectorPart q =
      q.imI • Quaternion.quatI + q.imJ • Quaternion.quatJ + q.imK • Quaternion.quatK := by
  ext <;> simp

/-- The vector part `v(q)` of any quaternion is a pure quaternion. -/
theorem isPureQuat_quatVectorPart (q : ℍ[ℝ]) : IsPureQuat (quatVectorPart q) := by simp

/-- A quaternion is pure if and only if it equals its vector part. -/
theorem isPureQuat_iff_eq_quatVectorPart {q : ℍ[ℝ]} :
    IsPureQuat q ↔ q = quatVectorPart q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isPureQuat_quatVectorPart q⟩
  ext <;> simp [isPureQuat_iff.mp h]

/-- Quaternion conjugation inverts the sign of the vector part: `q* = s(q) - v(q)`. -/
theorem star_eq_scalarPart_sub_vectorPart (q : ℍ[ℝ]) :
    star q = quatScalarPart q - quatVectorPart q := by
  ext <;> simp

/-- Three-channel pure-quaternion joint signal `f(t) = x(t) i + y(t) j + z(t) k` encoding coupled
Euler angle displacements over time. -/
def pureQuatSignal (x y z : ℝ → ℝ) (t : ℝ) : ℍ[ℝ] :=
  x t • Quaternion.quatI + y t • Quaternion.quatJ + z t • Quaternion.quatK

/-- Unfolding equation for `pureQuatSignal`. -/
theorem pureQuatSignal_def (x y z : ℝ → ℝ) (t : ℝ) :
    pureQuatSignal x y z t =
      x t • Quaternion.quatI + y t • Quaternion.quatJ + z t • Quaternion.quatK :=
  (rfl)

@[simp, grind =]
theorem re_pureQuatSignal (x y z : ℝ → ℝ) (t : ℝ) : (pureQuatSignal x y z t).re = 0 := by
  simp [pureQuatSignal]

@[simp, grind =]
theorem imI_pureQuatSignal (x y z : ℝ → ℝ) (t : ℝ) : (pureQuatSignal x y z t).imI = x t := by
  simp [pureQuatSignal]

@[simp, grind =]
theorem imJ_pureQuatSignal (x y z : ℝ → ℝ) (t : ℝ) : (pureQuatSignal x y z t).imJ = y t := by
  simp [pureQuatSignal]

@[simp, grind =]
theorem imK_pureQuatSignal (x y z : ℝ → ℝ) (t : ℝ) : (pureQuatSignal x y z t).imK = z t := by
  simp [pureQuatSignal]

/-- Every value of `pureQuatSignal x y z` is a pure quaternion. -/
theorem isPureQuat_pureQuatSignal (x y z : ℝ → ℝ) (t : ℝ) :
    IsPureQuat (pureQuatSignal x y z t) := by simp

/-- Pointwise Euclidean norm `√(x(t)² + y(t)² + z(t)²)` of `pureQuatSignal x y z`. -/
theorem norm_pureQuatSignal (x y z : ℝ → ℝ) (t : ℝ) :
    ‖pureQuatSignal x y z t‖ = Real.sqrt (x t ^ 2 + y t ^ 2 + z t ^ 2) := by
  rw [norm_quat_eq_sqrt]; simp

/-! ### 5. Quaternion exponentials and pure-quaternion characterization -/

/-- A quaternion satisfies `q ^ 2 = -‖q‖ ^ 2` in `ℍ[ℝ]` if and only if `q` is pure. -/
theorem sq_eq_neg_norm_sq_iff_isPureQuat {q : ℍ[ℝ]} :
    q ^ 2 = -((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) ↔ IsPureQuat q := by
  rw [sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.sq_eq_neg_normSq, isPureQuat_iff]

/-- Every unit pure quaternion squares to `-1`. -/
theorem sq_eq_neg_one_of_isPureQuat_of_isUnitQuat {u : ℍ[ℝ]} (hp : IsPureQuat u)
    (hu : IsUnitQuat u) : u ^ 2 = -1 := by
  rw [sq_eq_neg_norm_sq_iff_isPureQuat.mpr hp, isUnitQuat_iff.mp hu]
  simp

/-- For any nonzero pure quaternion `q`, the normalized direction `‖q‖⁻¹ • q` squares to `-1`,
acting as an imaginary square root of `-1`. -/
theorem inv_norm_smul_sq_eq_neg_one_of_isPureQuat {q : ℍ[ℝ]} (hq : IsPureQuat q) (hq0 : q ≠ 0) :
    (‖q‖⁻¹ • q) ^ 2 = -1 :=
  sq_eq_neg_one_of_isPureQuat_of_isUnitQuat (hq.smul ‖q‖⁻¹) (isUnitQuat_inv_norm_smul hq0)

/-- Closed-form exponential `exp q = cos ‖q‖ + (sin ‖q‖ / ‖q‖) • q` for any pure quaternion `q`. -/
theorem exp_eq_cos_add_sin_div_norm_of_isPureQuat {q : ℍ[ℝ]} (hq : IsPureQuat q) :
    NormedSpace.exp q = ↑(Real.cos ‖q‖) + (Real.sin ‖q‖ / ‖q‖) • q :=
  Quaternion.exp_of_re_eq_zero q (isPureQuat_iff.mp hq)

/-- The exponential of any pure quaternion has unit Euclidean norm. -/
theorem isUnitQuat_exp_of_isPureQuat {q : ℍ[ℝ]} (hq : IsPureQuat q) :
    IsUnitQuat (NormedSpace.exp q) := by
  rw [isUnitQuat_iff, Quaternion.norm_exp, isPureQuat_iff.mp hq, NormedSpace.exp_zero, norm_one]

/-- Euler's formula `exp (θ • u) = cos θ + sin θ • u` along any unit pure quaternion `u`. -/
theorem exp_smul_of_isPureQuat_of_isUnitQuat {u : ℍ[ℝ]} (hp : IsPureQuat u) (hu : IsUnitQuat u)
    (θ : ℝ) : NormedSpace.exp (θ • u) = ↑(Real.cos θ) + Real.sin θ • u := by
  rw [exp_eq_cos_add_sin_div_norm_of_isPureQuat (hp.smul θ), norm_smul, Real.norm_eq_abs,
    isUnitQuat_iff.mp hu, mul_one, Real.cos_abs, smul_smul]
  congr 2
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · rw [abs_of_neg hlt, Real.sin_neg]
    field_simp [hlt.ne]
  · simp
  · rw [abs_of_pos hgt]
    field_simp [hgt.ne']

/-- As `q → 0` in `ℍ[ℝ]`, the trigonometric expression `cos ‖q‖ + (sin ‖q‖ / ‖q‖) • q` converges
to `1 = exp 0`, justifying the removable-singularity value `1` at `q = 0`. -/
theorem tendsto_cos_add_sin_div_norm_nhds_zero :
    Tendsto (fun q : ℍ[ℝ] ↦ (↑(Real.cos ‖q‖) : ℍ[ℝ]) + (Real.sin ‖q‖ / ‖q‖) • q)
      (𝓝 0) (𝓝 1) := by
  have hcos : Tendsto (fun q : ℍ[ℝ] ↦ (↑(Real.cos ‖q‖) : ℍ[ℝ])) (𝓝 0) (𝓝 1) := by
    have hc : Continuous fun q : ℍ[ℝ] ↦ (↑(Real.cos ‖q‖) : ℍ[ℝ]) :=
      Quaternion.continuous_coe.comp (Real.continuous_cos.comp continuous_norm)
    simpa using hc.tendsto 0
  have hsin_norm : ∀ q : ℍ[ℝ], ‖(Real.sin ‖q‖ / ‖q‖) • q‖ = |Real.sin ‖q‖| := by
    intro q
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']
  have hsin : Tendsto (fun q : ℍ[ℝ] ↦ (Real.sin ‖q‖ / ‖q‖) • q) (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hsin_norm]
    have hs : Continuous fun q : ℍ[ℝ] ↦ |Real.sin ‖q‖| :=
      continuous_abs.comp (Real.continuous_sin.comp continuous_norm)
    simpa using hs.tendsto 0
  simpa using hcos.add hsin

/-- At `q = 0`, `NormedSpace.exp (0 : ℍ[ℝ]) = 1` agrees with the limit of
`cos ‖q‖ + (sin ‖q‖ / ‖q‖) • q` as `q → 0`. -/
theorem exp_zero_and_tendsto_cos_add_sin_div_norm :
    NormedSpace.exp (0 : ℍ[ℝ]) = 1 ∧
      Tendsto (fun q : ℍ[ℝ] ↦ (↑(Real.cos ‖q‖) : ℍ[ℝ]) + (Real.sin ‖q‖ / ‖q‖) • q)
        (𝓝 0) (𝓝 1) :=
  ⟨NormedSpace.exp_zero, tendsto_cos_add_sin_div_norm_nhds_zero⟩

/-- General closed-form quaternion exponential `exp q = exp(q.re) • (cos ‖v(q)‖ + (sin ‖v(q)‖ /
‖v(q)‖) • v(q))` valid for all `q : ℍ[ℝ]`. -/
theorem exp_quat_eq_exp_re_smul (q : ℍ[ℝ]) :
    NormedSpace.exp q =
      Real.exp q.re •
        (↑(Real.cos ‖quatVectorPart q‖) +
          (Real.sin ‖quatVectorPart q‖ / ‖quatVectorPart q‖) • quatVectorPart q) := by
  rw [Quaternion.exp_eq, Real.exp_eq_exp_ℝ, quatVectorPart_def]

/-! ### 6. Counterexamples to the unscaled exponential formula on non-pure quaternions -/

/-- At the nonzero real quaternion `q = π`, `NormedSpace.exp q` has positive real part `exp π`,
whereas `cos ‖q‖ + (sin ‖q‖ / ‖q‖) • q` equals `-1`. -/
theorem exp_coe_pi_ne_cos_add_sin_div_norm :
    NormedSpace.exp (Real.pi : ℍ[ℝ]) ≠
      ↑(Real.cos ‖(Real.pi : ℍ[ℝ])‖) +
        (Real.sin ‖(Real.pi : ℍ[ℝ])‖ / ‖(Real.pi : ℍ[ℝ])‖) • (Real.pi : ℍ[ℝ]) := by
  intro h
  have hre := congr_arg QuaternionAlgebra.re h
  rw [Quaternion.exp_coe, ← Real.exp_eq_exp_ℝ, Quaternion.re_coe, Quaternion.norm_coe,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Real.cos_pi, Real.sin_pi, zero_div, zero_smul,
    add_zero, Quaternion.re_coe] at hre
  linarith [Real.exp_pos Real.pi]

/-- There exists a nonzero quaternion `q : ℍ[ℝ]` for which `exp q ≠ cos ‖q‖ + (sin ‖q‖ / ‖q‖) • q`,
demonstrating that the unscaled trigonometric formula does not hold for arbitrary quaternions. -/
theorem exists_quat_exp_ne_cos_add_sin_div_norm :
    ∃ q : ℍ[ℝ], q ≠ 0 ∧
      NormedSpace.exp q ≠ ↑(Real.cos ‖q‖) + (Real.sin ‖q‖ / ‖q‖) • q := by
  refine ⟨(Real.pi : ℍ[ℝ]), ?_, exp_coe_pi_ne_cos_add_sin_div_norm⟩
  intro hpi
  exact Real.pi_ne_zero (by simpa using congr_arg QuaternionAlgebra.re hpi)

/-- At the unit quaternion `q = 1`, both `q ^ 2 = -‖q‖ ^ 2` and the unscaled exponential formula
`exp q = cos ‖q‖ + (sin ‖q‖ / ‖q‖) • q` fail. -/
theorem exp_one_ne_cos_add_sin_div_norm :
    (1 : ℍ[ℝ]) ^ 2 ≠ -((‖(1 : ℍ[ℝ])‖ ^ 2 : ℝ) : ℍ[ℝ]) ∧
      NormedSpace.exp (1 : ℍ[ℝ]) ≠
        ↑(Real.cos ‖(1 : ℍ[ℝ])‖) +
          (Real.sin ‖(1 : ℍ[ℝ])‖ / ‖(1 : ℍ[ℝ])‖) • (1 : ℍ[ℝ]) := by
  refine ⟨?_, ?_⟩
  · intro hsq
    have hre := congr_arg QuaternionAlgebra.re hsq
    simp at hre
    linarith
  · intro hexp
    have hre := congr_arg QuaternionAlgebra.re hexp
    have hexp1 : NormedSpace.exp (1 : ℍ[ℝ]) = (Real.exp 1 : ℍ[ℝ]) := by
      rw [← Quaternion.coe_one, Quaternion.exp_coe, Real.exp_eq_exp_ℝ]
    rw [hexp1, norm_one, div_one] at hre
    simp only [Quaternion.re_add, Quaternion.re_coe, Quaternion.re_smul, Quaternion.re_one,
      smul_eq_mul, mul_one] at hre
    have hgt : 2 < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    linarith [Real.cos_le_one 1, Real.sin_le_one 1]

/-- Even among unit quaternions (`IsUnitQuat q`), neither `q ^ 2 = -‖q‖ ^ 2` nor the unscaled
exponential formula `exp q = cos ‖q‖ + (sin ‖q‖ / ‖q‖) • q` holds without `IsPureQuat q`. -/
theorem exists_unitQuat_exp_ne_cos_add_sin_div_norm :
    ∃ q : ℍ[ℝ], IsUnitQuat q ∧
      q ^ 2 ≠ -((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) ∧
      NormedSpace.exp q ≠ ↑(Real.cos ‖q‖) + (Real.sin ‖q‖ / ‖q‖) • q :=
  ⟨1, IsUnitQuat.one, exp_one_ne_cos_add_sin_div_norm.1, exp_one_ne_cos_add_sin_div_norm.2⟩

/-! ### 7. Polar decomposition and logarithms of nonzero quaternions -/

private lemma re_sq_add_norm_im_sq (q : ℍ[ℝ]) : q.re ^ 2 + ‖q.im‖ ^ 2 = ‖q‖ ^ 2 := by
  have h1 : ‖q‖ ^ 2 = Quaternion.normSq q := by
    rw [sq, Quaternion.normSq_eq_norm_mul_self]
  have h2 : ‖q.im‖ ^ 2 = Quaternion.normSq q.im := by
    rw [sq, Quaternion.normSq_eq_norm_mul_self]
  rw [h1, h2, Quaternion.normSq_def', Quaternion.normSq_def']
  simp
  ring

private lemma abs_re_div_norm_le_one (q : ℍ[ℝ]) : -1 ≤ q.re / ‖q‖ ∧ q.re / ‖q‖ ≤ 1 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hsq : (q.re / ‖q‖) ^ 2 + (‖q.im‖ / ‖q‖) ^ 2 = 1 := by
      field_simp [hpos.ne']
      exact re_sq_add_norm_im_sq q
    have hle : (q.re / ‖q‖) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (‖q.im‖ / ‖q‖)]
    exact ⟨by nlinarith, by nlinarith⟩

private lemma sin_arccos_re_div_norm {q : ℍ[ℝ]} (hq : q ≠ 0) :
    Real.sin (Real.arccos (q.re / ‖q‖)) = ‖q.im‖ / ‖q‖ := by
  have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hsq : 1 - (q.re / ‖q‖) ^ 2 = (‖q.im‖ / ‖q‖) ^ 2 := by
    field_simp [hpos.ne']
    linarith [re_sq_add_norm_im_sq q]
  rw [Real.sin_arccos, hsq, Real.sqrt_sq (div_nonneg (norm_nonneg _) hpos.le)]

private noncomputable def quatUnitAxis (q : ℍ[ℝ]) : ℍ[ℝ] :=
  @ite ℍ[ℝ] (q.im = 0) (Classical.propDecidable _) Quaternion.quatI (‖q.im‖⁻¹ • q.im)

private lemma isPureQuat_quatUnitAxis (q : ℍ[ℝ]) : IsPureQuat (quatUnitAxis q) := by
  classical
  unfold quatUnitAxis
  split_ifs with him
  · exact isPureQuat_quatI
  · exact IsPureQuat.smul ‖q.im‖⁻¹ (by simp)

private lemma isUnitQuat_quatUnitAxis (q : ℍ[ℝ]) : IsUnitQuat (quatUnitAxis q) := by
  classical
  unfold quatUnitAxis
  split_ifs with him
  · rw [isUnitQuat_iff, Quaternion.norm_quatI]
  · exact isUnitQuat_inv_norm_smul him

private lemma norm_smul_exp_arccos_quatUnitAxis {q : ℍ[ℝ]} (hq : q ≠ 0) :
    ‖q‖ • NormedSpace.exp (Real.arccos (q.re / ‖q‖) • quatUnitAxis q) = q := by
  classical
  have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hbds := abs_re_div_norm_le_one q
  rw [exp_smul_of_isPureQuat_of_isUnitQuat (isPureQuat_quatUnitAxis q)
      (isUnitQuat_quatUnitAxis q),
    Real.cos_arccos hbds.1 hbds.2, sin_arccos_re_div_norm hq, smul_add, Quaternion.smul_coe,
    mul_div_cancel₀ _ hpos.ne']
  have him_part : ‖q‖ • ((‖q.im‖ / ‖q‖) • quatUnitAxis q) = q.im := by
    unfold quatUnitAxis
    split_ifs with him
    · simp [him]
    · have him_pos : 0 < ‖q.im‖ := norm_pos_iff.mpr him
      rw [smul_smul, smul_smul]
      have hscalar : ‖q‖ * (‖q.im‖ / ‖q‖) * ‖q.im‖⁻¹ = 1 := by
        field_simp [hpos.ne', him_pos.ne']
      rw [hscalar, one_smul]
  rw [him_part, Quaternion.re_add_im]

/-- Polar decomposition of any nonzero quaternion `q : ℍ[ℝ]` as `‖q‖ • exp (θ • u)` with polar
angle `θ ∈ [0, π]` and unit pure quaternion axis `u`. -/
theorem exists_polar_form_of_ne_zero {q : ℍ[ℝ]} (hq : q ≠ 0) :
    ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ u : ℍ[ℝ],
      IsPureQuat u ∧ IsUnitQuat u ∧ q = ‖q‖ • NormedSpace.exp (θ • u) :=
  ⟨Real.arccos (q.re / ‖q‖), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, quatUnitAxis q,
    isPureQuat_quatUnitAxis q, isUnitQuat_quatUnitAxis q,
    (norm_smul_exp_arccos_quatUnitAxis hq).symm⟩

/-- Principal quaternion logarithm `log ‖q‖ + arccos(q.re / ‖q‖) • u(q)` on `ℍ[ℝ]`, choosing the
pure unit axis `i` on the negative real ray where `q.im = 0`. -/
noncomputable def quatLog (q : ℍ[ℝ]) : ℍ[ℝ] :=
  (Real.log ‖q‖ : ℍ[ℝ]) +
    Real.arccos (q.re / ‖q‖) •
      @ite ℍ[ℝ] (q.im = 0) (Classical.propDecidable _) Quaternion.quatI (‖q.im‖⁻¹ • q.im)

/-- Unfolding equation for `quatLog`. -/
theorem quatLog_def (q : ℍ[ℝ]) :
    quatLog q =
      (Real.log ‖q‖ : ℍ[ℝ]) +
        Real.arccos (q.re / ‖q‖) •
          @ite ℍ[ℝ] (q.im = 0) (Classical.propDecidable _) Quaternion.quatI (‖q.im‖⁻¹ • q.im) :=
  (rfl)

/-- Explicit value of `quatLog q` when the imaginary part `q.im` vanishes. -/
theorem quatLog_of_im_eq_zero {q : ℍ[ℝ]} (him : q.im = 0) :
    quatLog q = (Real.log ‖q‖ : ℍ[ℝ]) + Real.arccos (q.re / ‖q‖) • Quaternion.quatI := by
  classical
  rw [quatLog_def]
  simp [him]

/-- Explicit value of `quatLog q` when the imaginary part `q.im` is nonzero. -/
theorem quatLog_of_im_ne_zero {q : ℍ[ℝ]} (him : q.im ≠ 0) :
    quatLog q =
      (Real.log ‖q‖ : ℍ[ℝ]) + Real.arccos (q.re / ‖q‖) • (‖q.im‖⁻¹ • q.im) := by
  classical
  rw [quatLog_def]
  simp [him]

@[simp, grind =]
theorem re_quatLog (q : ℍ[ℝ]) : (quatLog q).re = Real.log ‖q‖ := by
  have hp : (quatUnitAxis q).re = 0 := isPureQuat_iff.mp (isPureQuat_quatUnitAxis q)
  change ((Real.log ‖q‖ : ℍ[ℝ]) + Real.arccos (q.re / ‖q‖) • quatUnitAxis q).re = Real.log ‖q‖
  simp [hp]

@[simp]
theorem quatLog_one : quatLog 1 = 0 := by
  classical
  simp [quatLog]

/-- The principal logarithm of any unit quaternion is a pure quaternion. -/
theorem isPureQuat_quatLog_of_isUnitQuat {q : ℍ[ℝ]} (hq : IsUnitQuat q) :
    IsPureQuat (quatLog q) := by
  rw [isPureQuat_iff, re_quatLog, isUnitQuat_iff.mp hq, Real.log_one]

/-- `quatLog` is a right inverse to `NormedSpace.exp` on all nonzero quaternions `q : ℍ[ℝ]`. -/
theorem exp_quatLog {q : ℍ[ℝ]} (hq : q ≠ 0) : NormedSpace.exp (quatLog q) = q := by
  have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have him_eq : (quatLog q).im = Real.arccos (q.re / ‖q‖) • quatUnitAxis q := by
    have hu_re : (quatUnitAxis q).re = 0 := isPureQuat_iff.mp (isPureQuat_quatUnitAxis q)
    change ((Real.log ‖q‖ : ℍ[ℝ]) + Real.arccos (q.re / ‖q‖) • quatUnitAxis q).im =
      Real.arccos (q.re / ‖q‖) • quatUnitAxis q
    ext <;> simp [hu_re]
  rw [Quaternion.exp_eq, ← Quaternion.exp_of_re_eq_zero _ (Quaternion.re_im _), ← Real.exp_eq_exp_ℝ,
    re_quatLog, Real.exp_log hpos, him_eq]
  exact norm_smul_exp_arccos_quatUnitAxis hq

/-- Every nonzero quaternion `q : ℍ[ℝ]` admits a quaternion logarithm `l` with `exp l = q`. -/
theorem exists_exp_eq_of_ne_zero {q : ℍ[ℝ]} (hq : q ≠ 0) :
    ∃ l : ℍ[ℝ], NormedSpace.exp l = q :=
  ⟨quatLog q, exp_quatLog hq⟩

/-- On the open ball of pure quaternions of norm strictly less than `π`, `quatLog` is a left
inverse to `NormedSpace.exp`. -/
theorem quatLog_exp_of_isPureQuat_of_norm_lt_pi {v : ℍ[ℝ]} (hv : IsPureQuat v)
    (hlt : ‖v‖ < Real.pi) : quatLog (NormedSpace.exp v) = v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hsin_pos : 0 < Real.sin ‖v‖ := Real.sin_pos_of_pos_of_lt_pi hv_pos hlt
    have hexp : NormedSpace.exp v = ↑(Real.cos ‖v‖) + (Real.sin ‖v‖ / ‖v‖) • v :=
      exp_eq_cos_add_sin_div_norm_of_isPureQuat hv
    have hnorm_exp : ‖NormedSpace.exp v‖ = 1 := isUnitQuat_iff.mp (isUnitQuat_exp_of_isPureQuat hv)
    have hre_exp : (NormedSpace.exp v).re = Real.cos ‖v‖ := by
      rw [hexp]; simp [isPureQuat_iff.mp hv]
    have him_exp : (NormedSpace.exp v).im = (Real.sin ‖v‖ / ‖v‖) • v := by
      rw [hexp]; ext <;> simp [isPureQuat_iff.mp hv]
    have him_ne : (NormedSpace.exp v).im ≠ 0 := by
      rw [him_exp]; exact smul_ne_zero (div_ne_zero hsin_pos.ne' hv_pos.ne') hv0
    have hnorm_im : ‖(NormedSpace.exp v).im‖ = Real.sin ‖v‖ := by
      rw [him_exp, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hsin_pos hv_pos),
        div_mul_cancel₀ _ hv_pos.ne']
    rw [quatLog_of_im_ne_zero him_ne, hnorm_exp, Real.log_one, Quaternion.coe_zero, zero_add,
      hre_exp, div_one, Real.arccos_cos (norm_nonneg v) hlt.le, hnorm_im, him_exp, smul_smul,
      smul_smul]
    have hscalar : ‖v‖ * (Real.sin ‖v‖)⁻¹ * (Real.sin ‖v‖ / ‖v‖) = 1 := by
      field_simp [hv_pos.ne', hsin_pos.ne']
    rw [hscalar, one_smul]

/-- On the principal strip `‖l.im‖ < π`, `quatLog` is a left inverse to `NormedSpace.exp` for
arbitrary quaternions `l : ℍ[ℝ]`. -/
theorem quatLog_exp_of_norm_im_lt_pi {l : ℍ[ℝ]} (hlt : ‖l.im‖ < Real.pi) :
    quatLog (NormedSpace.exp l) = l := by
  classical
  set r : ℝ := Real.exp l.re
  set u : ℍ[ℝ] := NormedSpace.exp l.im
  have hr : 0 < r := Real.exp_pos l.re
  have hu : ‖u‖ = 1 := isUnitQuat_iff.mp (isUnitQuat_exp_of_isPureQuat (Quaternion.isPure_im l))
  have hexp : NormedSpace.exp l = r • u := by
    rw [Quaternion.exp_eq, ← Quaternion.exp_of_re_eq_zero _ (Quaternion.re_im _),
      ← Real.exp_eq_exp_ℝ]
  have hnorm : ‖r • u‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]
  have him : (r • u).im = r • u.im := by ext <;> simp
  have haxis : quatUnitAxis (r • u) = quatUnitAxis u := by
    unfold quatUnitAxis
    rw [him]
    by_cases hu0 : u.im = 0
    · simp [hu0]
    · have hru0 : r • u.im ≠ 0 := smul_ne_zero hr.ne' hu0
      simp only [hu0, ↓reduceIte, hru0, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        smul_smul, mul_inv_rev]
      congr 1
      field_simp [hr.ne']
  have hlog_u : Real.arccos u.re • quatUnitAxis u = l.im := by
    have h := quatLog_exp_of_isPureQuat_of_norm_lt_pi (Quaternion.isPure_im l) hlt
    change (Real.log ‖u‖ : ℍ[ℝ]) + Real.arccos (u.re / ‖u‖) • quatUnitAxis u = l.im at h
    simpa [hu] using h
  change (Real.log ‖NormedSpace.exp l‖ : ℍ[ℝ]) +
      Real.arccos ((NormedSpace.exp l).re / ‖NormedSpace.exp l‖) •
        quatUnitAxis (NormedSpace.exp l) = l
  rw [hexp, hnorm, Real.log_exp, Quaternion.re_smul, smul_eq_mul, mul_div_cancel_left₀ _ hr.ne',
    haxis, hlog_u, Quaternion.re_add_im]

end Papers.arxiv_2305_02802
