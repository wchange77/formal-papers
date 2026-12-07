module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Flamant, Sebastian Miron, David
   Brie, "A general framework for constrained convex quaternion optimization", arXiv:2102.02763
   (v1), https://arxiv.org/abs/2102.02763, DOI: https://doi.org/10.1109/TSP.2021.3137746.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Quaternion
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.Quaternion.Basic

import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Quaternion Algebra and Augmented Representations

Formalizes Section II-A and Section II-B of Flamant, Miron, and Brie (`arXiv:2102.02763v1`):

- Canonical imaginary units `qi`, `qj`, `qk` in `ℍ = Quaternion ℝ`, quaternion rotation
  `quatRot μ q = μ * q * μ⁻¹`, pure unit quaternion involutions `quatInvol`, and the three
  canonical involutions `quatInvolI`, `quatInvolJ`, `quatInvolK` together with component recovery.
- Canonical finite-dimensional coordinate carriers `QVec n := PiLp 2 (fun _ : Fin n ↦ ℍ)` and
  `RVec n := EuclideanSpace ℝ (Fin 4 × Fin n)`.
- The augmented real representation `augRealEquiv n : QVec n ≃ₗᵢ[ℝ] RVec n`, the augmented
  quaternion embedding `augQuat n : QVec n →ₗ[ℝ] (Fin 4 × Fin n → ℍ)`, and the transformation
  matrix `augJ n` satisfying `(augJ n)ᴴ * augJ n = (4 : ℍ) • 1` and
  `augJ n * (augJ n)ᴴ = (4 : ℍ) • 1`.
- Conservation of real inner products and induced Euclidean 2-norms across `QVec n`, `RVec n`,
  and the augmented quaternion representation `augQuat n`.

## Main declarations

- `Papers.«arxiv-2102.02763».qi`, `Papers.«arxiv-2102.02763».qj`, `Papers.«arxiv-2102.02763».qk`
- `Papers.«arxiv-2102.02763».quatRot`, `Papers.«arxiv-2102.02763».quatInvol`,
  `Papers.«arxiv-2102.02763».quatInvolI`, `Papers.«arxiv-2102.02763».quatInvolJ`,
  `Papers.«arxiv-2102.02763».quatInvolK`
- `Papers.«arxiv-2102.02763».QVec`, `Papers.«arxiv-2102.02763».RVec`
- `Papers.«arxiv-2102.02763».augRealEquiv`, `Papers.«arxiv-2102.02763».augQuat`,
  `Papers.«arxiv-2102.02763».augJ`
- `Papers.«arxiv-2102.02763».conservation_inner_product`,
  `Papers.«arxiv-2102.02763».conservation_norm_sq`

## Source correspondence

Anchored to `quaternionConvexOptimization.tex`
(`\label{sec:Preliminaries}`):

- Section II-A (`eq:transformationRotation`, `eq:involution2real`): `qi`, `qj`, `qk`, `quatRot`,
  `quatInvol`, `quatInvolI`, `quatInvolJ`, `quatInvolK`, and `re_eq_involution_sum`,
  `imI_eq_involution_sum`, `imJ_eq_involution_sum`, `imK_eq_involution_sum`.
- Section II-B (`\label{sub:representationQuaternionVectors}`): `augRealEquiv`, `augQuat`, `augJ`,
  `augJ_conjTranspose_mul_augJ`, `augQuat_eq_augJ_mul_augReal`, `augReal_eq_augJ_conjTranspose_mul`.
- Proposition 1 (`\label{prop:conservationInnerProduct}`): `conservation_inner_product` and
  `conservation_norm_sq`.
-/

namespace Papers.arxiv_2102_02763

open Quaternion Matrix
open scoped RealInnerProductSpace

public section

/-! ### Section II-A: Quaternion algebra, rotations, and canonical involutions -/

/-- Canonical imaginary unit `i = ⟨0, 1, 0, 0⟩` in `ℍ`. -/
def qi : ℍ := ⟨0, 1, 0, 0⟩

/-- Canonical imaginary unit `j = ⟨0, 0, 1, 0⟩` in `ℍ`. -/
def qj : ℍ := ⟨0, 0, 1, 0⟩

/-- Canonical imaginary unit `k = ⟨0, 0, 0, 1⟩` in `ℍ`. -/
def qk : ℍ := ⟨0, 0, 0, 1⟩

/-- Definitional unfolding of `qi`. -/
theorem qi_def : qi = ⟨0, 1, 0, 0⟩ := by unfold qi; rfl

/-- Definitional unfolding of `qj`. -/
theorem qj_def : qj = ⟨0, 0, 1, 0⟩ := by unfold qj; rfl

/-- Definitional unfolding of `qk`. -/
theorem qk_def : qk = ⟨0, 0, 0, 1⟩ := by unfold qk; rfl

@[simp] theorem qi_re : qi.re = 0 := by simp [qi_def]
@[simp] theorem qi_imI : qi.imI = 1 := by simp [qi_def]
@[simp] theorem qi_imJ : qi.imJ = 0 := by simp [qi_def]
@[simp] theorem qi_imK : qi.imK = 0 := by simp [qi_def]

@[simp] theorem qj_re : qj.re = 0 := by simp [qj_def]
@[simp] theorem qj_imI : qj.imI = 0 := by simp [qj_def]
@[simp] theorem qj_imJ : qj.imJ = 1 := by simp [qj_def]
@[simp] theorem qj_imK : qj.imK = 0 := by simp [qj_def]

@[simp] theorem qk_re : qk.re = 0 := by simp [qk_def]
@[simp] theorem qk_imI : qk.imI = 0 := by simp [qk_def]
@[simp] theorem qk_imJ : qk.imJ = 0 := by simp [qk_def]
@[simp] theorem qk_imK : qk.imK = 1 := by simp [qk_def]

@[simp] theorem qi_sq : qi * qi = -1 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qi_def]
@[simp] theorem qj_sq : qj * qj = -1 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qj_def]
@[simp] theorem qk_sq : qk * qk = -1 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qk_def]
@[simp] theorem qi_mul_qj : qi * qj = qk := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qi_def, qj_def, qk_def]
@[simp] theorem qj_mul_qi : qj * qi = -qk := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qi_def, qj_def, qk_def]
@[simp] theorem qj_mul_qk : qj * qk = qi := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qi_def, qj_def, qk_def]
@[simp] theorem qk_mul_qj : qk * qj = -qi := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qi_def, qj_def, qk_def]
@[simp] theorem qk_mul_qi : qk * qi = qj := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qi_def, qj_def, qk_def]
@[simp] theorem qi_mul_qk : qi * qk = -qj := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qi_def, qj_def, qk_def]
@[simp] theorem star_qi : star qi = -qi := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qi_def]
@[simp] theorem star_qj : star qj = -qj := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qj_def]
@[simp] theorem star_qk : star qk = -qk := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qk_def]

/-- Decomposition `q = q_a + i q_b + j q_c + k q_d` of a quaternion into real components. -/
theorem quat_decomp (q : ℍ) :
    q = (q.re : ℍ) + qi * (q.imI : ℍ) + qj * (q.imJ : ℍ) + qk * (q.imK : ℍ) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qi_def, qj_def, qk_def]

/-- Predicate characterizing a pure unit quaternion `μ` (`μ.re = 0` and `‖μ‖ = 1`, equivalently
`μ * μ = -1`). -/
def IsPureUnitQuat (μ : ℍ) : Prop :=
  μ.re = 0 ∧ ‖μ‖ = 1

/-- Definitional unfolding of `IsPureUnitQuat`. -/
theorem isPureUnitQuat_def (μ : ℍ) : IsPureUnitQuat μ = (μ.re = 0 ∧ ‖μ‖ = 1) := by
  unfold IsPureUnitQuat; rfl

@[simp]
theorem isPureUnitQuat_iff {μ : ℍ} : IsPureUnitQuat μ ↔ μ.re = 0 ∧ ‖μ‖ = 1 := by
  unfold IsPureUnitQuat; exact Iff.rfl

theorem IsPureUnitQuat.mul_self {μ : ℍ} (hμ : IsPureUnitQuat μ) : μ * μ = -1 := by
  rw [isPureUnitQuat_iff] at hμ
  have hnorm : normSq μ = 1 := by
    rw [normSq_eq_norm_mul_self, hμ.2, mul_one]
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp_all [normSq_def'] <;> linarith

theorem IsPureUnitQuat.inv_eq_neg {μ : ℍ} (hμ : IsPureUnitQuat μ) : μ⁻¹ = -μ := by
  have hmul : (-μ) * μ = 1 := by simp [hμ.mul_self]
  exact inv_eq_of_mul_eq_one_left hmul

theorem isPureUnitQuat_qi : IsPureUnitQuat qi := by
  rw [isPureUnitQuat_iff]
  refine ⟨rfl, ?_⟩
  have hsq : ‖qi‖ ^ 2 = 1 := by
    rw [sq, ← normSq_eq_norm_mul_self, normSq_def']
    simp
  nlinarith [norm_nonneg qi]

theorem isPureUnitQuat_qj : IsPureUnitQuat qj := by
  rw [isPureUnitQuat_iff]
  refine ⟨rfl, ?_⟩
  have hsq : ‖qj‖ ^ 2 = 1 := by
    rw [sq, ← normSq_eq_norm_mul_self, normSq_def']
    simp
  nlinarith [norm_nonneg qj]

theorem isPureUnitQuat_qk : IsPureUnitQuat qk := by
  rw [isPureUnitQuat_iff]
  refine ⟨rfl, ?_⟩
  have hsq : ‖qk‖ ^ 2 = 1 := by
    rw [sq, ← normSq_eq_norm_mul_self, normSq_def']
    simp
  nlinarith [norm_nonneg qk]

/-- Three-dimensional quaternion rotation `q^μ := μ * q * μ⁻¹` (`eq:transformationRotation`). -/
noncomputable def quatRot (μ q : ℍ) : ℍ :=
  μ * q * μ⁻¹

/-- Definitional unfolding of `quatRot`. -/
theorem quatRot_def (μ q : ℍ) : quatRot μ q = μ * q * μ⁻¹ := by unfold quatRot; rfl

/-- Rotation expressed via conjugate and squared norm: `q^μ = (‖μ‖^2)⁻¹ • (μ * q * star μ)`. -/
theorem quatRot_eq_smul_mul_star (μ q : ℍ) :
    quatRot μ q = (‖μ‖ ^ 2)⁻¹ • (μ * q * star μ) := by
  have hinv : μ⁻¹ = (‖μ‖ ^ 2)⁻¹ • star μ := by
    rw [Quaternion.inv_def, normSq_eq_norm_mul_self, sq]
  rw [quatRot_def, hinv, mul_smul_comm]

/-- Rotation commutes with quaternion conjugation: `(q^μ)* = (q*)^μ`. -/
@[simp]
theorem quatRot_star (μ q : ℍ) :
    quatRot μ (star q) = star (quatRot μ q) := by
  rw [quatRot_eq_smul_mul_star, quatRot_eq_smul_mul_star, Quaternion.star_smul, star_mul,
    star_mul, star_star, mul_assoc]

/-- Rotation distributes over quaternion multiplication: `(p * q)^μ = p^μ * q^μ`. -/
@[simp]
theorem quatRot_mul {μ : ℍ} (hμ : μ ≠ 0) (p q : ℍ) :
    quatRot μ (p * q) = quatRot μ p * quatRot μ q := by
  simp only [quatRot_def, mul_assoc]
  have hcancel : μ⁻¹ * (μ * (q * μ⁻¹)) = q * μ⁻¹ := by
    rw [← mul_assoc μ⁻¹ μ, inv_mul_cancel₀ hμ, one_mul]
  rw [hcancel]

@[simp]
theorem quatRot_add (μ p q : ℍ) : quatRot μ (p + q) = quatRot μ p + quatRot μ q := by
  simp [quatRot_def, mul_add, add_mul]

@[simp]
theorem quatRot_sub (μ p q : ℍ) : quatRot μ (p - q) = quatRot μ p - quatRot μ q := by
  simp [quatRot_def, mul_sub, sub_mul]

@[simp]
theorem quatRot_neg (μ q : ℍ) : quatRot μ (-q) = -quatRot μ q := by
  simp [quatRot_def]

@[simp]
theorem quatRot_one (q : ℍ) : quatRot 1 q = q := by
  simp [quatRot_def]

@[simp]
theorem quatRot_coe {μ : ℍ} (hμ : μ ≠ 0) (r : ℝ) : quatRot μ (r : ℍ) = (r : ℍ) := by
  rw [quatRot_def, ← Quaternion.coe_commutes, mul_assoc, mul_inv_cancel₀ hμ, mul_one]

@[simp]
theorem quatRot_smul (μ : ℍ) (r : ℝ) (q : ℍ) : quatRot μ (r • q) = r • quatRot μ q := by
  rw [quatRot_def, quatRot_def, mul_smul_comm, smul_mul_assoc]

/-- Quaternion involution `q^μ = -μ * q * μ` for a pure unit quaternion `μ`. -/
def quatInvol (μ q : ℍ) : ℍ :=
  -μ * q * μ

/-- Definitional unfolding of `quatInvol`. -/
theorem quatInvol_def (μ q : ℍ) : quatInvol μ q = -μ * q * μ := by unfold quatInvol; rfl

theorem quatRot_eq_quatInvol {μ : ℍ} (hμ : IsPureUnitQuat μ) (q : ℍ) :
    quatRot μ q = quatInvol μ q := by
  rw [quatRot_def, quatInvol_def, hμ.inv_eq_neg, mul_neg, neg_mul, neg_mul]

theorem quatInvol_invol {μ : ℍ} (hμ : IsPureUnitQuat μ) (q : ℍ) :
    quatInvol μ (quatInvol μ q) = q := by
  rw [← quatRot_eq_quatInvol hμ, ← quatRot_eq_quatInvol hμ, quatRot_def, quatRot_def]
  calc μ * (μ * q * μ⁻¹) * μ⁻¹
      = (μ * μ) * q * (μ⁻¹ * μ⁻¹) := by simp only [mul_assoc]
    _ = (-1) * q * ((-μ) * (-μ)) := by rw [hμ.mul_self, hμ.inv_eq_neg]
    _ = (-1) * q * (-1) := by simp [hμ.mul_self]
    _ = q := by simp

/-- Canonical involution along `i`: `q^i = -i * q * i = q_a + i q_b - j q_c - k q_d`. -/
def quatInvolI (q : ℍ) : ℍ := quatInvol qi q

/-- Canonical involution along `j`: `q^j = -j * q * j = q_a - i q_b + j q_c - k q_d`. -/
def quatInvolJ (q : ℍ) : ℍ := quatInvol qj q

/-- Canonical involution along `k`: `q^k = -k * q * k = q_a - i q_b - j q_c + k q_d`. -/
def quatInvolK (q : ℍ) : ℍ := quatInvol qk q

theorem quatInvolI_def (q : ℍ) : quatInvolI q = quatInvol qi q := by unfold quatInvolI; rfl
theorem quatInvolJ_def (q : ℍ) : quatInvolJ q = quatInvol qj q := by unfold quatInvolJ; rfl
theorem quatInvolK_def (q : ℍ) : quatInvolK q = quatInvol qk q := by unfold quatInvolK; rfl

theorem quatInvolI_apply (q : ℍ) : quatInvolI q = ⟨q.re, q.imI, -q.imJ, -q.imK⟩ := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatInvolI_def, quatInvol_def, qi_def]

theorem quatInvolJ_apply (q : ℍ) : quatInvolJ q = ⟨q.re, -q.imI, q.imJ, -q.imK⟩ := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatInvolJ_def, quatInvol_def, qj_def]

theorem quatInvolK_apply (q : ℍ) : quatInvolK q = ⟨q.re, -q.imI, -q.imJ, q.imK⟩ := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatInvolK_def, quatInvol_def, qk_def]

@[simp] theorem quatInvolI_re (q : ℍ) : (quatInvolI q).re = q.re := by
  rw [quatInvolI_apply]
@[simp] theorem quatInvolI_imI (q : ℍ) : (quatInvolI q).imI = q.imI := by
  rw [quatInvolI_apply]
@[simp] theorem quatInvolI_imJ (q : ℍ) : (quatInvolI q).imJ = -q.imJ := by
  rw [quatInvolI_apply]
@[simp] theorem quatInvolI_imK (q : ℍ) : (quatInvolI q).imK = -q.imK := by
  rw [quatInvolI_apply]

@[simp] theorem quatInvolJ_re (q : ℍ) : (quatInvolJ q).re = q.re := by
  rw [quatInvolJ_apply]
@[simp] theorem quatInvolJ_imI (q : ℍ) : (quatInvolJ q).imI = -q.imI := by
  rw [quatInvolJ_apply]
@[simp] theorem quatInvolJ_imJ (q : ℍ) : (quatInvolJ q).imJ = q.imJ := by
  rw [quatInvolJ_apply]
@[simp] theorem quatInvolJ_imK (q : ℍ) : (quatInvolJ q).imK = -q.imK := by
  rw [quatInvolJ_apply]

@[simp] theorem quatInvolK_re (q : ℍ) : (quatInvolK q).re = q.re := by
  rw [quatInvolK_apply]
@[simp] theorem quatInvolK_imI (q : ℍ) : (quatInvolK q).imI = -q.imI := by
  rw [quatInvolK_apply]
@[simp] theorem quatInvolK_imJ (q : ℍ) : (quatInvolK q).imJ = -q.imJ := by
  rw [quatInvolK_apply]
@[simp] theorem quatInvolK_imK (q : ℍ) : (quatInvolK q).imK = q.imK := by
  rw [quatInvolK_apply]

@[simp] theorem quatInvolI_zero : quatInvolI 0 = 0 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
@[simp] theorem quatInvolJ_zero : quatInvolJ 0 = 0 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
@[simp] theorem quatInvolK_zero : quatInvolK 0 = 0 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp

@[simp] theorem quatInvolI_one : quatInvolI 1 = 1 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
@[simp] theorem quatInvolJ_one : quatInvolJ 1 = 1 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
@[simp] theorem quatInvolK_one : quatInvolK 1 = 1 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp

@[simp] theorem quatInvolI_coe (r : ℝ) : quatInvolI (r : ℍ) = (r : ℍ) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
@[simp] theorem quatInvolJ_coe (r : ℝ) : quatInvolJ (r : ℍ) = (r : ℍ) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
@[simp] theorem quatInvolK_coe (r : ℝ) : quatInvolK (r : ℍ) = (r : ℍ) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp

@[simp] theorem quatInvolI_invol (q : ℍ) : quatInvolI (quatInvolI q) = q := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
@[simp] theorem quatInvolJ_invol (q : ℍ) : quatInvolJ (quatInvolJ q) = q := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
@[simp] theorem quatInvolK_invol (q : ℍ) : quatInvolK (quatInvolK q) = q := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp

@[simp] theorem quatInvolI_add (p q : ℍ) : quatInvolI (p + q) = quatInvolI p + quatInvolI q := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  all_goals ring
@[simp] theorem quatInvolJ_add (p q : ℍ) : quatInvolJ (p + q) = quatInvolJ p + quatInvolJ q := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  all_goals ring
@[simp] theorem quatInvolK_add (p q : ℍ) : quatInvolK (p + q) = quatInvolK p + quatInvolK q := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  all_goals ring

@[simp] theorem quatInvolI_sub (p q : ℍ) : quatInvolI (p - q) = quatInvolI p - quatInvolI q := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  all_goals ring
@[simp] theorem quatInvolJ_sub (p q : ℍ) : quatInvolJ (p - q) = quatInvolJ p - quatInvolJ q := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  all_goals ring
@[simp] theorem quatInvolK_sub (p q : ℍ) : quatInvolK (p - q) = quatInvolK p - quatInvolK q := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  all_goals ring

@[simp] theorem quatInvolI_smul (r : ℝ) (q : ℍ) : quatInvolI (r • q) = r • quatInvolI q := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
@[simp] theorem quatInvolJ_smul (r : ℝ) (q : ℍ) : quatInvolJ (r • q) = r • quatInvolJ q := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
@[simp] theorem quatInvolK_smul (r : ℝ) (q : ℍ) : quatInvolK (r • q) = r • quatInvolK q := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp

@[simp] theorem quatInvolI_mul (p q : ℍ) : quatInvolI (p * q) = quatInvolI p * quatInvolI q := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    (simp only [quatInvolI_re, quatInvolI_imI, quatInvolI_imJ, quatInvolI_imK,
      re_mul, imI_mul, imJ_mul, imK_mul]; ring)
@[simp] theorem quatInvolJ_mul (p q : ℍ) : quatInvolJ (p * q) = quatInvolJ p * quatInvolJ q := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    (simp only [quatInvolJ_re, quatInvolJ_imI, quatInvolJ_imJ, quatInvolJ_imK,
      re_mul, imI_mul, imJ_mul, imK_mul]; ring)
@[simp] theorem quatInvolK_mul (p q : ℍ) : quatInvolK (p * q) = quatInvolK p * quatInvolK q := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    (simp only [quatInvolK_re, quatInvolK_imI, quatInvolK_imJ, quatInvolK_imK,
      re_mul, imI_mul, imJ_mul, imK_mul]; ring)

@[simp] theorem quatInvolI_star (q : ℍ) : quatInvolI (star q) = star (quatInvolI q) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
@[simp] theorem quatInvolJ_star (q : ℍ) : quatInvolJ (star q) = star (quatInvolJ q) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
@[simp] theorem quatInvolK_star (q : ℍ) : quatInvolK (star q) = star (quatInvolK q) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp

/-- Component recovery for `q_a` from `q` and its canonical involutions (`eq:involution2real`). -/
theorem re_eq_involution_sum (q : ℍ) :
    (q.re : ℍ) = (1 / 4 : ℝ) • (q + quatInvolI q + quatInvolJ q + quatInvolK q) := by
  refine QuaternionAlgebra.ext (by simp; ring) (by simp) (by simp) (by simp)

/-- Component recovery for `q_b` from `q` and its canonical involutions (`eq:involution2real`). -/
theorem imI_eq_involution_sum (q : ℍ) :
    (q.imI : ℍ) =
      -((1 / 4 : ℝ) • qi) * (q + quatInvolI q - quatInvolJ q - quatInvolK q) := by
  refine QuaternionAlgebra.ext (by simp [qi_def]; ring) (by simp [qi_def])
    (by simp [qi_def]) (by simp [qi_def])

/-- Component recovery for `q_c` from `q` and its canonical involutions (`eq:involution2real`). -/
theorem imJ_eq_involution_sum (q : ℍ) :
    (q.imJ : ℍ) =
      -((1 / 4 : ℝ) • qj) * (q - quatInvolI q + quatInvolJ q - quatInvolK q) := by
  refine QuaternionAlgebra.ext (by simp [qj_def]; ring) (by simp [qj_def])
    (by simp [qj_def]) (by simp [qj_def])

/-- Component recovery for `q_d` from `q` and its canonical involutions (`eq:involution2real`). -/
theorem imK_eq_involution_sum (q : ℍ) :
    (q.imK : ℍ) =
      -((1 / 4 : ℝ) • qk) * (q - quatInvolI q - quatInvolJ q + quatInvolK q) := by
  refine QuaternionAlgebra.ext (by simp [qk_def]; ring) (by simp [qk_def])
    (by simp [qk_def]) (by simp [qk_def])

/-! ### Section II-B: Augmented representations and inner product conservation -/

/-- Canonical finite-dimensional quaternion Hilbert space `ℍ^n` equipped with the real inner
product `⟪q, p⟫ = ∑ i, (q i * star (p i)).re = Re(qᴴ p)`. -/
abbrev QVec (n : ℕ) := PiLp 2 (fun _ : Fin n ↦ ℍ)

/-- Canonical augmented real Euclidean space `ℝ^{4n}` indexed by `Fin 4 × Fin n`. -/
abbrev RVec (n : ℕ) := EuclideanSpace ℝ (Fin 4 × Fin n)

/-- Extract the `k`-th real component (`0 ↦ re`, `1 ↦ imI`, `2 ↦ imJ`, `3 ↦ imK`) of a
quaternion. -/
def quatPart (k : Fin 4) (q : ℍ) : ℝ :=
  match k with
  | 0 => q.re
  | 1 => q.imI
  | 2 => q.imJ
  | 3 => q.imK

@[simp] theorem quatPart_zero (q : ℍ) : quatPart 0 q = q.re := by unfold quatPart; rfl
@[simp] theorem quatPart_one (q : ℍ) : quatPart 1 q = q.imI := by unfold quatPart; rfl
@[simp] theorem quatPart_two (q : ℍ) : quatPart 2 q = q.imJ := by unfold quatPart; rfl
@[simp] theorem quatPart_three (q : ℍ) : quatPart 3 q = q.imK := by unfold quatPart; rfl

/-- Construct a quaternion from its four real components indexed by `Fin 4`. -/
def ofQuatParts (v : Fin 4 → ℝ) : ℍ :=
  ⟨v 0, v 1, v 2, v 3⟩

@[simp]
theorem quatPart_ofQuatParts (v : Fin 4 → ℝ) (k : Fin 4) :
    quatPart k (ofQuatParts v) = v k := by
  fin_cases k <;> rfl

@[simp]
theorem ofQuatParts_quatPart (q : ℍ) : ofQuatParts (fun k ↦ quatPart k q) = q := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> rfl

/-- Augmented real representation `q_R = (q_aᵀ, q_bᵀ, q_cᵀ, q_dᵀ)ᵀ ∈ ℝ^{4n}` packaged as a
`LinearIsometryEquiv` between `QVec n` and `RVec n`. -/
noncomputable def augRealEquiv (n : ℕ) : QVec n ≃ₗᵢ[ℝ] RVec n where
  toFun q := WithLp.toLp 2 (fun p : Fin 4 × Fin n ↦ quatPart p.1 (q p.2))
  invFun x := WithLp.toLp 2 (fun i : Fin n ↦ ofQuatParts (fun k : Fin 4 ↦ x (k, i)))
  left_inv q := by
    ext i : 1
    simp
  right_inv x := by
    ext ⟨k, i⟩ : 1
    simp
  map_add' q₁ q₂ := by
    ext ⟨k, i⟩ : 1
    fin_cases k <;> simp
  map_smul' r q := by
    ext ⟨k, i⟩ : 1
    fin_cases k <;> simp
  norm_map' q := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_four]
    simp [quatPart_zero, quatPart_one, quatPart_two, quatPart_three,
      ← normSq_eq_norm_mul_self, normSq_def', sq, abs_mul_abs_self]

@[simp]
theorem augRealEquiv_apply {n : ℕ} (q : QVec n) (p : Fin 4 × Fin n) :
    augRealEquiv n q p = quatPart p.1 (q p.2) := by
  unfold augRealEquiv; rfl

@[simp]
theorem augRealEquiv_symm_apply {n : ℕ} (x : RVec n) (i : Fin n) :
    (augRealEquiv n).symm x i = ofQuatParts (fun k ↦ x (k, i)) := by
  unfold augRealEquiv; rfl

/-- Apply the `k`-th canonical involution (`0 ↦ id`, `1 ↦ ^i`, `2 ↦ ^j`, `3 ↦ ^k`) to `q : ℍ`. -/
def canonInvol (k : Fin 4) (q : ℍ) : ℍ :=
  match k with
  | 0 => q
  | 1 => quatInvolI q
  | 2 => quatInvolJ q
  | 3 => quatInvolK q

@[simp] theorem canonInvol_zero (q : ℍ) : canonInvol 0 q = q := by unfold canonInvol; rfl
@[simp] theorem canonInvol_one (q : ℍ) : canonInvol 1 q = quatInvolI q := by unfold canonInvol; rfl
@[simp] theorem canonInvol_two (q : ℍ) : canonInvol 2 q = quatInvolJ q := by unfold canonInvol; rfl
@[simp] theorem canonInvol_three (q : ℍ) : canonInvol 3 q = quatInvolK q := by
  unfold canonInvol; rfl

@[simp]
theorem canonInvol_canonInvol (k : Fin 4) (q : ℍ) : canonInvol k (canonInvol k q) = q := by
  fin_cases k <;> simp

@[simp]
theorem canonInvol_add (k : Fin 4) (p q : ℍ) :
    canonInvol k (p + q) = canonInvol k p + canonInvol k q := by
  fin_cases k
  · rfl
  · exact quatInvolI_add p q
  · exact quatInvolJ_add p q
  · exact quatInvolK_add p q

@[simp]
theorem canonInvol_sub (k : Fin 4) (p q : ℍ) :
    canonInvol k (p - q) = canonInvol k p - canonInvol k q := by
  fin_cases k
  · rfl
  · exact quatInvolI_sub p q
  · exact quatInvolJ_sub p q
  · exact quatInvolK_sub p q

@[simp]
theorem canonInvol_smul (k : Fin 4) (r : ℝ) (q : ℍ) :
    canonInvol k (r • q) = r • canonInvol k q := by
  fin_cases k <;> simp

@[simp]
theorem canonInvol_mul (k : Fin 4) (p q : ℍ) :
    canonInvol k (p * q) = canonInvol k p * canonInvol k q := by
  fin_cases k
  · rfl
  · exact quatInvolI_mul p q
  · exact quatInvolJ_mul p q
  · exact quatInvolK_mul p q

@[simp]
theorem canonInvol_star (k : Fin 4) (q : ℍ) :
    canonInvol k (star q) = star (canonInvol k q) := by
  fin_cases k <;> simp

@[simp]
theorem canonInvol_apply_zero (k : Fin 4) : canonInvol k 0 = 0 := by
  fin_cases k <;> simp

@[simp]
theorem canonInvol_apply_one (k : Fin 4) : canonInvol k 1 = 1 := by
  fin_cases k <;> simp

@[simp]
theorem canonInvol_coe (k : Fin 4) (r : ℝ) : canonInvol k (r : ℍ) = (r : ℍ) := by
  fin_cases k <;> simp

/-- Augmented quaternion representation `q_H = (qᵀ, (q^i)ᵀ, (q^j)ᵀ, (q^k)ᵀ)ᵀ ∈ ℍ^{4n}` as an
`ℝ`-linear map `QVec n →ₗ[ℝ] (Fin 4 × Fin n → ℍ)`. -/
def augQuat (n : ℕ) : QVec n →ₗ[ℝ] (Fin 4 × Fin n → ℍ) where
  toFun q p := canonInvol p.1 (q p.2)
  map_add' q₁ q₂ := by
    ext ⟨k, i⟩ : 1
    fin_cases k <;> simp
  map_smul' r q := by
    ext ⟨k, i⟩ : 1
    fin_cases k <;> simp

@[simp]
theorem augQuat_apply {n : ℕ} (q : QVec n) (p : Fin 4 × Fin n) :
    augQuat n q p = canonInvol p.1 (q p.2) := by
  unfold augQuat; rfl

/-- Scalar entry `(r, c)` of the `4 × 4` quaternion transformation block matrix `J`. -/
def augJScalar (r c : Fin 4) : ℍ :=
  match r, c with
  | _, 0 => 1
  | 0, 1 => qi
  | 1, 1 => qi
  | 2, 1 => -qi
  | 3, 1 => -qi
  | 0, 2 => qj
  | 1, 2 => -qj
  | 2, 2 => qj
  | 3, 2 => -qj
  | 0, 3 => qk
  | 1, 3 => -qk
  | 2, 3 => -qk
  | 3, 3 => qk

/-- Definitional unfolding of `augJScalar`. -/
theorem augJScalar_def (r c : Fin 4) :
    augJScalar r c =
      match r, c with
      | _, 0 => 1
      | 0, 1 => qi
      | 1, 1 => qi
      | 2, 1 => -qi
      | 3, 1 => -qi
      | 0, 2 => qj
      | 1, 2 => -qj
      | 2, 2 => qj
      | 3, 2 => -qj
      | 0, 3 => qk
      | 1, 3 => -qk
      | 2, 3 => -qk
      | 3, 3 => qk := by
  unfold augJScalar; rfl

/-- The transformation matrix `J_n ∈ ℍ^{4n × 4n}` linking `q_R` and `q_H` via `q_H = J_n q_R`. -/
def augJ (n : ℕ) : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℍ :=
  Matrix.of fun r c ↦ if r.2 = c.2 then augJScalar r.1 c.1 else 0

theorem augJ_apply (n : ℕ) (r c : Fin 4 × Fin n) :
    augJ n r c = if r.2 = c.2 then augJScalar r.1 c.1 else 0 := by
  unfold augJ; rfl

/-- Orthogonality relation `J_nᴴ * J_n = 4 I_{4n}`, giving `J_n⁻¹ = (1/4) J_nᴴ`. -/
theorem augJ_conjTranspose_mul_augJ (n : ℕ) :
    (augJ n)ᴴ * augJ n = (4 : ℍ) • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℍ) := by
  have h4 : (1 : ℝ) + 1 + 1 + 1 = 4 := by norm_num
  ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ : 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, augJ_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  have hsum : ∀ x : Fin 4,
      (∑ y : Fin n,
        star (if y = i₁ then augJScalar x r₁ else 0) *
          if y = i₂ then augJScalar x r₂ else 0) =
      if i₁ = i₂ then star (augJScalar x r₁) * augJScalar x r₂ else 0 := by
    intro x
    by_cases h : i₁ = i₂
    · subst h
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : y = i₁
      · subst hy
        simp [h]
      · simp [hy]
  simp_rw [hsum]
  by_cases hi : i₁ = i₂
  · subst hi
    simp only [↓reduceIte, Prod.mk.injEq, and_true, Fin.sum_univ_four]
    fin_cases r₁ <;> fin_cases r₂ <;>
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [augJScalar, qi_def, qj_def, qk_def, QuaternionAlgebra.re_ofNat,
        QuaternionAlgebra.imI_ofNat, QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat, h4]
  · simp [hi]

/-- Dual orthogonality relation `J_n * J_nᴴ = 4 I_{4n}`. -/
theorem augJ_mul_augJ_conjTranspose (n : ℕ) :
    augJ n * (augJ n)ᴴ = (4 : ℍ) • (1 : Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℍ) := by
  have h4 : (1 : ℝ) + 1 + 1 + 1 = 4 := by norm_num
  ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ : 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, augJ_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  have hsum : ∀ x : Fin 4,
      (∑ y : Fin n,
        (if i₁ = y then augJScalar r₁ x else 0) *
          star (if i₂ = y then augJScalar r₂ x else 0)) =
      if i₁ = i₂ then augJScalar r₁ x * star (augJScalar r₂ x) else 0 := by
    intro x
    by_cases h : i₁ = i₂
    · subst h
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : i₁ = y
      · subst hy
        simp [Ne.symm h]
      · simp [hy]
  simp_rw [hsum]
  by_cases hi : i₁ = i₂
  · subst hi
    simp only [↓reduceIte, Prod.mk.injEq, and_true, Fin.sum_univ_four]
    fin_cases r₁ <;> fin_cases r₂ <;>
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [augJScalar, qi_def, qj_def, qk_def, QuaternionAlgebra.re_ofNat,
        QuaternionAlgebra.imI_ofNat, QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat, h4]
  · simp [hi]

/-- Linear relation `q_H = J_n q_R` between the augmented quaternion and augmented real
representations (`eq:transformationRotation` / Section II-B). -/
theorem augQuat_eq_augJ_mul_augReal {n : ℕ} (q : QVec n) :
    augQuat n q = augJ n *ᵥ fun p ↦ (augRealEquiv n q p : ℍ) := by
  ext ⟨r, i⟩ : 1
  simp only [augQuat_apply, Matrix.mulVec, dotProduct, augJ_apply, augRealEquiv_apply]
  rw [Fintype.sum_prod_type]
  have hsum : ∀ k : Fin 4,
      (∑ j : Fin n, (if i = j then augJScalar r k else 0) * (quatPart k (q j) : ℍ)) =
      augJScalar r k * (quatPart k (q i) : ℍ) := by
    intro k
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hsum, Fin.sum_univ_four]
  fin_cases r <;>
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [augJScalar, qi_def, qj_def, qk_def]

/-- Inverse linear relation `q_R = (1/4) J_nᴴ q_H`. -/
theorem augReal_eq_augJ_conjTranspose_mul {n : ℕ} (q : QVec n) :
    (fun p ↦ (augRealEquiv n q p : ℍ)) = ((1 / 4 : ℝ) : ℍ) • ((augJ n)ᴴ *ᵥ augQuat n q) := by
  rw [augQuat_eq_augJ_mul_augReal, Matrix.mulVec_mulVec, augJ_conjTranspose_mul_augJ,
    smul_mulVec, one_mulVec, smul_smul]
  have h4 : ((1 / 4 : ℝ) : ℍ) * (4 : ℍ) = 1 := by
    change ((1 / 4 : ℝ) : ℍ) * ((4 : ℝ) : ℍ) = ((1 : ℝ) : ℍ)
    rw [← Quaternion.coe_mul]
    norm_num
  rw [h4, one_smul]

/-- Real inner product on the augmented quaternion representation
`⟨q_H, p_H⟩_H = (1/4) Re(q_Hᴴ p_H)`. -/
noncomputable def augQuatInner {n : ℕ} (qH pH : Fin 4 × Fin n → ℍ) : ℝ :=
  (1 / 4 : ℝ) * (∑ idx : Fin 4 × Fin n, star (qH idx) * pH idx).re

/-- Definitional unfolding of `augQuatInner`. -/
theorem augQuatInner_def {n : ℕ} (qH pH : Fin 4 × Fin n → ℍ) :
    augQuatInner qH pH = (1 / 4 : ℝ) * (∑ idx : Fin 4 × Fin n, star (qH idx) * pH idx).re := by
  unfold augQuatInner; rfl

/-- **Proposition 1 (`prop:conservationInnerProduct`)**: Real-valued inner products are preserved
across `ℍ^n` (`QVec n`), the augmented real representation `RVec n`, and the augmented quaternion
representation `augQuat n`:
`⟪q, p⟫ = ⟪augRealEquiv n q, augRealEquiv n p⟫ = augQuatInner (augQuat n q) (augQuat n p)`. -/
theorem conservation_inner_product {n : ℕ} (q p : QVec n) :
    ⟪q, p⟫ = ⟪augRealEquiv n q, augRealEquiv n p⟫ ∧
      ⟪augRealEquiv n q, augRealEquiv n p⟫ = augQuatInner (augQuat n q) (augQuat n p) := by
  have h1 : ⟪augRealEquiv n q, augRealEquiv n p⟫ = ⟪q, p⟫ :=
    (augRealEquiv n).inner_map_map q p
  refine ⟨h1.symm, ?_⟩
  have hre :
      (∑ idx : Fin 4 × Fin n, star (augQuat n q idx) * augQuat n p idx).re =
        ∑ idx : Fin 4 × Fin n, (star (augQuat n q idx) * augQuat n p idx).re :=
    map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) _ _
  rw [h1, augQuatInner_def, hre, PiLp.inner_apply, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_four, Quaternion.inner_def]
  simp [augQuat_apply, canonInvol_zero, canonInvol_one, canonInvol_two, canonInvol_three,
    quatInvolI_apply, quatInvolJ_apply, quatInvolK_apply, QuaternionAlgebra.star_mk]
  ring

/-- Induced squared Euclidean 2-norms are identical across `QVec n`, `RVec n`, and `augQuat n`. -/
theorem conservation_norm_sq {n : ℕ} (q : QVec n) :
    ‖q‖ ^ 2 = ‖augRealEquiv n q‖ ^ 2 ∧
      ‖augRealEquiv n q‖ ^ 2 = augQuatInner (augQuat n q) (augQuat n q) := by
  have hinner := conservation_inner_product q q
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
  exact hinner

end

end Papers.arxiv_2102_02763
