module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Xiangke Wang, Ziyan Luo, "Dual
   Quaternion Matrices in Multi-Agent Formation Control", arXiv:2204.01229,
   https://arxiv.org/abs/2204.01229. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.DualNumber.Basic
public import PaperLib.Algebra.DualNumber.Order
public import PaperLib.Algebra.Quaternion.DualQuaternion
public import PaperLib.Algebra.Quaternion.SpatialRotation
public import PaperLib.LinearAlgebra.Quaternion.DualSpectral
public import PaperLib.LinearAlgebra.Quaternion.RightSpectrum
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Quaternion
public import Mathlib.Data.Matrix.Basic

/-!
# Dual Numbers, Quaternions, Dual Quaternions, and Rigid-Body Kinematics

This module formalizes Section 2.1–2.3 of Qi, Wang, and Luo (`arXiv:2204.01229`) on canonical
`PaperLib` carriers (`DualNumber.Order`, `DualNumber.IsAppreciable`, `DualNumber.dualAbs`,
`Quaternion.dualNorm`, and `unitary ℍ[ℝ[ε]]`) using standard Lean axioms:

1. **Dual quaternion splitting and norm**: primal/dual projections (`qPrimal`, `qDual`, `dqMk`),
   appreciable/imaginary/unit dual quaternions (`isUnitDualQuat`), explicit inverse
   `dualQuatInv`, invertibility (`isUnit_iff_isAppreciable`), and `Quaternion.dualNorm` order
   (`dualNorm_nonneg`) and triangle-inequality bridges.
2. **Rigid-body screw kinematics, adjoints, logarithm, and similarity**: `rigidPose`,
   `bodyFrameCoords`, `rigidTwist`, `rigidPose_deriv_eq_half_mul_twist`, `dualQuatLog`,
   `quatAdjoint`, `dualQuatAdjoint`, `relConfig`, `leftInvariantError_eq_rigidPose`, and
   quaternion/dual-quaternion similarity with singleton-class characterizations.
3. **Dual quaternion vectors**: Hermitian inner product `dualVecInner`, `isAppreciableVec`,
   `dualVecOrth`, and nonnegativity/positivity of `dualVecNormSq`.

## Source correspondence

- `main.tex`, Section 2.1–2.3 (`\eqref{uq}`–`\eqref{adjointudq}`):
  order on `ℝ[ε]`, quaternion conjugation/magnitude/similarity (including singleton classes),
  dual quaternion conjugation, magnitude (`\eqref{magnitude}`), invertibility, unit dual
  quaternions (`\eqref{udq1}`), rigid-body motion (`\eqref{udq}`–`\eqref{adjointudq}`), Property A,
  left-invariant error, dual-quaternion similarity, and dual-quaternion vector inner products.
-/

public section

namespace Papers.arxiv_2204_01229

open DualNumber TrivSqZeroExt
open scoped Quaternion Matrix RealInnerProductSpace DualNumber.Order

/-! ### 1. Quaternions, dual quaternions, and dual-number magnitude -/

section DualQuaternionBasics

/-- Primal quaternion part `q ∈ ℍ[ℝ]` of a dual quaternion `q̂ = q + q_d ε ∈ ℍ[ℝ[ε]]`. -/
@[expose] def qPrimal (q : ℍ[ℝ[ε]]) : ℍ[ℝ] := (Quaternion.dualNumberEquiv q).fst

/-- Dual quaternion part `q_d ∈ ℍ[ℝ]` of a dual quaternion `q̂ = q + q_d ε ∈ ℍ[ℝ[ε]]`. -/
@[expose] def qDual (q : ℍ[ℝ[ε]]) : ℍ[ℝ] := (Quaternion.dualNumberEquiv q).snd

/-- Assemble a dual quaternion `p + d ε ∈ ℍ[ℝ[ε]]` from primal and dual quaternion parts. -/
@[expose] def dqMk (p d : ℍ[ℝ]) : ℍ[ℝ[ε]] := Quaternion.dualNumberEquiv.symm (p, d)

theorem qPrimal_def (q : ℍ[ℝ[ε]]) : qPrimal q = (Quaternion.dualNumberEquiv q).fst := rfl
theorem qDual_def (q : ℍ[ℝ[ε]]) : qDual q = (Quaternion.dualNumberEquiv q).snd := rfl
theorem dqMk_def (p d : ℍ[ℝ]) : dqMk p d = Quaternion.dualNumberEquiv.symm (p, d) := rfl

@[simp] theorem qPrimal_dqMk (p d : ℍ[ℝ]) : qPrimal (dqMk p d) = p :=
  congrArg fst (Quaternion.dualNumberEquiv.apply_symm_apply (p, d))
@[simp] theorem qDual_dqMk (p d : ℍ[ℝ]) : qDual (dqMk p d) = d :=
  congrArg snd (Quaternion.dualNumberEquiv.apply_symm_apply (p, d))
@[simp] theorem dqMk_qPrimal_qDual (q : ℍ[ℝ[ε]]) : dqMk (qPrimal q) (qDual q) = q :=
  Quaternion.dualNumberEquiv.symm_apply_apply q

theorem dqExt {p q : ℍ[ℝ[ε]]} (hf : qPrimal p = qPrimal q) (hs : qDual p = qDual q) : p = q := by
  rw [← dqMk_qPrimal_qDual p, ← dqMk_qPrimal_qDual q, hf, hs]

@[simp] theorem qPrimal_zero : qPrimal 0 = 0 := rfl
@[simp] theorem qDual_zero : qDual 0 = 0 := rfl
@[simp] theorem qPrimal_one : qPrimal 1 = 1 := rfl
@[simp] theorem qDual_one : qDual 1 = 0 := rfl
@[simp] theorem qPrimal_add (p q : ℍ[ℝ[ε]]) : qPrimal (p + q) = qPrimal p + qPrimal q := rfl
@[simp] theorem qDual_add (p q : ℍ[ℝ[ε]]) : qDual (p + q) = qDual p + qDual q := rfl
@[simp] theorem qPrimal_sub (p q : ℍ[ℝ[ε]]) : qPrimal (p - q) = qPrimal p - qPrimal q := rfl
@[simp] theorem qDual_sub (p q : ℍ[ℝ[ε]]) : qDual (p - q) = qDual p - qDual q := rfl
@[simp] theorem qPrimal_neg (q : ℍ[ℝ[ε]]) : qPrimal (-q) = -qPrimal q := rfl
@[simp] theorem qDual_neg (q : ℍ[ℝ[ε]]) : qDual (-q) = -qDual q := rfl
@[simp] theorem qPrimal_mul (p q : ℍ[ℝ[ε]]) : qPrimal (p * q) = qPrimal p * qPrimal q := by
  simp [qPrimal, map_mul]
@[simp] theorem qDual_mul (p q : ℍ[ℝ[ε]]) :
    qDual (p * q) = qPrimal p * qDual q + qDual p * qPrimal q := by
  simp [qPrimal, qDual, map_mul]
@[simp] theorem qPrimal_star (q : ℍ[ℝ[ε]]) : qPrimal (star q) = star (qPrimal q) := by ext <;> rfl
@[simp] theorem qDual_star (q : ℍ[ℝ[ε]]) : qDual (star q) = star (qDual q) := by
  ext <;> simp [qDual]
@[simp] theorem qPrimal_coe_dual (z : ℝ[ε]) : qPrimal (z : ℍ[ℝ[ε]]) = (z.fst : ℍ[ℝ]) := by
  ext <;> rfl
@[simp] theorem qDual_coe_dual (z : ℝ[ε]) : qDual (z : ℍ[ℝ[ε]]) = (z.snd : ℍ[ℝ]) := by
  ext <;> rfl
@[simp] theorem qPrimal_smul_real (r : ℝ) (q : ℍ[ℝ[ε]]) : qPrimal (r • q) = r • qPrimal q := by
  ext <;> rfl
@[simp] theorem qDual_smul_real (r : ℝ) (q : ℍ[ℝ[ε]]) : qDual (r • q) = r • qDual q := by
  ext <;> rfl

/-- Embed a real quaternion `p : ℍ[ℝ]` into `ℍ[ℝ[ε]]` with zero dual part. -/
def ofQuat (p : ℍ[ℝ]) : ℍ[ℝ[ε]] := dqMk p 0
@[simp] theorem qPrimal_ofQuat (p : ℍ[ℝ]) : qPrimal (ofQuat p) = p := qPrimal_dqMk p 0
@[simp] theorem qDual_ofQuat (p : ℍ[ℝ]) : qDual (ofQuat p) = 0 := qDual_dqMk p 0

/-- A dual quaternion is appreciable if its primal quaternion part is nonzero. -/
def isAppreciable (q : ℍ[ℝ[ε]]) : Prop := qPrimal q ≠ 0
@[simp] theorem isAppreciable_iff {q : ℍ[ℝ[ε]]} : isAppreciable q ↔ qPrimal q ≠ 0 := Iff.rfl

/-- A dual quaternion is imaginary (pure) if both its primal and dual parts have zero scalar
part. -/
def isImagDualQuat (q : ℍ[ℝ[ε]]) : Prop := (qPrimal q).re = 0 ∧ (qDual q).re = 0
theorem isImagDualQuat_def (q : ℍ[ℝ[ε]]) :
    isImagDualQuat q ↔ (qPrimal q).re = 0 ∧ (qDual q).re = 0 := Iff.rfl

/-- A dual quaternion is a unit dual quaternion if it belongs to `unitary ℍ[ℝ[ε]]`. -/
def isUnitDualQuat (q : ℍ[ℝ[ε]]) : Prop := q ∈ unitary ℍ[ℝ[ε]]
theorem isUnitDualQuat_def (q : ℍ[ℝ[ε]]) : isUnitDualQuat q ↔ q ∈ unitary ℍ[ℝ[ε]] := Iff.rfl
theorem isUnitDualQuat_iff_dualNorm_eq_one (q : ℍ[ℝ[ε]]) :
    isUnitDualQuat q ↔ Quaternion.dualNorm q = 1 :=
  (Quaternion.dualNorm_eq_one_iff q).symm

private lemma quat_star_eq_self_imp_im_zero {a : ℍ[ℝ]} (h : star a = a) :
    a.imI = 0 ∧ a.imJ = 0 ∧ a.imK = 0 := by
  have hi := congrArg QuaternionAlgebra.imI h
  have hj := congrArg QuaternionAlgebra.imJ h
  have hk := congrArg QuaternionAlgebra.imK h
  simp only [QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star,
    QuaternionAlgebra.imK_star] at hi hj hk
  exact ⟨by linarith, by linarith, by linarith⟩

theorem star_eq_self_iff_exists_dualNumber (q : ℍ[ℝ[ε]]) :
    star q = q ↔ ∃ z : ℝ[ε], q = (z : ℍ[ℝ[ε]]) := by
  constructor
  · intro h
    obtain ⟨hpi, hpj, hpk⟩ := quat_star_eq_self_imp_im_zero
      (by simpa [qPrimal_star] using congrArg qPrimal h)
    obtain ⟨hdi, hdj, hdk⟩ := quat_star_eq_self_imp_im_zero
      (by simpa [qDual_star] using congrArg qDual h)
    refine ⟨q.re, ?_⟩
    apply dqExt <;> ext <;> simp [hpi, hpj, hpk, hdi, hdj, hdk] <;> rfl
  · rintro ⟨z, rfl⟩
    apply dqExt <;> ext <;> simp

theorem isImagDualQuat_iff_star_eq_neg (q : ℍ[ℝ[ε]]) :
    isImagDualQuat q ↔ star q = -q := by
  rw [isImagDualQuat]
  constructor
  · rintro ⟨hp, hd⟩
    apply dqExt <;> simp [QuaternionAlgebra.star_eq_neg_of_re_eq_zero hp,
      QuaternionAlgebra.star_eq_neg_of_re_eq_zero hd]
  · intro h
    have hp := congrArg (fun x ↦ (qPrimal x).re) h
    have hd := congrArg (fun x ↦ (qDual x).re) h
    simp only [qPrimal_star, qDual_star, qPrimal_neg, qDual_neg,
      QuaternionAlgebra.re_star, QuaternionAlgebra.re_neg] at hp hd
    exact ⟨by linarith, by linarith⟩

private lemma quat_normSq_eq_norm_sq (a : ℍ[ℝ]) : Quaternion.normSq a = ‖a‖ ^ 2 := by
  have h := real_inner_self_eq_norm_sq a
  rw [Quaternion.inner_def] at h
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, Quaternion.normSq_def'] at h ⊢
  ring_nf at h ⊢
  linarith

theorem isUnitDualQuat_iff_norm_and_orth (q : ℍ[ℝ[ε]]) :
    isUnitDualQuat q ↔
      ‖qPrimal q‖ = 1 ∧ qPrimal q * star (qDual q) + qDual q * star (qPrimal q) = 0 := by
  rw [isUnitDualQuat, Quaternion.mem_unitary_dualNumber_iff]
  change Quaternion.normSq (qPrimal q) = 1 ∧ 2 * (qPrimal q * star (qDual q)).re = 0 ↔
    ‖qPrimal q‖ = 1 ∧ qPrimal q * star (qDual q) + qDual q * star (qPrimal q) = 0
  have hnorm : Quaternion.normSq (qPrimal q) = 1 ↔ ‖qPrimal q‖ = 1 := by
    rw [quat_normSq_eq_norm_sq]
    exact ⟨fun hn ↦ by nlinarith [norm_nonneg (qPrimal q)], fun hn ↦ by rw [hn, one_pow]⟩
  refine and_congr hnorm ?_
  have hsum : qPrimal q * star (qDual q) + qDual q * star (qPrimal q) =
      ((2 * (qPrimal q * star (qDual q)).re : ℝ) : ℍ[ℝ]) := by ext <;> simp <;> ring
  rw [hsum]
  exact ⟨fun h ↦ by rw [h]; simp, fun h ↦ by simpa using congrArg QuaternionAlgebra.re h⟩

theorem isUnitDualQuat_iff_norm_and_star_orth (q : ℍ[ℝ[ε]]) :
    isUnitDualQuat q ↔
      ‖qPrimal q‖ = 1 ∧ star (qPrimal q) * qDual q + star (qDual q) * qPrimal q = 0 := by
  have heq : star (qPrimal q) * qDual q + star (qDual q) * qPrimal q =
      qPrimal q * star (qDual q) + qDual q * star (qPrimal q) := by ext <;> simp <;> ring
  rw [heq]
  exact isUnitDualQuat_iff_norm_and_orth q

theorem isUnitDualQuat_mul_star_self {q : ℍ[ℝ[ε]]} (hq : isUnitDualQuat q) : q * star q = 1 :=
  Unitary.mul_star_self_of_mem hq
theorem isUnitDualQuat_star_mul_self {q : ℍ[ℝ[ε]]} (hq : isUnitDualQuat q) : star q * q = 1 :=
  Unitary.star_mul_self_of_mem hq
theorem isUnitDualQuat_one : isUnitDualQuat 1 := one_mem _
theorem isUnitDualQuat_star {q : ℍ[ℝ[ε]]} (hq : isUnitDualQuat q) : isUnitDualQuat (star q) :=
  Unitary.star_mem hq
theorem isUnitDualQuat_mul {p q : ℍ[ℝ[ε]]} (hp : isUnitDualQuat p) (hq : isUnitDualQuat q) :
    isUnitDualQuat (p * q) := mul_mem hp hq

theorem isUnitDualQuat_isAppreciable {q : ℍ[ℝ[ε]]} (hq : isUnitDualQuat q) : isAppreciable q := by
  intro h0
  have h1 := ((isUnitDualQuat_iff_norm_and_orth q).mp hq).1
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- Explicit inverse `q⁻¹ - q⁻¹ q_d q⁻¹ ε` of an appreciable dual quaternion `q̂ = q + q_d ε`. -/
noncomputable def dualQuatInv (q : ℍ[ℝ[ε]]) : ℍ[ℝ[ε]] :=
  dqMk (qPrimal q)⁻¹ (-(qPrimal q)⁻¹ * qDual q * (qPrimal q)⁻¹)

theorem dualQuatInv_mul_self {q : ℍ[ℝ[ε]]} (hq : isAppreciable q) : dualQuatInv q * q = 1 := by
  apply dqExt
  · simp [dualQuatInv, inv_mul_cancel₀ hq]
  · simp only [qDual_mul, dualQuatInv, qPrimal_dqMk, qDual_dqMk, neg_mul, qDual_one]
    rw [mul_assoc ((qPrimal q)⁻¹ * qDual q), inv_mul_cancel₀ hq, mul_one, add_neg_cancel]

theorem mul_dualQuatInv_self {q : ℍ[ℝ[ε]]} (hq : isAppreciable q) : q * dualQuatInv q = 1 := by
  apply dqExt
  · simp [dualQuatInv, mul_inv_cancel₀ hq]
  · simp only [qDual_mul, dualQuatInv, qPrimal_dqMk, qDual_dqMk, neg_mul, qDual_one]
    rw [mul_neg, ← mul_assoc (qPrimal q), ← mul_assoc (qPrimal q), mul_inv_cancel₀ hq,
      one_mul, neg_add_cancel]

/-- A dual quaternion is invertible if and only if it is appreciable. -/
theorem isUnit_iff_isAppreciable (q : ℍ[ℝ[ε]]) : IsUnit q ↔ isAppreciable q :=
  Quaternion.isUnit_dualNumber_iff_fst_ne_zero q

theorem isUnitDualQuat_dualQuatInv_eq_star {q : ℍ[ℝ[ε]]} (hq : isUnitDualQuat q) :
    dualQuatInv q = star q := by
  calc dualQuatInv q
      = dualQuatInv q * (q * star q) := by rw [isUnitDualQuat_mul_star_self hq, mul_one]
    _ = (dualQuatInv q * q) * star q := by rw [mul_assoc]
    _ = star q := by rw [dualQuatInv_mul_self (isUnitDualQuat_isAppreciable hq), one_mul]

private lemma fst_dualNorm_eq (q : ℍ[ℝ[ε]]) : (Quaternion.dualNorm q).fst = ‖qPrimal q‖ :=
  Quaternion.fst_dualNorm q

private lemma quat_re_mul_star_eq_dot (a b : ℍ[ℝ]) :
    (a * star b).re = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  ring

private lemma dualNorm_snd_of_fst_eq_zero {q : ℍ[ℝ[ε]]} (hq : qPrimal q = 0) :
    (Quaternion.dualNorm q).snd = ‖qDual q‖ := by
  rw [Quaternion.dualNorm_of_fst_eq_zero hq]; rfl

private lemma dualNorm_snd_of_fst_ne_zero {q : ℍ[ℝ[ε]]} (hq : qPrimal q ≠ 0) :
    (Quaternion.dualNorm q).snd = (qPrimal q * star (qDual q)).re / ‖qPrimal q‖ := by
  rw [Quaternion.dualNorm_of_fst_ne_zero hq]
  change _ / ‖qPrimal q‖ = (qPrimal q * star (qDual q)).re / ‖qPrimal q‖
  rw [quat_re_mul_star_eq_dot]; rfl

theorem dualNorm_snd_of_fst_ne_zero_symm {q : ℍ[ℝ[ε]]} (hq : qPrimal q ≠ 0) :
    (Quaternion.dualNorm q).snd =
      (qPrimal q * star (qDual q) + qDual q * star (qPrimal q)).re / (2 * ‖qPrimal q‖) := by
  rw [dualNorm_snd_of_fst_ne_zero hq]
  have hre : (qPrimal q * star (qDual q) + qDual q * star (qPrimal q)).re =
      2 * (qPrimal q * star (qDual q)).re := by
    simp only [QuaternionAlgebra.re_add, quat_re_mul_star_eq_dot]
    ring
  rw [hre]
  ring

/-- Every dual quaternion has lexicographically nonnegative `Quaternion.dualNorm`. -/
theorem dualNorm_nonneg (q : ℍ[ℝ[ε]]) : (0 : ℝ[ε]) ≤ Quaternion.dualNorm q :=
  DualNumber.le_def.mpr
    ((DualNumber.leLex_def 0 (Quaternion.dualNorm q)).mp (Quaternion.dualNorm_nonneg q))

/-- An appreciable dual quaternion has lexicographically positive `Quaternion.dualNorm`. -/
theorem dualNorm_pos_of_isAppreciable {q : ℍ[ℝ[ε]]} (hq : isAppreciable q) :
    (0 : ℝ[ε]) < Quaternion.dualNorm q :=
  DualNumber.lt_of_fst_lt (by rw [fst_zero, fst_dualNorm_eq]; exact norm_pos_iff.mpr hq)

/-- A dual quaternion is appreciable if and only if its dual norm is appreciable. -/
theorem isAppreciable_iff_isAppreciable_dualNorm {q : ℍ[ℝ[ε]]} :
    isAppreciable q ↔ DualNumber.IsAppreciable (Quaternion.dualNorm q) := by
  simp [isAppreciable, DualNumber.isAppreciable_iff, qPrimal]

/-- On scalar dual numbers `(z : ℍ[ℝ[ε]])`, `Quaternion.dualNorm` agrees with
`DualNumber.dualAbs`. -/
theorem dualNorm_coe_dual (z : ℝ[ε]) :
    Quaternion.dualNorm (z : ℍ[ℝ[ε]]) = DualNumber.dualAbs z := by
  rw [DualNumber.dualAbs_def]
  have h0_iff : qPrimal (z : ℍ[ℝ[ε]]) = 0 ↔ z.fst = 0 := by
    rw [qPrimal_coe_dual]
    exact ⟨fun h ↦ by simpa using congrArg QuaternionAlgebra.re h, fun h ↦ by simp [h]⟩
  by_cases h0 : z.fst = 0
  · have hp0 : qPrimal (z : ℍ[ℝ[ε]]) = 0 := h0_iff.mpr h0
    simp only [h0, ↓reduceIte]
    ext
    · rw [fst_dualNorm_eq, hp0, norm_zero, fst_inr]
    · rw [dualNorm_snd_of_fst_eq_zero hp0, qDual_coe_dual, Quaternion.norm_coe,
        Real.norm_eq_abs, snd_inr]
  · have hpne : qPrimal (z : ℍ[ℝ[ε]]) ≠ 0 := fun h ↦ h0 (h0_iff.mp h)
    simp only [h0, ↓reduceIte]
    split_ifs with hpos
    · ext
      · rw [fst_dualNorm_eq, qPrimal_coe_dual, Quaternion.norm_coe, Real.norm_eq_abs,
          abs_of_pos hpos]
      · rw [dualNorm_snd_of_fst_ne_zero hpne, qPrimal_coe_dual, qDual_coe_dual,
          Quaternion.star_coe, ← Quaternion.coe_mul, Quaternion.re_coe, Quaternion.norm_coe,
          Real.norm_eq_abs, abs_of_pos hpos, mul_div_cancel_left₀ _ (ne_of_gt hpos)]
    · have hneg : z.fst < 0 := lt_of_le_of_ne (le_of_not_gt hpos) h0
      ext
      · rw [fst_dualNorm_eq, qPrimal_coe_dual, Quaternion.norm_coe, Real.norm_eq_abs,
          abs_of_neg hneg, fst_neg]
      · rw [dualNorm_snd_of_fst_ne_zero hpne, qPrimal_coe_dual, qDual_coe_dual,
          Quaternion.star_coe, ← Quaternion.coe_mul, Quaternion.re_coe, Quaternion.norm_coe,
          Real.norm_eq_abs, abs_of_neg hneg, div_neg, mul_div_cancel_left₀ _ h0, snd_neg]

/-- Negation preserves `Quaternion.dualNorm`. -/
theorem dualNorm_neg (q : ℍ[ℝ[ε]]) : Quaternion.dualNorm (-q) = Quaternion.dualNorm q := by
  by_cases hp : qPrimal q = 0
  · ext
    · simp [Quaternion.fst_dualNorm]
    · rw [dualNorm_snd_of_fst_eq_zero (by simp [hp]), dualNorm_snd_of_fst_eq_zero hp,
        qDual_neg, norm_neg]
  · ext
    · simp [Quaternion.fst_dualNorm]
    · rw [dualNorm_snd_of_fst_ne_zero (by simp [hp]), dualNorm_snd_of_fst_ne_zero hp,
        qPrimal_neg, qDual_neg, star_neg, neg_mul_neg, norm_neg]

/-- The dual norm of `1 : ℍ[ℝ[ε]]` is `1`. -/
theorem dualNorm_one : Quaternion.dualNorm (1 : ℍ[ℝ[ε]]) = 1 :=
  (Quaternion.dualNorm_eq_one_iff 1).mpr (one_mem _)

private lemma quat_re_mul_star_eq_norm_mul_norm_imp_re_div_eq {p q p_d q_d : ℍ[ℝ]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p + q ≠ 0) (heq : ‖p + q‖ = ‖p‖ + ‖q‖) :
    ((p + q) * star (p_d + q_d)).re / ‖p + q‖ =
      (p * star p_d).re / ‖p‖ + (q * star q_d).re / ‖q‖ := by
  have hsq : ‖p + q‖ ^ 2 = (‖p‖ + ‖q‖) ^ 2 := by rw [heq]
  rw [norm_add_sq_real, Quaternion.inner_def] at hsq
  have hinner : (p * star q).re = ‖p‖ * ‖q‖ := by linarith
  have hdiff : Quaternion.normSq (‖q‖ • p - ‖p‖ • q) = 0 := by
    rw [quat_normSq_eq_norm_sq, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
      Quaternion.inner_def, smul_mul_assoc, QuaternionAlgebra.star_smul, mul_smul_comm,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.re_smul, smul_eq_mul, smul_eq_mul, hinner]
    ring
  have hcol : ‖q‖ • p = ‖p‖ • q := sub_eq_zero.mp (Quaternion.normSq_eq_zero.mp hdiff)
  have hdir : ∀ {a b : ℍ[ℝ]}, a ≠ 0 → a + b ≠ 0 → ‖a + b‖ = ‖a‖ + ‖b‖ → ‖b‖ • a = ‖a‖ • b →
      (‖a + b‖)⁻¹ • (a + b) = (‖a‖)⁻¹ • a := fun {a b} ha hab heq' hcol' ↦ by
    have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    have hnab : ‖a + b‖ ≠ 0 := norm_ne_zero_iff.mpr hab
    apply smul_right_injective ℍ[ℝ] hna; apply smul_right_injective ℍ[ℝ] hnab
    calc ‖a + b‖ • (‖a‖ • ((‖a + b‖)⁻¹ • (a + b)))
        = ‖a‖ • (‖a + b‖ • ((‖a + b‖)⁻¹ • (a + b))) := smul_comm _ _ _
      _ = ‖a‖ • a + ‖b‖ • a := by
          rw [smul_smul ‖a + b‖, mul_inv_cancel₀ hnab, one_smul, smul_add, hcol']
      _ = ‖a + b‖ • (‖a‖ • ((‖a‖)⁻¹ • a)) := by
          rw [← add_smul, ← heq', smul_smul ‖a‖, mul_inv_cancel₀ hna, one_smul]
  have hdir_p : (‖p + q‖)⁻¹ • (p + q) = (‖p‖)⁻¹ • p := hdir hp hpq heq hcol
  have hdir_q : (‖p + q‖)⁻¹ • (p + q) = (‖q‖)⁻¹ • q := by
    simpa [add_comm] using hdir hq (by rwa [add_comm]) (by rw [add_comm, heq, add_comm]) hcol.symm
  calc ((p + q) * star (p_d + q_d)).re / ‖p + q‖
      = ((‖p + q‖)⁻¹ • (p + q) * star p_d).re + ((‖p + q‖)⁻¹ • (p + q) * star q_d).re := by
          rw [← inv_mul_eq_div, ← smul_eq_mul, ← QuaternionAlgebra.re_smul, ← smul_mul_assoc,
            star_add, mul_add, QuaternionAlgebra.re_add]
    _ = (p * star p_d).re / ‖p‖ + (q * star q_d).re / ‖q‖ := by
          congr 1
          · rw [hdir_p, smul_mul_assoc, QuaternionAlgebra.re_smul, smul_eq_mul, inv_mul_eq_div]
          · rw [hdir_q, smul_mul_assoc, QuaternionAlgebra.re_smul, smul_eq_mul, inv_mul_eq_div]

private lemma dualNorm_add_le_of_left_zero {p q : ℍ[ℝ[ε]]} (hp : qPrimal p = 0)
    (hq : qPrimal q ≠ 0) :
    Quaternion.dualNorm (p + q) ≤ Quaternion.dualNorm p + Quaternion.dualNorm q := by
  have hpq : qPrimal (p + q) ≠ 0 := by simpa [hp] using hq
  rw [DualNumber.le_def, fst_add, snd_add, fst_dualNorm_eq, fst_dualNorm_eq, fst_dualNorm_eq]
  refine Or.inr ⟨by simp [hp], ?_⟩
  rw [dualNorm_snd_of_fst_ne_zero hpq, dualNorm_snd_of_fst_eq_zero hp,
    dualNorm_snd_of_fst_ne_zero hq, qPrimal_add, qDual_add, hp, zero_add]
  have hbd : (qPrimal q * star (qDual p)).re ≤ ‖qPrimal q‖ * ‖qDual p‖ := by
    rw [← Quaternion.inner_def]; exact real_inner_le_norm _ _
  have hdiv : (qPrimal q * star (qDual p)).re / ‖qPrimal q‖ ≤ ‖qDual p‖ :=
    (div_le_iff₀ (norm_pos_iff.mpr hq)).mpr (by linarith)
  rw [star_add, mul_add, QuaternionAlgebra.re_add, add_div]; linarith

/-- Triangle inequality `|p̂ + q̂| ≤ |p̂| + |q̂|` for `Quaternion.dualNorm` under the lexicographic
order `DualNumber.Order`. -/
theorem dualNorm_add_le (p q : ℍ[ℝ[ε]]) :
    Quaternion.dualNorm (p + q) ≤ Quaternion.dualNorm p + Quaternion.dualNorm q := by
  by_cases hp : qPrimal p = 0
  · by_cases hq : qPrimal q = 0
    · rw [DualNumber.le_def, fst_add, snd_add, fst_dualNorm_eq, fst_dualNorm_eq, fst_dualNorm_eq]
      refine Or.inr ⟨by simp [hp, hq], ?_⟩
      rw [dualNorm_snd_of_fst_eq_zero (by simp [hp, hq]), dualNorm_snd_of_fst_eq_zero hp,
        dualNorm_snd_of_fst_eq_zero hq, qDual_add]
      exact norm_add_le _ _
    · exact dualNorm_add_le_of_left_zero hp hq
  · by_cases hq : qPrimal q = 0
    · simpa [add_comm] using dualNorm_add_le_of_left_zero hq hp
    · rw [DualNumber.le_def, fst_add, snd_add, fst_dualNorm_eq, fst_dualNorm_eq, fst_dualNorm_eq]
      by_cases hpq : qPrimal (p + q) = 0
      · exact Or.inl (by rw [hpq, norm_zero]; linarith [norm_pos_iff.mpr hp, norm_pos_iff.mpr hq])
      · rw [qPrimal_add] at hpq ⊢
        rcases lt_or_eq_of_le (norm_add_le (qPrimal p) (qPrimal q)) with hlt | heq
        · exact Or.inl hlt
        · refine Or.inr ⟨heq, ?_⟩
          rw [dualNorm_snd_of_fst_ne_zero (by simpa [qPrimal_add] using hpq),
            dualNorm_snd_of_fst_ne_zero hp, dualNorm_snd_of_fst_ne_zero hq, qPrimal_add, qDual_add]
          exact le_of_eq (quat_re_mul_star_eq_norm_mul_norm_imp_re_div_eq hp hq hpq heq)

end DualQuaternionBasics

/-! ### 2. Rigid-body screw motion, kinematics, logarithm, and similarity -/

section RigidBodyScrew

/-- Rigid-body configuration `q̂ = q + (1/2) ε q p^b` associated to attitude `q : ℍ[ℝ]` and
body-frame translation `p_b : ℍ[ℝ]`. -/
noncomputable def rigidPose (q p_b : ℍ[ℝ]) : ℍ[ℝ[ε]] := dqMk q ((1 / 2 : ℝ) • (q * p_b))

theorem rigidPose_def (q p_b : ℍ[ℝ]) :
    rigidPose q p_b = dqMk q ((1 / 2 : ℝ) • (q * p_b)) := by unfold rigidPose; rfl
@[simp] theorem qPrimal_rigidPose (q p_b : ℍ[ℝ]) :
    qPrimal (rigidPose q p_b) = q := by rw [rigidPose_def, qPrimal_dqMk]
@[simp] theorem qDual_rigidPose (q p_b : ℍ[ℝ]) :
    qDual (rigidPose q p_b) = (1 / 2 : ℝ) • (q * p_b) := by rw [rigidPose_def, qDual_dqMk]

theorem rigidPose_isUnitDualQuat {q p_b : ℍ[ℝ]} (hq : ‖q‖ = 1) (hp : p_b.re = 0) :
    isUnitDualQuat (rigidPose q p_b) := by
  rw [isUnitDualQuat_iff_norm_and_orth]
  simp only [rigidPose, qPrimal_dqMk, qDual_dqMk, hq, true_and]
  rw [QuaternionAlgebra.star_smul, star_mul, QuaternionAlgebra.star_eq_neg_of_re_eq_zero hp,
    smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, mul_assoc, smul_neg]
  exact neg_add_cancel _

/-- Coordinate transformation `r^n = q^* r^o q` of a point `r^o : ℍ[ℝ]`. -/
def bodyFrameCoords (q r_o : ℍ[ℝ]) : ℍ[ℝ] := star q * r_o * q

theorem bodyFrameCoords_re_eq_zero {q r_o : ℍ[ℝ]} (hr : r_o.re = 0) :
    (bodyFrameCoords q r_o).re = 0 := by
  simp only [bodyFrameCoords, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star,
    QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, hr]
  ring

/-- Rigid-body twist `ξ̂^b = ω^b + ε (v^b + ω^b × p^b)`. -/
noncomputable def rigidTwist (omega_b v_b p_b : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ[ε]] :=
  dqMk (Quaternion.ofVec omega_b)
    (Quaternion.ofVec (v_b + WithLp.toLp 2 (WithLp.ofLp omega_b ⨯₃ WithLp.ofLp p_b)))

/-- The rigid-body twist `ξ̂^b = ω^b + ε (v^b + ω^b × p^b)` is an imaginary dual quaternion. -/
theorem rigidTwist_isImagDualQuat (omega_b v_b p_b : EuclideanSpace ℝ (Fin 3)) :
    isImagDualQuat (rigidTwist omega_b v_b p_b) := by
  simp [isImagDualQuat, rigidTwist]

/-- Kinematic rate equation `d/dt q̂(t) = (1/2) q̂(t) ξ̂^b(t)` for a time-varying attitude
`q : ℝ → ℍ[ℝ]` and body position `p_b : ℝ → EuclideanSpace ℝ (Fin 3)` satisfying
`d/dt q(t) = (1/2) q(t) ω^b(t)` and `d/dt p_b(t) = v^b(t)`. -/
theorem rigidPose_deriv_eq_half_mul_twist
    {q : ℝ → ℍ[ℝ]} {p_b omega_b v_b : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hq : HasDerivAt q ((1 / 2 : ℝ) • (q t * Quaternion.ofVec (omega_b t))) t)
    (hp : HasDerivAt (fun s ↦ Quaternion.ofVec (p_b s)) (Quaternion.ofVec (v_b t)) t) :
    let qhat : ℝ → ℍ[ℝ[ε]] := fun s ↦ rigidPose (q s) (Quaternion.ofVec (p_b s))
    let rhs : ℍ[ℝ[ε]] :=
      (1 / 2 : ℝ) • (qhat t * rigidTwist (omega_b t) (v_b t) (p_b t))
    HasDerivAt (fun s ↦ qPrimal (qhat s)) (qPrimal rhs) t ∧
      HasDerivAt (fun s ↦ qDual (qhat s)) (qDual rhs) t := by
  intro qhat rhs
  have hcomm : Quaternion.ofVec (omega_b t) * Quaternion.ofVec (p_b t) -
      Quaternion.ofVec (p_b t) * Quaternion.ofVec (omega_b t) =
      (2 : ℝ) • Quaternion.ofVec
        (WithLp.toLp 2 (WithLp.ofLp (omega_b t) ⨯₃ WithLp.ofLp (p_b t))) := by
    rw [Quaternion.ofVec_mul_ofVec, Quaternion.ofVec_mul_ofVec, real_inner_comm (p_b t)]
    ext <;> simp [cross_apply, Quaternion.ofVec_def, Quaternion.mkVec_def] <;> ring
  have hdual_alg : qDual rhs =
      (1 / 2 : ℝ) • (((1 / 2 : ℝ) • (q t * Quaternion.ofVec (omega_b t))) *
        Quaternion.ofVec (p_b t) + q t * Quaternion.ofVec (v_b t)) := by
    simp only [rhs, qhat, rigidPose, rigidTwist, qDual_smul_real, qDual_mul, qPrimal_dqMk,
      qDual_dqMk]
    congr 1; rw [Quaternion.ofVec_add, mul_add]
    have h1 : (1 / 2 : ℝ) • (q t * Quaternion.ofVec (omega_b t)) * Quaternion.ofVec (p_b t) -
        (1 / 2 : ℝ) • (q t * Quaternion.ofVec (p_b t)) * Quaternion.ofVec (omega_b t) =
        q t * Quaternion.ofVec
          (WithLp.toLp 2 (WithLp.ofLp (omega_b t) ⨯₃ WithLp.ofLp (p_b t))) := by
      rw [smul_mul_assoc, smul_mul_assoc, ← smul_sub, mul_assoc, mul_assoc,
        ← mul_sub, hcomm, mul_smul_comm, smul_smul]; norm_num
    rw [← h1]; abel
  refine ⟨by simpa [qhat, rhs, rigidPose, rigidTwist] using hq, ?_⟩
  rw [hdual_alg]; exact (hq.mul hp).const_smul (1 / 2 : ℝ)

/-- Logarithm `ln q̂ = (1/2)(θ x + ε p^b)` of a screw motion parameterized by rotation angle
`θ : ℝ`, unit axis `x : EuclideanSpace ℝ (Fin 3)`, and body translation
`p_b : EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def dualQuatLog (theta : ℝ) (x p_b : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ[ε]] :=
  dqMk ((theta / 2) • Quaternion.ofVec x) ((1 / 2 : ℝ) • Quaternion.ofVec p_b)
theorem dualQuatLog_def (theta : ℝ) (x p_b : EuclideanSpace ℝ (Fin 3)) :
    dualQuatLog theta x p_b =
      dqMk ((theta / 2) • Quaternion.ofVec x) ((1 / 2 : ℝ) • Quaternion.ofVec p_b) := by
  unfold dualQuatLog; rfl
theorem dualQuatLog_isImagDualQuat (theta : ℝ) (x p_b : EuclideanSpace ℝ (Fin 3)) :
    isImagDualQuat (dualQuatLog theta x p_b) := by simp [isImagDualQuat, dualQuatLog]

/-- Adjoint action `Ad_q v = q v q^*` on `ℍ[ℝ]`. -/
def quatAdjoint (q v : ℍ[ℝ]) : ℍ[ℝ] := q * v * star q
/-- Adjoint action `Ad_{q̂} v̂ = q̂ v̂ q̂^*` on `ℍ[ℝ[ε]]`. -/
def dualQuatAdjoint (q v : ℍ[ℝ[ε]]) : ℍ[ℝ[ε]] := q * v * star q
theorem quatAdjoint_mul (p q v : ℍ[ℝ]) :
    quatAdjoint (p * q) v = quatAdjoint p (quatAdjoint q v) := by
  simp [quatAdjoint, star_mul, mul_assoc]
theorem dualQuatAdjoint_mul (p q v : ℍ[ℝ[ε]]) :
    dualQuatAdjoint (p * q) v = dualQuatAdjoint p (dualQuatAdjoint q v) := by
  simp [dualQuatAdjoint, star_mul, mul_assoc]

/-- The quaternion adjoint action `Ad_q v = q v q^*` preserves pure imaginary quaternions. -/
theorem quatAdjoint_re_eq_zero (q : ℍ[ℝ]) {v : ℍ[ℝ]} (hv : v.re = 0) :
    (quatAdjoint q v).re = 0 := by
  have hstar : star (quatAdjoint q v) = -(quatAdjoint q v) := by
    simp [quatAdjoint, star_mul, QuaternionAlgebra.star_eq_neg_of_re_eq_zero hv, mul_assoc]
  have hre := congrArg QuaternionAlgebra.re hstar
  simp only [QuaternionAlgebra.re_star, QuaternionAlgebra.re_neg] at hre
  linarith

/-- The dual-quaternion adjoint action `Ad_{q̂} v̂ = q̂ v̂ q̂^*` preserves imaginary dual
quaternions. -/
theorem dualQuatAdjoint_isImagDualQuat (q : ℍ[ℝ[ε]]) {v : ℍ[ℝ[ε]]} (hv : isImagDualQuat v) :
    isImagDualQuat (dualQuatAdjoint q v) := by
  rw [isImagDualQuat_iff_star_eq_neg] at hv ⊢
  simp [dualQuatAdjoint, star_mul, hv, mul_assoc]

/-- Relative configuration `q̂_{ij} = q̂_i^* q̂_j` between two unit dual quaternion poses
satisfying `q̂_j = q̂_i q̂_{ij}`. -/
def relConfig (q_i q_j : ℍ[ℝ[ε]]) : ℍ[ℝ[ε]] := star q_i * q_j
theorem relConfig_def (q_i q_j : ℍ[ℝ[ε]]) :
    relConfig q_i q_j = star q_i * q_j := by unfold relConfig; rfl
theorem mul_relConfig_of_isUnitDualQuat {q_i q_j : ℍ[ℝ[ε]]} (hi : isUnitDualQuat q_i) :
    q_i * relConfig q_i q_j = q_j := by
  rw [relConfig, ← mul_assoc, isUnitDualQuat_mul_star_self hi, one_mul]
theorem relConfig_swap_eq_star (q_i q_j : ℍ[ℝ[ε]]) :
    relConfig q_j q_i = star (relConfig q_i q_j) := by simp [relConfig, star_mul]
theorem relConfig_isUnitDualQuat {q_i q_j : ℍ[ℝ[ε]]}
    (hi : isUnitDualQuat q_i) (hj : isUnitDualQuat q_j) : isUnitDualQuat (relConfig q_i q_j) :=
  isUnitDualQuat_mul (isUnitDualQuat_star hi) hj

private lemma quat_mul_star_eq_one_of_norm_eq_one {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q * star q = 1 := by
  have hns : Quaternion.normSq q = 1 := by rw [quat_normSq_eq_norm_sq, hq, one_pow]
  rw [Quaternion.normSq_def'] at hns; ext <;> simp <;> linarith

/-- Left-invariant tracking error `q̂_e = q̂_t^* q̂` expands as `q_e + (1/2) ε q_e p_e^b` where
`q_e = q_t^* q` and `p_e^b = p^b - Ad_{q_e^*} p_t^b`. -/
theorem leftInvariantError_eq_rigidPose
    {q q_t p_b p_tb : ℍ[ℝ]} (hq : ‖q‖ = 1) (hq_t : ‖q_t‖ = 1) (hp_tb : p_tb.re = 0) :
    star (rigidPose q_t p_tb) * rigidPose q p_b =
      rigidPose (star q_t * q) (p_b - quatAdjoint (star (star q_t * q)) p_tb) := by
  have hq_mul : q * star q = 1 := quat_mul_star_eq_one_of_norm_eq_one hq
  have hqt_mul : star q_t * q_t = 1 := by
    have hnorm : ‖star q_t‖ = 1 := by simpa using hq_t
    simpa [star_star] using quat_mul_star_eq_one_of_norm_eq_one hnorm
  apply dqExt
  · simp [rigidPose]
  · simp only [rigidPose, qDual_mul, qPrimal_star, qDual_star, qPrimal_dqMk, qDual_dqMk,
      QuaternionAlgebra.star_smul, star_mul, QuaternionAlgebra.star_eq_neg_of_re_eq_zero hp_tb,
      quatAdjoint, star_star]
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, mul_sub]; congr 1
    have hcancel : (star q_t * q) * (star q * q_t * p_tb * (star q_t * q)) =
        p_tb * star q_t * q := by
      calc (star q_t * q) * (star q * q_t * p_tb * (star q_t * q))
          = star q_t * (q * star q) * q_t * p_tb * (star q_t * q) := by simp only [mul_assoc]
        _ = (star q_t * q_t) * p_tb * (star q_t * q) := by rw [hq_mul, mul_one]
        _ = p_tb * star q_t * q := by rw [hqt_mul, one_mul, mul_assoc]
    rw [hcancel]; simp only [neg_mul, mul_assoc, sub_eq_add_neg]

/-- The similarity equivalence class of a quaternion `q : ℍ[ℝ]` is a singleton if and only if
`q` is a real scalar. -/
theorem quatSimilar_singleton_iff (q : ℍ[ℝ]) :
    (∀ p, Quaternion.IsQuatSimilar p q → p = q) ↔ ∃ r : ℝ, q = (r : ℍ[ℝ]) := by
  constructor
  · intro h
    have hcomm : ∀ u : ℍ[ℝ], u ≠ 0 → q * u = u * q := fun u hu ↦ by
      have hsim : u⁻¹ * q * u = q :=
        h _ ((Quaternion.isQuatSimilar_iff q _).mpr ⟨u, hu, rfl⟩).symm
      calc q * u = (u * u⁻¹) * q * u := by rw [mul_inv_cancel₀ hu, one_mul]
        _ = u * (u⁻¹ * q * u) := by simp only [mul_assoc]
        _ = u * q := by rw [hsim]
    have hi := hcomm ⟨0, 1, 0, 0⟩ (fun h0 ↦ by simpa using congrArg QuaternionAlgebra.imI h0)
    have hj := hcomm ⟨0, 0, 1, 0⟩ (fun h0 ↦ by simpa using congrArg QuaternionAlgebra.imJ h0)
    have hK : q.imK = 0 := by have := congrArg QuaternionAlgebra.imJ hi; simp at this; linarith
    have hJ : q.imJ = 0 := by have := congrArg QuaternionAlgebra.imK hi; simp at this; linarith
    have hI : q.imI = 0 := by have := congrArg QuaternionAlgebra.imK hj; simp at this; linarith
    exact ⟨q.re, by ext <;> simp [hI, hJ, hK]⟩
  · rintro ⟨r, rfl⟩ p hpq
    obtain ⟨u, hu, rfl⟩ := (Quaternion.isQuatSimilar_iff (r : ℍ[ℝ]) p).mp hpq.symm
    have hcomm : (r : ℍ[ℝ]) * u = u * (r : ℍ[ℝ]) := by ext <;> simp <;> ring
    rw [mul_assoc, hcomm, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

/-- Similarity relation `p̂ ~ q̂` on dual quaternions `ℍ[ℝ[ε]]` via appreciable elements. -/
def dualQuatSimilar (p q : ℍ[ℝ[ε]]) : Prop :=
  ∃ u : ℍ[ℝ[ε]], isAppreciable u ∧ p = dualQuatInv u * q * u

theorem dualQuatSimilar_equivalence : Equivalence dualQuatSimilar where
  refl q := ⟨1, isUnitDualQuat_isAppreciable isUnitDualQuat_one, by
    have h1 : dualQuatInv 1 = 1 := by apply dqExt <;> simp [dualQuatInv]
    rw [h1, one_mul, mul_one]⟩
  symm := by
    rintro p q ⟨u, hu, hp⟩
    have happ_inv : isAppreciable (dualQuatInv u) := by
      rw [isAppreciable, dualQuatInv, qPrimal_dqMk]; exact inv_ne_zero hu
    refine ⟨dualQuatInv u, happ_inv, ?_⟩
    have hinv : dualQuatInv (dualQuatInv u) = u := by
      calc dualQuatInv (dualQuatInv u)
          = (dualQuatInv (dualQuatInv u) * dualQuatInv u) * u := by
              rw [mul_assoc, dualQuatInv_mul_self hu, mul_one]
        _ = u := by rw [dualQuatInv_mul_self happ_inv, one_mul]
    rw [hinv, hp, mul_assoc u (dualQuatInv u * q * u) (dualQuatInv u),
      mul_assoc (dualQuatInv u * q) u (dualQuatInv u), mul_dualQuatInv_self hu, mul_one,
      ← mul_assoc u (dualQuatInv u) q, mul_dualQuatInv_self hu, one_mul]
  trans := by
    rintro p q r ⟨u, hu, hp⟩ ⟨v, hv, hq⟩
    have hvu_app : isAppreciable (v * u) := by
      rw [isAppreciable, qPrimal_mul]; exact mul_ne_zero hv hu
    refine ⟨v * u, hvu_app, ?_⟩
    have hvu : dualQuatInv (v * u) = dualQuatInv u * dualQuatInv v := by
      have h1 : dualQuatInv (v * u) * (v * u) * (dualQuatInv u * dualQuatInv v) =
          dualQuatInv (v * u) := by
        calc dualQuatInv (v * u) * (v * u) * (dualQuatInv u * dualQuatInv v)
            = dualQuatInv (v * u) * (v * (u * dualQuatInv u) * dualQuatInv v) := by
                simp only [mul_assoc]
          _ = dualQuatInv (v * u) := by
                rw [mul_dualQuatInv_self hu, mul_one, mul_dualQuatInv_self hv, mul_one]
      rw [← h1, dualQuatInv_mul_self hvu_app, one_mul]
    rw [hp, hq, hvu, mul_assoc (dualQuatInv u) (dualQuatInv v * r * v) u,
      mul_assoc (dualQuatInv v * r) v u, ← mul_assoc (dualQuatInv u) (dualQuatInv v * r) (v * u),
      ← mul_assoc (dualQuatInv u) (dualQuatInv v) r]

/-- The similarity equivalence class of a dual quaternion `q̂ : ℍ[ℝ[ε]]` is a singleton if and only
if `q̂` is a scalar dual number. -/
theorem dualQuatSimilar_singleton_iff (q : ℍ[ℝ[ε]]) :
    (∀ p, dualQuatSimilar p q → p = q) ↔ ∃ z : ℝ[ε], q = (z : ℍ[ℝ[ε]]) := by
  constructor
  · intro h
    have hconj : ∀ u : ℍ[ℝ], u ≠ 0 →
        u⁻¹ * qPrimal q * u = qPrimal q ∧ u⁻¹ * qDual q * u = qDual q := fun u hu ↦ by
      have heq : dualQuatInv (ofQuat u) * q * ofQuat u = q :=
        h _ ⟨ofQuat u, by simpa [isAppreciable] using hu, rfl⟩
      exact ⟨by simpa [dualQuatInv] using congrArg qPrimal heq,
        by simpa [dualQuatInv] using congrArg qDual heq⟩
    obtain ⟨r₁, hr₁⟩ := (quatSimilar_singleton_iff (qPrimal q)).mp fun p hpq ↦ by
      obtain ⟨u, hu, rfl⟩ := (Quaternion.isQuatSimilar_iff (qPrimal q) p).mp hpq.symm
      exact (hconj u hu).1
    obtain ⟨r₂, hr₂⟩ := (quatSimilar_singleton_iff (qDual q)).mp fun p hpq ↦ by
      obtain ⟨u, hu, rfl⟩ := (Quaternion.isQuatSimilar_iff (qDual q) p).mp hpq.symm
      exact (hconj u hu).2
    exact ⟨inl r₁ + inr r₂, by apply dqExt <;> (ext <;> simp [hr₁, hr₂])⟩
  · rintro ⟨z, rfl⟩ p ⟨u, hu, rfl⟩
    have hcomm : (z : ℍ[ℝ[ε]]) * u = u * (z : ℍ[ℝ[ε]]) := by
      apply dqExt <;> ext <;> simp <;> ring
    rw [mul_assoc, hcomm, ← mul_assoc, dualQuatInv_mul_self hu, one_mul]
end RigidBodyScrew

/-! ### 3. Dual quaternion vectors and Hermitian inner product -/

section DualQuatVectors

variable {n : Type*} [Fintype n]

/-- Dual quaternion vector inner product `x̂^* ŷ = ∑ i, x̂_i^* ŷ_i ∈ ℍ[ℝ[ε]]`. -/
def dualVecInner (x y : n → ℍ[ℝ[ε]]) : ℍ[ℝ[ε]] := ∑ i : n, star (x i) * y i
theorem dualVecInner_def (x y : n → ℍ[ℝ[ε]]) :
    dualVecInner x y = ∑ i : n, star (x i) * y i := by unfold dualVecInner; rfl

/-- A dual quaternion vector `x̂` is appreciable if at least one component `x̂_i` is appreciable. -/
def isAppreciableVec (x : n → ℍ[ℝ[ε]]) : Prop := ∃ i : n, isAppreciable (x i)
omit [Fintype n] in
theorem isAppreciableVec_def (x : n → ℍ[ℝ[ε]]) :
    isAppreciableVec x ↔ ∃ i : n, isAppreciable (x i) := Iff.rfl

/-- Two dual quaternion vectors `x̂` and `ŷ` are orthogonal if `x̂^* ŷ = 0`. -/
def dualVecOrth (x y : n → ℍ[ℝ[ε]]) : Prop := dualVecInner x y = 0

theorem dualVecInner_star_self_eq_self (x : n → ℍ[ℝ[ε]]) :
    star (dualVecInner x x) = dualVecInner x x := by simp [dualVecInner, star_sum, star_mul]

/-- The Hermitian norm-squared `x̂^* x̂` of any dual quaternion vector lies in `ℝ[ε]`. -/
noncomputable def dualVecNormSq (x : n → ℍ[ℝ[ε]]) : ℝ[ε] := (dualVecInner x x).re
theorem dualVecNormSq_def (x : n → ℍ[ℝ[ε]]) :
    dualVecNormSq x = (dualVecInner x x).re := by unfold dualVecNormSq; rfl
theorem ofDualNumber_dualVecNormSq (x : n → ℍ[ℝ[ε]]) :
    (dualVecNormSq x : ℍ[ℝ[ε]]) = dualVecInner x x := by
  obtain ⟨z, hz⟩ := (star_eq_self_iff_exists_dualNumber (dualVecInner x x)).mp
    (dualVecInner_star_self_eq_self x)
  rw [hz]; ext <;> simp [dualVecNormSq, hz]

private lemma quat_re_star_mul_self (q : ℍ[ℝ]) : (star q * q).re = Quaternion.normSq q := by
  simp [Quaternion.normSq_def']; ring

private lemma re_finset_sum_dq (f : n → ℍ[ℝ[ε]]) : (∑ i : n, f i).re = ∑ i : n, (f i).re := by
  classical
  generalize (Finset.univ : Finset n) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma fst_dualVecNormSq (x : n → ℍ[ℝ[ε]]) :
    (dualVecNormSq x).fst = ∑ i : n, Quaternion.normSq (qPrimal (x i)) := by
  simp only [dualVecNormSq, dualVecInner, re_finset_sum_dq, fst_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : (star (x i) * x i).re.fst = (qPrimal (star (x i) * x i)).re := rfl
  rw [hmul, qPrimal_mul, qPrimal_star, quat_re_star_mul_self]

private lemma fst_dualVecNormSq_pos {x : n → ℍ[ℝ[ε]]} (hx : isAppreciableVec x) :
    0 < (dualVecNormSq x).fst := by
  obtain ⟨i₀, hi₀⟩ := hx
  rw [fst_dualVecNormSq]
  exact Finset.sum_pos' (fun _ _ ↦ Quaternion.normSq_nonneg)
    ⟨i₀, Finset.mem_univ i₀,
      lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_eq_zero.not.mpr hi₀))⟩

theorem dualVecNormSq_nonneg (x : n → ℍ[ℝ[ε]]) : (0 : ℝ[ε]) ≤ dualVecNormSq x := by
  rw [DualNumber.nonneg_iff]
  by_cases h0 : ∀ i : n, qPrimal (x i) = 0
  · refine Or.inr ⟨by simp [fst_dualVecNormSq, h0], ?_⟩
    have hsnd : (dualVecNormSq x).snd = 0 := by
      simp only [dualVecNormSq, dualVecInner, re_finset_sum_dq, snd_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hmul : (star (x i) * x i).re.snd = (qDual (star (x i) * x i)).re := rfl
      rw [hmul, qDual_mul, qPrimal_star, h0 i, star_zero, zero_mul, mul_zero, add_zero]; simp
    simp [hsnd]
  · push Not at h0
    exact Or.inl (fst_dualVecNormSq_pos h0)

theorem dualVecNormSq_pos_of_isAppreciableVec {x : n → ℍ[ℝ[ε]]} (hx : isAppreciableVec x) :
    (0 : ℝ[ε]) < dualVecNormSq x ∧ DualNumber.IsAppreciable (dualVecNormSq x) :=
  have hpos := fst_dualVecNormSq_pos hx
  ⟨DualNumber.lt_of_fst_lt hpos, DualNumber.isAppreciable_iff.mpr (ne_of_gt hpos)⟩
end DualQuatVectors
end Papers.arxiv_2204_01229
