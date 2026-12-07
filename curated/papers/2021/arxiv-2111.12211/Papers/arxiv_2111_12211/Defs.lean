module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Ziyan Luo, "Eigenvalues and
   Singular Values of Dual Quaternion Matrices", arXiv:2111.12211,
   https://arxiv.org/abs/2111.12211. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank
public import PaperLib.LinearAlgebra.Quaternion.DualComplexAdjoint
public import PaperLib.LinearAlgebra.Quaternion.DualSpectral
public import PaperLib.LinearAlgebra.Quaternion.RightSpectrum

import PaperLib.Algebra.Quaternion.DualQuaternion
import Mathlib.Analysis.Real.Sqrt

/-!
# Shared Definitions and Basic API for Dual Quaternion Matrix Spectral Theory

This module provides the shared definitions and algebraic lemmas for the formalization of
Liqun Qi and Ziyan Luo, *Eigenvalues and Singular Values of Dual Quaternion Matrices*
(`arXiv:2111.12211`), built directly on the canonical carriers `ℝ[ε]`, `ℍ[ℝ]`, `ℍ[ℝ[ε]]`,
`Matrix`, `Matrix.IsHermitian`, `unitary`, `DualNumber.leLex`, and
`Matrix.IsDualQuatRightEigenpair`.

## Main definitions

* `IsAppreciableDual`, `IsInfinitesimalDual`, `dualInv`, `dualSqrt`: dual-number predicates,
  inversion of appreciable dual numbers, and square root of appreciable positive dual numbers.
* `dqSt`, `dqInf`, `dqMk`, `IsAppreciableDQ`, `IsDualNumberDQ`, `dqInv`, `IsDQSimilar`:
  standard/infinitesimal parts, invertibility, and similarity of dual quaternions.
* `vecSt`, `vecInf`, `vecMk`, `IsAppreciableVec`, `IsOrthogonalVec`: dual quaternion vector
  projections, appreciability, and orthogonality.
* `IsQuatNormal`, `IsQuatPosSemidef`, `IsQuatPosDef`: normality and definiteness for quaternion
  matrices.
* `IsDualQuatNormal`, `IsDualQuatPosSemidef`, `IsDualQuatPosDef`, `IsPartiallyUnitary`,
  `IsDualQuatLeftEigenpair`, `IsDualQuatEigenpair`, `IsPerfectHermitian`: spectral and structural
  predicates for dual quaternion matrices.
* `coe_dualNumber_commute`, `star_star_dotProduct`, `star_dotProduct_mulVec`: shared commutativity
  and adjoint dot-product helpers.
-/

public section

namespace Papers.arxiv_2111_12211

open DualNumber TrivSqZeroExt
open scoped Quaternion Matrix

/-! ### 1. Dual Numbers (`ℝ[ε]`) -/

/-- A real dual number `q = q_st + q_I ε` is *appreciable* if its standard part is nonzero. -/
def IsAppreciableDual (q : ℝ[ε]) : Prop := q.fst ≠ 0

/-- Defining formula for `IsAppreciableDual`. -/
theorem isAppreciableDual_def (q : ℝ[ε]) : IsAppreciableDual q = (q.fst ≠ 0) := by rfl

/-- Equivalence characterization of `IsAppreciableDual`. -/
@[simp]
theorem isAppreciableDual_iff (q : ℝ[ε]) : IsAppreciableDual q ↔ q.fst ≠ 0 := by rfl

/-- A real dual number `q = q_st + q_I ε` is *infinitesimal* if its standard part is zero. -/
def IsInfinitesimalDual (q : ℝ[ε]) : Prop := q.fst = 0

/-- Defining formula for `IsInfinitesimalDual`. -/
theorem isInfinitesimalDual_def (q : ℝ[ε]) : IsInfinitesimalDual q = (q.fst = 0) := by rfl

/-- Equivalence characterization of `IsInfinitesimalDual`. -/
@[simp]
theorem isInfinitesimalDual_iff (q : ℝ[ε]) : IsInfinitesimalDual q ↔ q.fst = 0 := by rfl

/-- Strict positivity characterization `DualNumber.ltLex 0 p`. -/
theorem zero_ltLex_iff (p : ℝ[ε]) :
    DualNumber.ltLex 0 p ↔ 0 < p.fst ∨ (p.fst = 0 ∧ 0 < p.snd) := by
  simp [DualNumber.ltLex_def, eq_comm]

/-- A real dual number is positive and appreciable iff its standard part is strictly positive. -/
theorem isAppreciable_and_zero_ltLex_iff (p : ℝ[ε]) :
    IsAppreciableDual p ∧ DualNumber.ltLex 0 p ↔ 0 < p.fst := by
  rw [isAppreciableDual_iff, zero_ltLex_iff]
  constructor
  · rintro ⟨hne, hpos | ⟨h0, _⟩⟩
    · exact hpos
    · exact absurd h0 hne
  · intro hpos
    exact ⟨hpos.ne', Or.inl hpos⟩

/-- A real dual number is positive and infinitesimal iff its standard part is zero and its
infinitesimal part is strictly positive. -/
theorem isInfinitesimal_and_zero_ltLex_iff (p : ℝ[ε]) :
    IsInfinitesimalDual p ∧ DualNumber.ltLex 0 p ↔ p.fst = 0 ∧ 0 < p.snd := by
  rw [isInfinitesimalDual_iff, zero_ltLex_iff]
  constructor
  · rintro ⟨h0, hpos | ⟨_, hsnd⟩⟩
    · linarith
    · exact ⟨h0, hsnd⟩
  · rintro ⟨h0, hsnd⟩
    exact ⟨h0, Or.inr ⟨h0, hsnd⟩⟩

/-- Addition of real dual numbers respects `DualNumber.leLex`. -/
theorem leLex_add_leLex {a b c d : ℝ[ε]}
    (hab : DualNumber.leLex a b) (hcd : DualNumber.leLex c d) :
    DualNumber.leLex (a + c) (b + d) := by
  rw [DualNumber.leLex_def] at hab hcd ⊢
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hcd with h3 | ⟨h3, h4⟩
  · exact Or.inl (by simp only [fst_add]; linarith)
  · exact Or.inl (by simp only [fst_add]; linarith)
  · exact Or.inl (by simp only [fst_add]; linarith)
  · exact Or.inr ⟨by simp only [fst_add]; linarith, by simp only [snd_add]; linarith⟩

/-- A finite sum of nonnegative real dual numbers is nonnegative in `DualNumber.leLex`. -/
theorem sum_nonneg_leLex {ι : Type*} (s : Finset ι) (f : ι → ℝ[ε])
    (hf : ∀ i ∈ s, DualNumber.leLex 0 (f i)) :
    DualNumber.leLex 0 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [DualNumber.leLex_refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h0 : (0 : ℝ[ε]) = 0 + 0 := (add_zero 0).symm
    rw [h0]
    exact leLex_add_leLex (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Product of two nonnegative real dual numbers is nonnegative in `DualNumber.leLex`. -/
theorem mul_nonneg_leLex {a b : ℝ[ε]}
    (ha : DualNumber.leLex 0 a) (hb : DualNumber.leLex 0 b) :
    DualNumber.leLex 0 (a * b) := by
  rw [DualNumber.zero_leLex_iff] at ha hb ⊢
  rcases ha with ha1 | ⟨ha1, ha2⟩ <;> rcases hb with hb1 | ⟨hb1, hb2⟩
  · exact Or.inl (by simp only [fst_mul]; positivity)
  · exact Or.inr ⟨by simp [fst_mul, hb1],
      by simp only [DualNumber.snd_mul, hb1, mul_zero, add_zero]; positivity⟩
  · exact Or.inr ⟨by simp [fst_mul, ha1],
      by simp only [DualNumber.snd_mul, ha1, zero_mul, zero_add]; positivity⟩
  · exact Or.inr ⟨by simp [fst_mul, ha1], by simp [ha1, hb1]⟩

/-- If `a` has positive standard part and `a * b ≥ₗ 0`, then `b ≥ₗ 0`. -/
theorem nonneg_leLex_of_mul_nonneg_of_fst_pos {a b : ℝ[ε]}
    (ha : 0 < a.fst) (hab : DualNumber.leLex 0 (a * b)) :
    DualNumber.leLex 0 b := by
  rw [DualNumber.zero_leLex_iff] at hab ⊢
  simp only [fst_mul, DualNumber.snd_mul] at hab
  rcases hab with hpos | ⟨h0, hsnd⟩
  · exact Or.inl (by nlinarith)
  · have hb0 : b.fst = 0 := by nlinarith
    rw [hb0, mul_zero, add_zero] at hsnd
    exact Or.inr ⟨hb0, by nlinarith⟩

/-- Inverse formula for a real dual number: `(a + b ε)⁻¹ = a⁻¹ - a⁻² b ε` (zero when `a = 0`). -/
noncomputable def dualInv (p : ℝ[ε]) : ℝ[ε] :=
  (p.fst⁻¹, -(p.fst⁻¹ * p.snd * p.fst⁻¹))

/-- Defining formula for `dualInv`. -/
theorem dualInv_def (p : ℝ[ε]) :
    dualInv p = (p.fst⁻¹, -(p.fst⁻¹ * p.snd * p.fst⁻¹)) := by rfl

@[simp]
theorem fst_dualInv (p : ℝ[ε]) : (dualInv p).fst = p.fst⁻¹ := by rfl

@[simp]
theorem snd_dualInv (p : ℝ[ε]) : (dualInv p).snd = -(p.fst⁻¹ * p.snd * p.fst⁻¹) := by rfl

/-- Left inverse cancellation for an appreciable real dual number. -/
theorem dualInv_mul_cancel {p : ℝ[ε]} (hp : IsAppreciableDual p) : dualInv p * p = 1 := by
  rw [isAppreciableDual_iff] at hp
  apply TrivSqZeroExt.ext
  · simp [inv_mul_cancel₀ hp]
  · simp
    field_simp [hp]
    ring

/-- Right inverse cancellation for an appreciable real dual number. -/
theorem mul_dualInv_cancel {p : ℝ[ε]} (hp : IsAppreciableDual p) : p * dualInv p = 1 := by
  rw [mul_comm, dualInv_mul_cancel hp]

/-- Square root of a real dual number: `√p_st + (p_I / (2 √p_st)) ε` when `p_st ≠ 0`, else `0`. -/
noncomputable def dualSqrt (p : ℝ[ε]) : ℝ[ε] :=
  if p.fst = 0 then 0 else (Real.sqrt p.fst, p.snd / (2 * Real.sqrt p.fst))

/-- Defining formula for `dualSqrt`. -/
theorem dualSqrt_def (p : ℝ[ε]) :
    dualSqrt p = if p.fst = 0 then 0 else (Real.sqrt p.fst, p.snd / (2 * Real.sqrt p.fst)) := by rfl

@[simp]
theorem dualSqrt_zero : dualSqrt 0 = 0 := by rw [dualSqrt_def]; exact ite_eq_left rfl

/-- Standard part of `dualSqrt p` when `p.fst > 0`. -/
theorem fst_dualSqrt_of_pos {p : ℝ[ε]} (hp : 0 < p.fst) :
    (dualSqrt p).fst = Real.sqrt p.fst := by
  simp [dualSqrt_def, hp.ne']

/-- Infinitesimal part of `dualSqrt p` when `p.fst > 0`. -/
theorem snd_dualSqrt_of_pos {p : ℝ[ε]} (hp : 0 < p.fst) :
    (dualSqrt p).snd = p.snd / (2 * Real.sqrt p.fst) := by
  simp [dualSqrt_def, hp.ne']

/-- Squaring `dualSqrt p` recovers `p` whenever `p` has strictly positive standard part. -/
theorem dualSqrt_mul_self {p : ℝ[ε]} (hp : 0 < p.fst) : dualSqrt p * dualSqrt p = p := by
  have hs : 0 < Real.sqrt p.fst := Real.sqrt_pos.mpr hp
  apply TrivSqZeroExt.ext
  · simp [fst_dualSqrt_of_pos hp, Real.mul_self_sqrt hp.le]
  · simp [fst_dualSqrt_of_pos hp, snd_dualSqrt_of_pos hp]
    field_simp [hs.ne']
    ring

/-- Uniqueness of the positive appreciable square root of an appreciable positive dual number. -/
theorem eq_of_sq_eq_of_fst_pos {p q : ℝ[ε]} (hp : 0 < p.fst) (hq : 0 < q.fst)
    (hsq : p * p = q * q) : p = q := by
  have h1 : p.fst * p.fst = q.fst * q.fst := by
    have := congrArg TrivSqZeroExt.fst hsq
    simpa [fst_mul] using this
  have hfst : p.fst = q.fst := by nlinarith
  have h2 : p.fst * p.snd + p.snd * p.fst = q.fst * q.snd + q.snd * q.fst := by
    have := congrArg TrivSqZeroExt.snd hsq
    simpa [DualNumber.snd_mul] using this
  have hsnd : p.snd = q.snd := by rw [hfst] at h2; nlinarith
  exact TrivSqZeroExt.ext hfst hsnd

/-! ### 2. Dual Quaternions (`ℍ[ℝ[ε]]`) and Vectors -/

/-- Standard (primal) quaternion part of a dual quaternion `q ∈ ℍ[ℝ[ε]]`. -/
def dqSt (q : ℍ[ℝ[ε]]) : ℍ[ℝ] := (Quaternion.dualNumberEquiv q).fst

/-- Infinitesimal (dual) quaternion part of a dual quaternion `q ∈ ℍ[ℝ[ε]]`. -/
def dqInf (q : ℍ[ℝ[ε]]) : ℍ[ℝ] := (Quaternion.dualNumberEquiv q).snd

/-- Constructor of a dual quaternion `a + b ε ∈ ℍ[ℝ[ε]]` from standard and infinitesimal parts. -/
def dqMk (a b : ℍ[ℝ]) : ℍ[ℝ[ε]] := Quaternion.dualNumberEquiv.symm (a, b)

/-- Defining formula for `dqSt`. -/
theorem dqSt_def (q : ℍ[ℝ[ε]]) : dqSt q = (Quaternion.dualNumberEquiv q).fst := by rfl

/-- Defining formula for `dqInf`. -/
theorem dqInf_def (q : ℍ[ℝ[ε]]) : dqInf q = (Quaternion.dualNumberEquiv q).snd := by rfl

/-- Defining formula for `dqMk`. -/
theorem dqMk_def (a b : ℍ[ℝ]) : dqMk a b = Quaternion.dualNumberEquiv.symm (a, b) := by rfl

@[simp]
theorem dqSt_dqMk (a b : ℍ[ℝ]) : dqSt (dqMk a b) = a := by
  rw [dqSt_def, dqMk_def]; ext <;> rfl

@[simp]
theorem dqInf_dqMk (a b : ℍ[ℝ]) : dqInf (dqMk a b) = b := by
  rw [dqInf_def, dqMk_def]; ext <;> rfl

@[simp]
theorem dqMk_dqSt_dqInf (q : ℍ[ℝ[ε]]) : dqMk (dqSt q) (dqInf q) = q := by
  rw [dqMk_def, dqSt_def, dqInf_def]
  exact AlgEquiv.symm_apply_apply Quaternion.dualNumberEquiv q

/-- Extensionality for dual quaternions via standard and infinitesimal parts. -/
theorem dq_ext {p q : ℍ[ℝ[ε]]} (h1 : dqSt p = dqSt q) (h2 : dqInf p = dqInf q) : p = q := by
  rw [← dqMk_dqSt_dqInf p, ← dqMk_dqSt_dqInf q, h1, h2]

@[simp] theorem dqSt_zero : dqSt 0 = 0 := by simp [dqSt_def]
@[simp] theorem dqInf_zero : dqInf 0 = 0 := by simp [dqInf_def]
@[simp] theorem dqSt_one : dqSt 1 = 1 := by simp [dqSt_def]
@[simp] theorem dqInf_one : dqInf 1 = 0 := by simp [dqInf_def]

@[simp]
theorem dqSt_add (p q : ℍ[ℝ[ε]]) : dqSt (p + q) = dqSt p + dqSt q := by
  simp [dqSt_def]

@[simp]
theorem dqInf_add (p q : ℍ[ℝ[ε]]) : dqInf (p + q) = dqInf p + dqInf q := by
  simp [dqInf_def]

@[simp]
theorem dqSt_sub (p q : ℍ[ℝ[ε]]) : dqSt (p - q) = dqSt p - dqSt q := by
  simp [dqSt_def]

@[simp]
theorem dqInf_sub (p q : ℍ[ℝ[ε]]) : dqInf (p - q) = dqInf p - dqInf q := by
  simp [dqInf_def]

@[simp]
theorem dqSt_neg (q : ℍ[ℝ[ε]]) : dqSt (-q) = -dqSt q := by
  simp [dqSt_def]

@[simp]
theorem dqInf_neg (q : ℍ[ℝ[ε]]) : dqInf (-q) = -dqInf q := by
  simp [dqInf_def]

@[simp]
theorem dqSt_mul (p q : ℍ[ℝ[ε]]) : dqSt (p * q) = dqSt p * dqSt q := by
  simp [dqSt_def]

@[simp]
theorem dqInf_mul (p q : ℍ[ℝ[ε]]) :
    dqInf (p * q) = dqSt p * dqInf q + dqInf p * dqSt q := by
  simp [dqSt_def, dqInf_def]

@[simp]
theorem dqSt_star (q : ℍ[ℝ[ε]]) : dqSt (star q) = star (dqSt q) := by
  ext <;> simp [dqSt_def]

@[simp]
theorem dqInf_star (q : ℍ[ℝ[ε]]) : dqInf (star q) = star (dqInf q) := by
  ext <;> simp [dqInf_def]

@[simp]
theorem dqSt_coe (d : ℝ[ε]) : dqSt (d : ℍ[ℝ[ε]]) = (d.fst : ℍ[ℝ]) := by
  ext <;> simp [dqSt_def]

@[simp]
theorem dqInf_coe (d : ℝ[ε]) : dqInf (d : ℍ[ℝ[ε]]) = (d.snd : ℍ[ℝ]) := by
  ext <;> simp [dqInf_def]

@[simp]
theorem dqSt_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ[ε]]) :
    dqSt (∑ i ∈ s, f i) = ∑ i ∈ s, dqSt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dqSt_add, ih]

@[simp]
theorem dqInf_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ[ε]]) :
    dqInf (∑ i ∈ s, f i) = ∑ i ∈ s, dqInf (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dqInf_add, ih]

@[simp]
theorem dqMk_mul (a₁ b₁ a₂ b₂ : ℍ[ℝ]) :
    dqMk a₁ b₁ * dqMk a₂ b₂ = dqMk (a₁ * a₂) (a₁ * b₂ + b₁ * a₂) := by
  apply dq_ext <;> simp

@[simp]
theorem dqMk_star (a b : ℍ[ℝ]) : star (dqMk a b) = dqMk (star a) (star b) := by
  apply dq_ext <;> simp

/-- A dual quaternion `q` is *appreciable* if its standard part `dqSt q` is nonzero. -/
def IsAppreciableDQ (q : ℍ[ℝ[ε]]) : Prop := dqSt q ≠ 0

/-- Defining formula for `IsAppreciableDQ`. -/
theorem isAppreciableDQ_def (q : ℍ[ℝ[ε]]) : IsAppreciableDQ q = (dqSt q ≠ 0) := by rfl

@[simp]
theorem isAppreciableDQ_iff (q : ℍ[ℝ[ε]]) : IsAppreciableDQ q ↔ dqSt q ≠ 0 := by rfl

/-- A dual quaternion is a *dual number* if it lies in the image of `ℝ[ε] → ℍ[ℝ[ε]]`. -/
def IsDualNumberDQ (q : ℍ[ℝ[ε]]) : Prop := ∃ d : ℝ[ε], q = (d : ℍ[ℝ[ε]])

/-- Defining formula for `IsDualNumberDQ`. -/
theorem isDualNumberDQ_def (q : ℍ[ℝ[ε]]) :
    IsDualNumberDQ q = (∃ d : ℝ[ε], q = (d : ℍ[ℝ[ε]])) := by rfl

@[simp]
theorem isDualNumberDQ_iff (q : ℍ[ℝ[ε]]) :
    IsDualNumberDQ q ↔ ∃ d : ℝ[ε], q = (d : ℍ[ℝ[ε]]) := by rfl

/-- A dual quaternion is self-conjugate (`q* = q`) iff it is a dual number. -/
theorem star_eq_self_iff_isDualNumberDQ (q : ℍ[ℝ[ε]]) :
    star q = q ↔ IsDualNumberDQ q := by
  constructor
  · intro h
    refine ⟨q.re, ?_⟩
    have hI : -q.imI = q.imI := congrArg QuaternionAlgebra.imI h
    have hJ : -q.imJ = q.imJ := congrArg QuaternionAlgebra.imJ h
    have hK : -q.imK = q.imK := congrArg QuaternionAlgebra.imK h
    have hzero : ∀ x : ℝ[ε], -x = x → x = 0 := fun x hx ↦ by
      apply TrivSqZeroExt.ext
      · have h1 : -x.fst = x.fst := congrArg TrivSqZeroExt.fst hx
        simp only [fst_zero]; linarith
      · have h2 : -x.snd = x.snd := congrArg TrivSqZeroExt.snd hx
        simp only [snd_zero]; linarith
    ext <;> simp [hzero _ hI, hzero _ hJ, hzero _ hK]
  · rintro ⟨d, rfl⟩
    simp

/-- Every dual number commutes with every dual quaternion. -/
theorem coe_dualNumber_commute (d : ℝ[ε]) (q : ℍ[ℝ[ε]]) :
    (d : ℍ[ℝ[ε]]) * q = q * (d : ℍ[ℝ[ε]]) :=
  QuaternionAlgebra.coe_commutes d q

/-- Explicit inverse of a dual quaternion: `q⁻¹ = q_st⁻¹ - q_st⁻¹ q_I q_st⁻¹ ε`. -/
noncomputable def dqInv (q : ℍ[ℝ[ε]]) : ℍ[ℝ[ε]] :=
  dqMk (dqSt q)⁻¹ (-((dqSt q)⁻¹ * dqInf q * (dqSt q)⁻¹))

/-- Defining formula for `dqInv`. -/
theorem dqInv_def (q : ℍ[ℝ[ε]]) :
    dqInv q = dqMk (dqSt q)⁻¹ (-((dqSt q)⁻¹ * dqInf q * (dqSt q)⁻¹)) := by rfl

/-- Left inverse cancellation for an appreciable dual quaternion. -/
theorem dqInv_mul_cancel {q : ℍ[ℝ[ε]]} (hq : IsAppreciableDQ q) : dqInv q * q = 1 := by
  rw [isAppreciableDQ_iff] at hq
  apply dq_ext
  · simp [dqInv_def, inv_mul_cancel₀ hq]
  · simp [dqInv_def, mul_assoc, inv_mul_cancel₀ hq]

/-- Right inverse cancellation for an appreciable dual quaternion. -/
theorem mul_dqInv_cancel {q : ℍ[ℝ[ε]]} (hq : IsAppreciableDQ q) : q * dqInv q = 1 := by
  rw [isAppreciableDQ_iff] at hq
  apply dq_ext
  · simp [dqInv_def, mul_inv_cancel₀ hq]
  · simp only [dqInf_mul, dqInv_def, dqSt_dqMk, dqInf_dqMk, dqInf_one, mul_neg, mul_assoc]
    rw [← mul_assoc (dqSt q) (dqSt q)⁻¹, mul_inv_cancel₀ hq, one_mul]
    abel

/-- A dual quaternion is invertible (`IsUnit`) iff it is appreciable. -/
theorem isUnit_dq_iff_isAppreciable (q : ℍ[ℝ[ε]]) : IsUnit q ↔ IsAppreciableDQ q :=
  Quaternion.isUnit_dualNumber_iff_fst_ne_zero q

/-- Similarity of dual quaternions: `p ~ q` iff `q = u⁻¹ p u` for some appreciable `u`. -/
def IsDQSimilar (p q : ℍ[ℝ[ε]]) : Prop :=
  ∃ u : ℍ[ℝ[ε]], IsAppreciableDQ u ∧ q = dqInv u * p * u

/-- Defining formula for `IsDQSimilar`. -/
theorem isDQSimilar_def (p q : ℍ[ℝ[ε]]) :
    IsDQSimilar p q = (∃ u : ℍ[ℝ[ε]], IsAppreciableDQ u ∧ q = dqInv u * p * u) := by rfl

/-- Standard part of a dual quaternion vector. -/
def vecSt {n : Type*} (x : n → ℍ[ℝ[ε]]) : n → ℍ[ℝ] := fun i ↦ dqSt (x i)

/-- Infinitesimal part of a dual quaternion vector. -/
def vecInf {n : Type*} (x : n → ℍ[ℝ[ε]]) : n → ℍ[ℝ] := fun i ↦ dqInf (x i)

/-- Constructor of a dual quaternion vector from standard and infinitesimal parts. -/
def vecMk {n : Type*} (a b : n → ℍ[ℝ]) : n → ℍ[ℝ[ε]] := fun i ↦ dqMk (a i) (b i)

/-- Defining formula for `vecSt`. -/
theorem vecSt_def {n : Type*} (x : n → ℍ[ℝ[ε]]) : vecSt x = fun i ↦ dqSt (x i) := by rfl

/-- Defining formula for `vecInf`. -/
theorem vecInf_def {n : Type*} (x : n → ℍ[ℝ[ε]]) : vecInf x = fun i ↦ dqInf (x i) := by rfl

/-- Defining formula for `vecMk`. -/
theorem vecMk_def {n : Type*} (a b : n → ℍ[ℝ]) : vecMk a b = fun i ↦ dqMk (a i) (b i) := by rfl

@[simp]
theorem vecSt_apply {n : Type*} (x : n → ℍ[ℝ[ε]]) (i : n) : vecSt x i = dqSt (x i) := by rfl

@[simp]
theorem vecInf_apply {n : Type*} (x : n → ℍ[ℝ[ε]]) (i : n) : vecInf x i = dqInf (x i) := by rfl

@[simp]
theorem vecMk_apply {n : Type*} (a b : n → ℍ[ℝ]) (i : n) :
    vecMk a b i = dqMk (a i) (b i) := by rfl

@[simp]
theorem vecSt_vecMk {n : Type*} (a b : n → ℍ[ℝ]) : vecSt (vecMk a b) = a := by
  funext i; simp

@[simp]
theorem vecInf_vecMk {n : Type*} (a b : n → ℍ[ℝ]) : vecInf (vecMk a b) = b := by
  funext i; simp

@[simp]
theorem vecMk_vecSt_vecInf {n : Type*} (x : n → ℍ[ℝ[ε]]) : vecMk (vecSt x) (vecInf x) = x := by
  funext i; simp

/-- A dual quaternion vector `x` is *appreciable* if at least one component is appreciable. -/
def IsAppreciableVec {n : Type*} (x : n → ℍ[ℝ[ε]]) : Prop := vecSt x ≠ 0

/-- Defining formula for `IsAppreciableVec`. -/
theorem isAppreciableVec_def {n : Type*} (x : n → ℍ[ℝ[ε]]) :
    IsAppreciableVec x = (vecSt x ≠ 0) := by rfl

@[simp]
theorem isAppreciableVec_iff {n : Type*} (x : n → ℍ[ℝ[ε]]) :
    IsAppreciableVec x ↔ ∃ i, IsAppreciableDQ (x i) := by
  simp only [isAppreciableVec_def, funext_iff, Pi.zero_apply, not_forall, ne_eq,
    vecSt_apply, isAppreciableDQ_iff]

/-- Two dual quaternion vectors `x, y` are *orthogonal* if `x* y = 0`. -/
def IsOrthogonalVec {n : Type*} [Fintype n] (x y : n → ℍ[ℝ[ε]]) : Prop :=
  star x ⬝ᵥ y = 0

/-- Defining formula for `IsOrthogonalVec`. -/
theorem isOrthogonalVec_def {n : Type*} [Fintype n] (x y : n → ℍ[ℝ[ε]]) :
    IsOrthogonalVec x y = (star x ⬝ᵥ y = 0) := by rfl

@[simp]
theorem isOrthogonalVec_iff {n : Type*} [Fintype n] (x y : n → ℍ[ℝ[ε]]) :
    IsOrthogonalVec x y ↔ star x ⬝ᵥ y = 0 := by rfl

/-- Standard part of `A *ᵥ x` for a dual quaternion matrix `A` and vector `x`. -/
theorem vecSt_mulVec {m n : Type*} [Fintype n] (A : Matrix m n ℍ[ℝ[ε]]) (x : n → ℍ[ℝ[ε]]) :
    vecSt (A *ᵥ x) = Matrix.quatDualFst A *ᵥ vecSt x := by
  funext i
  simp only [vecSt_apply, Matrix.mulVec, dotProduct, dqSt_sum, dqSt_mul, Matrix.quatDualFst_apply]
  rfl

/-- Infinitesimal part of `A *ᵥ x` for a dual quaternion matrix `A` and vector `x`. -/
theorem vecInf_mulVec {m n : Type*} [Fintype n] (A : Matrix m n ℍ[ℝ[ε]]) (x : n → ℍ[ℝ[ε]]) :
    vecInf (A *ᵥ x) =
      Matrix.quatDualFst A *ᵥ vecInf x + Matrix.quatDualSnd A *ᵥ vecSt x := by
  funext i
  simp only [vecInf_apply, Pi.add_apply, Matrix.mulVec, dotProduct, dqInf_sum, dqInf_mul,
    Finset.sum_add_distrib, Matrix.quatDualFst_apply, Matrix.quatDualSnd_apply, vecSt_apply]
  rfl

/-- Standard part of the Hermitian inner product `star x ⬝ᵥ y`. -/
theorem dqSt_star_dotProduct {n : Type*} [Fintype n] (x y : n → ℍ[ℝ[ε]]) :
    dqSt (star x ⬝ᵥ y) = star (vecSt x) ⬝ᵥ vecSt y := by
  simp only [dotProduct, dqSt_sum, dqSt_mul, Pi.star_apply, dqSt_star, vecSt_apply]

/-- Infinitesimal part of the Hermitian inner product `star x ⬝ᵥ y`. -/
theorem dqInf_star_dotProduct {n : Type*} [Fintype n] (x y : n → ℍ[ℝ[ε]]) :
    dqInf (star x ⬝ᵥ y) =
      star (vecSt x) ⬝ᵥ vecInf y + star (vecInf x) ⬝ᵥ vecSt y := by
  simp only [dotProduct, dqInf_sum, dqInf_mul, Pi.star_apply, dqSt_star, dqInf_star,
    Finset.sum_add_distrib, vecSt_apply, vecInf_apply]

/-- Conjugate of `star x ⬝ᵥ y` equals `star y ⬝ᵥ x`. -/
theorem star_star_dotProduct {n : Type*} [Fintype n] {R : Type*} [Ring R] [StarRing R]
    (x y : n → R) : star (star x ⬝ᵥ y) = star y ⬝ᵥ x := by
  simp [dotProduct, star_sum, star_mul]

/-- Adjoint identity for `star x ⬝ᵥ (A *ᵥ y)` over any star ring. -/
theorem star_dotProduct_mulVec {m n : Type*} [Fintype m] [Fintype n]
    {R : Type*} [Ring R] [StarRing R]
    (A : Matrix m n R) (x : m → R) (y : n → R) :
    star x ⬝ᵥ (A *ᵥ y) = star (Aᴴ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul,
    Matrix.conjTranspose_apply, star_star, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- For any quaternion vector `x`, `star x ⬝ᵥ x` is the real number `∑ i, normSq (x i)`. -/
theorem quat_star_dotProduct_self {n : Type*} [Fintype n] (x : n → ℍ[ℝ]) :
    star x ⬝ᵥ x = ((∑ i, Quaternion.normSq (x i) : ℝ) : ℍ[ℝ]) := by
  simp only [dotProduct, Pi.star_apply, Quaternion.star_mul_self]
  change ∑ i, algebraMap ℝ ℍ[ℝ] (Quaternion.normSq (x i)) = _
  rw [← map_sum (algebraMap ℝ ℍ[ℝ])]
  rfl

/-- For a nonzero quaternion vector `x`, `(star x ⬝ᵥ x).re > 0`. -/
theorem quat_star_dotProduct_self_pos {n : Type*} [Fintype n] {x : n → ℍ[ℝ]} (hx : x ≠ 0) :
    0 < (star x ⬝ᵥ x).re := by
  rw [quat_star_dotProduct_self]
  change 0 < ∑ i, Quaternion.normSq (x i)
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  have hi_pos : 0 < Quaternion.normSq (x i) :=
    lt_of_le_of_ne (Quaternion.normSq_nonneg) (Ne.symm (mt Quaternion.normSq_eq_zero.mp hi))
  exact Finset.sum_pos' (fun j _ ↦ Quaternion.normSq_nonneg) ⟨i, Finset.mem_univ i, hi_pos⟩

/-- A quaternion vector satisfies `star x ⬝ᵥ x = 0` iff `x = 0`. -/
theorem quat_star_dotProduct_self_eq_zero_iff {n : Type*} [Fintype n] (x : n → ℍ[ℝ]) :
    star x ⬝ᵥ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have hpos := quat_star_dotProduct_self_pos hx
    rw [h] at hpos
    simp at hpos
  · rintro rfl; simp

/-- For any dual quaternion vector `x`, `star x ⬝ᵥ x` is a dual number. -/
theorem dq_star_dotProduct_self_eq_coe_re {n : Type*} [Fintype n] (x : n → ℍ[ℝ[ε]]) :
    star x ⬝ᵥ x = ((star x ⬝ᵥ x).re : ℍ[ℝ[ε]]) := by
  have hstar : star (star x ⬝ᵥ x) = star x ⬝ᵥ x := star_star_dotProduct x x
  obtain ⟨d, hd⟩ := (star_eq_self_iff_isDualNumberDQ _).mp hstar
  rw [hd]; simp

/-- Standard part of `(star x ⬝ᵥ x).re` equals `∑ i, Quaternion.normSq (vecSt x i)`. -/
theorem fst_re_dq_star_dotProduct_self {n : Type*} [Fintype n] (x : n → ℍ[ℝ[ε]]) :
    ((star x ⬝ᵥ x).re).fst = ∑ i, Quaternion.normSq (vecSt x i) := by
  have h := congrArg QuaternionAlgebra.re (dqSt_star_dotProduct x x)
  rw [quat_star_dotProduct_self] at h
  simpa [dqSt_def] using h

/-- For any dual quaternion vector `x`, `(star x ⬝ᵥ x).re` is nonnegative in `DualNumber.leLex`. -/
theorem dq_star_dotProduct_self_nonneg {n : Type*} [Fintype n] (x : n → ℍ[ℝ[ε]]) :
    DualNumber.leLex 0 (star x ⬝ᵥ x).re := by
  rw [DualNumber.zero_leLex_iff, fst_re_dq_star_dotProduct_self]
  by_cases hx : vecSt x = 0
  · right
    have hx' : ∀ i, dqSt (x i) = 0 := congr_fun hx
    have h0 : ∑ i, Quaternion.normSq (vecSt x i) = 0 := by
      simp [vecSt_apply, hx']
    refine ⟨h0, ?_⟩
    have hinf := congrArg QuaternionAlgebra.re (dqInf_star_dotProduct x x)
    rw [hx] at hinf
    simp only [star_zero, zero_dotProduct, dotProduct_zero, add_zero,
      QuaternionAlgebra.re_zero] at hinf
    have hre : ((star x ⬝ᵥ x).re).snd = (dqInf (star x ⬝ᵥ x)).re := rfl
    rw [hre, hinf]
  · left
    have hpos := quat_star_dotProduct_self_pos hx
    rw [quat_star_dotProduct_self] at hpos
    simpa using hpos

/-- For an appreciable dual quaternion vector `x`, `(star x ⬝ᵥ x).re` has positive standard part. -/
theorem dq_star_dotProduct_self_fst_pos {n : Type*} [Fintype n] {x : n → ℍ[ℝ[ε]]}
    (hx : IsAppreciableVec x) : 0 < ((star x ⬝ᵥ x).re).fst := by
  rw [fst_re_dq_star_dotProduct_self]
  have hpos := quat_star_dotProduct_self_pos hx
  rw [quat_star_dotProduct_self] at hpos
  simpa using hpos

/-! ### 3. Quaternion and Dual Quaternion Matrix Predicates -/

/-- A square quaternion matrix `A` is *normal* if `Aᴴ * A = A * Aᴴ`. -/
def IsQuatNormal {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) : Prop :=
  Aᴴ * A = A * Aᴴ

/-- Defining formula for `IsQuatNormal`. -/
theorem isQuatNormal_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    IsQuatNormal A = (Aᴴ * A = A * Aᴴ) := by rfl

@[simp]
theorem isQuatNormal_iff {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    IsQuatNormal A ↔ Aᴴ * A = A * Aᴴ := by rfl

/-- For a quaternion Hermitian matrix `A`, the quadratic form `star x ⬝ᵥ (A *ᵥ x)` is real. -/
theorem quat_hermitian_quadForm_eq_coe_re {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ]}
    (hA : A.IsHermitian) (x : n → ℍ[ℝ]) :
    star x ⬝ᵥ (A *ᵥ x) = ((star x ⬝ᵥ (A *ᵥ x)).re : ℍ[ℝ]) := by
  have hstar : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
    calc
      star (star x ⬝ᵥ (A *ᵥ x)) = star (A *ᵥ x) ⬝ᵥ x := star_star_dotProduct x (A *ᵥ x)
      _ = star (Aᴴ *ᵥ x) ⬝ᵥ x := by rw [hA.eq]
      _ = star x ⬝ᵥ (A *ᵥ x) := (star_dotProduct_mulVec A x x).symm
  ext
  · simp
  · have h := congrArg QuaternionAlgebra.imI hstar; simp at h; simp; linarith
  · have h := congrArg QuaternionAlgebra.imJ hstar; simp at h; simp; linarith
  · have h := congrArg QuaternionAlgebra.imK hstar; simp at h; simp; linarith

/-- A quaternion Hermitian matrix `A` is *positive semidefinite* if `x* A x ≥ 0` for all `x`. -/
def IsQuatPosSemidef {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) : Prop :=
  A.IsHermitian ∧ ∀ x : n → ℍ[ℝ], 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re

/-- Defining formula for `IsQuatPosSemidef`. -/
theorem isQuatPosSemidef_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    IsQuatPosSemidef A = (A.IsHermitian ∧ ∀ x : n → ℍ[ℝ], 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re) := by rfl

/-- A quaternion Hermitian matrix `A` is *positive definite* if `x* A x > 0` for all `x ≠ 0`. -/
def IsQuatPosDef {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) : Prop :=
  A.IsHermitian ∧ ∀ x : n → ℍ[ℝ], x ≠ 0 → 0 < (star x ⬝ᵥ (A *ᵥ x)).re

/-- Defining formula for `IsQuatPosDef`. -/
theorem isQuatPosDef_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ]) :
    IsQuatPosDef A =
      (A.IsHermitian ∧ ∀ x : n → ℍ[ℝ], x ≠ 0 → 0 < (star x ⬝ᵥ (A *ᵥ x)).re) := by rfl

/-- A square dual quaternion matrix `A` is *normal* if `Aᴴ * A = A * Aᴴ`. -/
def IsDualQuatNormal {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]]) : Prop :=
  Aᴴ * A = A * Aᴴ

/-- Defining formula for `IsDualQuatNormal`. -/
theorem isDualQuatNormal_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]]) :
    IsDualQuatNormal A = (Aᴴ * A = A * Aᴴ) := by rfl

/-- A dual quaternion matrix `A` is Hermitian iff both its standard and infinitesimal parts are
quaternion Hermitian matrices. -/
theorem isHermitian_dualQuat_iff {n : Type*} (A : Matrix n n ℍ[ℝ[ε]]) :
    A.IsHermitian ↔ (Matrix.quatDualFst A).IsHermitian ∧ (Matrix.quatDualSnd A).IsHermitian := by
  constructor
  · intro hA
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, ← Matrix.quatDualFst_conjTranspose, hA.eq]
    · rw [Matrix.IsHermitian, ← Matrix.quatDualSnd_conjTranspose, hA.eq]
  · rintro ⟨h1, h2⟩
    rw [Matrix.IsHermitian]
    apply Matrix.ext_quatDual
    · rw [Matrix.quatDualFst_conjTranspose, h1.eq]
    · rw [Matrix.quatDualSnd_conjTranspose, h2.eq]

/-- For a dual quaternion Hermitian matrix `A`, `star x ⬝ᵥ (A *ᵥ x)` is a dual number. -/
theorem dq_hermitian_quadForm_eq_coe_re {n : Type*} [Fintype n] {A : Matrix n n ℍ[ℝ[ε]]}
    (hA : A.IsHermitian) (x : n → ℍ[ℝ[ε]]) :
    star x ⬝ᵥ (A *ᵥ x) = ((star x ⬝ᵥ (A *ᵥ x)).re : ℍ[ℝ[ε]]) := by
  have hstar : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
    calc
      star (star x ⬝ᵥ (A *ᵥ x)) = star (A *ᵥ x) ⬝ᵥ x := star_star_dotProduct x (A *ᵥ x)
      _ = star (Aᴴ *ᵥ x) ⬝ᵥ x := by rw [hA.eq]
      _ = star x ⬝ᵥ (A *ᵥ x) := (star_dotProduct_mulVec A x x).symm
  obtain ⟨d, hd⟩ := (star_eq_self_iff_isDualNumberDQ _).mp hstar
  rw [hd]; simp

/-- A dual quaternion Hermitian matrix `A` is *positive semidefinite* if `x* A x ≥ₗ 0` for all
`x : n → ℍ[ℝ[ε]]`. -/
def IsDualQuatPosSemidef {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]]) : Prop :=
  A.IsHermitian ∧ ∀ x : n → ℍ[ℝ[ε]], DualNumber.leLex 0 (star x ⬝ᵥ (A *ᵥ x)).re

/-- Defining formula for `IsDualQuatPosSemidef`. -/
theorem isDualQuatPosSemidef_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]]) :
    IsDualQuatPosSemidef A =
      (A.IsHermitian ∧ ∀ x : n → ℍ[ℝ[ε]], DualNumber.leLex 0 (star x ⬝ᵥ (A *ᵥ x)).re) := by rfl

/-- A dual quaternion Hermitian matrix `A` is *positive definite* if for every appreciable `x`,
`x* A x` is appreciable and positive (equivalently `(x* A x)_st > 0`). -/
def IsDualQuatPosDef {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]]) : Prop :=
  A.IsHermitian ∧ ∀ x : n → ℍ[ℝ[ε]], IsAppreciableVec x →
    IsAppreciableDual (star x ⬝ᵥ (A *ᵥ x)).re ∧ DualNumber.ltLex 0 (star x ⬝ᵥ (A *ᵥ x)).re

/-- Defining formula for `IsDualQuatPosDef`. -/
theorem isDualQuatPosDef_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]]) :
    IsDualQuatPosDef A =
      (A.IsHermitian ∧ ∀ x : n → ℍ[ℝ[ε]], IsAppreciableVec x →
        IsAppreciableDual (star x ⬝ᵥ (A *ᵥ x)).re ∧
          DualNumber.ltLex 0 (star x ⬝ᵥ (A *ᵥ x)).re) := by rfl

/-- Equivalent characterization of `IsDualQuatPosDef` via strict positivity of the standard part. -/
theorem isDualQuatPosDef_iff {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]]) :
    IsDualQuatPosDef A ↔
      A.IsHermitian ∧ ∀ x : n → ℍ[ℝ[ε]], IsAppreciableVec x →
        0 < ((star x ⬝ᵥ (A *ᵥ x)).re).fst := by
  simp only [isDualQuatPosDef_def, isAppreciable_and_zero_ltLex_iff]

/-- A matrix `P : Matrix m n ℍ[ℝ[ε]]` is *partially unitary* if `Pᴴ * P = 1`. -/
def IsPartiallyUnitary {m n : Type*} [Fintype m] [DecidableEq n]
    (P : Matrix m n ℍ[ℝ[ε]]) : Prop := Pᴴ * P = 1

/-- Defining formula for `IsPartiallyUnitary`. -/
theorem isPartiallyUnitary_def {m n : Type*} [Fintype m] [DecidableEq n]
    (P : Matrix m n ℍ[ℝ[ε]]) : IsPartiallyUnitary P = (Pᴴ * P = 1) := by rfl

@[simp]
theorem isPartiallyUnitary_iff {m n : Type*} [Fintype m] [DecidableEq n]
    (P : Matrix m n ℍ[ℝ[ε]]) : IsPartiallyUnitary P ↔ Pᴴ * P = 1 := by rfl

/-- For a square dual quaternion matrix `U`, `Uᴴ * U = 1` implies `U * Uᴴ = 1`, hence
`U ∈ unitary (Matrix n n ℍ[ℝ[ε]])`. -/
theorem mem_unitary_dualQuat_iff_conjTranspose_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℍ[ℝ[ε]]) :
    U ∈ unitary (Matrix n n ℍ[ℝ[ε]]) ↔ Uᴴ * U = 1 := by
  constructor
  · intro hU
    exact (Unitary.mem_iff.mp hU).1
  · intro hL
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    refine ⟨hL, ?_⟩
    have hstL : (Matrix.quatDualFst U)ᴴ * Matrix.quatDualFst U = 1 := by
      have h := congrArg Matrix.quatDualFst hL
      rwa [Matrix.quatDualFst_mul, Matrix.quatDualFst_conjTranspose, Matrix.quatDualFst_one] at h
    have hstR : Matrix.quatDualFst U * (Matrix.quatDualFst U)ᴴ = 1 :=
      (Matrix.mul_eq_one_iff_eq_one_mul _ _).mp hstL
    have hsndL : (Matrix.quatDualFst U)ᴴ * Matrix.quatDualSnd U +
        (Matrix.quatDualSnd U)ᴴ * Matrix.quatDualFst U = 0 := by
      have h := congrArg Matrix.quatDualSnd hL
      rwa [Matrix.quatDualSnd_mul, Matrix.quatDualSnd_conjTranspose,
        Matrix.quatDualFst_conjTranspose, Matrix.quatDualSnd_one] at h
    have hsndR : Matrix.quatDualFst U * (Matrix.quatDualSnd U)ᴴ +
        Matrix.quatDualSnd U * (Matrix.quatDualFst U)ᴴ = 0 := by
      have h := congrArg (fun M ↦ Matrix.quatDualFst U * M * (Matrix.quatDualFst U)ᴴ) hsndL
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at h
      calc
        Matrix.quatDualFst U * (Matrix.quatDualSnd U)ᴴ +
            Matrix.quatDualSnd U * (Matrix.quatDualFst U)ᴴ
          = Matrix.quatDualSnd U * (Matrix.quatDualFst U)ᴴ +
              Matrix.quatDualFst U * (Matrix.quatDualSnd U)ᴴ := add_comm _ _
        _ = (Matrix.quatDualFst U * (Matrix.quatDualFst U)ᴴ) * Matrix.quatDualSnd U *
              (Matrix.quatDualFst U)ᴴ +
            Matrix.quatDualFst U * (Matrix.quatDualSnd U)ᴴ *
              (Matrix.quatDualFst U * (Matrix.quatDualFst U)ᴴ) := by
          rw [hstR, Matrix.one_mul, Matrix.mul_one]
        _ = Matrix.quatDualFst U * ((Matrix.quatDualFst U)ᴴ * Matrix.quatDualSnd U) *
              (Matrix.quatDualFst U)ᴴ +
            Matrix.quatDualFst U * ((Matrix.quatDualSnd U)ᴴ * Matrix.quatDualFst U) *
              (Matrix.quatDualFst U)ᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := h
    apply Matrix.ext_quatDual
    · rw [Matrix.quatDualFst_mul, Matrix.quatDualFst_conjTranspose, Matrix.quatDualFst_one, hstR]
    · rw [Matrix.quatDualSnd_mul, Matrix.quatDualSnd_conjTranspose,
        Matrix.quatDualFst_conjTranspose, Matrix.quatDualSnd_one, hsndR]

/-- Left eigenpair predicate for a dual quaternion matrix: `x` appreciable and `A *ᵥ x = μ • x`. -/
def IsDualQuatLeftEigenpair {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]])
    (x : n → ℍ[ℝ[ε]]) (μ : ℍ[ℝ[ε]]) : Prop :=
  IsAppreciableVec x ∧ A *ᵥ x = fun i ↦ μ * x i

/-- Defining formula for `IsDualQuatLeftEigenpair`. -/
theorem isDualQuatLeftEigenpair_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]])
    (x : n → ℍ[ℝ[ε]]) (μ : ℍ[ℝ[ε]]) :
    IsDualQuatLeftEigenpair A x μ = (IsAppreciableVec x ∧ A *ᵥ x = fun i ↦ μ * x i) := by rfl

/-- Dual-number eigenpair predicate for a dual quaternion matrix `A`: `d ∈ ℝ[ε]` is a right
(equivalently left) eigenvalue with appreciable eigenvector `x`. -/
def IsDualQuatEigenpair {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]])
    (x : n → ℍ[ℝ[ε]]) (d : ℝ[ε]) : Prop :=
  Matrix.IsDualQuatRightEigenpair A x (d : ℍ[ℝ[ε]])

/-- Defining formula for `IsDualQuatEigenpair`. -/
theorem isDualQuatEigenpair_def {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]])
    (x : n → ℍ[ℝ[ε]]) (d : ℝ[ε]) :
    IsDualQuatEigenpair A x d = Matrix.IsDualQuatRightEigenpair A x (d : ℍ[ℝ[ε]]) := by rfl

/-- If a right eigenvalue `d ∈ ℝ[ε]` is a dual number, it is also a left eigenvalue with the same
eigenvector (Section 3, line 338). -/
theorem isDualQuatEigenpair_iff_left {n : Type*} [Fintype n] (A : Matrix n n ℍ[ℝ[ε]])
    (x : n → ℍ[ℝ[ε]]) (d : ℝ[ε]) :
    IsDualQuatEigenpair A x d ↔ IsDualQuatLeftEigenpair A x (d : ℍ[ℝ[ε]]) := by
  rw [isDualQuatEigenpair_def, Matrix.isDualQuatRightEigenpair_def, isDualQuatLeftEigenpair_def,
    isAppreciableVec_def, vecSt_def]
  refine and_congr Iff.rfl ?_
  have hcomm : (fun i ↦ x i * (d : ℍ[ℝ[ε]])) = fun i ↦ (d : ℍ[ℝ[ε]]) * x i := by
    funext i; exact (coe_dualNumber_commute d (x i)).symm
  rw [hcomm]

/-- A positive semidefinite dual quaternion Hermitian matrix `M` is *perfect Hermitian* if
`M = L * L` for some positive semidefinite dual quaternion Hermitian matrix `L` (Section 5). -/
def IsPerfectHermitian {n : Type*} [Fintype n] (M : Matrix n n ℍ[ℝ[ε]]) : Prop :=
  IsDualQuatPosSemidef M ∧ ∃ L : Matrix n n ℍ[ℝ[ε]], IsDualQuatPosSemidef L ∧ M = L * L

/-- Defining formula for `IsPerfectHermitian`. -/
theorem isPerfectHermitian_def {n : Type*} [Fintype n] (M : Matrix n n ℍ[ℝ[ε]]) :
    IsPerfectHermitian M =
      (IsDualQuatPosSemidef M ∧
        ∃ L : Matrix n n ℍ[ℝ[ε]], IsDualQuatPosSemidef L ∧ M = L * L) := by rfl

/-- `Bᴴ * B` is positive semidefinite Hermitian for every dual quaternion matrix `B`. -/
theorem isDualQuatPosSemidef_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℍ[ℝ[ε]]) : IsDualQuatPosSemidef (Bᴴ * B) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · have h : star x ⬝ᵥ ((Bᴴ * B) *ᵥ x) = star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, star_dotProduct_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [h]
    exact dq_star_dotProduct_self_nonneg (B *ᵥ x)

end Papers.arxiv_2111_12211
