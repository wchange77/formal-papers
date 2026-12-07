module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongming Chen, Chen Ling, Liqun Qi, Hong
   Yan, "A regularization-patching dual quaternion optimization method for solving the hand-eye
   calibration problem", arXiv:2209.07870 (v1), https://arxiv.org/abs/2209.07870. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07870.DualNumbers
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dual Quaternions, Unit Dual Quaternions, and Vector 2-Norms

This module formalizes Section 2.3 of Chen, Ling, Qi, and Yan (`arXiv:2209.07870v1`) on canonical
`Mathlib` and `PaperLib` carriers:

1. **Dual quaternion numbers (`DQ := ℍ[ℝ[ε]]`)**: standard and infinitesimal quaternion parts
   `dqSt`, `dqInf`, and constructor `mkDQ` via `Quaternion.dualNumberEquiv`, the dual quaternion
   magnitude `dqAbs`, unit dual quaternions `IsUnitDQ` (equivalence with `unitary DQ` and Study's
   quadric conditions), and **Corollary 2.3** (`cor_2_3_sc_zero`, `cor_2_3_conj_sc_zero`).
2. **Quaternion and dual quaternion vector 2-norms**: `quatVecNorm`, `quatVecInner`, and the
   dual-quaternion vector 2-norm `dqVecNorm`, including nonnegativity and the expansion formula
   Eq. (7) for vectors with nonzero standard part.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open TrivSqZeroExt DualNumber Quaternion
open scoped Quaternion BigOperators

namespace Papers.arxiv_2209_07870

/-! ### 1. Section 2.3: Dual Quaternions, Magnitude, and Unit Dual Quaternions -/

section DualQuaternions

/-- Canonical carrier `ℍ[ℝ[ε]]` for dual quaternion numbers. -/
abbrev DQ := Quaternion (DualNumber ℝ)

/-- Standard (primal) quaternion part `q_st ∈ ℍ[ℝ]` of a dual quaternion `q`. -/
def dqSt (q : DQ) : ℍ[ℝ] :=
  (Quaternion.dualNumberEquiv q).fst

/-- Infinitesimal (dual) quaternion part `q_I ∈ ℍ[ℝ]` of a dual quaternion `q`. -/
def dqInf (q : DQ) : ℍ[ℝ] :=
  (Quaternion.dualNumberEquiv q).snd

/-- Construct a dual quaternion `p + d ε ∈ DQ` from its standard and infinitesimal parts
`p, d ∈ ℍ[ℝ]`. -/
def mkDQ (p d : ℍ[ℝ]) : DQ :=
  Quaternion.dualNumberEquiv.symm (inl p + inr d)

/-- Unfolding formula for `dqSt`. -/
theorem dqSt_def (q : DQ) : dqSt q = (Quaternion.dualNumberEquiv q).fst := by
  rw [dqSt]

/-- Unfolding formula for `dqInf`. -/
theorem dqInf_def (q : DQ) : dqInf q = (Quaternion.dualNumberEquiv q).snd := by
  rw [dqInf]

/-- Unfolding formula for `mkDQ`. -/
theorem mkDQ_def (p d : ℍ[ℝ]) : mkDQ p d = Quaternion.dualNumberEquiv.symm (inl p + inr d) := by
  rw [mkDQ]

@[simp] theorem dqSt_mkDQ (p d : ℍ[ℝ]) : dqSt (mkDQ p d) = p := by
  rw [dqSt, mkDQ, Quaternion.dualNumberEquiv.apply_symm_apply]
  simp

@[simp] theorem dqInf_mkDQ (p d : ℍ[ℝ]) : dqInf (mkDQ p d) = d := by
  rw [dqInf, mkDQ, Quaternion.dualNumberEquiv.apply_symm_apply]
  simp

@[simp] theorem mkDQ_dqSt_dqInf (q : DQ) : mkDQ (dqSt q) (dqInf q) = q := by
  rw [dqSt, dqInf, mkDQ, inl_fst_add_inr_snd_eq]
  exact Quaternion.dualNumberEquiv.symm_apply_apply q

/-- Extensionality for dual quaternions via `dqSt` and `dqInf`. -/
theorem dq_ext {p q : DQ} (hst : dqSt p = dqSt q) (hinf : dqInf p = dqInf q) : p = q := by
  rw [← mkDQ_dqSt_dqInf p, ← mkDQ_dqSt_dqInf q, hst, hinf]

@[simp] theorem dqSt_zero : dqSt 0 = 0 := by
  simp [dqSt]

@[simp] theorem dqInf_zero : dqInf 0 = 0 := by
  simp [dqInf]

@[simp] theorem dqSt_one : dqSt 1 = 1 := by
  simp [dqSt]

@[simp] theorem dqInf_one : dqInf 1 = 0 := by
  simp [dqInf]

@[simp] theorem dqSt_add (p q : DQ) : dqSt (p + q) = dqSt p + dqSt q := by
  simp [dqSt]

@[simp] theorem dqInf_add (p q : DQ) : dqInf (p + q) = dqInf p + dqInf q := by
  simp [dqInf]

@[simp] theorem dqSt_sub (p q : DQ) : dqSt (p - q) = dqSt p - dqSt q := by
  simp [dqSt]

@[simp] theorem dqInf_sub (p q : DQ) : dqInf (p - q) = dqInf p - dqInf q := by
  simp [dqInf]

@[simp] theorem dqSt_neg (q : DQ) : dqSt (-q) = -dqSt q := by
  simp [dqSt]

@[simp] theorem dqInf_neg (q : DQ) : dqInf (-q) = -dqInf q := by
  simp [dqInf]

@[simp] theorem dqSt_smul (r : ℝ) (q : DQ) : dqSt (r • q) = r • dqSt q := by
  simp [dqSt]

@[simp] theorem dqInf_smul (r : ℝ) (q : DQ) : dqInf (r • q) = r • dqInf q := by
  simp [dqInf]

@[simp] theorem dqSt_mul (p q : DQ) : dqSt (p * q) = dqSt p * dqSt q := by
  simp [dqSt]

@[simp] theorem dqInf_mul (p q : DQ) : dqInf (p * q) = dqSt p * dqInf q + dqInf p * dqSt q := by
  simp [dqSt, dqInf]

@[simp] theorem dqSt_star (q : DQ) : dqSt (star q) = star (dqSt q) := by
  ext <;> simp [dqSt]

@[simp] theorem dqInf_star (q : DQ) : dqInf (star q) = star (dqInf q) := by
  ext <;> simp [dqInf]

@[simp] theorem mkDQ_zero_zero : mkDQ 0 0 = 0 :=
  dq_ext (by simp) (by simp)

@[simp] theorem mkDQ_one_zero : mkDQ 1 0 = 1 :=
  dq_ext (by simp) (by simp)

@[simp] theorem mkDQ_add (p₁ d₁ p₂ d₂ : ℍ[ℝ]) :
    mkDQ p₁ d₁ + mkDQ p₂ d₂ = mkDQ (p₁ + p₂) (d₁ + d₂) :=
  dq_ext (by simp) (by simp)

@[simp] theorem mkDQ_sub (p₁ d₁ p₂ d₂ : ℍ[ℝ]) :
    mkDQ p₁ d₁ - mkDQ p₂ d₂ = mkDQ (p₁ - p₂) (d₁ - d₂) :=
  dq_ext (by simp) (by simp)

@[simp] theorem mkDQ_neg (p d : ℍ[ℝ]) : -mkDQ p d = mkDQ (-p) (-d) :=
  dq_ext (by simp) (by simp)

@[simp] theorem mkDQ_smul (r : ℝ) (p d : ℍ[ℝ]) : r • mkDQ p d = mkDQ (r • p) (r • d) :=
  dq_ext (by simp) (by simp)

@[simp] theorem mkDQ_mul (p₁ d₁ p₂ d₂ : ℍ[ℝ]) :
    mkDQ p₁ d₁ * mkDQ p₂ d₂ = mkDQ (p₁ * p₂) (p₁ * d₂ + d₁ * p₂) :=
  dq_ext (by simp) (by simp)

@[simp] theorem mkDQ_star (p d : ℍ[ℝ]) : star (mkDQ p d) = mkDQ (star p) (star d) :=
  dq_ext (by simp) (by simp)

/-- Scalar part identity `Sc(a^* b) = Sc(a b^*)` for quaternions. -/
theorem re_star_mul_eq_re_mul_star (a b : ℍ[ℝ]) :
    (star a * b).re = (a * star b).re := by
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, zero_mul, add_zero]
  ring

/-- Magnitude `|q|` of a dual quaternion `q = q_st + q_I ε` (Section 2.3):
`|q_st| + (Sc(q_st^* q_I) / |q_st|) ε` when `q_st ≠ 0`, and `|q_I| ε` when `q_st = 0`. -/
noncomputable def dqAbs (q : DQ) : ℝ[ε] := by
  classical
  exact if dqSt q ≠ 0 then
    inl (Real.sqrt (normSq (dqSt q))) +
      inr ((dqSt q * star (dqInf q)).re / Real.sqrt (normSq (dqSt q)))
  else
    inr (Real.sqrt (normSq (dqInf q)))

/-- Unfolding formula for `dqAbs`. -/
theorem dqAbs_def (q : DQ) :
    dqAbs q = by
      classical
      exact if dqSt q ≠ 0 then
        inl (Real.sqrt (normSq (dqSt q))) +
          inr ((dqSt q * star (dqInf q)).re / Real.sqrt (normSq (dqSt q)))
      else
        inr (Real.sqrt (normSq (dqInf q))) := by
  rw [dqAbs]

/-- Evaluation of `dqAbs q` when `dqSt q ≠ 0`. -/
@[simp] theorem dqAbs_of_dqSt_ne_zero {q : DQ} (h : dqSt q ≠ 0) :
    dqAbs q = inl (Real.sqrt (normSq (dqSt q))) +
      inr ((dqSt q * star (dqInf q)).re / Real.sqrt (normSq (dqSt q))) := by
  rw [dqAbs]
  split_ifs
  rfl

/-- Evaluation of `dqAbs q` when `dqSt q = 0`. -/
@[simp] theorem dqAbs_of_dqSt_eq_zero {q : DQ} (h : dqSt q = 0) :
    dqAbs q = inr (Real.sqrt (normSq (dqInf q))) := by
  rw [dqAbs, h]
  simp

/-- Standard part of `dqAbs q` is `√(normSq (dqSt q))`. -/
@[simp] theorem fst_dqAbs (q : DQ) : (dqAbs q).fst = Real.sqrt (normSq (dqSt q)) := by
  by_cases h : dqSt q ≠ 0
  · simp [h]
  · push Not at h
    simp [h]

/-- `dqAbs 0 = 0`. -/
theorem dqAbs_zero : dqAbs 0 = 0 := by
  simp [dqAbs_of_dqSt_eq_zero]

/-- `dqAbs 1 = 1`. -/
theorem dqAbs_one : dqAbs 1 = 1 := by
  rw [dqAbs_of_dqSt_ne_zero (by simp)]
  simp

/-- Nonnegativity `0 ≤ᵈ dqAbs q` for every dual quaternion `q`. -/
theorem dqAbs_nonneg (q : DQ) : 0 ≤ᵈ dqAbs q := by
  rw [zero_dualLe_iff]
  by_cases h : dqSt q ≠ 0
  · rw [dqAbs_of_dqSt_ne_zero h]
    have hpos : 0 < normSq (dqSt q) :=
      lt_of_le_of_ne normSq_nonneg (Ne.symm (mt normSq_eq_zero.mp h))
    exact Or.inl (by simp [Real.sqrt_pos.mpr hpos])
  · push Not at h
    rw [dqAbs_of_dqSt_eq_zero h]
    exact Or.inr ⟨by simp, by simp [Real.sqrt_nonneg]⟩

/-- `dqAbs q = 0` if and only if `q = 0`. -/
@[simp] theorem dqAbs_eq_zero_iff (q : DQ) : dqAbs q = 0 ↔ q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dqAbs_zero⟩
  by_cases hst : dqSt q ≠ 0
  · have h1 := congrArg TrivSqZeroExt.fst h
    simp [hst] at h1
  · push Not at hst
    rw [dqAbs_of_dqSt_eq_zero hst] at h
    have hsnd : Real.sqrt (normSq (dqInf q)) = 0 := by
      simpa using congrArg TrivSqZeroExt.snd h
    have hns : normSq (dqInf q) = 0 :=
      (Real.sqrt_eq_zero normSq_nonneg).mp hsnd
    exact dq_ext hst (normSq_eq_zero.mp hns)

/-- Conjugate invariance `dqAbs (star q) = dqAbs q`. -/
@[simp] theorem dqAbs_star (q : DQ) : dqAbs (star q) = dqAbs q := by
  by_cases h : dqSt q ≠ 0
  · have hs : dqSt (star q) ≠ 0 := by simp [h]
    rw [dqAbs_of_dqSt_ne_zero hs, dqAbs_of_dqSt_ne_zero h]
    simp only [dqSt_star, dqInf_star, normSq_star, star_star]
    rw [re_star_mul_eq_re_mul_star]
  · push Not at h
    have hs : dqSt (star q) = 0 := by simp [h]
    simp [h, hs]

/-- Negation invariance `dqAbs (-q) = dqAbs q`. -/
@[simp] theorem dqAbs_neg (q : DQ) : dqAbs (-q) = dqAbs q := by
  by_cases h : dqSt q ≠ 0
  · have hn : dqSt (-q) ≠ 0 := by simp [h]
    rw [dqAbs_of_dqSt_ne_zero hn, dqAbs_of_dqSt_ne_zero h]
    simp
  · push Not at h
    simp [h]

/-- Square of `dqAbs q` equals `normSq (dqSt q) + 2 Sc(q_st q_I^*) ε` for every `q : DQ`. -/
theorem dqAbs_sq (q : DQ) :
    dqAbs q ^ 2 =
      inl (normSq (dqSt q)) + inr (2 * (dqSt q * star (dqInf q)).re) := by
  by_cases h : dqSt q ≠ 0
  · rw [dqAbs_of_dqSt_ne_zero h]
    have hpos : 0 < normSq (dqSt q) :=
      lt_of_le_of_ne normSq_nonneg (Ne.symm (mt normSq_eq_zero.mp h))
    have hsqrt_ne : Real.sqrt (normSq (dqSt q)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    ext
    · simp [sq, Real.mul_self_sqrt (le_of_lt hpos)]
    · simp only [sq, DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl,
        snd_inr, zero_add]
      field_simp [hsqrt_ne]
      ring
  · push Not at h
    rw [dqAbs_of_dqSt_eq_zero h]
    ext <;> simp [sq, h]

/-- Predicate characterizing unit dual quaternions `|q| = 1` (Section 2.3). -/
def IsUnitDQ (q : DQ) : Prop :=
  dqAbs q = 1

/-- Unfolding lemma for `IsUnitDQ`. -/
theorem isUnitDQ_def (q : DQ) : IsUnitDQ q ↔ dqAbs q = 1 :=
  Iff.rfl

/-- Componentwise Study quadric characterization: `IsUnitDQ q` iff `normSq (dqSt q) = 1` and
`Sc(q_st q_I^*) = 0`. -/
theorem isUnitDQ_iff_normSq_and_re (q : DQ) :
    IsUnitDQ q ↔ normSq (dqSt q) = 1 ∧ (dqSt q * star (dqInf q)).re = 0 := by
  constructor
  · intro h
    have hfst : Real.sqrt (normSq (dqSt q)) = 1 := by
      simpa using congrArg TrivSqZeroExt.fst h
    have hns : normSq (dqSt q) = 1 := by
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hfst
      simpa [Real.sq_sqrt (normSq_nonneg (a := dqSt q))] using hsq
    have hne : dqSt q ≠ 0 := by
      intro h0
      simp [h0] at hns
    rw [isUnitDQ_def, dqAbs_of_dqSt_ne_zero hne, hns, Real.sqrt_one, div_one] at h
    have hsnd : (dqSt q * star (dqInf q)).re = 0 := by
      simpa using congrArg TrivSqZeroExt.snd h
    exact ⟨hns, hsnd⟩
  · rintro ⟨hns, hre⟩
    have hne : dqSt q ≠ 0 := by
      intro h0
      simp [h0] at hns
    rw [isUnitDQ_def, dqAbs_of_dqSt_ne_zero hne, hns, hre]
    simp

/-- Equivalence between `IsUnitDQ q` and membership in `unitary DQ`. -/
theorem isUnitDQ_iff_mem_unitary (q : DQ) : IsUnitDQ q ↔ q ∈ unitary DQ := by
  rw [isUnitDQ_iff_normSq_and_re, Quaternion.mem_unitary_dualNumber_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [dqSt_def, dqInf_def]
  refine ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left two_ne_zero⟩

/-- Multiplicative form of the unit dual quaternion condition: `q_st q_st^* = 1` and
`q_st q_I^* + q_I q_st^* = 0`. -/
theorem isUnitDQ_iff_mul_star (q : DQ) :
    IsUnitDQ q ↔
      dqSt q * star (dqSt q) = 1 ∧ dqSt q * star (dqInf q) + dqInf q * star (dqSt q) = 0 := by
  rw [isUnitDQ_iff_normSq_and_re]
  have h1 : dqSt q * star (dqSt q) = 1 ↔ normSq (dqSt q) = 1 := by
    rw [Quaternion.self_mul_star]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    simpa using congrArg QuaternionAlgebra.re h
  have h2 : dqSt q * star (dqInf q) + dqInf q * star (dqSt q) = 0 ↔
      (dqSt q * star (dqInf q)).re = 0 := by
    have hsum : dqSt q * star (dqInf q) + dqInf q * star (dqSt q) =
        ((2 * (dqSt q * star (dqInf q)).re : ℝ) : ℍ[ℝ]) := by
      ext <;> simp <;> ring
    rw [hsum]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_zero]; simp⟩
    have hre := congrArg QuaternionAlgebra.re h
    simp only [QuaternionAlgebra.re_zero] at hre
    exact (mul_eq_zero.mp hre).resolve_left two_ne_zero
  rw [h1, h2]

/-- Conjugate-on-left form of the unit dual quaternion condition (Section 2.3):
`q_st^* q_st = 1` and `q_st^* q_I + q_I^* q_st = 0`. -/
theorem isUnitDQ_iff_star_mul (q : DQ) :
    IsUnitDQ q ↔
      star (dqSt q) * dqSt q = 1 ∧ star (dqSt q) * dqInf q + star (dqInf q) * dqSt q = 0 := by
  rw [isUnitDQ_iff_normSq_and_re, ← re_star_mul_eq_re_mul_star]
  have h1 : star (dqSt q) * dqSt q = 1 ↔ normSq (dqSt q) = 1 := by
    rw [Quaternion.star_mul_self]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    simpa using congrArg QuaternionAlgebra.re h
  have h2 : star (dqSt q) * dqInf q + star (dqInf q) * dqSt q = 0 ↔
      (star (dqSt q) * dqInf q).re = 0 := by
    have hsum : star (dqSt q) * dqInf q + star (dqInf q) * dqSt q =
        ((2 * (star (dqSt q) * dqInf q).re : ℝ) : ℍ[ℝ]) := by
      ext <;> simp <;> ring
    rw [hsum]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_zero]; simp⟩
    have hre := congrArg QuaternionAlgebra.re h
    simp only [QuaternionAlgebra.re_zero] at hre
    exact (mul_eq_zero.mp hre).resolve_left two_ne_zero
  rw [h1, h2]

/-- `1 : DQ` is a unit dual quaternion. -/
theorem IsUnitDQ.one : IsUnitDQ 1 :=
  (isUnitDQ_iff_mem_unitary 1).mpr (one_mem _)

/-- The product of two unit dual quaternions is a unit dual quaternion. -/
theorem IsUnitDQ.mul {p q : DQ} (hp : IsUnitDQ p) (hq : IsUnitDQ q) : IsUnitDQ (p * q) := by
  rw [isUnitDQ_iff_mem_unitary] at hp hq ⊢
  exact mul_mem hp hq

/-- The conjugate of a unit dual quaternion is a unit dual quaternion. -/
theorem IsUnitDQ.star {q : DQ} (hq : IsUnitDQ q) : IsUnitDQ (star q) := by
  rw [isUnitDQ_iff_mem_unitary] at hq ⊢
  exact Unitary.star_mem hq

/-- A pure rotation dual quaternion `mkDQ u 0` with `normSq u = 1` is a unit dual quaternion. -/
theorem IsUnitDQ.of_st {u : ℍ[ℝ]} (hu : normSq u = 1) : IsUnitDQ (mkDQ u 0) := by
  rw [isUnitDQ_iff_normSq_and_re]
  simp [hu]

/-- Standard part of a unit dual quaternion has squared norm `1`. -/
theorem IsUnitDQ.normSq_dqSt {q : DQ} (hq : IsUnitDQ q) : normSq (dqSt q) = 1 :=
  ((isUnitDQ_iff_normSq_and_re q).mp hq).1

/-- Standard part of a unit dual quaternion is nonzero. -/
theorem IsUnitDQ.dqSt_ne_zero {q : DQ} (hq : IsUnitDQ q) : dqSt q ≠ 0 := by
  intro h0
  have h1 := hq.normSq_dqSt
  simp [h0] at h1

/-- Commutativity of scalar part `Sc(a b) = Sc(b a)` for quaternions. -/
theorem re_mul_comm_quat (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  simp only [QuaternionAlgebra.re_mul, zero_mul, add_zero]
  ring

/-- **Corollary 2.3 (`\label{c2-3}`, first part)**: if `q` is a unit dual quaternion, then
`Sc(q_st^* q_I) = Sc(q_I^* q_st) = 0`. -/
theorem cor_2_3_sc_zero {q : DQ} (hq : IsUnitDQ q) :
    (star (dqSt q) * dqInf q).re = 0 ∧ (star (dqInf q) * dqSt q).re = 0 := by
  have hre : (dqSt q * star (dqInf q)).re = 0 := ((isUnitDQ_iff_normSq_and_re q).mp hq).2
  have h1 : (star (dqSt q) * dqInf q).re = 0 := by
    rw [re_star_mul_eq_re_mul_star]
    exact hre
  have h2 : (star (dqInf q) * dqSt q).re = 0 := by
    rw [re_star_mul_eq_re_mul_star, re_mul_comm_quat]
    exact h1
  exact ⟨h1, h2⟩

/-- **Corollary 2.3 (`\label{c2-3}`, second part)**: if `q` is a unit dual quaternion, then for any
`a : ℍ[ℝ]`, `Sc(a^* q_st^* q_I a) = Sc(a^* q_I^* q_st a) = 0`. -/
theorem cor_2_3_conj_sc_zero {q : DQ} (hq : IsUnitDQ q) (a : ℍ[ℝ]) :
    (star a * star (dqSt q) * dqInf q * a).re = 0 ∧
      (star a * star (dqInf q) * dqSt q * a).re = 0 := by
  have horth : star (dqSt q) * dqInf q + star (dqInf q) * dqSt q = 0 :=
    ((isUnitDQ_iff_star_mul q).mp hq).2
  have hsum : star a * star (dqSt q) * dqInf q * a + star a * star (dqInf q) * dqSt q * a = 0 := by
    calc
      star a * star (dqSt q) * dqInf q * a + star a * star (dqInf q) * dqSt q * a
          = star a * (star (dqSt q) * dqInf q + star (dqInf q) * dqSt q) * a := by
              simp only [mul_add, add_mul, mul_assoc]
      _ = 0 := by rw [horth, mul_zero, zero_mul]
  have hstar : star (star a * star (dqSt q) * dqInf q * a) =
      star a * star (dqInf q) * dqSt q * a := by
    simp [mul_assoc]
  have hre1 : (star a * star (dqSt q) * dqInf q * a).re = 0 := by
    have hdiag := congrArg QuaternionAlgebra.re hsum
    rw [← hstar] at hdiag
    simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_star, QuaternionAlgebra.re_zero,
      zero_mul, add_zero] at hdiag
    linarith
  have hre2 : (star a * star (dqInf q) * dqSt q * a).re = 0 := by
    have hdiag := congrArg QuaternionAlgebra.re hsum
    rw [← hstar] at hdiag
    simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_star, QuaternionAlgebra.re_zero,
      zero_mul, add_zero] at hdiag
    rw [← hstar]
    simp only [QuaternionAlgebra.re_star, zero_mul, add_zero]
    linarith
  exact ⟨hre1, hre2⟩

end DualQuaternions

/-! ### 2. Quaternion and Dual Quaternion Vector 2-Norms -/

section VectorNorms

/-- Quaternion vector `x ∈ ℍ[ℝ]^n`. -/
abbrev QVec (n : ℕ) := Fin n → ℍ[ℝ]

/-- Dual quaternion vector `x ∈ ℍ[ℝ[ε]]^n`. -/
abbrev DQVec (n : ℕ) := Fin n → DQ

/-- Standard quaternion vector part `x_st ∈ ℍ[ℝ]^n` of `x ∈ DQVec n`. -/
def dqVecSt {n : ℕ} (x : DQVec n) : QVec n :=
  fun i ↦ dqSt (x i)

/-- Infinitesimal quaternion vector part `x_I ∈ ℍ[ℝ]^n` of `x ∈ DQVec n`. -/
def dqVecInf {n : ℕ} (x : DQVec n) : QVec n :=
  fun i ↦ dqInf (x i)

/-- Construct a dual quaternion vector `p + d ε ∈ DQVec n` from `p, d ∈ QVec n`. -/
def mkDQVec {n : ℕ} (p d : QVec n) : DQVec n :=
  fun i ↦ mkDQ (p i) (d i)

/-- Unfolding formula for `dqVecSt`. -/
theorem dqVecSt_def {n : ℕ} (x : DQVec n) : dqVecSt x = fun i ↦ dqSt (x i) := by
  funext i
  rw [dqVecSt]

/-- Unfolding formula for `dqVecInf`. -/
theorem dqVecInf_def {n : ℕ} (x : DQVec n) : dqVecInf x = fun i ↦ dqInf (x i) := by
  funext i
  rw [dqVecInf]

/-- Unfolding formula for `mkDQVec`. -/
theorem mkDQVec_def {n : ℕ} (p d : QVec n) : mkDQVec p d = fun i ↦ mkDQ (p i) (d i) := by
  funext i
  rw [mkDQVec]

@[simp] theorem dqVecSt_apply {n : ℕ} (x : DQVec n) (i : Fin n) :
    dqVecSt x i = dqSt (x i) := by
  rw [dqVecSt_def]

@[simp] theorem dqVecInf_apply {n : ℕ} (x : DQVec n) (i : Fin n) :
    dqVecInf x i = dqInf (x i) := by
  rw [dqVecInf_def]

@[simp] theorem mkDQVec_apply {n : ℕ} (p d : QVec n) (i : Fin n) :
    mkDQVec p d i = mkDQ (p i) (d i) := by
  rw [mkDQVec_def]

@[simp] theorem dqVecSt_mkDQVec {n : ℕ} (p d : QVec n) :
    dqVecSt (mkDQVec p d) = p := by
  funext i
  simp

@[simp] theorem dqVecInf_mkDQVec {n : ℕ} (p d : QVec n) :
    dqVecInf (mkDQVec p d) = d := by
  funext i
  simp

@[simp] theorem mkDQVec_dqVecSt_dqVecInf {n : ℕ} (x : DQVec n) :
    mkDQVec (dqVecSt x) (dqVecInf x) = x := by
  funext i
  simp

@[simp] theorem dqVecSt_zero (n : ℕ) : dqVecSt (0 : DQVec n) = 0 := by
  funext i
  simp

@[simp] theorem dqVecInf_zero (n : ℕ) : dqVecInf (0 : DQVec n) = 0 := by
  funext i
  simp

@[simp] theorem dqVecSt_add {n : ℕ} (x y : DQVec n) :
    dqVecSt (x + y) = dqVecSt x + dqVecSt y := by
  funext i
  simp

@[simp] theorem dqVecInf_add {n : ℕ} (x y : DQVec n) :
    dqVecInf (x + y) = dqVecInf x + dqVecInf y := by
  funext i
  simp

@[simp] theorem dqVecSt_sub {n : ℕ} (x y : DQVec n) :
    dqVecSt (x - y) = dqVecSt x - dqVecSt y := by
  funext i
  simp

@[simp] theorem dqVecInf_sub {n : ℕ} (x y : DQVec n) :
    dqVecInf (x - y) = dqVecInf x - dqVecInf y := by
  funext i
  simp

@[simp] theorem dqVecSt_neg {n : ℕ} (x : DQVec n) :
    dqVecSt (-x) = -dqVecSt x := by
  funext i
  simp

@[simp] theorem dqVecInf_neg {n : ℕ} (x : DQVec n) :
    dqVecInf (-x) = -dqVecInf x := by
  funext i
  simp

@[simp] theorem dqVecSt_smul {n : ℕ} (r : ℝ) (x : DQVec n) :
    dqVecSt (r • x) = r • dqVecSt x := by
  funext i
  simp

@[simp] theorem dqVecInf_smul {n : ℕ} (r : ℝ) (x : DQVec n) :
    dqVecInf (r • x) = r • dqVecInf x := by
  funext i
  simp

/-- Euclidean 2-norm `‖x‖_2 = √(∑ i, |x_i|^2)` on `QVec n` (Section 2.2). -/
noncomputable def quatVecNorm {n : ℕ} (x : QVec n) : ℝ :=
  Real.sqrt (∑ i : Fin n, normSq (x i))

/-- Scalar real inner product `Sc(x^* y) = ∑ i, Sc(x_i^* y_i)` on `QVec n`. -/
def quatVecInner {n : ℕ} (x y : QVec n) : ℝ :=
  ∑ i : Fin n, (star (x i) * y i).re

/-- Unfolding formula for `quatVecNorm`. -/
theorem quatVecNorm_def {n : ℕ} (x : QVec n) :
    quatVecNorm x = Real.sqrt (∑ i : Fin n, normSq (x i)) := by
  simp only [quatVecNorm]

/-- Unfolding formula for `quatVecInner`. -/
theorem quatVecInner_def {n : ℕ} (x y : QVec n) :
    quatVecInner x y = ∑ i : Fin n, (star (x i) * y i).re := by
  simp only [quatVecInner]

/-- Nonnegativity of `quatVecNorm`. -/
theorem quatVecNorm_nonneg {n : ℕ} (x : QVec n) : 0 ≤ quatVecNorm x :=
  Real.sqrt_nonneg _

/-- Squared norm `‖x‖_2^2 = ∑ i, normSq (x i)`. -/
theorem quatVecNorm_sq {n : ℕ} (x : QVec n) :
    quatVecNorm x ^ 2 = ∑ i : Fin n, normSq (x i) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ normSq_nonneg)

@[simp] theorem quatVecNorm_zero (n : ℕ) : quatVecNorm (0 : QVec n) = 0 := by
  simp [quatVecNorm]

@[simp] theorem quatVecNorm_eq_zero_iff {n : ℕ} (x : QVec n) : quatVecNorm x = 0 ↔ x = 0 := by
  have hnonneg : 0 ≤ ∑ i : Fin n, normSq (x i) :=
    Finset.sum_nonneg fun _ _ ↦ normSq_nonneg
  rw [quatVecNorm_def, Real.sqrt_eq_zero hnonneg,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ normSq_nonneg]
  simp [funext_iff]

/-- Positivity `0 < ‖x‖_2 ↔ x ≠ 0`. -/
theorem quatVecNorm_pos_iff {n : ℕ} (x : QVec n) : 0 < quatVecNorm x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp [quatVecNorm_nonneg x]

/-- Symmetry `quatVecInner x y = quatVecInner y x`. -/
theorem quatVecInner_comm {n : ℕ} (x y : QVec n) : quatVecInner x y = quatVecInner y x := by
  simp only [quatVecInner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [re_star_mul_eq_re_mul_star, QuaternionAlgebra.re_mul_comm]

/-- Self inner product `quatVecInner x x = ∑ i, normSq (x i)`. -/
theorem quatVecInner_self {n : ℕ} (x : QVec n) :
    quatVecInner x x = ∑ i : Fin n, normSq (x i) := by
  simp only [quatVecInner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Quaternion.star_mul_self]
  simp

/-- Self inner product equals `quatVecNorm x ^ 2`. -/
theorem quatVecInner_self_eq_norm_sq {n : ℕ} (x : QVec n) :
    quatVecInner x x = quatVecNorm x ^ 2 := by
  rw [quatVecInner_self, quatVecNorm_sq]

/-- Alternative summation formula `quatVecInner x y = ∑ i, Sc(x_i y_i^*)`. -/
theorem quatVecInner_eq_sum_re_mul_star {n : ℕ} (x y : QVec n) :
    quatVecInner x y = ∑ i : Fin n, (x i * star (y i)).re := by
  simp only [quatVecInner]
  refine Finset.sum_congr rfl fun i _ ↦ re_star_mul_eq_re_mul_star (x i) (y i)

/-- Dual quaternion vector 2-norm `‖x‖_2` (Eq. (6) and Eq. (7)):
`‖x_st‖_2 + (Sc(x_st^* x_I) / ‖x_st‖_2) ε` when `x_st ≠ 0`, and `‖x_I‖_2 ε` when `x_st = 0`. -/
noncomputable def dqVecNorm {n : ℕ} (x : DQVec n) : ℝ[ε] := by
  classical
  exact if dqVecSt x ≠ 0 then
    inl (Real.sqrt (∑ i : Fin n, normSq (dqSt (x i)))) +
      inr ((∑ i : Fin n, (dqSt (x i) * star (dqInf (x i))).re) /
        Real.sqrt (∑ i : Fin n, normSq (dqSt (x i))))
  else
    inr (quatVecNorm (dqVecInf x))

/-- Unfolding formula for `dqVecNorm`. -/
theorem dqVecNorm_def {n : ℕ} (x : DQVec n) :
    dqVecNorm x = by
      classical
      exact if dqVecSt x ≠ 0 then
        inl (Real.sqrt (∑ i : Fin n, normSq (dqSt (x i)))) +
          inr ((∑ i : Fin n, (dqSt (x i) * star (dqInf (x i))).re) /
            Real.sqrt (∑ i : Fin n, normSq (dqSt (x i))))
      else
        inr (quatVecNorm (dqVecInf x)) := by
  rw [dqVecNorm]

/-- Expansion formula Eq. (7) for `dqVecNorm x` when `dqVecSt x ≠ 0`. -/
theorem dqVecNorm_of_st_ne_zero {n : ℕ} {x : DQVec n} (hx : dqVecSt x ≠ 0) :
    dqVecNorm x = inl (quatVecNorm (dqVecSt x)) +
      inr (quatVecInner (dqVecSt x) (dqVecInf x) / quatVecNorm (dqVecSt x)) := by
  rw [dqVecNorm]
  split_ifs
  rw [quatVecNorm_def, quatVecInner_eq_sum_re_mul_star]
  rfl

/-- Evaluation of `dqVecNorm x` when `dqVecSt x = 0`. -/
@[simp] theorem dqVecNorm_of_st_eq_zero {n : ℕ} {x : DQVec n} (hx : dqVecSt x = 0) :
    dqVecNorm x = inr (quatVecNorm (dqVecInf x)) := by
  rw [dqVecNorm, hx]
  simp

/-- Standard part of `dqVecNorm x` is always `quatVecNorm (dqVecSt x)`. -/
@[simp] theorem fst_dqVecNorm {n : ℕ} (x : DQVec n) :
    (dqVecNorm x).fst = quatVecNorm (dqVecSt x) := by
  by_cases hx : dqVecSt x ≠ 0
  · simp [dqVecNorm_of_st_ne_zero hx]
  · push Not at hx
    simp [hx]

/-- Nonnegativity `0 ≤ᵈ dqVecNorm x` for every dual quaternion vector `x`. -/
theorem dqVecNorm_nonneg {n : ℕ} (x : DQVec n) : 0 ≤ᵈ dqVecNorm x := by
  rw [zero_dualLe_iff]
  by_cases hx : dqVecSt x ≠ 0
  · rw [dqVecNorm_of_st_ne_zero hx]
    exact Or.inl (by simp [(quatVecNorm_pos_iff _).mpr hx])
  · push Not at hx
    rw [dqVecNorm_of_st_eq_zero hx]
    exact Or.inr ⟨by simp, by simp [quatVecNorm_nonneg]⟩

theorem dqVecNorm_zero (n : ℕ) : dqVecNorm (0 : DQVec n) = 0 := by
  simp [dqVecNorm_of_st_eq_zero]

@[simp] theorem dqVecNorm_eq_zero_iff {n : ℕ} (x : DQVec n) : dqVecNorm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dqVecNorm_zero n⟩
  by_cases hx : dqVecSt x ≠ 0
  · have h1 := congrArg TrivSqZeroExt.fst h
    simp [dqVecNorm_of_st_ne_zero hx, hx] at h1
  · push Not at hx
    rw [dqVecNorm_of_st_eq_zero hx] at h
    have hinf : dqVecInf x = 0 := by
      have hsnd : quatVecNorm (dqVecInf x) = 0 := by
        simpa using congrArg TrivSqZeroExt.snd h
      exact (quatVecNorm_eq_zero_iff _).mp hsnd
    rw [← mkDQVec_dqVecSt_dqVecInf x, hx, hinf]
    funext i
    simp

/-- Equivalence with Eq. (6) when `dqVecSt x ≠ 0`:
`(dqVecNorm x)^2 = ∑ i, (dqAbs (x i))^2`. -/
theorem dqVecNorm_sq_of_st_ne_zero {n : ℕ} {x : DQVec n} (hx : dqVecSt x ≠ 0) :
    dqVecNorm x ^ 2 = ∑ i : Fin n, dqAbs (x i) ^ 2 := by
  rw [dqVecNorm_of_st_ne_zero hx]
  have hnorm_ne : quatVecNorm (dqVecSt x) ≠ 0 :=
    ne_of_gt ((quatVecNorm_pos_iff _).mpr hx)
  have hsum_abs : (∑ i : Fin n, dqAbs (x i) ^ 2) =
      inl (∑ i : Fin n, normSq (dqSt (x i))) +
        inr (2 * quatVecInner (dqVecSt x) (dqVecInf x)) := by
    ext
    · simp [TrivSqZeroExt.fst_sum, dqAbs_sq]
    · simp [TrivSqZeroExt.snd_sum, dqAbs_sq, quatVecInner_eq_sum_re_mul_star, Finset.mul_sum]
  rw [hsum_abs]
  ext
  · simp [sq, ← quatVecNorm_sq, ← dqVecSt_def]
  · simp only [sq, DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl,
      snd_inr, zero_add]
    field_simp [hnorm_ne]
    ring

end VectorNorms

end Papers.arxiv_2209_07870
