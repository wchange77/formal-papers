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

public import Mathlib.Algebra.DualQuaternion
public import Mathlib.Analysis.Normed.Algebra.DualNumber
public import PaperLib.Algebra.DualNumber.Basic
public import PaperLib.Algebra.Quaternion.DualQuaternion
public import PaperLib.Analysis.Fourier.QuaternionFourier

/-!
# Dual-Quaternion Algebra, Conjugations, and Exponentials

This module formalizes the dual-quaternion algebra, the three dual-quaternion conjugation
operators (`quatConj`, `dualConj`, `combinedConj`), `dualSqMag`, `IsPureDualQuat`,
`IsUnitDualQuat`, dual-quaternion square roots of `-1`, `complexToDualQuat`, and Banach-algebra
exponentials `NormedSpace.exp` from `arXiv:2305.02802v1` under standard Lean axioms. 3D rigid-body
kinematics and Plücker screw coordinates are formalized in
`Papers.«arxiv-2305.02802».RigidScrewKinematics`.

Dual quaternions are modeled on `DualNumber ℍ[ℝ]`, bridging to `DualNumber.conj`,
`QuaternionAlgebra.screwStar (-1) 0 (-1)`, and `unitary ℍ[DualNumber ℝ]` from
`PaperLib.Algebra.DualNumber.Basic` and `PaperLib.Algebra.Quaternion.DualQuaternion`.

## Source correspondence

* Subsection "Dual-Quaternion Algebra" (`paper.tex`, lines 648–672):
  `dualQuat_eq_inl_add_mul_eps`, `dualNumberEquiv_eq_inl_add_mul_eps`, `smul_dualQuat_eq`,
  `add_dualQuat_eq`, `mul_dualQuat_eq`, `quatConj`, `dualSqMag`.
* Section 3.3, "Dual-Quaternion Exponentials and Logarithms" (`paper.tex`, lines 674–689):
  `sq_eq_neg_one_iff`, `isPureDualQuat_sq_eq_neg_one_iff`, `canonicalDualAxis`,
  `complexToDualQuat`, `map_exp_complexToDualQuat`, `exp_smul_of_sq_eq_neg_one`,
  `exp_dualQuat_of_commute`, `screwTwist`, `exp_screwTwist`, `isUnitDualQuat_exp_screwTwist`.
* Section 3.3, "Dual-Quaternion Vector Transformation" (`paper.tex`, lines 690–707):
  `quatConj_eq_dualNumberEquiv_star`, `dualConj`, `combinedConj`, `combinedConj_eq_screwStar`,
  `IsUnitDualQuat.inv_eq_quatConj`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_02802

open scoped Quaternion RealInnerProductSpace

/-! ### 1. Dual-Quaternion Arithmetic and the Three Conjugates -/

/-- Decomposition of a dual quaternion `ζ : DualNumber ℍ[ℝ]` into primal and dual quaternion
parts `ζ.fst + ζ.snd * ε`. -/
theorem dualQuat_eq_inl_add_mul_eps (ζ : DualNumber ℍ[ℝ]) :
    ζ = TrivSqZeroExt.inl ζ.fst + TrivSqZeroExt.inl ζ.snd * DualNumber.eps := by
  ext1 <;> simp

/-- Real scalar multiplication on `DualNumber ℍ[ℝ]` in `q_r + q_d ε` form. -/
theorem smul_dualQuat_eq (s : ℝ) (ζ : DualNumber ℍ[ℝ]) :
    s • ζ =
      TrivSqZeroExt.inl (s • ζ.fst) + TrivSqZeroExt.inl (s • ζ.snd) * DualNumber.eps := by
  ext1 <;> simp

/-- Addition on `DualNumber ℍ[ℝ]` in `q_r + q_d ε` form. -/
theorem add_dualQuat_eq (ζ₁ ζ₂ : DualNumber ℍ[ℝ]) :
    ζ₁ + ζ₂ =
      TrivSqZeroExt.inl (ζ₁.fst + ζ₂.fst) +
        TrivSqZeroExt.inl (ζ₁.snd + ζ₂.snd) * DualNumber.eps := by
  ext1 <;> simp

/-- Multiplication on `DualNumber ℍ[ℝ]` in `q_r + q_d ε` form. -/
theorem mul_dualQuat_eq (ζ₁ ζ₂ : DualNumber ℍ[ℝ]) :
    ζ₁ * ζ₂ =
      TrivSqZeroExt.inl (ζ₁.fst * ζ₂.fst) +
        TrivSqZeroExt.inl (ζ₁.fst * ζ₂.snd + ζ₁.snd * ζ₂.fst) * DualNumber.eps := by
  ext1 <;> simp

/-- Compatibility of `Quaternion.dualNumberEquiv` with the `q_r + q_d ε` decomposition on
`DualNumber ℍ[ℝ]`. -/
theorem dualNumberEquiv_eq_inl_add_mul_eps (q : Quaternion (DualNumber ℝ)) :
    Quaternion.dualNumberEquiv q =
      TrivSqZeroExt.inl ⟨q.re.fst, q.imI.fst, q.imJ.fst, q.imK.fst⟩ +
        TrivSqZeroExt.inl ⟨q.re.snd, q.imI.snd, q.imJ.snd, q.imK.snd⟩ * DualNumber.eps := by
  rw [dualQuat_eq_inl_add_mul_eps (Quaternion.dualNumberEquiv q)]; rfl

/-- Primary quaternion-componentwise conjugate `ζ* = q_r* + q_d* ε` on `DualNumber ℍ[ℝ]`. -/
def quatConj (ζ : DualNumber ℍ[ℝ]) : DualNumber ℍ[ℝ] := (star ζ.fst, star ζ.snd)

/-- Explicit pair formula for `quatConj`. -/
theorem quatConj_def (ζ : DualNumber ℍ[ℝ]) : quatConj ζ = (star ζ.fst, star ζ.snd) := by rfl
/-- Primal part of `quatConj ζ`. -/
@[simp, grind =] theorem fst_quatConj (ζ : DualNumber ℍ[ℝ]) : (quatConj ζ).fst = star ζ.fst := by
  rfl
/-- Dual part of `quatConj ζ`. -/
@[simp, grind =] theorem snd_quatConj (ζ : DualNumber ℍ[ℝ]) : (quatConj ζ).snd = star ζ.snd := by
  rfl
/-- `quatConj` maps `0` to `0`. -/
@[simp] theorem quatConj_zero : quatConj 0 = 0 := by ext1 <;> simp
/-- `quatConj` maps `1` to `1`. -/
@[simp] theorem quatConj_one : quatConj 1 = 1 := by ext1 <;> simp
/-- `quatConj` is additive. -/
@[simp] theorem quatConj_add (ζ₁ ζ₂ : DualNumber ℍ[ℝ]) :
    quatConj (ζ₁ + ζ₂) = quatConj ζ₁ + quatConj ζ₂ := by ext1 <;> simp
/-- `quatConj` preserves subtraction. -/
@[simp] theorem quatConj_sub (ζ₁ ζ₂ : DualNumber ℍ[ℝ]) :
    quatConj (ζ₁ - ζ₂) = quatConj ζ₁ - quatConj ζ₂ := by ext1 <;> simp
/-- `quatConj` commutes with negation. -/
@[simp] theorem quatConj_neg (ζ : DualNumber ℍ[ℝ]) : quatConj (-ζ) = -quatConj ζ := by
  ext1 <;> simp
/-- `quatConj` is `ℝ`-linear. -/
@[simp] theorem quatConj_smul (r : ℝ) (ζ : DualNumber ℍ[ℝ]) :
    quatConj (r • ζ) = r • quatConj ζ := by
  ext1 <;> simp
/-- `quatConj` is an involution. -/
@[simp] theorem quatConj_quatConj (ζ : DualNumber ℍ[ℝ]) : quatConj (quatConj ζ) = ζ := by
  ext1 <;> simp
/-- `quatConj` is an anti-endomorphism with respect to dual-quaternion multiplication. -/
theorem quatConj_mul (ζ₁ ζ₂ : DualNumber ℍ[ℝ]) :
    quatConj (ζ₁ * ζ₂) = quatConj ζ₂ * quatConj ζ₁ := by
  ext1
  · simp
  · simp only [snd_quatConj, DualNumber.snd_mul, fst_quatConj, star_add, star_mul]
    exact add_comm _ _
/-- `quatConj` on a purely primal quaternion `inl q`. -/
@[simp] theorem quatConj_inl (q : ℍ[ℝ]) :
    quatConj (TrivSqZeroExt.inl q) = TrivSqZeroExt.inl (star q) := by ext1 <;> simp
/-- `quatConj` on a purely dual quaternion `inr q`. -/
theorem quatConj_inr (q : ℍ[ℝ]) :
    quatConj (TrivSqZeroExt.inr q) = TrivSqZeroExt.inr (star q) := by ext1 <;> simp
/-- `quatConj` fixes the dual unit `ε`. -/
@[simp] theorem quatConj_eps : quatConj (DualNumber.eps : DualNumber ℍ[ℝ]) = DualNumber.eps := by
  ext1 <;> simp
/-- `quatConj` commutes with finite sums. -/
theorem quatConj_sum {ι : Type*} (s : Finset ι) (f : ι → DualNumber ℍ[ℝ]) :
    quatConj (∑ i ∈ s, f i) = ∑ i ∈ s, quatConj (f i) := by
  ext1 <;> simp [TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, star_sum]

/-- Bridge relating `quatConj ζ` via `Quaternion.dualNumberEquiv` to quaternion conjugation
`star` on `ℍ[DualNumber ℝ]`. -/
theorem quatConj_eq_dualNumberEquiv_star (ζ : DualNumber ℍ[ℝ]) :
    quatConj ζ = Quaternion.dualNumberEquiv (star (Quaternion.dualNumberEquiv.symm ζ)) := by
  ext1 <;> ext <;> simp

/-- Second dual-quaternion conjugate `q_r - q_d ε` negating the dual part, abbreviating
`DualNumber.conj` from `PaperLib.Algebra.DualNumber.Basic`. -/
abbrev dualConj (ζ : DualNumber ℍ[ℝ]) : DualNumber ℍ[ℝ] := DualNumber.conj ζ

/-- Explicit pair formula for `dualConj`. -/
theorem dualConj_def (ζ : DualNumber ℍ[ℝ]) : dualConj ζ = (ζ.fst, -ζ.snd) := by rfl
/-- Primal part of `dualConj ζ`. -/
@[grind =] theorem fst_dualConj (ζ : DualNumber ℍ[ℝ]) : (dualConj ζ).fst = ζ.fst := by rfl
/-- Dual part of `dualConj ζ`. -/
@[grind =] theorem snd_dualConj (ζ : DualNumber ℍ[ℝ]) : (dualConj ζ).snd = -ζ.snd := by rfl
/-- `dualConj` maps `0` to `0`. -/
theorem dualConj_zero : dualConj 0 = 0 := DualNumber.conj_zero
/-- `dualConj` maps `1` to `1`. -/
theorem dualConj_one : dualConj 1 = 1 := DualNumber.conj_one
/-- `dualConj` is additive. -/
theorem dualConj_add (ζ₁ ζ₂ : DualNumber ℍ[ℝ]) :
    dualConj (ζ₁ + ζ₂) = dualConj ζ₁ + dualConj ζ₂ := DualNumber.conj_add ζ₁ ζ₂
/-- `dualConj` preserves subtraction. -/
theorem dualConj_sub (ζ₁ ζ₂ : DualNumber ℍ[ℝ]) :
    dualConj (ζ₁ - ζ₂) = dualConj ζ₁ - dualConj ζ₂ := DualNumber.conj_sub ζ₁ ζ₂
/-- `dualConj` commutes with negation. -/
theorem dualConj_neg (ζ : DualNumber ℍ[ℝ]) : dualConj (-ζ) = -dualConj ζ :=
  DualNumber.conj_neg ζ
/-- `dualConj` is `ℝ`-linear. -/
theorem dualConj_smul (r : ℝ) (ζ : DualNumber ℍ[ℝ]) : dualConj (r • ζ) = r • dualConj ζ :=
  DualNumber.conj_smul r ζ
/-- `dualConj` is an involution. -/
theorem dualConj_dualConj (ζ : DualNumber ℍ[ℝ]) : dualConj (dualConj ζ) = ζ :=
  DualNumber.conj_conj ζ
/-- `dualConj` is a ring endomorphism preserving multiplication order. -/
theorem dualConj_mul (ζ₁ ζ₂ : DualNumber ℍ[ℝ]) :
    dualConj (ζ₁ * ζ₂) = dualConj ζ₁ * dualConj ζ₂ := DualNumber.conj_mul ζ₁ ζ₂
/-- `dualConj` fixes `inl q`. -/
theorem dualConj_inl (q : ℍ[ℝ]) : dualConj (TrivSqZeroExt.inl q) = TrivSqZeroExt.inl q :=
  DualNumber.conj_inl q
/-- `dualConj` negates `inr q`. -/
theorem dualConj_inr (q : ℍ[ℝ]) : dualConj (TrivSqZeroExt.inr q) = -TrivSqZeroExt.inr q := by
  ext1 <;> simp
/-- `dualConj` negates the dual unit `ε`. -/
theorem dualConj_eps : dualConj (DualNumber.eps : DualNumber ℍ[ℝ]) = -DualNumber.eps :=
  DualNumber.conj_eps

/-- Third (combined) dual-quaternion conjugate `q_r* - q_d* ε`, combining quaternion conjugation
with dual-sign conjugation. -/
def combinedConj (ζ : DualNumber ℍ[ℝ]) : DualNumber ℍ[ℝ] := (star ζ.fst, -star ζ.snd)

/-- Explicit pair formula for `combinedConj`. -/
theorem combinedConj_def (ζ : DualNumber ℍ[ℝ]) :
    combinedConj ζ = (star ζ.fst, -star ζ.snd) := by rfl
/-- Primal part of `combinedConj ζ`. -/
@[simp, grind =]
theorem fst_combinedConj (ζ : DualNumber ℍ[ℝ]) : (combinedConj ζ).fst = star ζ.fst := by rfl
/-- Dual part of `combinedConj ζ`. -/
@[simp, grind =]
theorem snd_combinedConj (ζ : DualNumber ℍ[ℝ]) : (combinedConj ζ).snd = -star ζ.snd := by rfl
/-- `combinedConj` is the composition `quatConj ∘ dualConj`. -/
theorem combinedConj_eq_quatConj_dualConj (ζ : DualNumber ℍ[ℝ]) :
    combinedConj ζ = quatConj (dualConj ζ) := by ext1 <;> simp
/-- `combinedConj` also equals `dualConj ∘ quatConj`. -/
theorem combinedConj_eq_dualConj_quatConj (ζ : DualNumber ℍ[ℝ]) :
    combinedConj ζ = dualConj (quatConj ζ) := by rfl
/-- `combinedConj` maps `0` to `0`. -/
@[simp] theorem combinedConj_zero : combinedConj 0 = 0 := by ext1 <;> simp
/-- `combinedConj` maps `1` to `1`. -/
@[simp] theorem combinedConj_one : combinedConj 1 = 1 := by ext1 <;> simp
/-- `combinedConj` is additive. -/
@[simp] theorem combinedConj_add (ζ₁ ζ₂ : DualNumber ℍ[ℝ]) :
    combinedConj (ζ₁ + ζ₂) = combinedConj ζ₁ + combinedConj ζ₂ := by
  ext1 <;> simp [add_comm]
/-- `combinedConj` preserves subtraction. -/
@[simp] theorem combinedConj_sub (ζ₁ ζ₂ : DualNumber ℍ[ℝ]) :
    combinedConj (ζ₁ - ζ₂) = combinedConj ζ₁ - combinedConj ζ₂ := by
  ext1 <;> simp [sub_eq_add_neg]
/-- `combinedConj` commutes with negation. -/
@[simp] theorem combinedConj_neg (ζ : DualNumber ℍ[ℝ]) : combinedConj (-ζ) = -combinedConj ζ := by
  ext1 <;> simp
/-- `combinedConj` is `ℝ`-linear. -/
@[simp] theorem combinedConj_smul (r : ℝ) (ζ : DualNumber ℍ[ℝ]) :
    combinedConj (r • ζ) = r • combinedConj ζ := by ext1 <;> simp
/-- `combinedConj` is an involution. -/
@[simp] theorem combinedConj_combinedConj (ζ : DualNumber ℍ[ℝ]) :
    combinedConj (combinedConj ζ) = ζ := by ext1 <;> simp
/-- `combinedConj` is an anti-endomorphism with respect to dual-quaternion multiplication. -/
theorem combinedConj_mul (ζ₁ ζ₂ : DualNumber ℍ[ℝ]) :
    combinedConj (ζ₁ * ζ₂) = combinedConj ζ₂ * combinedConj ζ₁ := by
  rw [combinedConj_eq_quatConj_dualConj, dualConj_mul, quatConj_mul,
    ← combinedConj_eq_quatConj_dualConj, ← combinedConj_eq_quatConj_dualConj]
/-- `combinedConj` on `inl q`. -/
@[simp] theorem combinedConj_inl (q : ℍ[ℝ]) :
    combinedConj (TrivSqZeroExt.inl q) = TrivSqZeroExt.inl (star q) := by ext1 <;> simp
/-- `combinedConj` on `inr q`. -/
theorem combinedConj_inr (q : ℍ[ℝ]) :
    combinedConj (TrivSqZeroExt.inr q) = -TrivSqZeroExt.inr (star q) := by ext1 <;> simp
/-- `combinedConj` negates the dual unit `ε`. -/
@[simp] theorem combinedConj_eps :
    combinedConj (DualNumber.eps : DualNumber ℍ[ℝ]) = -DualNumber.eps := by ext1 <;> simp

/-- Bridge relating `combinedConj ζ` via `Quaternion.dualNumberEquiv` to
`QuaternionAlgebra.screwStar (-1) 0 (-1)` from `PaperLib.Algebra.Quaternion.DualQuaternion`. -/
theorem combinedConj_eq_screwStar (ζ : DualNumber ℍ[ℝ]) :
    combinedConj ζ =
      let q := Quaternion.dualNumberEquiv.symm ζ
      let s := QuaternionAlgebra.screwStar (-1 : ℝ) 0 (-1) ⟨q.re, q.imI, q.imJ, q.imK⟩
      Quaternion.dualNumberEquiv ⟨s.re, s.imI, s.imJ, s.imK⟩ := by
  dsimp only
  set q := Quaternion.dualNumberEquiv.symm ζ
  set q' : ℍ[DualNumber ℝ, TrivSqZeroExt.inl (-1), TrivSqZeroExt.inl 0,
      TrivSqZeroExt.inl (-1)] := ⟨q.re, q.imI, q.imJ, q.imK⟩
  have hfst := QuaternionAlgebra.fst_dualNumberEquiv_screwStar
    (c₁ := (-1 : ℝ)) (c₂ := 0) (c₃ := -1) q'
  have hsnd := QuaternionAlgebra.snd_dualNumberEquiv_screwStar
    (c₁ := (-1 : ℝ)) (c₂ := 0) (c₃ := -1) q'
  rw [QuaternionAlgebra.fst_dualNumberEquiv, QuaternionAlgebra.fst_dualNumberEquiv] at hfst
  rw [QuaternionAlgebra.snd_dualNumberEquiv, QuaternionAlgebra.snd_dualNumberEquiv] at hsnd
  ext1 <;> ext
  · exact (congrArg QuaternionAlgebra.re hfst).symm
  · exact (congrArg QuaternionAlgebra.imI hfst).symm
  · exact (congrArg QuaternionAlgebra.imJ hfst).symm
  · exact (congrArg QuaternionAlgebra.imK hfst).symm
  · exact (congrArg QuaternionAlgebra.re hsnd).symm
  · exact (congrArg QuaternionAlgebra.imI hsnd).symm
  · exact (congrArg QuaternionAlgebra.imJ hsnd).symm
  · exact (congrArg QuaternionAlgebra.imK hsnd).symm

/-! ### 2. Dual-Squared Magnitude, Pure Dual Quaternions, and Unit Dual Quaternions -/

/-- Dual-squared magnitude `ζ * quatConj ζ` of a dual quaternion, taking values in the central
dual-real subalgebra `ℝ[ε] ↪ DualNumber ℍ[ℝ]`. -/
def dualSqMag (ζ : DualNumber ℍ[ℝ]) : DualNumber ℍ[ℝ] := ζ * quatConj ζ

/-- Unfolding lemma for `dualSqMag`. -/
theorem dualSqMag_def (ζ : DualNumber ℍ[ℝ]) : dualSqMag ζ = ζ * quatConj ζ := by rfl

/-- Primal part of `dualSqMag ζ`, equal to the scalar quaternion `‖ζ.fst‖ ^ 2`. -/
theorem fst_dualSqMag (ζ : DualNumber ℍ[ℝ]) : (dualSqMag ζ).fst = ↑(‖ζ.fst‖ ^ 2) := by
  simp [dualSqMag, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]

/-- Dual part of `dualSqMag ζ`, equal to the scalar quaternion `2 * ⟪ζ.fst, ζ.snd⟫_ℝ`. -/
theorem snd_dualSqMag (ζ : DualNumber ℍ[ℝ]) :
    (dualSqMag ζ).snd = ↑(2 * inner ℝ ζ.fst ζ.snd) := by
  have hstar : ζ.snd * star ζ.fst = star (ζ.fst * star ζ.snd) := by simp
  change ζ.fst * star ζ.snd + ζ.snd * star ζ.fst = ↑(2 * (ζ.fst * star ζ.snd).re)
  rw [hstar, Quaternion.self_add_star']

/-- Left-multiplying by `quatConj ζ` produces the same dual-squared magnitude `dualSqMag ζ`. -/
theorem quatConj_mul_self_eq_dualSqMag (ζ : DualNumber ℍ[ℝ]) : quatConj ζ * ζ = dualSqMag ζ := by
  ext <;> simp [dualSqMag] <;> ring

/-- `dualSqMag ζ` lies in the center of `DualNumber ℍ[ℝ]`. -/
theorem commute_dualSqMag (ζ η : DualNumber ℍ[ℝ]) : Commute (dualSqMag ζ) η := by
  rw [commute_iff_eq]; ext1
  · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, fst_dualSqMag]
    exact Quaternion.coe_commutes (‖ζ.fst‖ ^ 2) η.fst
  · rw [DualNumber.snd_mul, DualNumber.snd_mul, fst_dualSqMag, snd_dualSqMag,
      Quaternion.coe_commutes (‖ζ.fst‖ ^ 2) η.snd,
      Quaternion.coe_commutes (2 * inner ℝ ζ.fst ζ.snd) η.fst, add_comm]

/-- Multiplicativity of `dualSqMag` under dual-quaternion multiplication. -/
theorem dualSqMag_mul (ζ₁ ζ₂ : DualNumber ℍ[ℝ]) :
    dualSqMag (ζ₁ * ζ₂) = dualSqMag ζ₁ * dualSqMag ζ₂ := by
  calc
    dualSqMag (ζ₁ * ζ₂) = ζ₁ * (ζ₂ * quatConj ζ₂) * quatConj ζ₁ := by
      simp [dualSqMag, quatConj_mul, mul_assoc]
    _ = ζ₁ * (dualSqMag ζ₂ * quatConj ζ₁) := by rw [← dualSqMag_def, mul_assoc]
    _ = ζ₁ * (quatConj ζ₁ * dualSqMag ζ₂) := by rw [(commute_dualSqMag ζ₂ (quatConj ζ₁)).eq]
    _ = dualSqMag ζ₁ * dualSqMag ζ₂ := by rw [← mul_assoc, ← dualSqMag_def]

/-- `dualSqMag` of `0` is `0`. -/
@[simp] theorem dualSqMag_zero : dualSqMag 0 = 0 := by simp [dualSqMag]
/-- `dualSqMag` of `1` is `1`. -/
@[simp] theorem dualSqMag_one : dualSqMag 1 = 1 := by simp [dualSqMag]
/-- `dualSqMag` is invariant under `quatConj`. -/
@[simp] theorem dualSqMag_quatConj (ζ : DualNumber ℍ[ℝ]) :
    dualSqMag (quatConj ζ) = dualSqMag ζ := by
  rw [dualSqMag_def, quatConj_quatConj, quatConj_mul_self_eq_dualSqMag]
/-- Homogeneous quadratic scaling of `dualSqMag` under real scalar multiplication. -/
theorem dualSqMag_smul (r : ℝ) (ζ : DualNumber ℍ[ℝ]) :
    dualSqMag (r • ζ) = (r ^ 2) • dualSqMag ζ := by
  rw [dualSqMag_def, dualSqMag_def, quatConj_smul, smul_mul_smul_comm, sq]

/-- A dual quaternion is pure imaginary when both its primal and dual quaternion parts have
zero real part. -/
def IsPureDualQuat (ζ : DualNumber ℍ[ℝ]) : Prop := ζ.fst.re = 0 ∧ ζ.snd.re = 0

/-- Unfolding lemma for `IsPureDualQuat`. -/
theorem isPureDualQuat_def (ζ : DualNumber ℍ[ℝ]) :
    IsPureDualQuat ζ ↔ ζ.fst.re = 0 ∧ ζ.snd.re = 0 := Iff.rfl

/-- Characterization of `IsPureDualQuat` by vanishing real parts of both components. -/
@[simp, grind =]
theorem isPureDualQuat_iff (ζ : DualNumber ℍ[ℝ]) :
    IsPureDualQuat ζ ↔ ζ.fst.re = 0 ∧ ζ.snd.re = 0 := Iff.rfl

/-- A dual quaternion satisfies `quatConj ζ = -ζ` if and only if it is pure. -/
theorem quatConj_eq_neg_iff_isPureDualQuat {ζ : DualNumber ℍ[ℝ]} :
    quatConj ζ = -ζ ↔ IsPureDualQuat ζ := by
  simp [TrivSqZeroExt.ext_iff, Quaternion.star_eq_neg]

/-- A dual quaternion is a unit dual quaternion when `dualSqMag ζ = 1`. -/
def IsUnitDualQuat (ζ : DualNumber ℍ[ℝ]) : Prop := dualSqMag ζ = 1

/-- Unfolding lemma for `IsUnitDualQuat`. -/
theorem isUnitDualQuat_def (ζ : DualNumber ℍ[ℝ]) : IsUnitDualQuat ζ ↔ dualSqMag ζ = 1 := Iff.rfl

/-- Geometric characterization of unit dual quaternions: unit primal norm together with
orthogonality `⟪ζ.fst, ζ.snd⟫_ℝ = 0` in `ℍ[ℝ]`. -/
theorem isUnitDualQuat_iff_norm_and_inner {ζ : DualNumber ℍ[ℝ]} :
    IsUnitDualQuat ζ ↔ ‖ζ.fst‖ = 1 ∧ inner ℝ ζ.fst ζ.snd = 0 := by
  rw [isUnitDualQuat_def, TrivSqZeroExt.ext_iff, fst_dualSqMag, snd_dualSqMag]
  simp only [TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, ← Quaternion.coe_one,
    ← Quaternion.coe_zero, Quaternion.coe_inj, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  refine and_congr_left' ⟨fun h => ?_, fun h => by rw [h, one_pow]⟩
  nlinarith [norm_nonneg ζ.fst]

/-- Equivalence between `IsUnitDualQuat ζ` and membership of `Quaternion.dualNumberEquiv.symm ζ`
in `unitary ℍ[DualNumber ℝ]` (Study's quadric). -/
theorem isUnitDualQuat_iff_mem_unitary (ζ : DualNumber ℍ[ℝ]) :
    IsUnitDualQuat ζ ↔ Quaternion.dualNumberEquiv.symm ζ ∈ unitary ℍ[DualNumber ℝ] := by
  rw [Quaternion.mem_unitary_dualNumber_iff, Quaternion.dualNumberEquiv.apply_symm_apply,
    isUnitDualQuat_iff_norm_and_inner, Quaternion.normSq_eq_norm_mul_self, ← sq,
    Quaternion.inner_def]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  refine and_congr_left' ⟨fun h => by rw [h, one_pow], fun h => ?_⟩
  nlinarith [norm_nonneg ζ.fst]

/-- `1` is a unit dual quaternion. -/
theorem IsUnitDualQuat.one : IsUnitDualQuat 1 := by simp [IsUnitDualQuat]
/-- Unit dual quaternions are closed under multiplication. -/
theorem IsUnitDualQuat.mul {ζ₁ ζ₂ : DualNumber ℍ[ℝ]}
    (h₁ : IsUnitDualQuat ζ₁) (h₂ : IsUnitDualQuat ζ₂) : IsUnitDualQuat (ζ₁ * ζ₂) := by
  rw [isUnitDualQuat_def, dualSqMag_mul, h₁, h₂, mul_one]
/-- Right-inverse identity `ζ * quatConj ζ = 1` for unit dual quaternions. -/
theorem IsUnitDualQuat.mul_quatConj {ζ : DualNumber ℍ[ℝ]} (hζ : IsUnitDualQuat ζ) :
    ζ * quatConj ζ = 1 := hζ
/-- Left-inverse identity `quatConj ζ * ζ = 1` for unit dual quaternions. -/
theorem IsUnitDualQuat.quatConj_mul {ζ : DualNumber ℍ[ℝ]} (hζ : IsUnitDualQuat ζ) :
    quatConj ζ * ζ = 1 := (quatConj_mul_self_eq_dualSqMag ζ).trans hζ
/-- Unit dual quaternions are closed under `quatConj`. -/
theorem IsUnitDualQuat.quatConj {ζ : DualNumber ℍ[ℝ]} (hζ : IsUnitDualQuat ζ) :
    IsUnitDualQuat (Papers.arxiv_2305_02802.quatConj ζ) := by
  rwa [isUnitDualQuat_def, dualSqMag_quatConj]
/-- Unit dual quaternions are closed under `dualConj`. -/
theorem IsUnitDualQuat.dualConj {ζ : DualNumber ℍ[ℝ]} (hζ : IsUnitDualQuat ζ) :
    IsUnitDualQuat (Papers.arxiv_2305_02802.dualConj ζ) := by
  rcases isUnitDualQuat_iff_norm_and_inner.mp hζ with ⟨hn, hi⟩
  exact isUnitDualQuat_iff_norm_and_inner.mpr ⟨hn, by simp [hi]⟩
/-- Unit dual quaternions are closed under `combinedConj`. -/
theorem IsUnitDualQuat.combinedConj {ζ : DualNumber ℍ[ℝ]} (hζ : IsUnitDualQuat ζ) :
    IsUnitDualQuat (Papers.arxiv_2305_02802.combinedConj ζ) := by
  rw [combinedConj_eq_quatConj_dualConj]; exact hζ.dualConj.quatConj
/-- The primal quaternion of a unit dual quaternion is nonzero. -/
theorem IsUnitDualQuat.fst_ne_zero {ζ : DualNumber ℍ[ℝ]} (hζ : IsUnitDualQuat ζ) :
    ζ.fst ≠ 0 := by
  intro h0; have hn := (isUnitDualQuat_iff_norm_and_inner.mp hζ).1; simp [h0] at hn
/-- For any unit dual quaternion `ζ`, its multiplicative inverse `ζ⁻¹` in `DualNumber ℍ[ℝ]`
coincides with its primary conjugate `quatConj ζ`. -/
theorem IsUnitDualQuat.inv_eq_quatConj {ζ : DualNumber ℍ[ℝ]} (hζ : IsUnitDualQuat ζ) :
    ζ⁻¹ = Papers.arxiv_2305_02802.quatConj ζ := by
  calc
    ζ⁻¹ = ζ⁻¹ * (ζ * Papers.arxiv_2305_02802.quatConj ζ) := by rw [hζ.mul_quatConj, mul_one]
    _ = (ζ⁻¹ * ζ) * Papers.arxiv_2305_02802.quatConj ζ := by rw [mul_assoc]
    _ = Papers.arxiv_2305_02802.quatConj ζ := by
      rw [TrivSqZeroExt.inv_mul_cancel hζ.fst_ne_zero, one_mul]

/-! ### 3. Square Roots of `-1` and the Dual-Quaternion Exponential -/

private lemma quat_sq_eq_neg_one_iff (q : ℍ[ℝ]) :
    q ^ 2 = -1 ↔ q.re = 0 ∧ ‖q‖ = 1 := by
  constructor
  · intro hq
    have hnormSq : ‖q‖ ^ 2 = 1 := by rw [← norm_pow, hq, norm_neg, norm_one]
    have hnorm : ‖q‖ = 1 := by nlinarith [norm_nonneg q]
    have hns : Quaternion.normSq q = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hnorm, mul_one]
    refine ⟨Quaternion.sq_eq_neg_normSq.mp ?_, hnorm⟩
    rw [hns, Quaternion.coe_one, hq]
  · rintro ⟨hre, hnorm⟩
    rw [Quaternion.sq_eq_neg_normSq.mpr hre, Quaternion.normSq_eq_norm_mul_self, hnorm, mul_one,
      Quaternion.coe_one]

private lemma anticommutator_eq_neg_two_inner_of_pure {p q : ℍ[ℝ]}
    (hp : p.re = 0) (hq : q.re = 0) :
    p * q + q * p = -↑(2 * inner ℝ p q) := by
  rw [Quaternion.inner_def]; ext <;> simp [hp, hq] <;> ring

/-- Characterization of square roots of `-1` in `DualNumber ℍ[ℝ]`. -/
theorem sq_eq_neg_one_iff (μ : DualNumber ℍ[ℝ]) :
    μ ^ 2 = -1 ↔ μ.fst.re = 0 ∧ ‖μ.fst‖ = 1 ∧ μ.fst * μ.snd + μ.snd * μ.fst = 0 := by
  rw [sq, TrivSqZeroExt.ext_iff, TrivSqZeroExt.fst_mul, DualNumber.snd_mul, ← sq,
    TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_neg, TrivSqZeroExt.snd_one,
    neg_zero, quat_sq_eq_neg_one_iff, and_assoc]

/-- For a pure dual quaternion `μ`, `μ ^ 2 = -1` holds if and only if `μ` is a unit dual
quaternion. -/
theorem isPureDualQuat_sq_eq_neg_one_iff {μ : DualNumber ℍ[ℝ]} (hp : IsPureDualQuat μ) :
    μ ^ 2 = -1 ↔ IsUnitDualQuat μ := by
  rw [sq_eq_neg_one_iff, isUnitDualQuat_iff_norm_and_inner,
    anticommutator_eq_neg_two_inner_of_pure hp.1 hp.2, ← Quaternion.coe_neg, ← Quaternion.coe_zero,
    Quaternion.coe_inj]
  simp [hp.1]

/-- Every pure unit dual quaternion satisfies `μ ^ 2 = -1`. -/
theorem sq_eq_neg_one_of_pure_unit {μ : DualNumber ℍ[ℝ]}
    (hp : IsPureDualQuat μ) (hu : IsUnitDualQuat μ) : μ ^ 2 = -1 :=
  (isPureDualQuat_sq_eq_neg_one_iff hp).mpr hu

/-- Canonical non-degenerate pure unit dual-quaternion axis `i + ε j` with both primal and dual
parts nonzero. -/
def canonicalDualAxis : DualNumber ℍ[ℝ] :=
  TrivSqZeroExt.inl Quaternion.quatI + TrivSqZeroExt.inr Quaternion.quatJ

/-- Unfolding lemma for `canonicalDualAxis`. -/
theorem canonicalDualAxis_def :
    canonicalDualAxis =
      TrivSqZeroExt.inl Quaternion.quatI + TrivSqZeroExt.inr Quaternion.quatJ := by rfl
/-- Primal part of `canonicalDualAxis`. -/
@[simp] theorem fst_canonicalDualAxis : canonicalDualAxis.fst = Quaternion.quatI := by
  simp [canonicalDualAxis]
/-- Dual part of `canonicalDualAxis`. -/
@[simp] theorem snd_canonicalDualAxis : canonicalDualAxis.snd = Quaternion.quatJ := by
  simp [canonicalDualAxis]
/-- `canonicalDualAxis` is a pure dual quaternion. -/
theorem isPureDualQuat_canonicalDualAxis : IsPureDualQuat canonicalDualAxis := by
  simp [canonicalDualAxis]
/-- `canonicalDualAxis` is a unit dual quaternion. -/
theorem isUnitDualQuat_canonicalDualAxis : IsUnitDualQuat canonicalDualAxis := by
  rw [isUnitDualQuat_iff_norm_and_inner]; simp [Quaternion.inner_def]
/-- `canonicalDualAxis` squares to `-1`. -/
theorem canonicalDualAxis_sq : canonicalDualAxis ^ 2 = -1 :=
  sq_eq_neg_one_of_pure_unit isPureDualQuat_canonicalDualAxis isUnitDualQuat_canonicalDualAxis
/-- The primal part of `canonicalDualAxis` is nonzero. -/
theorem fst_canonicalDualAxis_ne_zero : canonicalDualAxis.fst ≠ 0 := by
  intro h; have h1 : (canonicalDualAxis.fst).imI = 0 := by rw [h]; rfl
  simp at h1
/-- The dual part of `canonicalDualAxis` is nonzero. -/
theorem snd_canonicalDualAxis_ne_zero : canonicalDualAxis.snd ≠ 0 := by
  intro h; have h1 : (canonicalDualAxis.snd).imJ = 0 := by rw [h]; rfl
  simp at h1

/-- `ℝ`-algebra embedding `ℂ →ₐ[ℝ] DualNumber ℍ[ℝ]` generated by a dual-quaternion square root
`μ` of `-1`, sending `z ↦ z.re • 1 + z.im • μ`. -/
def complexToDualQuat (μ : DualNumber ℍ[ℝ]) (hμ : μ ^ 2 = -1) : ℂ →ₐ[ℝ] DualNumber ℍ[ℝ] where
  toFun z := z.re • 1 + z.im • μ
  map_one' := by simp
  map_zero' := by simp
  map_add' z w := by simp only [Complex.add_re, Complex.add_im, add_smul]; abel
  map_mul' z w := by
    have hμ' : μ * μ = -1 := by simpa [sq] using hμ
    simp only [Complex.mul_re, Complex.mul_im, add_mul, mul_add, smul_mul_smul_comm, one_mul,
      mul_one, hμ', smul_neg, sub_smul, add_smul]
    abel
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

/-- Explicit formula for `complexToDualQuat`. -/
theorem complexToDualQuat_def (μ : DualNumber ℍ[ℝ]) (hμ : μ ^ 2 = -1) (z : ℂ) :
    complexToDualQuat μ hμ z = z.re • 1 + z.im • μ := by rfl

/-- Evaluation of `complexToDualQuat` on a complex number `z`. -/
@[grind =]
theorem complexToDualQuat_apply (μ : DualNumber ℍ[ℝ]) (hμ : μ ^ 2 = -1) (z : ℂ) :
    complexToDualQuat μ hμ z = z.re • 1 + z.im • μ := by rfl

/-- `complexToDualQuat` sends a real scalar `r : ℂ` to `algebraMap ℝ (DualNumber ℍ[ℝ]) r`. -/
theorem complexToDualQuat_ofReal (μ : DualNumber ℍ[ℝ]) (hμ : μ ^ 2 = -1) (r : ℝ) :
    complexToDualQuat μ hμ (r : ℂ) = algebraMap ℝ (DualNumber ℍ[ℝ]) r := by
  rw [complexToDualQuat_def]; simp [Algebra.algebraMap_eq_smul_one]

/-- `complexToDualQuat` sends the complex imaginary unit `Complex.I` to `μ`. -/
@[simp]
theorem complexToDualQuat_I (μ : DualNumber ℍ[ℝ]) (hμ : μ ^ 2 = -1) :
    complexToDualQuat μ hμ Complex.I = μ := by
  rw [complexToDualQuat_def]; simp

/-- Continuity of the slice algebra homomorphism `complexToDualQuat μ hμ`. -/
theorem continuous_complexToDualQuat (μ : DualNumber ℍ[ℝ]) (hμ : μ ^ 2 = -1) :
    Continuous (complexToDualQuat μ hμ) :=
  (Complex.continuous_re.smul continuous_const).add (Complex.continuous_im.smul continuous_const)

/-- `complexToDualQuat μ hμ` intertwines `Complex.exp` with `NormedSpace.exp` on
`DualNumber ℍ[ℝ]`. -/
theorem map_exp_complexToDualQuat (μ : DualNumber ℍ[ℝ]) (hμ : μ ^ 2 = -1) (z : ℂ) :
    NormedSpace.exp (complexToDualQuat μ hμ z) = complexToDualQuat μ hμ (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  refine (NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (complexToDualQuat μ hμ)
    (continuous_complexToDualQuat μ hμ) z ?_).symm
  rw [NormedSpace.expSeries_radius_eq_top ℝ ℂ]
  exact edist_lt_top z 0

/-- Euler's formula in `DualNumber ℍ[ℝ]` along any axis `μ` satisfying `μ ^ 2 = -1`. -/
theorem exp_smul_of_sq_eq_neg_one {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1) (θ : ℝ) :
    NormedSpace.exp (θ • μ) =
      algebraMap ℝ (DualNumber ℍ[ℝ]) (Real.cos θ) + Real.sin θ • μ := by
  have hθ : θ • μ = complexToDualQuat μ hμ ((θ : ℂ) * Complex.I) := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hθ, map_exp_complexToDualQuat, Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, Algebra.algebraMap_eq_smul_one]

/-- Angle-addition law for `NormedSpace.exp` along any square root `μ` of `-1` in
`DualNumber ℍ[ℝ]`. -/
theorem exp_add_smul_of_sq_eq_neg_one {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1) (α β : ℝ) :
    NormedSpace.exp ((α + β) • μ) = NormedSpace.exp (α • μ) * NormedSpace.exp (β • μ) := by
  have h : ∀ t : ℝ, t • μ = complexToDualQuat μ hμ ((t : ℂ) * Complex.I) := fun t => by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [h (α + β), h α, h β, map_exp_complexToDualQuat, map_exp_complexToDualQuat,
    map_exp_complexToDualQuat, Complex.ofReal_add, add_mul, Complex.exp_add, map_mul]

/-- Primary conjugation of `exp (θ • μ)` negates the angle when `μ` is pure and unit. -/
theorem quatConj_exp_smul_of_pure_unit {μ : DualNumber ℍ[ℝ]}
    (hp : IsPureDualQuat μ) (hu : IsUnitDualQuat μ) (θ : ℝ) :
    quatConj (NormedSpace.exp (θ • μ)) = NormedSpace.exp ((-θ) • μ) := by
  have hμ : μ ^ 2 = -1 := sq_eq_neg_one_of_pure_unit hp hu
  rw [exp_smul_of_sq_eq_neg_one hμ θ, exp_smul_of_sq_eq_neg_one hμ (-θ), Real.cos_neg,
    Real.sin_neg, Algebra.algebraMap_eq_smul_one, quatConj_add, quatConj_smul, quatConj_one,
    quatConj_smul, quatConj_eq_neg_iff_isPureDualQuat.mpr hp, smul_neg, neg_smul]

/-- For a pure unit dual quaternion `μ`, `exp (θ • μ)` is a unit dual quaternion for every
`θ : ℝ`. -/
theorem isUnitDualQuat_exp_smul_of_pure_unit {μ : DualNumber ℍ[ℝ]}
    (hp : IsPureDualQuat μ) (hu : IsUnitDualQuat μ) (θ : ℝ) :
    IsUnitDualQuat (NormedSpace.exp (θ • μ)) := by
  have hμ : μ ^ 2 = -1 := sq_eq_neg_one_of_pure_unit hp hu
  rw [isUnitDualQuat_def, dualSqMag_def, quatConj_exp_smul_of_pure_unit hp hu θ,
    ← exp_add_smul_of_sq_eq_neg_one hμ θ (-θ), add_neg_cancel, zero_smul, NormedSpace.exp_zero]

/-- Multiplicative factorization of `NormedSpace.exp ζ` for any dual quaternion `ζ` whose primal
and dual parts commute, via `NormedSpace.exp_add_of_commute` and `TrivSqZeroExt.exp_inr`. -/
theorem exp_dualQuat_of_commute {ζ : DualNumber ℍ[ℝ]} (hcomm : Commute ζ.fst ζ.snd) :
    NormedSpace.exp ζ =
      TrivSqZeroExt.inl (NormedSpace.exp ζ.fst) * (1 + TrivSqZeroExt.inr ζ.snd) := by
  let : NormedAlgebra ℚ (DualNumber ℍ[ℝ]) := .restrictScalars ℚ ℝ (DualNumber ℍ[ℝ])
  have hζ : ζ = TrivSqZeroExt.inl ζ.fst + TrivSqZeroExt.inr ζ.snd := by ext1 <;> simp
  have hcomm' : Commute (TrivSqZeroExt.inl ζ.fst : DualNumber ℍ[ℝ]) (TrivSqZeroExt.inr ζ.snd) := by
    rw [commute_iff_eq]; ext1
    · simp
    · simp [hcomm.eq]
  have hinl : NormedSpace.exp (TrivSqZeroExt.inl ζ.fst : DualNumber ℍ[ℝ]) =
      TrivSqZeroExt.inl (NormedSpace.exp ζ.fst) := by
    refine (NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ)
      (TrivSqZeroExt.inlAlgHom ℝ ℍ[ℝ] ℍ[ℝ]) TrivSqZeroExt.continuous_inl ζ.fst ?_).symm
    rw [NormedSpace.expSeries_radius_eq_top ℝ ℍ[ℝ]]
    exact edist_lt_top ζ.fst 0
  conv_lhs => rw [hζ]
  rw [NormedSpace.exp_add_of_commute hcomm', hinl, TrivSqZeroExt.exp_inr]

/-- Half-angle dual-quaternion screw generator `((θ + ε d) / 2) * μ`. -/
def screwTwist (θ d : ℝ) (μ : DualNumber ℍ[ℝ]) : DualNumber ℍ[ℝ] :=
  (1 / 2 : ℝ) • ((TrivSqZeroExt.inl (θ : ℍ[ℝ]) + TrivSqZeroExt.inr (d : ℍ[ℝ])) * μ)

/-- Unfolding lemma for `screwTwist`. -/
theorem screwTwist_def (θ d : ℝ) (μ : DualNumber ℍ[ℝ]) :
    screwTwist θ d μ =
      (1 / 2 : ℝ) • ((TrivSqZeroExt.inl (θ : ℍ[ℝ]) + TrivSqZeroExt.inr (d : ℍ[ℝ])) * μ) := by rfl

/-- Decomposition of `screwTwist θ d μ` into commuting rotational and pure-dual parts. -/
theorem screwTwist_eq_add_inr (θ d : ℝ) (μ : DualNumber ℍ[ℝ]) :
    screwTwist θ d μ = (θ / 2) • μ + TrivSqZeroExt.inr ((d / 2) • μ.fst) := by
  ext1 <;> simp [screwTwist, Quaternion.coe_mul_eq_smul, smul_smul, div_eq_inv_mul]

/-- Multiplicative factorization of `exp (screwTwist θ d μ)` via `NormedSpace.exp_add_of_commute`
and `TrivSqZeroExt.exp_inr`. -/
theorem exp_screwTwist_eq_mul (θ d : ℝ) (μ : DualNumber ℍ[ℝ]) :
    NormedSpace.exp (screwTwist θ d μ) =
      NormedSpace.exp ((θ / 2) • μ) * (1 + TrivSqZeroExt.inr ((d / 2) • μ.fst)) := by
  let : NormedAlgebra ℚ (DualNumber ℍ[ℝ]) := .restrictScalars ℚ ℝ (DualNumber ℍ[ℝ])
  have hcomm : Commute ((θ / 2) • μ) (TrivSqZeroExt.inr ((d / 2) • μ.fst)) := by
    rw [commute_iff_eq]; ext1
    · simp
    · simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm]
  rw [screwTwist_eq_add_inr, NormedSpace.exp_add_of_commute hcomm, TrivSqZeroExt.exp_inr]

/-- Closed-form Mozzi–Chasles screw exponential for any dual-quaternion axis `μ` with
`μ ^ 2 = -1`. -/
theorem exp_screwTwist {μ : DualNumber ℍ[ℝ]} (hμ : μ ^ 2 = -1) (θ d : ℝ) :
    NormedSpace.exp (screwTwist θ d μ) =
      (TrivSqZeroExt.inl (Real.cos (θ / 2) : ℍ[ℝ]) -
        TrivSqZeroExt.inr (↑(d / 2 * Real.sin (θ / 2)) : ℍ[ℝ])) +
      (TrivSqZeroExt.inl (Real.sin (θ / 2) : ℍ[ℝ]) +
        TrivSqZeroExt.inr (↑(d / 2 * Real.cos (θ / 2)) : ℍ[ℝ])) * μ := by
  have hfst_sq : μ.fst * μ.fst = -1 := by
    have h := (sq_eq_neg_one_iff μ).mp hμ
    simpa [sq] using (quat_sq_eq_neg_one_iff μ.fst).mpr ⟨h.1, h.2.1⟩
  have halg : algebraMap ℝ (DualNumber ℍ[ℝ]) (Real.cos (θ / 2)) =
      TrivSqZeroExt.inl (Real.cos (θ / 2) : ℍ[ℝ]) := rfl
  rw [exp_screwTwist_eq_mul, exp_smul_of_sq_eq_neg_one hμ (θ / 2), halg]
  ext1
  · ext <;> simp [Quaternion.coe_mul_eq_smul]
  · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one,
      TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul, add_zero, zero_add, zero_sub, mul_one]
    have hlhs : ((Real.cos (θ / 2) : ℍ[ℝ]) + Real.sin (θ / 2) • μ.fst) * ((d / 2) • μ.fst) =
        -(↑(d / 2 * Real.sin (θ / 2)) : ℍ[ℝ]) + (d / 2 * Real.cos (θ / 2)) • μ.fst := by
      rw [add_mul, Quaternion.coe_mul_eq_smul, smul_smul, mul_comm (Real.cos (θ / 2)) (d / 2),
        smul_mul_smul_comm, mul_comm (Real.sin (θ / 2)) (d / 2), hfst_sq, smul_neg,
        ← Quaternion.coe_one, ← Quaternion.coe_smul, smul_eq_mul, mul_one, add_comm]
    rw [hlhs, Quaternion.coe_mul_eq_smul, Quaternion.coe_mul_eq_smul]
    abel

/-- For any pure unit dual-quaternion axis `μ`, `exp (screwTwist θ d μ)` is a unit dual
quaternion. -/
theorem isUnitDualQuat_exp_screwTwist {μ : DualNumber ℍ[ℝ]}
    (hp : IsPureDualQuat μ) (hu : IsUnitDualQuat μ) (θ d : ℝ) :
    IsUnitDualQuat (NormedSpace.exp (screwTwist θ d μ)) := by
  rw [exp_screwTwist_eq_mul]
  refine (isUnitDualQuat_exp_smul_of_pure_unit hp hu (θ / 2)).mul ?_
  rw [isUnitDualQuat_iff_norm_and_inner]
  simp [Quaternion.inner_def, hp.1]

end Papers.arxiv_2305_02802
