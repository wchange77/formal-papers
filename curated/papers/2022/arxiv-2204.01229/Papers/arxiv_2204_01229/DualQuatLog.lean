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

public import Papers.arxiv_2204_01229.DualQuatOrder
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Dual Quaternion Exponential, Principal Screw Logarithm, and Eq. `(\ref{lnudq})` Analysis

This module develops the exponential map and principal screw logarithm on dual quaternions
`ℍ[ℝ[ε]]`, and formalizes the source discrepancy showing that the body-frame logarithm formula
`(\ref{lnudq})` in Qi, Wang, and Luo (`arXiv:2204.01229`, line 267) does not satisfy
`\ln(\hat q^{-1}) = -\ln(\hat q)` in general:

1. **Dual quaternion exponential `dualQuatExp`**: closed-form exponential of any imaginary dual
   quaternion `w = w₀ + ε w₁`, landing in `unitary ℍ[ℝ[ε]]` (`dualQuatExp_isUnitDualQuat`),
   recovering the axis–angle quaternion formula `(\ref{uq})` (`dualQuatExp_axisAngle`), and
   satisfying `dualQuatExp (-w) = star (dualQuatExp w)`.
2. **Principal screw logarithm `dualQuatPrincipalLog`**: inverse of `dualQuatExp` on unit dual
   quaternions with `qPrimal q ≠ -1` (`dualQuatExp_principalLog`), unconditionally satisfying
   `dualQuatPrincipalLog (star q) = -dualQuatPrincipalLog q` (`dualQuatPrincipalLog_star_eq_neg`),
   failing additivity `ln(p q) ≠ ln p + ln q` in general (`dualQuatPrincipalLog_not_additive`),
   and agreeing with eq. `(\ref{lnudq})` whenever translation is parallel to the screw axis
   (`dualQuatPrincipalLog_eq_dualQuatLog_of_parallel`).
3. **Eq. `(\ref{lnudq})` inversion discrepancy (`erratum_eq9_log_not_skew`)**: explicit rigid
   motion `q̂ = q + (1/2) ε q p^b` with `90°` rotation about the `z`-axis and `p^b = (1, 0, 0)`
   where `dualQuatLog` of `q̂⁻¹ = q̂^*` disagrees with `-dualQuatLog` of `q̂`.

## Source correspondence

- `main.tex`, Section 2.1 (`\eqref{uq}` and `\eqref{lnuq}`,
  lines 147–155), Section 2.3 (`\eqref{lnudq}`, line 267), and Section 3
  (Theorem `\ref{dqmhermitian}`, lines 416–420).

## Source discrepancies

See `Papers/arxiv-2204.01229/README.md` (`## Formalization Notes`) for the eq. `(\ref{lnudq})`
logarithm inversion and unit-logarithm discrepancies (`erratum_eq9_log_not_skew`,
`erratum_eq9_log_not_unitDualQuat`).
-/

public section

namespace Papers.arxiv_2204_01229

open DualNumber TrivSqZeroExt
open scoped Quaternion Matrix RealInnerProductSpace DualNumber.Order

section QuatHelpers

private lemma quat_im_neg (a : ℍ[ℝ]) : (-a).im = -a.im := by
  ext <;> simp

private lemma quat_im_star (a : ℍ[ℝ]) : (star a).im = -a.im := by
  ext <;> simp

private lemma quat_im_smul (r : ℝ) (a : ℍ[ℝ]) : (r • a).im = r • a.im := by
  ext <;> simp

private lemma quat_im_add (a b : ℍ[ℝ]) : (a + b).im = a.im + b.im := by
  ext <;> simp

private lemma quat_re_add_im (a : ℍ[ℝ]) : (a.re : ℍ[ℝ]) + a.im = a := by
  ext <;> simp

private lemma quat_im_of_re_eq_zero {a : ℍ[ℝ]} (ha : a.re = 0) : a.im = a := by
  ext <;> simp [ha]

private lemma quat_im_ofVec (v : EuclideanSpace ℝ (Fin 3)) :
    (Quaternion.ofVec v).im = Quaternion.ofVec v := by
  ext <;> simp

private lemma quat_ofVec_neg (v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.ofVec (-v) = -Quaternion.ofVec v := by
  rw [← neg_one_smul ℝ v, Quaternion.ofVec_smul, neg_one_smul]

private lemma quat_inner_eq (a b : ℍ[ℝ]) :
    inner ℝ a b = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  rw [Quaternion.inner_def]
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  ring

private lemma quat_norm_sq_eq (a : ℍ[ℝ]) :
    ‖a‖ ^ 2 = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, quat_inner_eq]
  ring

private lemma quat_norm_sq_eq_re_sq_add_norm_im_sq (a : ℍ[ℝ]) :
    ‖a‖ ^ 2 = a.re ^ 2 + ‖a.im‖ ^ 2 := by
  rw [quat_norm_sq_eq, quat_norm_sq_eq]
  simp
  ring

private lemma quat_inner_eq_re_mul_add_inner_im (a b : ℍ[ℝ]) :
    inner ℝ a b = a.re * b.re + inner ℝ a.im b.im := by
  rw [quat_inner_eq, quat_inner_eq]
  simp
  ring

private lemma quat_mul_star_add_eq_two_inner (p d : ℍ[ℝ]) :
    p * star d + d * star p = ((2 * inner ℝ p d : ℝ) : ℍ[ℝ]) := by
  rw [quat_inner_eq]
  ext <;> simp <;> ring

private lemma quat_norm_ofVec (v : EuclideanSpace ℝ (Fin 3)) :
    ‖Quaternion.ofVec v‖ = ‖v‖ := by
  have hsq : ‖Quaternion.ofVec v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [quat_norm_sq_eq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp [Quaternion.ofVec_def, Quaternion.mkVec_def]
  nlinarith [norm_nonneg (Quaternion.ofVec v), norm_nonneg v]

end QuatHelpers

section DualQuatExpAndLog

/-- Classical decidable equality on real quaternions scoped to `DualQuatExpAndLog`. -/
noncomputable local instance instDecidableEqQuat : DecidableEq ℍ[ℝ] :=
  Classical.typeDecidableEq ℍ[ℝ]

/-- Exponential `exp(ŵ)` of a dual quaternion `ŵ` acting on its imaginary part `w₀ + ε w₁`,
returning a unit dual quaternion in `unitary ℍ[ℝ[ε]]`. -/
noncomputable def dualQuatExp (w : ℍ[ℝ[ε]]) : ℍ[ℝ[ε]] :=
  let w₀ := (qPrimal w).im
  let w₁ := (qDual w).im
  if w₀ = 0 then
    dqMk 1 w₁
  else
    let α := ‖w₀‖
    let u := α⁻¹ • w₀
    let β := inner ℝ w₁ u
    let w₁_perp := w₁ - β • u
    dqMk ((Real.cos α : ℍ[ℝ]) + Real.sin α • u)
      ((-(Real.sin α * β) : ℍ[ℝ]) + (Real.cos α * β) • u + (Real.sin α / α) • w₁_perp)

/-- Unapplied definitional equality for `dualQuatExp`. -/
theorem dualQuatExp_def :
    dualQuatExp = fun w : ℍ[ℝ[ε]] ↦
      let w₀ := (qPrimal w).im
      let w₁ := (qDual w).im
      if w₀ = 0 then
        dqMk 1 w₁
      else
        let α := ‖w₀‖
        let u := α⁻¹ • w₀
        let β := inner ℝ w₁ u
        let w₁_perp := w₁ - β • u
        dqMk ((Real.cos α : ℍ[ℝ]) + Real.sin α • u)
          ((-(Real.sin α * β) : ℍ[ℝ]) + (Real.cos α * β) • u +
            (Real.sin α / α) • w₁_perp) := by
  unfold dualQuatExp
  rfl

@[simp] theorem dualQuatExp_of_im_eq_zero {w : ℍ[ℝ[ε]]} (hw : (qPrimal w).im = 0) :
    dualQuatExp w = dqMk 1 (qDual w).im := by
  rw [dualQuatExp]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hw h

@[simp] theorem dualQuatExp_of_im_ne_zero {w : ℍ[ℝ[ε]]} (hw : (qPrimal w).im ≠ 0) :
    dualQuatExp w =
      let α := ‖(qPrimal w).im‖
      let u := α⁻¹ • (qPrimal w).im
      let β := inner ℝ (qDual w).im u
      let w₁_perp := (qDual w).im - β • u
      dqMk ((Real.cos α : ℍ[ℝ]) + Real.sin α • u)
        ((-(Real.sin α * β) : ℍ[ℝ]) + (Real.cos α * β) • u +
          (Real.sin α / α) • w₁_perp) := by
  rw [dualQuatExp]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hw

@[simp] theorem dualQuatExp_zero : dualQuatExp 0 = 1 := by
  have h0 : (qPrimal (0 : ℍ[ℝ[ε]])).im = 0 := by ext <;> simp
  have h1 : (qDual (0 : ℍ[ℝ[ε]])).im = 0 := by ext <;> simp
  rw [dualQuatExp_of_im_eq_zero h0, h1]
  apply dqExt <;> simp

/-- For every `w : ℍ[ℝ[ε]]`, `dualQuatExp w` is a unit dual quaternion. -/
theorem dualQuatExp_isUnitDualQuat (w : ℍ[ℝ[ε]]) : isUnitDualQuat (dualQuatExp w) := by
  rw [isUnitDualQuat_iff_norm_and_orth]
  by_cases hw₀ : (qPrimal w).im = 0
  · simp only [dualQuatExp_of_im_eq_zero hw₀, qPrimal_dqMk, qDual_dqMk, norm_one, one_mul,
      mul_one, star_one, true_and]
    rw [Quaternion.star_im]
    exact neg_add_cancel _
  · rw [dualQuatExp_of_im_ne_zero hw₀]
    dsimp only
    set w₀ := (qPrimal w).im
    set w₁ := (qDual w).im
    set α := ‖w₀‖
    set u := α⁻¹ • w₀
    set β := inner ℝ w₁ u
    set w₁_perp := w₁ - β • u
    have hα_pos : 0 < α := norm_pos_iff.mpr hw₀
    have hu_re : u.re = 0 := by simp [u, w₀]
    have hu_im : u.im = u := quat_im_of_re_eq_zero hu_re
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le),
        inv_mul_cancel₀ hα_pos.ne']
    have hu_sq : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    set p' : ℍ[ℝ] := (Real.cos α : ℍ[ℝ]) + Real.sin α • u
    set d' : ℍ[ℝ] :=
      (-(Real.sin α * β) : ℍ[ℝ]) + (Real.cos α * β) • u + (Real.sin α / α) • w₁_perp
    have hp'_re : p'.re = Real.cos α := by simp [p', hu_re]
    have hp'_im : p'.im = Real.sin α • u := by
      rw [quat_im_add, Quaternion.im_coe, zero_add, quat_im_smul, hu_im]
    have hp'_norm : ‖p'‖ = 1 := by
      have hsq : ‖p'‖ ^ 2 = 1 := by
        rw [quat_norm_sq_eq_re_sq_add_norm_im_sq, hp'_re, hp'_im, norm_smul, Real.norm_eq_abs,
          hu_norm, mul_one, sq_abs]
        exact Real.cos_sq_add_sin_sq α
      nlinarith [norm_nonneg p']
    simp only [qPrimal_dqMk, qDual_dqMk]
    refine ⟨hp'_norm, ?_⟩
    rw [quat_mul_star_add_eq_two_inner]
    have hd'_re : d'.re = -(Real.sin α * β) := by
      have hw₁p_re : w₁_perp.re = 0 := by simp [w₁_perp, w₁, hu_re]
      simp [d', hu_re, hw₁p_re]
    have hd'_im : d'.im = (Real.cos α * β) • u + (Real.sin α / α) • w₁_perp := by
      have hw₁p_re : w₁_perp.re = 0 := by simp [w₁_perp, w₁, hu_re]
      have hw₁p_im : w₁_perp.im = w₁_perp := quat_im_of_re_eq_zero hw₁p_re
      have hcoe_im : ((-(Real.sin α * β) : ℝ) : ℍ[ℝ]).im = 0 := Quaternion.im_coe _
      rw [show d' = ((-(Real.sin α * β) : ℝ) : ℍ[ℝ]) + (Real.cos α * β) • u +
          (Real.sin α / α) • w₁_perp by push_cast; rfl,
        quat_im_add, quat_im_add, hcoe_im, zero_add]
      rw [quat_im_smul (Real.cos α * β) u, hu_im,
        quat_im_smul (Real.sin α / α) w₁_perp, hw₁p_im]
    have hu_perp : inner ℝ u w₁_perp = 0 := by
      simp only [w₁_perp, inner_sub_right, inner_smul_right, hu_sq, mul_one]
      rw [real_inner_comm]
      exact sub_self β
    have hi1 : inner ℝ (Real.sin α • u) ((Real.cos α * β) • u) =
        Real.sin α * (Real.cos α * β) := by
      rw [inner_smul_left, inner_smul_right, hu_sq]
      simp
    have hi2 : inner ℝ (Real.sin α • u) ((Real.sin α / α) • w₁_perp) = 0 := by
      rw [inner_smul_left, inner_smul_right, hu_perp, mul_zero, mul_zero]
    have hinner : inner ℝ p' d' = 0 := by
      rw [quat_inner_eq_re_mul_add_inner_im, hp'_re, hd'_re, hp'_im, hd'_im,
        inner_add_right, hi1, hi2]
      ring
    rw [hinner, mul_zero]
    simp

/-- Negating the argument of `dualQuatExp` conjugates the resulting unit dual quaternion. -/
theorem dualQuatExp_neg_eq_star (w : ℍ[ℝ[ε]]) :
    dualQuatExp (-w) = star (dualQuatExp w) := by
  have hw₀_neg : (qPrimal (-w)).im = -(qPrimal w).im := by
    rw [qPrimal_neg, quat_im_neg]
  have hw₁_neg : (qDual (-w)).im = -(qDual w).im := by
    rw [qDual_neg, quat_im_neg]
  by_cases hw₀ : (qPrimal w).im = 0
  · have hneg0 : (qPrimal (-w)).im = 0 := by simp [hw₀]
    rw [dualQuatExp_of_im_eq_zero hneg0, dualQuatExp_of_im_eq_zero hw₀, hw₁_neg]
    apply dqExt
    · simp
    · simp only [qDual_dqMk, qDual_star]
      exact (Quaternion.star_im (qDual w)).symm
  · have hneg0 : (qPrimal (-w)).im ≠ 0 := by rw [hw₀_neg]; exact neg_ne_zero.mpr hw₀
    rw [dualQuatExp_of_im_ne_zero hneg0, dualQuatExp_of_im_ne_zero hw₀]
    dsimp only
    rw [hw₀_neg, hw₁_neg]
    set w₀ := (qPrimal w).im
    set w₁ := (qDual w).im
    set α := ‖w₀‖
    set u := α⁻¹ • w₀
    set β := inner ℝ w₁ u
    set w₁_perp := w₁ - β • u
    have hα : ‖-w₀‖ = α := norm_neg w₀
    have hu : ‖-w₀‖⁻¹ • (-w₀) = -u := by rw [hα, smul_neg]
    have hβ : inner ℝ (-w₁) (‖-w₀‖⁻¹ • (-w₀)) = β := by
      rw [hu, inner_neg_neg]
    have hw₁p : -w₁ - inner ℝ (-w₁) (‖-w₀‖⁻¹ • (-w₀)) • (‖-w₀‖⁻¹ • (-w₀)) = -w₁_perp := by
      rw [hβ, hu]
      simp only [w₁_perp, smul_neg]
      abel
    rw [hw₁p, hβ, hu, hα]
    have hu_re : u.re = 0 := by simp [u, w₀]
    have hw₁p_re : w₁_perp.re = 0 := by simp [w₁_perp, w₁, hu_re]
    apply dqExt
    · simp only [qPrimal_dqMk, qPrimal_star, star_add, Quaternion.star_coe,
        QuaternionAlgebra.star_smul, QuaternionAlgebra.star_eq_neg_of_re_eq_zero hu_re,
        smul_neg]
    · simp only [qDual_dqMk, qDual_star, ← Quaternion.coe_mul, ← Quaternion.coe_neg, star_add,
        Quaternion.star_coe, QuaternionAlgebra.star_smul,
        QuaternionAlgebra.star_eq_neg_of_re_eq_zero hu_re,
        QuaternionAlgebra.star_eq_neg_of_re_eq_zero hw₁p_re, smul_neg]

/-- Exponential recovery of the axis–angle rotation quaternion
(`main.tex`, eq. `(\ref{uq})`, line 148): for any unit axis
`x : EuclideanSpace ℝ (Fin 3)` and angle `theta`,
`dualQuatExp (ofQuat ((theta / 2) • Quaternion.ofVec x))` equals
`ofQuat (Quaternion.axisAngleQuat x (theta / 2))`. -/
theorem dualQuatExp_axisAngle {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) (theta : ℝ) :
    dualQuatExp (ofQuat ((theta / 2) • Quaternion.ofVec x)) =
      ofQuat (Quaternion.axisAngleQuat x (theta / 2)) := by
  by_cases htheta : theta = 0
  · subst htheta
    have h0 : (qPrimal (ofQuat (((0 : ℝ) / 2) • Quaternion.ofVec x))).im = 0 := by
      ext <;> simp
    have h1 : (qDual (ofQuat (((0 : ℝ) / 2) • Quaternion.ofVec x))).im = 0 := by
      ext <;> simp
    rw [dualQuatExp_of_im_eq_zero h0, h1, zero_div, Quaternion.axisAngleQuat_zero]
    apply dqExt <;> simp
  · set w₀ : ℍ[ℝ] := (theta / 2) • Quaternion.ofVec x
    have hw₀_re : w₀.re = 0 := by simp [w₀]
    have hw₀_im : (qPrimal (ofQuat w₀)).im = w₀ := by
      rw [qPrimal_ofQuat]
      exact quat_im_of_re_eq_zero hw₀_re
    have hofVec_ne : Quaternion.ofVec x ≠ 0 := by
      intro h0
      have hn := quat_norm_ofVec x
      rw [h0, norm_zero, hx] at hn
      exact zero_ne_one hn
    have hw₀_ne : (qPrimal (ofQuat w₀)).im ≠ 0 := by
      rw [hw₀_im]
      exact smul_ne_zero (div_ne_zero htheta two_ne_zero) hofVec_ne
    rw [dualQuatExp_of_im_ne_zero hw₀_ne]
    dsimp only
    have hd_im : (qDual (ofQuat w₀)).im = 0 := by ext <;> simp
    rw [hw₀_im, hd_im]
    set α := ‖w₀‖
    have hα : α = |theta / 2| := by
      rw [show α = ‖(theta / 2) • Quaternion.ofVec x‖ from rfl, norm_smul, Real.norm_eq_abs,
        quat_norm_ofVec x, hx, mul_one]
    have hsin_u : Real.sin α • (α⁻¹ • w₀) = Real.sin (theta / 2) • Quaternion.ofVec x := by
      rw [hα, show w₀ = (theta / 2) • Quaternion.ofVec x from rfl, smul_smul, smul_smul]
      congr 1
      rcases lt_or_gt_of_ne htheta with hneg | hpos
      · have hhalf : theta / 2 < 0 := by linarith
        rw [abs_of_neg hhalf, Real.sin_neg, inv_neg, mul_neg, ← neg_mul, neg_neg, mul_assoc,
          inv_mul_cancel₀ hhalf.ne, mul_one]
      · have hhalf : 0 < theta / 2 := by linarith
        rw [abs_of_pos hhalf, mul_assoc, inv_mul_cancel₀ hhalf.ne', mul_one]
    have hcos : Real.cos α = Real.cos (theta / 2) := by
      rw [hα, Real.cos_abs]
    apply dqExt
    · simp only [qPrimal_dqMk, qPrimal_ofQuat, hcos, hsin_u, Quaternion.axisAngleQuat_def,
        ← Quaternion.ofVec_smul]
      ext <;> simp [Quaternion.mkVec_def, Quaternion.ofVec_def]
    · simp only [qDual_dqMk, qDual_ofQuat, inner_zero_left, mul_zero, neg_zero,
        Quaternion.coe_zero, zero_smul, add_zero, sub_zero, smul_zero]

/-- Principal screw logarithm `ln q̂` of a dual quaternion `q̂ = p + ε d`, inverse to `dualQuatExp`
on unit dual quaternions with `qPrimal q ≠ -1`. -/
noncomputable def dualQuatPrincipalLog (q : ℍ[ℝ[ε]]) : ℍ[ℝ[ε]] :=
  let p := qPrimal q
  let d := qDual q
  let v := p.im
  if v = 0 then
    dqMk 0 d.im
  else
    let α := Real.arccos p.re
    let nv := ‖v‖
    let w₀ := (α / nv) • v
    let w₁ := ((-d.re / nv ^ 2) + (α * p.re * d.re / nv ^ 3)) • v + (α / nv) • d.im
    dqMk w₀ w₁

/-- Unapplied definitional equality for `dualQuatPrincipalLog`. -/
theorem dualQuatPrincipalLog_def :
    dualQuatPrincipalLog = fun q : ℍ[ℝ[ε]] ↦
      let p := qPrimal q
      let d := qDual q
      let v := p.im
      if v = 0 then
        dqMk 0 d.im
      else
        let α := Real.arccos p.re
        let nv := ‖v‖
        let w₀ := (α / nv) • v
        let w₁ := ((-d.re / nv ^ 2) + (α * p.re * d.re / nv ^ 3)) • v + (α / nv) • d.im
        dqMk w₀ w₁ := by
  unfold dualQuatPrincipalLog
  rfl

@[simp] theorem dualQuatPrincipalLog_of_im_eq_zero {q : ℍ[ℝ[ε]]}
    (hq : (qPrimal q).im = 0) :
    dualQuatPrincipalLog q = dqMk 0 (qDual q).im := by
  rw [dualQuatPrincipalLog]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hq h

@[simp] theorem dualQuatPrincipalLog_of_im_ne_zero {q : ℍ[ℝ[ε]]}
    (hq : (qPrimal q).im ≠ 0) :
    dualQuatPrincipalLog q =
      let p := qPrimal q
      let d := qDual q
      let α := Real.arccos p.re
      let nv := ‖p.im‖
      let w₀ := (α / nv) • p.im
      let w₁ := ((-d.re / nv ^ 2) + (α * p.re * d.re / nv ^ 3)) • p.im + (α / nv) • d.im
      dqMk w₀ w₁ := by
  rw [dualQuatPrincipalLog]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hq

/-- For every `q : ℍ[ℝ[ε]]`, `dualQuatPrincipalLog q` is an imaginary dual quaternion. -/
theorem dualQuatPrincipalLog_isImagDualQuat (q : ℍ[ℝ[ε]]) :
    isImagDualQuat (dualQuatPrincipalLog q) := by
  rw [isImagDualQuat_def]
  by_cases hv : (qPrimal q).im = 0
  · simp [hv]
  · simp [hv]

@[simp] theorem dualQuatPrincipalLog_one : dualQuatPrincipalLog 1 = 0 := by
  have h1 : (qPrimal (1 : ℍ[ℝ[ε]])).im = 0 := by ext <;> simp
  have h2 : (qDual (1 : ℍ[ℝ[ε]])).im = 0 := by ext <;> simp
  rw [dualQuatPrincipalLog_of_im_eq_zero h1, h2]
  apply dqExt <;> simp

/-- Unconditional skew-symmetry under quaternion conjugation:
`dualQuatPrincipalLog (star q) = -dualQuatPrincipalLog q` for every `q : ℍ[ℝ[ε]]`. -/
theorem dualQuatPrincipalLog_star_eq_neg (q : ℍ[ℝ[ε]]) :
    dualQuatPrincipalLog (star q) = -dualQuatPrincipalLog q := by
  have hp_star_re : (qPrimal (star q)).re = (qPrimal q).re := by simp
  have hd_star_re : (qDual (star q)).re = (qDual q).re := by simp
  have hp_star_im : (qPrimal (star q)).im = -(qPrimal q).im := by
    rw [qPrimal_star]; exact quat_im_star (qPrimal q)
  have hd_star_im : (qDual (star q)).im = -(qDual q).im := by
    rw [qDual_star]; exact quat_im_star (qDual q)
  by_cases hv : (qPrimal q).im = 0
  · have hneg : (qPrimal (star q)).im = 0 := by simp [hv]
    rw [dualQuatPrincipalLog_of_im_eq_zero hneg, dualQuatPrincipalLog_of_im_eq_zero hv, hd_star_im]
    apply dqExt <;> simp
  · have hneg : (qPrimal (star q)).im ≠ 0 := by rw [hp_star_im]; exact neg_ne_zero.mpr hv
    rw [dualQuatPrincipalLog_of_im_ne_zero hneg, dualQuatPrincipalLog_of_im_ne_zero hv]
    dsimp only
    rw [hp_star_im, hd_star_im, hp_star_re, hd_star_re, norm_neg]
    apply dqExt
    · simp [smul_neg]
    · simp only [qDual_dqMk, qDual_neg, smul_neg, neg_add_rev, add_comm]

/-- Non-additivity of the quaternion/dual-quaternion logarithm
(`main.tex`, line 155): there exist unit dual quaternions `p` and
`q` with `qPrimal p ≠ -1`, `qPrimal q ≠ -1`, and `qPrimal (p * q) ≠ -1` such that
`dualQuatPrincipalLog (p * q) ≠ dualQuatPrincipalLog p + dualQuatPrincipalLog q`. -/
theorem dualQuatPrincipalLog_not_additive :
    ∃ p q : ℍ[ℝ[ε]],
      isUnitDualQuat p ∧ isUnitDualQuat q ∧
      qPrimal p ≠ -1 ∧ qPrimal q ≠ -1 ∧ qPrimal (p * q) ≠ -1 ∧
      dualQuatPrincipalLog (p * q) ≠ dualQuatPrincipalLog p + dualQuatPrincipalLog q := by
  let e1 : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  let e2 : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
  let p0 : ℍ[ℝ] := Quaternion.axisAngleQuat e1 (Real.pi / 4)
  let q0 : ℍ[ℝ] := Quaternion.axisAngleQuat e2 (Real.pi / 4)
  let p : ℍ[ℝ[ε]] := ofQuat p0
  let q : ℍ[ℝ[ε]] := ofQuat q0
  have hpq_re : (qPrimal (p * q)).re = 1 / 2 := by
    simp only [p, q, qPrimal_mul, qPrimal_ofQuat, QuaternionAlgebra.re_mul]
    simp [p0, q0, e1, e2, Quaternion.axisAngleQuat_def, Quaternion.mkVec_def,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨p, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have he1 : ‖e1‖ = 1 := by
      have hsq : ‖e1‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
        simp [e1]
      nlinarith [norm_nonneg e1]
    have hp0 : ‖p0‖ = 1 := by
      have hsq : ‖p0‖ ^ 2 = 1 := by
        rw [quat_norm_sq_eq, ← Quaternion.normSq_def']
        exact Quaternion.normSq_axisAngleQuat he1 (Real.pi / 4)
      nlinarith [norm_nonneg p0]
    rw [isUnitDualQuat_iff_norm_and_orth]
    simp [p, hp0]
  · have he2 : ‖e2‖ = 1 := by
      have hsq : ‖e2‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
        simp [e2]
      nlinarith [norm_nonneg e2]
    have hq0 : ‖q0‖ = 1 := by
      have hsq : ‖q0‖ ^ 2 = 1 := by
        rw [quat_norm_sq_eq, ← Quaternion.normSq_def']
        exact Quaternion.normSq_axisAngleQuat he2 (Real.pi / 4)
      nlinarith [norm_nonneg q0]
    rw [isUnitDualQuat_iff_norm_and_orth]
    simp [q, hq0]
  · intro h
    have hre := congrArg QuaternionAlgebra.re h
    simp [p, p0, Real.cos_pi_div_four] at hre
    linarith [Real.sqrt_nonneg 2]
  · intro h
    have hre := congrArg QuaternionAlgebra.re h
    simp [q, q0, Real.cos_pi_div_four] at hre
    linarith [Real.sqrt_nonneg 2]
  · intro h
    have hre := congrArg QuaternionAlgebra.re h
    rw [hpq_re] at hre
    simp at hre
    norm_num at hre
  · have hp_imK : (qPrimal (dualQuatPrincipalLog p)).imK = 0 := by
      by_cases hp_im : (qPrimal p).im = 0
      · simp [hp_im]
      · rw [dualQuatPrincipalLog_of_im_ne_zero hp_im]
        simp [p, p0, e1, Quaternion.axisAngleQuat_def, Quaternion.mkVec_def]
    have hq_imK : (qPrimal (dualQuatPrincipalLog q)).imK = 0 := by
      by_cases hq_im : (qPrimal q).im = 0
      · simp [hq_im]
      · rw [dualQuatPrincipalLog_of_im_ne_zero hq_im]
        simp [q, q0, e2, Quaternion.axisAngleQuat_def, Quaternion.mkVec_def]
    have hpq_imK : (qPrimal (p * q)).imK = 1 / 2 := by
      simp only [p, q, qPrimal_mul, qPrimal_ofQuat, QuaternionAlgebra.imK_mul]
      simp [p0, q0, e1, e2, Quaternion.axisAngleQuat_def, Quaternion.mkVec_def,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hpq_im_ne : (qPrimal (p * q)).im ≠ 0 := by
      intro h0
      have hk := congrArg QuaternionAlgebra.imK h0
      change (qPrimal (p * q)).imK = QuaternionAlgebra.imK 0 at hk
      rw [hpq_imK] at hk
      simp at hk
    have hpq_log_imK_pos : 0 < (qPrimal (dualQuatPrincipalLog (p * q))).imK := by
      rw [dualQuatPrincipalLog_of_im_ne_zero hpq_im_ne]
      dsimp only
      rw [qPrimal_dqMk, QuaternionAlgebra.imK_smul, smul_eq_mul]
      change 0 < Real.arccos (qPrimal (p * q)).re / ‖(qPrimal (p * q)).im‖ *
        (qPrimal (p * q)).imK
      rw [hpq_imK, hpq_re]
      have harccos : 0 < Real.arccos (1 / 2 : ℝ) := Real.arccos_pos.mpr (by norm_num)
      have hnorm : 0 < ‖(qPrimal (p * q)).im‖ := norm_pos_iff.mpr hpq_im_ne
      exact mul_pos (div_pos harccos hnorm) (by norm_num)
    intro heq
    have hk := congrArg (fun x ↦ (qPrimal x).imK) heq
    rw [qPrimal_add, QuaternionAlgebra.imK_add, hp_imK, hq_imK, add_zero] at hk
    linarith

/-- Right inverse property on `unitary ℍ[ℝ[ε]]`: for any unit dual quaternion `q` with
`qPrimal q ≠ -1`, `dualQuatExp (dualQuatPrincipalLog q) = q`. -/
theorem dualQuatExp_principalLog {q : ℍ[ℝ[ε]]} (hq : isUnitDualQuat q)
    (hne : qPrimal q ≠ -1) :
    dualQuatExp (dualQuatPrincipalLog q) = q := by
  obtain ⟨hnorm, horth⟩ := (isUnitDualQuat_iff_norm_and_orth q).mp hq
  set p := qPrimal q
  set d := qDual q
  set v := p.im
  have hinner_pd : inner ℝ p d = 0 := by
    rw [quat_mul_star_add_eq_two_inner] at horth
    have hre := congrArg QuaternionAlgebra.re horth
    simp only [Quaternion.re_coe, QuaternionAlgebra.re_zero] at hre
    linarith
  by_cases hv : (qPrimal q).im = 0
  · rw [dualQuatPrincipalLog_of_im_eq_zero hv]
    have hp_eq_coe : p = (p.re : ℍ[ℝ]) := by
      have h := quat_re_add_im p
      rw [hv, add_zero] at h
      exact h.symm
    have hre_sq : p.re ^ 2 = 1 := by
      have hsq : ‖p‖ ^ 2 = 1 := by rw [hnorm, one_pow]
      rwa [quat_norm_sq_eq_re_sq_add_norm_im_sq, hv, norm_zero,
        zero_pow two_ne_zero, add_zero] at hsq
    have hp1 : p = 1 := by
      rcases sq_eq_one_iff.mp hre_sq with h1 | h1
      · rw [hp_eq_coe, h1, Quaternion.coe_one]
      · exact absurd (by rw [hp_eq_coe, h1, Quaternion.coe_neg, Quaternion.coe_one]) hne
    have hd_re : d.re = 0 := by
      have h1 : inner ℝ (1 : ℍ[ℝ]) d = d.re := by simp [quat_inner_eq]
      rw [hp1, h1] at hinner_pd
      exact hinner_pd
    have hd_im : d.im = d := quat_im_of_re_eq_zero hd_re
    have hd_im_im : d.im.im = d.im := QuaternionAlgebra.im_idem d
    have h0_im : (qPrimal (dqMk (0 : ℍ[ℝ]) d.im)).im = 0 := by ext <;> simp
    rw [dualQuatExp_of_im_eq_zero h0_im, qDual_dqMk, hd_im_im, hd_im]
    exact dqExt hp1.symm rfl
  · rw [dualQuatPrincipalLog_of_im_ne_zero hv]
    dsimp only
    set α := Real.arccos p.re
    set nv := ‖v‖
    set w₀ := (α / nv) • v
    set w₁ := ((-d.re / nv ^ 2) + (α * p.re * d.re / nv ^ 3)) • v + (α / nv) • d.im
    have hnv_pos : 0 < nv := norm_pos_iff.mpr hv
    have hpyth : p.re ^ 2 + nv ^ 2 = 1 := by
      have hsq : ‖p‖ ^ 2 = 1 := by rw [hnorm, one_pow]
      rwa [quat_norm_sq_eq_re_sq_add_norm_im_sq] at hsq
    have hre_sq_lt : p.re ^ 2 < 1 := by nlinarith [sq_pos_of_pos hnv_pos]
    have hre_gt : -1 < p.re := by nlinarith
    have hre_lt : p.re < 1 := by nlinarith
    have hα_pos : 0 < α := Real.arccos_pos.mpr hre_lt
    have hcos_α : Real.cos α = p.re := Real.cos_arccos hre_gt.le hre_lt.le
    have hsin_α : Real.sin α = nv := by
      rw [Real.sin_arccos, show 1 - p.re ^ 2 = nv ^ 2 by linarith, Real.sqrt_sq hnv_pos.le]
    have hw₀_re : w₀.re = 0 := by simp [w₀, v]
    have hw₁_re : w₁.re = 0 := by simp [w₁, v]
    have hw₀_im : (qPrimal (dqMk w₀ w₁)).im = w₀ := by
      rw [qPrimal_dqMk]; exact quat_im_of_re_eq_zero hw₀_re
    have hw₁_im : (qDual (dqMk w₀ w₁)).im = w₁ := by
      rw [qDual_dqMk]; exact quat_im_of_re_eq_zero hw₁_re
    have hw₀_ne : (qPrimal (dqMk w₀ w₁)).im ≠ 0 := by
      rw [hw₀_im]; exact smul_ne_zero (div_ne_zero hα_pos.ne' hnv_pos.ne') hv
    rw [dualQuatExp_of_im_ne_zero hw₀_ne]
    dsimp only
    rw [hw₀_im, hw₁_im]
    have hnorm_w₀ : ‖w₀‖ = α := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hα_pos.le hnv_pos.le),
        div_mul_cancel₀ _ hnv_pos.ne']
    have hu_eq : ‖w₀‖⁻¹ • w₀ = nv⁻¹ • v := by
      rw [hnorm_w₀, smul_smul]
      congr 1
      field_simp
    have hinner_dv : inner ℝ d.im v = -(p.re * d.re) := by
      rw [quat_inner_eq_re_mul_add_inner_im, real_inner_comm d.im v] at hinner_pd
      linarith
    have hinner_vv : inner ℝ v v = nv ^ 2 := real_inner_self_eq_norm_sq v
    have hβ_eq : inner ℝ w₁ (‖w₀‖⁻¹ • w₀) = -d.re / nv := by
      rw [hu_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, hinner_vv, hinner_dv]
      field_simp
      ring
    have hw₁_perp_eq : w₁ - inner ℝ w₁ (‖w₀‖⁻¹ • w₀) • (‖w₀‖⁻¹ • w₀) =
        (α * p.re * d.re / nv ^ 3) • v + (α / nv) • d.im := by
      rw [hβ_eq, hu_eq, smul_smul]
      have hcoef : (-d.re / nv ^ 2 + α * p.re * d.re / nv ^ 3) - (-d.re / nv) * nv⁻¹ =
          α * p.re * d.re / nv ^ 3 := by
        field_simp
        ring
      dsimp only [w₁]
      rw [add_comm ((_ : ℝ) • v), add_sub_assoc, ← sub_smul, hcoef, add_comm]
    rw [hw₁_perp_eq, hβ_eq, hu_eq, hnorm_w₀, hcos_α, hsin_α]
    apply dqExt
    · simp only [qPrimal_dqMk, smul_smul, mul_inv_cancel₀ hnv_pos.ne', one_smul]
      exact quat_re_add_im p
    · simp only [qDual_dqMk, smul_add, smul_smul, ← add_assoc]
      have hc1 : -((nv : ℍ[ℝ]) * ((-d.re / nv : ℝ) : ℍ[ℝ])) = (d.re : ℍ[ℝ]) := by
        rw [← Quaternion.coe_mul, ← Quaternion.coe_neg]
        congr 1
        field_simp
      have hc2 : p.re * (-d.re / nv) * nv⁻¹ + (nv / α) * (α * p.re * d.re / nv ^ 3) = 0 := by
        field_simp
        ring
      have hc3 : (nv / α) * (α / nv) = 1 := by field_simp
      rw [hc1, hc3, one_smul, add_assoc ((d.re : ℍ[ℝ])), ← add_smul, hc2, zero_smul, add_zero]
      exact quat_re_add_im d

private lemma axisAngleQuat_mul_ofVec_self (x : EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    Quaternion.axisAngleQuat x α * Quaternion.ofVec x =
      Quaternion.ofVec x * Quaternion.axisAngleQuat x α := by
  rw [Quaternion.axisAngleQuat_def, Quaternion.ofVec_def, Quaternion.mkVec_mul_mkVec,
    Quaternion.mkVec_mul_mkVec]
  have hcross1 : WithLp.ofLp (Real.sin α • x) ⨯₃ WithLp.ofLp x = 0 := by
    change (Real.sin α • WithLp.ofLp x) ⨯₃ WithLp.ofLp x = 0
    rw [LinearMap.map_smul₂, cross_self, smul_zero]
  have hcross2 : WithLp.ofLp x ⨯₃ WithLp.ofLp (Real.sin α • x) = 0 := by
    change WithLp.ofLp x ⨯₃ (Real.sin α • WithLp.ofLp x) = 0
    rw [map_smul, cross_self, smul_zero]
  rw [hcross1, hcross2, WithLp.toLp_zero, add_zero, add_zero]
  congr 1
  · simp only [mul_zero, zero_mul, real_inner_comm (Real.sin α • x) x]
  · simp [add_comm]

private lemma star_rigidPose_parallel (x : EuclideanSpace ℝ (Fin 3)) (θ c : ℝ) :
    star (rigidPose (Quaternion.axisAngleQuat x (θ / 2)) (Quaternion.ofVec (c • x))) =
      rigidPose (Quaternion.axisAngleQuat x (-θ / 2)) (Quaternion.ofVec ((-c) • x)) := by
  apply dqExt
  · simp [neg_div]
  · simp only [qDual_star, qDual_rigidPose, QuaternionAlgebra.star_smul, star_mul,
      Quaternion.star_ofVec, Quaternion.star_axisAngleQuat]
    congr 1
    have hdiv : -(θ / 2) = -θ / 2 := by ring
    rw [hdiv, Quaternion.ofVec_smul, Quaternion.ofVec_smul, neg_smul, neg_mul,
      mul_neg, smul_mul_assoc, mul_smul_comm, axisAngleQuat_mul_ofVec_self]

private lemma dualQuatPrincipalLog_eq_dualQuatLog_of_parallel_nonneg
    {θ c : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = 1) (hθ0 : 0 ≤ θ) (hθpi : θ < 2 * Real.pi) :
    dualQuatPrincipalLog
        (rigidPose (Quaternion.axisAngleQuat x (θ / 2)) (Quaternion.ofVec (c • x))) =
      dualQuatLog θ x (c • x) := by
  rcases eq_or_lt_of_le hθ0 with rfl | hpos
  · have hp_im : (qPrimal (rigidPose (Quaternion.axisAngleQuat x (0 / 2))
        (Quaternion.ofVec (c • x)))).im = 0 := by
      ext <;> simp
    have hd_im : (qDual (rigidPose (Quaternion.axisAngleQuat x (0 / 2))
        (Quaternion.ofVec (c • x)))).im = (1 / 2 : ℝ) • Quaternion.ofVec (c • x) := by
      rw [qDual_rigidPose, zero_div, Quaternion.axisAngleQuat_zero, one_mul]
      exact quat_im_of_re_eq_zero (by simp)
    rw [dualQuatPrincipalLog_of_im_eq_zero hp_im, hd_im, dualQuatLog_def, zero_div, zero_smul]
  · have hhalf_pos : 0 < θ / 2 := by linarith
    have hhalf_pi : θ / 2 < Real.pi := by linarith
    have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_pi
    set p := Quaternion.axisAngleQuat x (θ / 2)
    set d := (1 / 2 : ℝ) • (p * Quaternion.ofVec (c • x))
    have hq_primal : qPrimal (rigidPose p (Quaternion.ofVec (c • x))) = p :=
      qPrimal_rigidPose p (Quaternion.ofVec (c • x))
    have hq_dual : qDual (rigidPose p (Quaternion.ofVec (c • x))) = d :=
      qDual_rigidPose p (Quaternion.ofVec (c • x))
    have hp_re : p.re = Real.cos (θ / 2) := Quaternion.re_axisAngleQuat x (θ / 2)
    have hp_im : p.im = Real.sin (θ / 2) • Quaternion.ofVec x := by
      ext <;> simp [p, Quaternion.axisAngleQuat_def, Quaternion.mkVec_def, Quaternion.ofVec_def]
    have hofVec_ne : Quaternion.ofVec x ≠ 0 := by
      intro h0
      have hn := quat_norm_ofVec x
      rw [h0, norm_zero, hx] at hn
      exact zero_ne_one hn
    have hv_ne : (qPrimal (rigidPose p (Quaternion.ofVec (c • x)))).im ≠ 0 := by
      rw [hq_primal, hp_im]; exact smul_ne_zero hsin_pos.ne' hofVec_ne
    have hnv : ‖p.im‖ = Real.sin (θ / 2) := by
      rw [hp_im, norm_smul, Real.norm_of_nonneg hsin_pos.le, quat_norm_ofVec x, hx, mul_one]
    have hα : Real.arccos p.re = θ / 2 := by
      rw [hp_re]; exact Real.arccos_cos hhalf_pos.le hhalf_pi.le
    have hpd_mul : p * Quaternion.ofVec (c • x) =
        Quaternion.mkVec (-(c * Real.sin (θ / 2))) ((c * Real.cos (θ / 2)) • x) := by
      rw [show p = Quaternion.axisAngleQuat x (θ / 2) from rfl, Quaternion.axisAngleQuat_def,
        Quaternion.ofVec_def, Quaternion.mkVec_mul_mkVec, mul_zero, zero_sub, zero_smul, add_zero,
        inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hx]
      have hcross : WithLp.ofLp (Real.sin (θ / 2) • x) ⨯₃ WithLp.ofLp (c • x) = 0 := by
        change (Real.sin (θ / 2) • WithLp.ofLp x) ⨯₃ (c • WithLp.ofLp x) = 0
        rw [LinearMap.map_smul₂, map_smul, cross_self, smul_zero, smul_zero]
      rw [hcross, WithLp.toLp_zero, add_zero, smul_smul]
      congr 1
      · simp [mul_comm]
      · rw [mul_comm c]
    have hd_re : d.re = -(1 / 2 : ℝ) * (c * Real.sin (θ / 2)) := by
      rw [show d = (1 / 2 : ℝ) • (p * Quaternion.ofVec (c • x)) from rfl, hpd_mul,
        Quaternion.re_smul, Quaternion.re_mkVec]
      ring
    have hd_im : d.im = ((1 / 2 : ℝ) * (c * Real.cos (θ / 2))) • Quaternion.ofVec x := by
      have hmk : Quaternion.mkVec (-(c * Real.sin (θ / 2))) ((c * Real.cos (θ / 2)) • x) =
          ((-(c * Real.sin (θ / 2)) : ℝ) : ℍ[ℝ]) +
            (c * Real.cos (θ / 2)) • Quaternion.ofVec x := by
        ext <;> simp [Quaternion.mkVec_def, Quaternion.ofVec_def]
      rw [show d = (1 / 2 : ℝ) • (p * Quaternion.ofVec (c • x)) from rfl, hpd_mul, hmk,
        quat_im_smul, quat_im_add, Quaternion.im_coe, zero_add, quat_im_smul,
        quat_im_ofVec, smul_smul]
    rw [dualQuatPrincipalLog_of_im_ne_zero hv_ne]
    dsimp only
    rw [hq_primal, hq_dual, hα, hnv]
    apply dqExt
    · simp only [qPrimal_dqMk, hp_im, smul_smul, dualQuatLog_def]
      congr 1
      field_simp
    · simp only [qDual_dqMk, hp_re, hd_re, hd_im, hp_im, smul_smul, ← add_smul,
        dualQuatLog_def, Quaternion.ofVec_smul]
      congr 1
      field_simp
      ring

/-- Agreement of `dualQuatPrincipalLog` with eq. `(\ref{lnudq})` (`dualQuatLog`) on screw motions
whose translation `c • x` is parallel to the unit rotation axis `x` (`|θ| < 2π`). -/
theorem dualQuatPrincipalLog_eq_dualQuatLog_of_parallel
    {θ c : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = 1) (hθ : |θ| < 2 * Real.pi) :
    dualQuatPrincipalLog
        (rigidPose (Quaternion.axisAngleQuat x (θ / 2)) (Quaternion.ofVec (c • x))) =
      dualQuatLog θ x (c • x) := by
  rcases le_or_gt 0 θ with hge | hlt
  · exact dualQuatPrincipalLog_eq_dualQuatLog_of_parallel_nonneg hx hge (abs_lt.mp hθ).2
  · have hpos : 0 ≤ -θ := by linarith
    have hlt' : -θ < 2 * Real.pi := by linarith [(abs_lt.mp hθ).1]
    have hmain := dualQuatPrincipalLog_eq_dualQuatLog_of_parallel_nonneg (c := -c) hx hpos hlt'
    have hstar := star_rigidPose_parallel x θ c
    have hlog_neg : dualQuatLog (-θ) x ((-c) • x) = -dualQuatLog θ x (c • x) := by
      apply dqExt <;> simp [dualQuatLog_def, neg_div, quat_ofVec_neg]
    rw [← hstar, dualQuatPrincipalLog_star_eq_neg, hlog_neg, neg_inj] at hmain
    exact hmain

/-- **Source discrepancy in eq. `(\ref{lnudq})` inversion
(`main.tex`, line 267 and lines 416–420)**: for
`q = cos(π/4) + sin(π/4) k` and body-frame translation `p^b = (1, 0, 0)`, the unit dual
quaternion `q̂ = q + (1/2) ε q p^b` has inverse `q̂⁻¹ = q̂^* = q^* + (1/2) ε q^* (0, -1, 0)`, so
applying eq. `(\ref{lnudq})` to `q̂⁻¹` produces `(1/2)(-(π/2) k + ε (0, -1, 0))`, which equals
neither `-dualQuatLog (π/2) k (1, 0, 0)` nor `star (dualQuatLog (π/2) k (1, 0, 0))`. -/
theorem erratum_eq9_log_not_skew :
    let q_rot := Quaternion.axisAngleQuat !₂[0, 0, 1] (Real.pi / 4)
    let p_b : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let p_b_inv : EuclideanSpace ℝ (Fin 3) := !₂[0, -1, 0]
    let q := rigidPose q_rot (Quaternion.ofVec p_b)
    isUnitDualQuat q ∧
      star q = rigidPose (Quaternion.axisAngleQuat !₂[0, 0, 1] (-Real.pi / 4))
        (Quaternion.ofVec p_b_inv) ∧
      dualQuatLog (-(Real.pi / 2)) !₂[0, 0, 1] p_b_inv ≠
        -dualQuatLog (Real.pi / 2) !₂[0, 0, 1] p_b ∧
      dualQuatLog (-(Real.pi / 2)) !₂[0, 0, 1] p_b_inv ≠
        star (dualQuatLog (Real.pi / 2) !₂[0, 0, 1] p_b) := by
  intro q_rot p_b p_b_inv q
  have haxis : ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    have hsq : ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp
    nlinarith [norm_nonneg (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))]
  have hq_norm : ‖q_rot‖ = 1 := by
    have hsq : ‖q_rot‖ ^ 2 = 1 := by
      rw [quat_norm_sq_eq, ← Quaternion.normSq_def']
      exact Quaternion.normSq_axisAngleQuat haxis (Real.pi / 4)
    nlinarith [norm_nonneg q_rot]
  have hunit : isUnitDualQuat q := rigidPose_isUnitDualQuat hq_norm (by simp)
  have hstar_q : star q = rigidPose (Quaternion.axisAngleQuat !₂[0, 0, 1] (-Real.pi / 4))
      (Quaternion.ofVec p_b_inv) := by
    apply dqExt
    · simp [q, q_rot, neg_div]
    · simp only [q, qDual_star, qDual_rigidPose, QuaternionAlgebra.star_smul]
      congr 1
      have hcs : Real.cos (Real.pi / 4) = Real.sin (Real.pi / 4) := by
        rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hcos_neg : Real.cos (-Real.pi / 4) = Real.cos (Real.pi / 4) := by
        rw [neg_div, Real.cos_neg]
      have hsin_neg : Real.sin (-Real.pi / 4) = -Real.sin (Real.pi / 4) := by
        rw [neg_div, Real.sin_neg]
      ext
      · simp [q_rot, p_b, p_b_inv, Quaternion.axisAngleQuat_def, Quaternion.mkVec_def,
          Quaternion.ofVec_def]
      · simp [q_rot, p_b, p_b_inv, Quaternion.axisAngleQuat_def, Quaternion.mkVec_def,
          Quaternion.ofVec_def, hcos_neg, hsin_neg, hcs]
      · simp [q_rot, p_b, p_b_inv, Quaternion.axisAngleQuat_def, Quaternion.mkVec_def,
          Quaternion.ofVec_def, hcos_neg, hsin_neg, hcs]
      · simp [q_rot, p_b, p_b_inv, Quaternion.axisAngleQuat_def, Quaternion.mkVec_def,
          Quaternion.ofVec_def]
  have hneq1 : dualQuatLog (-(Real.pi / 2)) !₂[0, 0, 1] p_b_inv ≠
      -dualQuatLog (Real.pi / 2) !₂[0, 0, 1] p_b := by
    intro heq
    have him := congrArg (fun x ↦ (qDual x).imI) heq
    simp [dualQuatLog_def, p_b, p_b_inv, Quaternion.ofVec_def] at him
  have hneq2 : dualQuatLog (-(Real.pi / 2)) !₂[0, 0, 1] p_b_inv ≠
      star (dualQuatLog (Real.pi / 2) !₂[0, 0, 1] p_b) := by
    rw [(isImagDualQuat_iff_star_eq_neg _).mp (dualQuatLog_isImagDualQuat _ _ _)]
    exact hneq1
  exact ⟨hunit, hstar_q, hneq1, hneq2⟩

/-- **Source discrepancy in Section 3 unit-logarithm remark
(`main.tex`, line 391)**: whereas `\ln \hat q_{ij}` is described
there as a unit imaginary dual quaternion, for `θ = 0`, `x = (1, 0, 0)`, and `p^b = (1, 0, 0)`,
`dualQuatLog 0 !₂[1, 0, 0] !₂[1, 0, 0]` has zero primal part and hence is not a unit dual
quaternion. -/
theorem erratum_eq9_log_not_unitDualQuat :
    ¬ isUnitDualQuat (dualQuatLog 0 !₂[1, 0, 0] !₂[1, 0, 0]) := by
  intro hq
  have happ : qPrimal (dualQuatLog 0 !₂[1, 0, 0] !₂[1, 0, 0]) ≠ 0 :=
    isAppreciable_iff.mp (isUnitDualQuat_isAppreciable hq)
  simp [dualQuatLog_def] at happ

end DualQuatExpAndLog

end Papers.arxiv_2204_01229
