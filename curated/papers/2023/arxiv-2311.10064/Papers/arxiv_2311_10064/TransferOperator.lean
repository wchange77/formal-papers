/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Simon Karpenko, "Analyzing
   Deviations of Dyadic Lines in Fast Hough Transform", arXiv:2311.10064 (v1),
   https://arxiv.org/abs/2311.10064. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_10064.Defs
public import Papers.arxiv_2311_10064.RiemannApprox

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ruelle Transfer Operator, Nagaev's Identity, and `C^1` Resolvent

Formalization of the transfer-operator framework in Section 4 of `arXiv:2311.10064v1`
(*Analyzing Deviations of Dyadic Lines in Fast Hough Transform*), under standard Lean axioms:

1. **Adjoint and mean-preservation properties of `transferOpZero`**: change-of-variables duality
   `∫_0^1 (L_0 h)(x) g(x) dx = ∫_0^1 h(x) g(T(x)) dx` and integral invariance
   `∫_0^1 (L_0 h)(x) dx = ∫_0^1 h(x) dx`.
2. **Exact twisted transfer operator and Nagaev's identity**: representation of
   `∫_0^1 charFunProduct p ξ x dx` as `∫_0^1 (ℒ_{ξ / √p})^p 1 x dx` (`main.tex:857-860`).
3. **`C^1` contraction and resolvent of `L_0`**: uniform exponential decay of `L_0^n` on
   mean-zero `C^1` functions and existence of `(I - L_0)^{-1} g` (`main.tex:865-890`).
-/

public section

namespace Papers.arxiv_2311_10064

noncomputable section

/-! ### Adjoint and mean-preservation properties of `transferOpZero` -/

private lemma doublingMap_eq_two_mul_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    doublingMap x = 2 * x := by
  rw [doublingMap_def]
  have h1 : (0 : ℝ) < x := hx.1
  have h2 : x < (1 / 2 : ℝ) := hx.2
  exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

private lemma doublingMap_eq_two_mul_sub_one_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    doublingMap x = 2 * x - 1 := by
  rw [doublingMap_def]
  have h1 : (1 : ℝ) < 2 * x := by
    have h0 : (1 / 2 : ℝ) < x := hx.1
    linarith [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
  have h2 : x < (1 : ℝ) := hx.2
  have hsplit : 2 * x = 1 + (2 * x - 1) := by ring
  rw [hsplit, Int.fract_one_add]
  exact (Int.fract_eq_self.mpr
    ⟨sub_nonneg.mpr (le_of_lt h1), sub_lt_iff_lt_add.mpr (by linarith)⟩).trans (by ring)

private lemma measurable_doublingMap : Measurable doublingMap := by
  have h : doublingMap = fun x ↦ 2 * x - ((Int.floor (2 * x) : ℤ) : ℝ) :=
    funext fun x ↦ by rw [doublingMap_def, Int.fract]
  have hfl : Measurable (fun x : ℝ ↦ Int.floor (2 * x)) :=
    Monotone.measurable fun _ _ hab ↦ Int.floor_mono (mul_le_mul_of_nonneg_left hab zero_le_two)
  rw [h]
  exact (measurable_const.mul measurable_id).sub (measurable_from_top.comp hfl)

private lemma intervalIntegrable_mul_of_measurable_bdd {f g : ℝ → ℂ} {a b C : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f MeasureTheory.volume a b) (hg : Measurable g)
    (hbdd : ∀ x ∈ Set.Icc a b, ‖g x‖ ≤ C) :
    IntervalIntegrable (fun x ↦ f x * g x) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hf ⊢
  refine hf.mul_bdd (c := C) hg.aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
  exact hbdd x ⟨le_of_lt hx.1, hx.2⟩

/-- Adjoint identity `∫_0^1 (L_0 h)(x) g(x) dx = ∫_0^1 h(x) g(T(x)) dx`. -/
theorem integral_transferOpZero_mul {h g : ℝ → ℂ}
    (hh : IntervalIntegrable h MeasureTheory.volume 0 1) (hg : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖g x‖ ≤ C) :
    (∫ x in (0 : ℝ)..1, transferOpZero h x * g x) =
      ∫ x in (0 : ℝ)..1, h x * g (doublingMap x) := by
  obtain ⟨C, hC⟩ := hg_bdd
  have hh1 : IntervalIntegrable h MeasureTheory.volume 0 (1 / 2) :=
    hh.mono_set (Set.uIcc_subset_uIcc_left (by norm_num : (1 / 2 : ℝ) ∈ Set.uIcc 0 1))
  have hh2 : IntervalIntegrable h MeasureTheory.volume (1 / 2) 1 :=
    hh.mono_set (Set.uIcc_subset_uIcc_right (by norm_num : (1 / 2 : ℝ) ∈ Set.uIcc 0 1))
  have h_left_eq :
      (∫ x in (0 : ℝ)..1, h (x / 2) * g x) =
        (2 : ℝ) • ∫ y in (0 : ℝ)..(1 / 2), h y * g (doublingMap y) := by
    have hcomp := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := 1)
      (fun y ↦ h y * g (2 * y)) (two_ne_zero' ℝ)
    have hsimp : (fun x ↦ h (x / 2) * g x) = fun x ↦ (fun y ↦ h y * g (2 * y)) (x / 2) := by
      ext x; ring_nf
    rw [hsimp, hcomp, zero_div]
    refine congrArg ((2 : ℝ) • ·) (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr
      (MeasureTheory.measure_singleton (1 / 2 : ℝ))] with y hy_ne hy_uioc
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hy_uioc
    rw [doublingMap_eq_two_mul_on_Ioo ⟨hy_uioc.1, lt_of_le_of_ne hy_uioc.2 hy_ne⟩]
  have h_right_eq :
      (∫ x in (0 : ℝ)..1, h (1 / 2 + x / 2) * g x) =
        (2 : ℝ) • ∫ y in (1 / 2 : ℝ)..1, h y * g (doublingMap y) := by
    have hcomp := intervalIntegral.integral_comp_add_div (a := (0 : ℝ)) (b := 1)
      (fun y ↦ h y * g (2 * y - 1)) (two_ne_zero' ℝ) (1 / 2 : ℝ)
    have hsimp :
        (fun x ↦ h (1 / 2 + x / 2) * g x) =
          fun x ↦ (fun y ↦ h y * g (2 * y - 1)) (1 / 2 + x / 2) := by
      ext x; ring_nf
    have ha : (1 / 2 : ℝ) + 0 / 2 = 1 / 2 := by norm_num
    have hb : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [hsimp, hcomp, ha, hb]
    refine congrArg ((2 : ℝ) • ·) (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr
      (MeasureTheory.measure_singleton (1 : ℝ))] with y hy_ne hy_uioc
    rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hy_uioc
    rw [doublingMap_eq_two_mul_sub_one_on_Ioo ⟨hy_uioc.1, lt_of_le_of_ne hy_uioc.2 hy_ne⟩]
  have hint_left : IntervalIntegrable (fun x ↦ h (x / 2) * g x) MeasureTheory.volume 0 1 := by
    have h1 : IntervalIntegrable (fun y ↦ h y * g (2 * y)) MeasureTheory.volume 0 (1 / 2) :=
      intervalIntegrable_mul_of_measurable_bdd (by norm_num) hh1
        (hg.comp (measurable_const.mul measurable_id))
        (fun y hy ↦ hC (2 * y) ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    have h2 : IntervalIntegrable (fun x ↦ h ((2 : ℝ)⁻¹ * x) * g (2 * ((2 : ℝ)⁻¹ * x)))
        MeasureTheory.volume 0 1 := by
      convert IntervalIntegrable.comp_mul_left (c := (2 : ℝ)⁻¹) (a := (0 : ℝ)) (b := 1 / 2) h1
        using 2 <;> norm_num
    exact h2.congr fun x _ ↦ by ring_nf
  have hint_right :
      IntervalIntegrable (fun x ↦ h (1 / 2 + x / 2) * g x) MeasureTheory.volume 0 1 := by
    have h1 : IntervalIntegrable (fun y ↦ h y * g (2 * y - 1)) MeasureTheory.volume (1 / 2) 1 :=
      intervalIntegrable_mul_of_measurable_bdd (by norm_num) hh2
        (hg.comp ((measurable_const.mul measurable_id).sub measurable_const))
        (fun y hy ↦ hC (2 * y - 1) ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    have h2 : IntervalIntegrable
        (fun y ↦ h ((1 / 2 : ℝ) + y) * g (2 * ((1 / 2 : ℝ) + y) - 1))
        MeasureTheory.volume 0 (1 / 2) := by
      convert IntervalIntegrable.comp_add_left h1 (1 / 2 : ℝ) using 2 <;> norm_num
    have h3 : IntervalIntegrable
        (fun x ↦ h ((1 / 2 : ℝ) + (2 : ℝ)⁻¹ * x) * g (2 * ((1 / 2 : ℝ) + (2 : ℝ)⁻¹ * x) - 1))
        MeasureTheory.volume 0 1 := by
      convert IntervalIntegrable.comp_mul_left (c := (2 : ℝ)⁻¹) (a := (0 : ℝ)) (b := 1 / 2) h2
        using 2 <;> norm_num
    exact h3.congr fun x _ ↦ by ring_nf
  have hdoub_bdd : ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖g (doublingMap y)‖ ≤ C := fun y _ ↦
    hC (doublingMap y)
      (by rw [doublingMap_def]; exact ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩)
  have hint_T1 :
      IntervalIntegrable (fun x ↦ h x * g (doublingMap x)) MeasureTheory.volume 0 (1 / 2) :=
    intervalIntegrable_mul_of_measurable_bdd (by norm_num) hh1
      (hg.comp measurable_doublingMap) (fun y hy ↦ hdoub_bdd y ⟨hy.1, by linarith [hy.2]⟩)
  have hint_T2 :
      IntervalIntegrable (fun x ↦ h x * g (doublingMap x)) MeasureTheory.volume (1 / 2) 1 :=
    intervalIntegrable_mul_of_measurable_bdd (by norm_num) hh2
      (hg.comp measurable_doublingMap) (fun y hy ↦ hdoub_bdd y ⟨by linarith [hy.1], hy.2⟩)
  have hfun_eq :
      (fun x ↦ transferOpZero h x * g x) =
        fun x ↦ ((1 / 2 : ℝ) : ℂ) * (h (x / 2) * g x + h (1 / 2 + x / 2) * g x) := by
    ext x; rw [transferOpZero_def]; ring
  rw [hfun_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hint_left hint_right, h_left_eq, h_right_eq, ← smul_add,
    intervalIntegral.integral_add_adjacent_intervals hint_T1 hint_T2, Complex.real_smul]
  push_cast; ring

/-- Mean preservation `∫_0^1 (L_0 h)(x) dx = ∫_0^1 h(x) dx`. -/
theorem integral_transferOpZero {h : ℝ → ℂ} (hh : IntervalIntegrable h MeasureTheory.volume 0 1) :
    (∫ x in (0 : ℝ)..1, transferOpZero h x) = ∫ x in (0 : ℝ)..1, h x := by
  have hadj := integral_transferOpZero_mul hh measurable_const ⟨1, fun _ _ ↦ by rw [norm_one]⟩
  simp only [mul_one] at hadj
  exact hadj

/-! ### Exact twisted transfer operator and Nagaev's identity -/

/-- Exact twisted transfer operator
`(ℒ_z h)(x) = (1/4) (h(x/2)(1 + e^{-i z x/2}) + h(1/2 + x/2)(1 + e^{i z (1 - x)/2}))`
matching `transferOpZero (fun y ↦ (1/2) (1 + e^{i z f(y)}) h(y))` on `(0, 1)`. -/
@[expose] def exactTwistedTransferOp (z : ℝ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((1 / 4 : ℝ) : ℂ) *
    (h (x / 2) * (1 + Complex.exp (Complex.I * (z : ℂ) * ((-x / 2 : ℝ) : ℂ))) +
      h (1 / 2 + x / 2) * (1 + Complex.exp (Complex.I * (z : ℂ) * (((1 - x) / 2 : ℝ) : ℂ))))

theorem exactTwistedTransferOp_def (z : ℝ) (h : ℝ → ℂ) (x : ℝ) :
    exactTwistedTransferOp z h x =
      ((1 / 4 : ℝ) : ℂ) *
        (h (x / 2) * (1 + Complex.exp (Complex.I * (z : ℂ) * ((-x / 2 : ℝ) : ℂ))) +
          h (1 / 2 + x / 2) *
            (1 + Complex.exp (Complex.I * (z : ℂ) * (((1 - x) / 2 : ℝ) : ℂ)))) := rfl

/-- On `(0, 1)`, `exactTwistedTransferOp z h` coincides with
`transferOpZero (fun y ↦ (1/2) (1 + exp(i z f(y))) h(y))`. -/
theorem exactTwistedTransferOp_eq_transferOpZero_on_Ioo (z : ℝ) (h : ℝ → ℂ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    exactTwistedTransferOp z h x =
      transferOpZero
        (fun y ↦ ((1 / 2 : ℝ) : ℂ) *
          (1 + Complex.exp (Complex.I * (z : ℂ) * (sawtoothCentered y : ℂ))) * h y) x := by
  rw [exactTwistedTransferOp_def, transferOpZero_def,
    sawtoothCentered_of_lt (by linarith [hx.2] : x / 2 < 1 / 2),
    sawtoothCentered_of_ge (by linarith [hx.1] : (1 / 2 : ℝ) ≤ 1 / 2 + x / 2)]
  have h1 : (-(x / 2) : ℝ) = -x / 2 := by ring
  have h2 : (1 - (1 / 2 + x / 2) : ℝ) = (1 - x) / 2 := by ring
  rw [h1, h2]; push_cast; ring

private lemma norm_exp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_one_add_exp_I_mul_ofReal_le (r : ℝ) :
    ‖1 + Complex.exp (Complex.I * (r : ℂ))‖ ≤ 2 :=
  (norm_add_le _ _).trans (by rw [norm_one, norm_exp_I_mul_ofReal]; norm_num)

private def twistWeight (z : ℝ) (y : ℝ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * (1 + Complex.exp (Complex.I * (z : ℂ) * (sawtoothCentered y : ℂ)))

private lemma measurable_sawtoothCentered : Measurable sawtoothCentered := by
  have h : sawtoothCentered = fun x ↦ if x < (1 / 2 : ℝ) then -x else 1 - x :=
    funext sawtoothCentered_def
  rw [h]
  exact Measurable.ite measurableSet_Iio measurable_neg (measurable_const.sub measurable_id)

private lemma measurable_twistWeight (z : ℝ) : Measurable (twistWeight z) :=
  (measurable_const (a := ((1 / 2 : ℝ) : ℂ))).mul ((measurable_const (a := (1 : ℂ))).add
    (Complex.continuous_exp.measurable.comp ((measurable_const (a := Complex.I * (z : ℂ))).mul
      (Complex.continuous_ofReal.measurable.comp measurable_sawtoothCentered))))

private lemma norm_twistWeight_le_one (z : ℝ) (y : ℝ) : ‖twistWeight z y‖ ≤ 1 := by
  unfold twistWeight
  have harg : Complex.I * (z : ℂ) * (sawtoothCentered y : ℂ) =
      Complex.I * ((z * sawtoothCentered y : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), harg]
  exact (mul_le_mul_of_nonneg_left (norm_one_add_exp_I_mul_ofReal_le _) (by norm_num)).trans
    (by norm_num)

theorem measurable_iter_exactTwistedTransferOp (z : ℝ) (m : ℕ) :
    Measurable ((exactTwistedTransferOp z)^[m] (fun _ ↦ 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hfun :
        exactTwistedTransferOp z ((exactTwistedTransferOp z)^[m] (fun _ ↦ 1)) =
          fun x ↦ ((1 / 4 : ℝ) : ℂ) *
            (((exactTwistedTransferOp z)^[m] (fun _ ↦ 1)) (x / 2) *
              (1 + Complex.exp (Complex.I * (z : ℂ) * ((-x / 2 : ℝ) : ℂ))) +
              ((exactTwistedTransferOp z)^[m] (fun _ ↦ 1)) (1 / 2 + x / 2) *
                (1 + Complex.exp (Complex.I * (z : ℂ) * (((1 - x) / 2 : ℝ) : ℂ)))) :=
      funext (exactTwistedTransferOp_def z _)
    rw [hfun]
    have h1 := (ih.comp (measurable_id.div_const 2)).mul ((measurable_const (a := (1 : ℂ))).add
      (Complex.continuous_exp.measurable.comp ((measurable_const (a := Complex.I * (z : ℂ))).mul
        (Complex.continuous_ofReal.measurable.comp (measurable_id.neg.div_const 2)))))
    have h2 := (ih.comp ((measurable_const (a := (1 / 2 : ℝ))).add (measurable_id.div_const 2))).mul
      ((measurable_const (a := (1 : ℂ))).add (Complex.continuous_exp.measurable.comp
        ((measurable_const (a := Complex.I * (z : ℂ))).mul
          (Complex.continuous_ofReal.measurable.comp
            (((measurable_const (a := (1 : ℝ))).sub measurable_id).div_const 2)))))
    exact (measurable_const (a := ((1 / 4 : ℝ) : ℂ))).mul (h1.add h2)

theorem norm_iter_exactTwistedTransferOp_le_one (z : ℝ) (m : ℕ) (x : ℝ) :
    ‖(exactTwistedTransferOp z)^[m] (fun _ ↦ 1) x‖ ≤ 1 := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', exactTwistedTransferOp_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    have ha1 : Complex.I * (z : ℂ) * ((-x / 2 : ℝ) : ℂ) =
        Complex.I * ((z * (-x / 2) : ℝ) : ℂ) := by push_cast; ring
    have ha2 : Complex.I * (z : ℂ) * (((1 - x) / 2 : ℝ) : ℂ) =
        Complex.I * ((z * ((1 - x) / 2) : ℝ) : ℂ) := by push_cast; ring
    have hb1 :
        ‖((exactTwistedTransferOp z)^[m] (fun _ ↦ 1)) (x / 2) *
          (1 + Complex.exp (Complex.I * (z : ℂ) * ((-x / 2 : ℝ) : ℂ)))‖ ≤ 2 := by
      rw [norm_mul, ha1]
      exact (mul_le_mul (ih (x / 2)) (norm_one_add_exp_I_mul_ofReal_le _)
        (norm_nonneg _) zero_le_one).trans (by norm_num)
    have hb2 :
        ‖((exactTwistedTransferOp z)^[m] (fun _ ↦ 1)) (1 / 2 + x / 2) *
          (1 + Complex.exp (Complex.I * (z : ℂ) * (((1 - x) / 2 : ℝ) : ℂ)))‖ ≤ 2 := by
      rw [norm_mul, ha2]
      exact (mul_le_mul (ih (1 / 2 + x / 2)) (norm_one_add_exp_I_mul_ofReal_le _)
        (norm_nonneg _) zero_le_one).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hb1 hb2))
      (by norm_num)).trans (by norm_num)

private lemma integral_iter_exactTwistedTransferOp_mul (z : ℝ) (m : ℕ) {g : ℝ → ℂ} {C : ℝ}
    (hg : Measurable g) (hg_bdd : ∀ y : ℝ, ‖g y‖ ≤ C) :
    (∫ x in (0 : ℝ)..1, (exactTwistedTransferOp z)^[m] (fun _ ↦ 1) x * g x) =
      ∫ x in (0 : ℝ)..1,
        (∏ k ∈ Finset.range m, twistWeight z (doublingMap^[k] x)) * g (doublingMap^[m] x) := by
  induction m generalizing g C with
  | zero => simp
  | succ m ih =>
    let hm : ℝ → ℂ := (exactTwistedTransferOp z)^[m] (fun _ ↦ 1)
    have h_congr :
        (∫ x in (0 : ℝ)..1, exactTwistedTransferOp z hm x * g x) =
          ∫ x in (0 : ℝ)..1, transferOpZero (fun y ↦ twistWeight z y * hm y) x * g x := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr
        (MeasureTheory.measure_singleton (1 : ℝ))] with x hx_ne hx_uioc
      rw [Set.uIoc_of_le zero_le_one] at hx_uioc
      rw [exactTwistedTransferOp_eq_transferOpZero_on_Ioo z hm
        ⟨hx_uioc.1, lt_of_le_of_ne hx_uioc.2 hx_ne⟩]
      rfl
    have h_int_whm :
        IntervalIntegrable (fun y ↦ twistWeight z y * hm y) MeasureTheory.volume 0 1 := by
      refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
        ((measurable_twistWeight z).mul
          (measurable_iter_exactTwistedTransferOp z m)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [norm_mul]
      exact (mul_le_mul (norm_twistWeight_le_one z y)
        (norm_iter_exactTwistedTransferOp_le_one z m y) (norm_nonneg _) zero_le_one).trans
        (by norm_num)
    rw [Function.iterate_succ_apply']
    change (∫ x in (0 : ℝ)..1, exactTwistedTransferOp z hm x * g x) = _
    have hrew :
        (∫ x in (0 : ℝ)..1, (twistWeight z x * hm x) * g (doublingMap x)) =
          ∫ x in (0 : ℝ)..1,
            (exactTwistedTransferOp z)^[m] (fun _ ↦ 1) x * (twistWeight z x * g (doublingMap x)) :=
      intervalIntegral.integral_congr fun x _ ↦ by dsimp only [hm]; ring
    rw [h_congr, integral_transferOpZero_mul h_int_whm hg ⟨C, fun y _ ↦ hg_bdd y⟩, hrew]
    let g' : ℝ → ℂ := fun y ↦ twistWeight z y * g (doublingMap y)
    have hg'_meas : Measurable g' := (measurable_twistWeight z).mul (hg.comp measurable_doublingMap)
    have hg'_bdd : ∀ y : ℝ, ‖g' y‖ ≤ max C 0 := fun y ↦ by
      dsimp only [g']; rw [norm_mul]
      exact (mul_le_mul (norm_twistWeight_le_one z y)
        ((hg_bdd (doublingMap y)).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one).trans
        (one_mul (max C 0)).le
    rw [ih hg'_meas hg'_bdd]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [g']
    rw [Finset.prod_range_succ, Function.iterate_succ_apply']
    ring

/-- Nagaev's identity (`main.tex:857-860`):
`∫_0^1 u_p(ξ, x) dx = ∫_0^1 (ℒ_{ξ / √p})^p 1 x dx`. -/
theorem integral_charFunProduct_eq_integral_iter_exactTwistedTransferOp (p : ℕ) (ξ : ℝ) :
    (∫ x in (0 : ℝ)..1, charFunProduct p ξ x) =
      ∫ x in (0 : ℝ)..1, (exactTwistedTransferOp (ξ / Real.sqrt p))^[p] (fun _ ↦ 1) x := by
  have h1 := integral_iter_exactTwistedTransferOp_mul (ξ / Real.sqrt p) p
    (g := fun _ ↦ 1) (C := 1) measurable_const (fun _ ↦ by rw [norm_one])
  simp only [mul_one] at h1
  rw [h1]
  have hprod : (2 : ℂ)⁻¹ ^ p = ∏ _k ∈ Finset.range p, ((1 / 2 : ℝ) : ℂ) := by
    rw [Finset.prod_const, Finset.card_range]; push_cast; ring_nf
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [charFunProduct_def, hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  unfold twistWeight; push_cast; ring_nf

/-! ### `C^1` contraction and resolvent of `transferOpZero` -/

/-- Continuously differentiable complex-valued function on `[-1, 2]` with derivative on `(-1, 2)`
extending continuously to `[-1, 2]`. -/
structure C1Fun where
  /-- Underlying function `ℝ → ℂ`. -/
  toFun : ℝ → ℂ
  /-- Continuous derivative on `[-1, 2]`. -/
  deriv : ℝ → ℂ
  /-- Pointwise differentiability on `(-1, 2)`. -/
  hasDerivAt : ∀ x ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt toFun (deriv x) x
  /-- Continuity of `deriv` on `[-1, 2]`. -/
  continuousOn_deriv : ContinuousOn deriv (Set.Icc (-1 : ℝ) 2)

theorem C1Fun.continuousOn_toFun_Ioo (h : C1Fun) : ContinuousOn h.toFun (Set.Ioo (-1 : ℝ) 2) :=
  fun x hx ↦ (h.hasDerivAt x hx).continuousAt.continuousWithinAt

theorem C1Fun.continuousOn_toFun (h : C1Fun) : ContinuousOn h.toFun (Set.Icc (0 : ℝ) 1) := by
  refine h.continuousOn_toFun_Ioo.mono fun x hx ↦ ?_
  have hx1 : (0 : ℝ) ≤ x := hx.1
  have hx2 : x ≤ (1 : ℝ) := hx.2
  exact ⟨by linarith, by linarith⟩

theorem intervalIntegrable_Icc01 {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable f MeasureTheory.volume 0 1 := by
  refine (hf.mono ?_).intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]

/-- Supremum norm of `f : ℝ → ℂ` on `[0, 1]`. -/
def supNorm01 (f : ℝ → ℂ) : ℝ :=
  sSup ((fun x ↦ ‖f x‖) '' Set.Icc (0 : ℝ) 1)

theorem supNorm01_def (f : ℝ → ℂ) :
    supNorm01 f = sSup ((fun x ↦ ‖f x‖) '' Set.Icc (0 : ℝ) 1) := by
  simp [supNorm01]

theorem norm_le_supNorm01 {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : ‖f x‖ ≤ supNorm01 f :=
  le_csSup (isCompact_Icc.bddAbove_image (continuous_norm.comp_continuousOn hf)) ⟨x, hx, rfl⟩

theorem supNorm01_nonneg {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    0 ≤ supNorm01 f :=
  (norm_nonneg (f 0)).trans (norm_le_supNorm01 hf ⟨le_rfl, zero_le_one⟩)

theorem supNorm01_le {f : ℝ → ℂ} {C : ℝ}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ≤ C) : supNorm01 f ≤ C := by
  refine csSup_le ⟨‖f 0‖, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩; exact h x hx

/-- `C^1` norm `‖h‖_{C^1} = ‖h‖_∞ + ‖h'‖_∞` on `[0, 1]`. -/
def c1Norm01 (h : C1Fun) : ℝ :=
  supNorm01 h.toFun + supNorm01 h.deriv

theorem c1Norm01_def (h : C1Fun) :
    c1Norm01 h = supNorm01 h.toFun + supNorm01 h.deriv := by
  simp [c1Norm01]

theorem C1Fun.continuousOn_deriv_Icc01 (h : C1Fun) :
    ContinuousOn h.deriv (Set.Icc (0 : ℝ) 1) :=
  h.continuousOn_deriv.mono
    (Set.Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (1 : ℝ) ≤ 2))

theorem c1Norm01_nonneg (h : C1Fun) : 0 ≤ c1Norm01 h :=
  add_nonneg (supNorm01_nonneg h.continuousOn_toFun) (supNorm01_nonneg h.continuousOn_deriv_Icc01)

theorem supNorm01_toFun_le_c1Norm01 (h : C1Fun) : supNorm01 h.toFun ≤ c1Norm01 h := by
  unfold c1Norm01
  linarith [supNorm01_nonneg h.continuousOn_deriv_Icc01]

/-- Constant function `1` as a `C1Fun`. -/
def oneC1 : C1Fun where
  toFun _ := 1
  deriv _ := 0
  hasDerivAt _ _ := hasDerivAt_const _ _
  continuousOn_deriv := continuousOn_const

@[simp]
theorem oneC1_toFun (x : ℝ) : oneC1.toFun x = 1 := by
  simp [oneC1]

/-- Pointwise sum of two `C1Fun` elements. -/
def addC1 (h₁ h₂ : C1Fun) : C1Fun where
  toFun x := h₁.toFun x + h₂.toFun x
  deriv x := h₁.deriv x + h₂.deriv x
  hasDerivAt x hx := (h₁.hasDerivAt x hx).add (h₂.hasDerivAt x hx)
  continuousOn_deriv := h₁.continuousOn_deriv.add h₂.continuousOn_deriv

@[simp]
theorem addC1_toFun (h₁ h₂ : C1Fun) (x : ℝ) :
    (addC1 h₁ h₂).toFun x = h₁.toFun x + h₂.toFun x := by
  simp [addC1]

/-- Pointwise difference of two `C1Fun` elements. -/
def subC1 (h₁ h₂ : C1Fun) : C1Fun where
  toFun x := h₁.toFun x - h₂.toFun x
  deriv x := h₁.deriv x - h₂.deriv x
  hasDerivAt x hx := (h₁.hasDerivAt x hx).sub (h₂.hasDerivAt x hx)
  continuousOn_deriv := h₁.continuousOn_deriv.sub h₂.continuousOn_deriv

@[simp]
theorem subC1_toFun (h₁ h₂ : C1Fun) (x : ℝ) :
    (subC1 h₁ h₂).toFun x = h₁.toFun x - h₂.toFun x := by
  simp [subC1]

/-- Scalar multiple `c • h` of a `C1Fun` element. -/
def smulC1 (c : ℂ) (h : C1Fun) : C1Fun where
  toFun x := c * h.toFun x
  deriv x := c * h.deriv x
  hasDerivAt x hx := (h.hasDerivAt x hx).const_mul c
  continuousOn_deriv := continuousOn_const.mul h.continuousOn_deriv

@[simp]
theorem smulC1_toFun (c : ℂ) (h : C1Fun) (x : ℝ) :
    (smulC1 c h).toFun x = c * h.toFun x := by
  simp [smulC1]

theorem c1Norm01_add_le (h₁ h₂ : C1Fun) :
    c1Norm01 (addC1 h₁ h₂) ≤ c1Norm01 h₁ + c1Norm01 h₂ := by
  have hf := supNorm01_le (f := (addC1 h₁ h₂).toFun) fun x hx ↦ (norm_add_le _ _).trans
    (add_le_add (norm_le_supNorm01 h₁.continuousOn_toFun hx)
      (norm_le_supNorm01 h₂.continuousOn_toFun hx))
  have hd := supNorm01_le (f := (addC1 h₁ h₂).deriv) fun x hx ↦ (norm_add_le _ _).trans
    (add_le_add (norm_le_supNorm01 h₁.continuousOn_deriv_Icc01 hx)
      (norm_le_supNorm01 h₂.continuousOn_deriv_Icc01 hx))
  unfold c1Norm01; linarith

theorem c1Norm01_smul_le (c : ℂ) (h : C1Fun) :
    c1Norm01 (smulC1 c h) ≤ ‖c‖ * c1Norm01 h := by
  have hf := supNorm01_le (f := (smulC1 c h).toFun) fun x hx ↦ by
    rw [smulC1, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_supNorm01 h.continuousOn_toFun hx) (norm_nonneg _)
  have hd := supNorm01_le (f := (smulC1 c h).deriv) fun x hx ↦ by
    rw [smulC1, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_le_supNorm01 h.continuousOn_deriv_Icc01 hx) (norm_nonneg _)
  unfold c1Norm01; nlinarith

theorem half_mem_Ioo12 {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 2) : x / 2 ∈ Set.Ioo (-1 : ℝ) 2 := by
  have h1 := hx.1; have h2 := hx.2; exact ⟨by linarith, by linarith⟩

theorem half_add_half_mem_Ioo12 {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 2) :
    1 / 2 + x / 2 ∈ Set.Ioo (-1 : ℝ) 2 := by
  have h1 := hx.1; have h2 := hx.2; exact ⟨by linarith, by linarith⟩

theorem half_mem_Icc12 {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 2) : x / 2 ∈ Set.Icc (-1 : ℝ) 2 := by
  have h1 := hx.1; have h2 := hx.2; exact ⟨by linarith, by linarith⟩

theorem half_add_half_mem_Icc12 {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 2) :
    1 / 2 + x / 2 ∈ Set.Icc (-1 : ℝ) 2 := by
  have h1 := hx.1; have h2 := hx.2; exact ⟨by linarith, by linarith⟩

theorem half_mem_Icc01 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : x / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := hx.1; have h2 := hx.2; exact ⟨by linarith, by linarith⟩

theorem half_add_half_mem_Icc01 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 + x / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := hx.1; have h2 := hx.2; exact ⟨by linarith, by linarith⟩

theorem continuousOn_comp_half {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 2)) :
    ContinuousOn (fun x ↦ f (x / 2)) (Set.Icc (-1 : ℝ) 2) :=
  hf.comp (continuous_id.div_const 2).continuousOn (fun _ hx ↦ half_mem_Icc12 hx)

theorem continuousOn_comp_half_add_half {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 2)) :
    ContinuousOn (fun x ↦ f (1 / 2 + x / 2)) (Set.Icc (-1 : ℝ) 2) :=
  hf.comp (continuous_const.add (continuous_id.div_const 2)).continuousOn
    (fun _ hx ↦ half_add_half_mem_Icc12 hx)

theorem hasDerivAt_comp_half {f f' : ℝ → ℂ} {x : ℝ} (hf : HasDerivAt f (f' (x / 2)) (x / 2)) :
    HasDerivAt (fun y ↦ f (y / 2)) (((1 / 2 : ℝ) : ℂ) * f' (x / 2)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2 : ℝ) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const ((2 : ℝ)⁻¹)
  simpa [Function.comp_def, Complex.real_smul, mul_comm] using hf.scomp x hlin

theorem hasDerivAt_comp_half_add_half {f f' : ℝ → ℂ} {x : ℝ}
    (hf : HasDerivAt f (f' (1 / 2 + x / 2)) (1 / 2 + x / 2)) :
    HasDerivAt (fun y ↦ f (1 / 2 + y / 2)) (((1 / 2 : ℝ) : ℂ) * f' (1 / 2 + x / 2)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 / 2 + y / 2) (1 / 2 : ℝ) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).mul_const ((2 : ℝ)⁻¹)).const_add (1 / 2 : ℝ)
  simpa [Function.comp_def, Complex.real_smul, mul_comm] using hf.scomp x hlin

/-- Action of `transferOpZero` on `C1Fun`. -/
@[expose] def transferOpZeroC1 (h : C1Fun) : C1Fun where
  toFun := transferOpZero h.toFun
  deriv x := ((1 / 4 : ℝ) : ℂ) * (h.deriv (x / 2) + h.deriv (1 / 2 + x / 2))
  hasDerivAt x hx := by
    have hd1 := hasDerivAt_comp_half (h.hasDerivAt (x / 2) (half_mem_Ioo12 hx))
    have hd2 := hasDerivAt_comp_half_add_half
      (h.hasDerivAt (1 / 2 + x / 2) (half_add_half_mem_Ioo12 hx))
    have hfun : transferOpZero h.toFun =
        fun y ↦ ((1 / 2 : ℝ) : ℂ) * (h.toFun (y / 2) + h.toFun (1 / 2 + y / 2)) :=
      funext (transferOpZero_def h.toFun)
    rw [hfun]
    convert (hd1.add hd2).const_mul ((1 / 2 : ℝ) : ℂ) using 1
    push_cast; ring
  continuousOn_deriv := continuousOn_const.mul
    ((continuousOn_comp_half h.continuousOn_deriv).add
      (continuousOn_comp_half_add_half h.continuousOn_deriv))

private lemma supNorm01_transferOpZeroC1_deriv_le (h : C1Fun) :
    supNorm01 (transferOpZeroC1 h).deriv ≤ (1 / 2 : ℝ) * supNorm01 h.deriv := by
  refine supNorm01_le fun x hx ↦ ?_
  dsimp only [transferOpZeroC1]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have htri := (norm_add_le _ _).trans (add_le_add
    (norm_le_supNorm01 h.continuousOn_deriv_Icc01 (half_mem_Icc01 hx))
    (norm_le_supNorm01 h.continuousOn_deriv_Icc01 (half_add_half_mem_Icc01 hx)))
  linarith

private lemma supNorm01_iter_transferOpZeroC1_deriv_le (h : C1Fun) (n : ℕ) :
    supNorm01 ((transferOpZeroC1)^[n] h).deriv ≤ (1 / 2 : ℝ) ^ n * supNorm01 h.deriv := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 := supNorm01_transferOpZeroC1_deriv_le ((transferOpZeroC1)^[n] h)
    calc supNorm01 (transferOpZeroC1 ((transferOpZeroC1)^[n] h)).deriv
        ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * supNorm01 h.deriv) := by linarith
      _ = (1 / 2 : ℝ) ^ (n + 1) * supNorm01 h.deriv := by rw [pow_succ']; ring

private lemma exists_re_eq_zero_of_integral_eq_zero {h : C1Fun}
    (hmean : (∫ x in (0 : ℝ)..1, h.toFun x) = 0) :
    ∃ x₀ ∈ Set.Icc (0 : ℝ) 1, (h.toFun x₀).re = 0 := by
  let u : ℝ → ℝ := fun x ↦ (h.toFun x).re
  have hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn h.continuousOn_toFun
  have hu_int : (∫ x in (0 : ℝ)..1, u x) = 0 := by
    simpa [u, hmean] using
      Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_Icc01 h.continuousOn_toFun)
  have h_not_pos : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < u x := fun hpos ↦ by
    have hgt := intervalIntegral.integral_pos zero_lt_one hu_cont
      (fun x hx ↦ le_of_lt (hpos x ⟨le_of_lt hx.1, hx.2⟩))
      ⟨0, ⟨le_rfl, zero_le_one⟩, hpos 0 ⟨le_rfl, zero_le_one⟩⟩
    linarith
  have h_not_neg : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, u x < 0 := fun hneg ↦ by
    have hlt := intervalIntegral.integral_pos zero_lt_one hu_cont.neg
      (fun x hx ↦ by
        rw [Pi.neg_apply]
        linarith [hneg x ⟨le_of_lt hx.1, hx.2⟩])
      ⟨0, ⟨le_rfl, zero_le_one⟩, by
        rw [Pi.neg_apply]
        linarith [hneg 0 ⟨le_rfl, zero_le_one⟩]⟩
    change 0 < ∫ x in (0 : ℝ)..1, -u x at hlt
    rw [intervalIntegral.integral_neg, hu_int, neg_zero] at hlt
    linarith
  push Not at h_not_pos h_not_neg
  obtain ⟨x₁, hx₁, hle1⟩ := h_not_pos
  obtain ⟨x₂, hx₂, hle2⟩ := h_not_neg
  rcases le_total x₁ x₂ with h12 | h21
  · obtain ⟨x₀, hx₀, heq⟩ := intermediate_value_Icc h12
      (hu_cont.mono (Set.Icc_subset_Icc hx₁.1 hx₂.2)) ⟨hle1, hle2⟩
    exact ⟨x₀, ⟨le_trans hx₁.1 hx₀.1, le_trans hx₀.2 hx₂.2⟩, heq⟩
  · obtain ⟨x₀, hx₀, heq⟩ := intermediate_value_Icc' h21
      (hu_cont.mono (Set.Icc_subset_Icc hx₂.1 hx₁.2)) ⟨hle1, hle2⟩
    exact ⟨x₀, ⟨le_trans hx₂.1 hx₀.1, le_trans hx₀.2 hx₁.2⟩, heq⟩

private lemma exists_im_eq_zero_of_integral_eq_zero {h : C1Fun}
    (hmean : (∫ x in (0 : ℝ)..1, h.toFun x) = 0) :
    ∃ y₀ ∈ Set.Icc (0 : ℝ) 1, (h.toFun y₀).im = 0 := by
  let hI : C1Fun := smulC1 (-Complex.I) h
  have hmeanI : (∫ x in (0 : ℝ)..1, hI.toFun x) = 0 := by
    change (∫ x in (0 : ℝ)..1, (-Complex.I) * h.toFun x) = 0
    rw [intervalIntegral.integral_const_mul, hmean, mul_zero]
  obtain ⟨y₀, hy₀, hre⟩ := exists_re_eq_zero_of_integral_eq_zero hmeanI
  exact ⟨y₀, hy₀, by simpa [hI, smulC1] using hre⟩

private lemma supNorm01_toFun_le_of_integral_eq_zero {h : C1Fun}
    (hmean : (∫ x in (0 : ℝ)..1, h.toFun x) = 0) :
    supNorm01 h.toFun ≤ 2 * supNorm01 h.deriv := by
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_re_eq_zero_of_integral_eq_zero hmean
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := exists_im_eq_zero_of_integral_eq_zero hmean
  have hD_nonneg : 0 ≤ supNorm01 h.deriv := supNorm01_nonneg h.continuousOn_deriv_Icc01
  refine supNorm01_le fun x hx ↦ ?_
  have hmvt_re := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy ↦ by
      have hy1 : (0 : ℝ) ≤ y := hy.1
      have hy2 : y ≤ (1 : ℝ) := hy.2
      simpa [Function.comp_def] using (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
        (h.hasDerivAt y ⟨by linarith, by linarith⟩)).hasDerivWithinAt)
    (fun y hy ↦ (Complex.abs_re_le_norm (h.deriv y)).trans
      (norm_le_supNorm01 h.continuousOn_deriv_Icc01 hy))
    (convex_Icc (0 : ℝ) 1) hx₀ hx
  have hmvt_im := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy ↦ by
      have hy1 : (0 : ℝ) ≤ y := hy.1
      have hy2 : y ≤ (1 : ℝ) := hy.2
      simpa [Function.comp_def] using (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y
        (h.hasDerivAt y ⟨by linarith, by linarith⟩)).hasDerivWithinAt)
    (fun y hy ↦ (Complex.abs_im_le_norm (h.deriv y)).trans
      (norm_le_supNorm01 h.continuousOn_deriv_Icc01 hy))
    (convex_Icc (0 : ℝ) 1) hy₀ hx
  rw [hx₀_eq, sub_zero, Real.norm_eq_abs] at hmvt_re
  rw [hy₀_eq, sub_zero, Real.norm_eq_abs] at hmvt_im
  have hx1 : (0 : ℝ) ≤ x := hx.1
  have hx2 : x ≤ (1 : ℝ) := hx.2
  have hx₀1 : (0 : ℝ) ≤ x₀ := hx₀.1
  have hx₀2 : x₀ ≤ (1 : ℝ) := hx₀.2
  have hy₀1 : (0 : ℝ) ≤ y₀ := hy₀.1
  have hy₀2 : y₀ ≤ (1 : ℝ) := hy₀.2
  have hdist1 : ‖x - x₀‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  have hdist2 : ‖x - y₀‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  have hre_le := hmvt_re.trans (mul_le_mul_of_nonneg_left hdist1 hD_nonneg)
  have him_le := hmvt_im.trans (mul_le_mul_of_nonneg_left hdist2 hD_nonneg)
  linarith [Complex.norm_le_abs_re_add_abs_im (h.toFun x)]

private lemma integral_iter_transferOpZeroC1_eq_zero {g : C1Fun}
    (hmean : (∫ x in (0 : ℝ)..1, g.toFun x) = 0) (n : ℕ) :
    (∫ x in (0 : ℝ)..1, ((transferOpZeroC1)^[n] g).toFun x) = 0 := by
  induction n with
  | zero => simpa using hmean
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (integral_transferOpZero
      (intervalIntegrable_Icc01 ((transferOpZeroC1)^[n] g).continuousOn_toFun)).trans ih

private lemma summable_half_pow_mul (C : ℝ) : Summable (fun n : ℕ ↦ C * (1 / 2 : ℝ) ^ n) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C

private lemma norm_iter_transferOpZeroC1_toFun_le {g : C1Fun}
    (hmean : (∫ x in (0 : ℝ)..1, g.toFun x) = 0) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ‖((transferOpZeroC1)^[n] g).toFun x‖ ≤ (2 * supNorm01 g.deriv) * (1 / 2 : ℝ) ^ n := by
  have h1 := norm_le_supNorm01 ((transferOpZeroC1)^[n] g).continuousOn_toFun hx
  have h2 := supNorm01_toFun_le_of_integral_eq_zero (integral_iter_transferOpZeroC1_eq_zero hmean n)
  have h3 := supNorm01_iter_transferOpZeroC1_deriv_le g n
  linarith

/-- Sup norm on `[-1, 2]` for derivative estimates across `[-1, 2]`. -/
def supNorm12 (f : ℝ → ℂ) : ℝ :=
  sSup ((fun x ↦ ‖f x‖) '' Set.Icc (-1 : ℝ) 2)

theorem norm_le_supNorm12 {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 2)) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 2) : ‖f x‖ ≤ supNorm12 f :=
  le_csSup (isCompact_Icc.bddAbove_image (continuous_norm.comp_continuousOn hf)) ⟨x, hx, rfl⟩

theorem supNorm12_nonneg {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 2)) :
    0 ≤ supNorm12 f :=
  (norm_nonneg (f 0)).trans (norm_le_supNorm12 hf ⟨by norm_num, by norm_num⟩)

theorem supNorm12_le {f : ℝ → ℂ} {C : ℝ}
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 2, ‖f x‖ ≤ C) : supNorm12 f ≤ C := by
  refine csSup_le ⟨‖f 0‖, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩; exact h x hx

private lemma supNorm12_iter_transferOpZeroC1_deriv_le (h : C1Fun) (n : ℕ) :
    supNorm12 ((transferOpZeroC1)^[n] h).deriv ≤ (1 / 2 : ℝ) ^ n * supNorm12 h.deriv := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 : supNorm12 (transferOpZeroC1 ((transferOpZeroC1)^[n] h)).deriv ≤
        (1 / 2 : ℝ) * supNorm12 ((transferOpZeroC1)^[n] h).deriv := by
      refine supNorm12_le fun x hx ↦ ?_
      dsimp only [transferOpZeroC1]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      have htri := (norm_add_le _ _).trans (add_le_add
        (norm_le_supNorm12 ((transferOpZeroC1)^[n] h).continuousOn_deriv (half_mem_Icc12 hx))
        (norm_le_supNorm12 ((transferOpZeroC1)^[n] h).continuousOn_deriv
          (half_add_half_mem_Icc12 hx)))
      linarith
    calc supNorm12 (transferOpZeroC1 ((transferOpZeroC1)^[n] h)).deriv
        ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * supNorm12 h.deriv) := by linarith
      _ = (1 / 2 : ℝ) ^ (n + 1) * supNorm12 h.deriv := by rw [pow_succ']; ring

/-- Existence of a mean-zero `C^1` solution `ψ` to `(I - L_0) ψ = g` for every mean-zero
`g : C1Fun` (`main.tex:880-889`). -/
theorem exists_resolventC1 {g : C1Fun} (hmean : (∫ x in (0 : ℝ)..1, g.toFun x) = 0) :
    ∃ ψ : C1Fun,
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ψ.toFun x - transferOpZero ψ.toFun x = g.toFun x) ∧
      (∫ x in (0 : ℝ)..1, ψ.toFun x) = 0 := by
  let toFun : ℝ → ℂ := fun x ↦ ∑' n : ℕ, ((transferOpZeroC1)^[n] g).toFun x
  let deriv : ℝ → ℂ := fun x ↦ ∑' n : ℕ, ((transferOpZeroC1)^[n] g).deriv x
  have h_summ_toFun : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      Summable (fun n : ℕ ↦ ((transferOpZeroC1)^[n] g).toFun y) := fun y hy ↦
    Summable.of_norm_bounded (summable_half_pow_mul (2 * supNorm01 g.deriv)) fun n ↦
      norm_iter_transferOpZeroC1_toFun_le hmean n hy
  have h_deriv_bound : ∀ (n : ℕ) {y : ℝ}, y ∈ Set.Icc (-1 : ℝ) 2 →
      ‖((transferOpZeroC1)^[n] g).deriv y‖ ≤ supNorm12 g.deriv * (1 / 2 : ℝ) ^ n := fun n y hy ↦
    (norm_le_supNorm12 ((transferOpZeroC1)^[n] g).continuousOn_deriv hy).trans
      ((supNorm12_iter_transferOpZeroC1_deriv_le g n).trans_eq (mul_comm _ _))
  let ψ : C1Fun :=
    { toFun := toFun
      deriv := deriv
      hasDerivAt := fun x hx ↦ hasDerivAt_tsum_of_isPreconnected
        (summable_half_pow_mul (supNorm12 g.deriv)) isOpen_Ioo isPreconnected_Ioo
        (fun n y hy ↦ ((transferOpZeroC1)^[n] g).hasDerivAt y hy)
        (fun n y hy ↦ h_deriv_bound n ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
        ⟨by norm_num, by norm_num⟩ (h_summ_toFun 0 ⟨le_rfl, zero_le_one⟩) hx
      continuousOn_deriv := continuousOn_tsum
        (fun n ↦ ((transferOpZeroC1)^[n] g).continuousOn_deriv)
        (summable_half_pow_mul (supNorm12 g.deriv)) (fun n _ hy ↦ h_deriv_bound n hy) }
  refine ⟨ψ, ?_, ?_⟩
  · intro x hx
    have hs1 := h_summ_toFun (x / 2) (half_mem_Icc01 hx)
    have hs2 := h_summ_toFun (1 / 2 + x / 2) (half_add_half_mem_Icc01 hx)
    have hshift :
        transferOpZero toFun x = ∑' n : ℕ, ((transferOpZeroC1)^[n + 1] g).toFun x := by
      rw [transferOpZero_def, ← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [Function.iterate_succ_apply']; rfl
    change (∑' n : ℕ, ((transferOpZeroC1)^[n] g).toFun x) - transferOpZero toFun x = g.toFun x
    rw [hshift, ← (h_summ_toFun x hx).sum_add_tsum_nat_add 1, Finset.sum_range_one,
      Function.iterate_zero, id_eq]
    ring
  · have hint := intervalIntegrable_Icc01 ψ.continuousOn_toFun
    have h_bound : ∀ N : ℕ,
        ‖∫ x in (0 : ℝ)..1, ψ.toFun x‖ ≤ (4 * supNorm01 g.deriv) * (1 / 2 : ℝ) ^ N := by
      intro N
      have h_psum :
          IntervalIntegrable
            (fun x ↦ ∑ n ∈ Finset.range N, ((transferOpZeroC1)^[n] g).toFun x)
            MeasureTheory.volume 0 1 ∧
          (∫ x in (0 : ℝ)..1, ∑ n ∈ Finset.range N, ((transferOpZeroC1)^[n] g).toFun x) = 0 := by
        induction N with
        | zero => simp
        | succ N ih =>
          have hterm := intervalIntegrable_Icc01 ((transferOpZeroC1)^[N] g).continuousOn_toFun
          have hsum_eq :
              (fun x ↦ ∑ n ∈ Finset.range (N + 1), ((transferOpZeroC1)^[n] g).toFun x) =
                fun x ↦ (∑ n ∈ Finset.range N, ((transferOpZeroC1)^[n] g).toFun x) +
                  ((transferOpZeroC1)^[N] g).toFun x := by
            ext x; rw [Finset.sum_range_succ]
          rw [hsum_eq]
          refine ⟨ih.1.add hterm, ?_⟩
          rw [intervalIntegral.integral_add ih.1 hterm, ih.2,
            integral_iter_transferOpZeroC1_eq_zero hmean N, add_zero]
      rw [← sub_zero (∫ x in (0 : ℝ)..1, ψ.toFun x), ← h_psum.2,
        ← intervalIntegral.integral_sub hint h_psum.1]
      calc ‖∫ x in (0 : ℝ)..1,
              (ψ.toFun x - ∑ n ∈ Finset.range N, ((transferOpZeroC1)^[n] g).toFun x)‖
          ≤ ((4 * supNorm01 g.deriv) * (1 / 2 : ℝ) ^ N) * |(1 : ℝ) - 0| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
              rw [Set.uIoc_of_le zero_le_one] at hx
              have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, hx.2⟩
              change ‖(∑' n : ℕ, ((transferOpZeroC1)^[n] g).toFun x) -
                  ∑ n ∈ Finset.range N, ((transferOpZeroC1)^[n] g).toFun x‖ ≤ _
              rw [← (h_summ_toFun x hx01).sum_add_tsum_nat_add N, add_sub_cancel_left]
              have h_tail_summ : Summable (fun k : ℕ ↦
                  ((2 * supNorm01 g.deriv) * (1 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ k) :=
                summable_half_pow_mul _
              have h_term_le : ∀ k : ℕ,
                  ‖((transferOpZeroC1)^[k + N] g).toFun x‖ ≤
                    ((2 * supNorm01 g.deriv) * (1 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ k := fun k ↦ by
                calc ‖((transferOpZeroC1)^[k + N] g).toFun x‖
                    ≤ (2 * supNorm01 g.deriv) * (1 / 2 : ℝ) ^ (k + N) :=
                        norm_iter_transferOpZeroC1_toFun_le hmean (k + N) hx01
                  _ = ((2 * supNorm01 g.deriv) * (1 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ k := by
                        rw [pow_add]; ring
              have h_norm_summ : Summable (fun k : ℕ ↦ ‖((transferOpZeroC1)^[k + N] g).toFun x‖) :=
                Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_term_le h_tail_summ
              calc ‖∑' k : ℕ, ((transferOpZeroC1)^[k + N] g).toFun x‖
                  ≤ ∑' k : ℕ, ‖((transferOpZeroC1)^[k + N] g).toFun x‖ :=
                      norm_tsum_le_tsum_norm h_norm_summ
                _ ≤ ∑' k : ℕ, ((2 * supNorm01 g.deriv) * (1 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ k :=
                      h_norm_summ.tsum_le_tsum h_term_le h_tail_summ
                _ = (4 * supNorm01 g.deriv) * (1 / 2 : ℝ) ^ N := by
                      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
                      norm_num; ring
        _ = (4 * supNorm01 g.deriv) * (1 / 2 : ℝ) ^ N := by norm_num
    have h_lim :
        Filter.Tendsto (fun N : ℕ ↦ (4 * supNorm01 g.deriv) * (1 / 2 : ℝ) ^ N)
          Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [mul_zero] using hpow.const_mul (4 * supNorm01 g.deriv)
    exact norm_le_zero_iff.mp (ge_of_tendsto' h_lim h_bound)

end

end Papers.arxiv_2311_10064
