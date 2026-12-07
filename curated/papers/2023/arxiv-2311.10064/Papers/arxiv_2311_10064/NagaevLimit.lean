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

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2311_10064.Defs
public import Papers.arxiv_2311_10064.RiemannApprox
public import Papers.arxiv_2311_10064.TransferOperator

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nagaev Spectral Perturbation and Asymptotic Normality of Dyadic Line Deviations

Formalization of the spectral perturbation analysis in Section 4 and Proposition 3 of
`arXiv:2311.10064v1` (*Analyzing Deviations of Dyadic Lines in Fast Hough Transform*), under
standard Lean axioms:

1. **Analyticity and Taylor expansion of `ℒ_z` on `C^1`**: third-order expansion of
   `exactTwistedTransferOp z` around `z = 0`, uniform stability `‖ℒ_z^m h‖_{C^1} ≤ 2 ‖h‖_{C^1}`,
   and leading eigenvalue curvature `μ_2 = -1 / 96` (`main.tex:892-901`).
2. **Nagaev spectral limit**: convergence `∫_0^1 (ℒ_{ξ / √p})^p 1 x dx → exp(-ξ^2 / 96)` and
   `∫_0^1 charFunProduct p ξ x dx → exp(-ξ^2 / 96)` as `p → ∞` (`main.tex:903-909`).
3. **Asymptotic normality (Proposition 3)**: pointwise convergence of
   characteristic functions of `√48 * E(x, t) / √p` to `exp(-ξ^2 / 2)`, convergence in
   distribution to `gaussianReal 0 1`, and uniform Kolmogorov convergence of both `≤ a` and `< a`
   cumulative distribution functions to the standard normal CDF (`main.tex:253-262`).
-/

public section

namespace Papers.arxiv_2311_10064

noncomputable section

local instance instIsProbabilityMeasureUniformImageMeasure (p : ℕ) :
    MeasureTheory.IsProbabilityMeasure (uniformImageMeasure p) :=
  PMF.toMeasure.isProbabilityMeasure (uniformImagePMF p)

private lemma norm_exp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_one_add_exp_I_mul_ofReal_le (r : ℝ) :
    ‖1 + Complex.exp (Complex.I * (r : ℂ))‖ ≤ 2 :=
  (norm_add_le _ _).trans (by rw [norm_one, norm_exp_I_mul_ofReal]; norm_num)

/-! ### Taylor expansion of `exactTwistedTransferOp z` and eigenvalue asymptotics -/

private def twistedOp1 (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((1 / 4 : ℝ) : ℂ) *
    (h (x / 2) * (Complex.I * ((-x / 2 : ℝ) : ℂ)) +
      h (1 / 2 + x / 2) * (Complex.I * (((1 - x) / 2 : ℝ) : ℂ)))

private def twistedOp2 (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((1 / 4 : ℝ) : ℂ) *
    (h (x / 2) * (-((-x / 2 : ℝ) : ℂ) ^ 2 / 2) +
      h (1 / 2 + x / 2) * (-(((1 - x) / 2 : ℝ) : ℂ) ^ 2 / 2))

private def twistedOp3 (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((1 / 4 : ℝ) : ℂ) *
    (h (x / 2) * (-Complex.I * ((-x / 2 : ℝ) : ℂ) ^ 3 / 6) +
      h (1 / 2 + x / 2) * (-Complex.I * (((1 - x) / 2 : ℝ) : ℂ) ^ 3 / 6))

private def expTail4 (w : ℂ) : ℂ := Complex.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)

private def expTail3 (w : ℂ) : ℂ := Complex.exp w - (1 + w + w ^ 2 / 2)

private def twistedRem (z : ℝ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((1 / 4 : ℝ) : ℂ) *
    (h (x / 2) * expTail4 (Complex.I * (z : ℂ) * ((-x / 2 : ℝ) : ℂ)) +
      h (1 / 2 + x / 2) * expTail4 (Complex.I * (z : ℂ) * (((1 - x) / 2 : ℝ) : ℂ)))

private lemma exactTwistedTransferOp_expand (z : ℝ) (h : ℝ → ℂ) (x : ℝ) :
    exactTwistedTransferOp z h x =
      transferOpZero h x + (z : ℂ) * twistedOp1 h x + (z : ℂ) ^ 2 * twistedOp2 h x +
        (z : ℂ) ^ 3 * twistedOp3 h x + twistedRem z h x := by
  rw [exactTwistedTransferOp_def, transferOpZero_def]
  unfold twistedOp1 twistedOp2 twistedOp3 twistedRem expTail4
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hI2]; ring
  push_cast
  linear_combination
    ((1 / 4 : ℂ) * h (x / 2) * ((z : ℂ) ^ 2 * (-(x : ℂ) / 2) ^ 2 / 2)) * hI2 +
    ((1 / 4 : ℂ) * h (x / 2) * ((z : ℂ) ^ 3 * (-(x : ℂ) / 2) ^ 3 / 6)) * hI3 +
    ((1 / 4 : ℂ) * h (1 / 2 + x / 2) * ((z : ℂ) ^ 2 * ((1 - (x : ℂ)) / 2) ^ 2 / 2)) * hI2 +
    ((1 / 4 : ℂ) * h (1 / 2 + x / 2) * ((z : ℂ) ^ 3 * ((1 - (x : ℂ)) / 2) ^ 3 / 6)) * hI3

private lemma continuousOn_neg_half_ofReal :
    ContinuousOn (fun x : ℝ ↦ ((-x / 2 : ℝ) : ℂ)) (Set.Icc (-1 : ℝ) 2) :=
  Complex.continuous_ofReal.comp_continuousOn (continuous_id.neg.div_const 2).continuousOn

private lemma continuousOn_one_sub_half_ofReal :
    ContinuousOn (fun x : ℝ ↦ (((1 - x) / 2 : ℝ) : ℂ)) (Set.Icc (-1 : ℝ) 2) :=
  Complex.continuous_ofReal.comp_continuousOn
    ((continuous_const.sub continuous_id).div_const 2).continuousOn

private lemma hasDerivAt_neg_half_ofReal (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ((-y / 2 : ℝ) : ℂ)) ((-1 / 2 : ℝ) : ℂ) x := by
  have hr : HasDerivAt (fun y : ℝ ↦ -y / 2) (-1 / 2 : ℝ) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).neg.mul_const ((2 : ℝ)⁻¹)
  simpa using hr.ofReal_comp

private lemma hasDerivAt_one_sub_half_ofReal (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (((1 - y) / 2 : ℝ) : ℂ)) ((-1 / 2 : ℝ) : ℂ) x := by
  have hr : HasDerivAt (fun y : ℝ ↦ (1 - y) / 2) (-1 / 2 : ℝ) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).const_sub (1 : ℝ)).mul_const ((2 : ℝ)⁻¹)
  simpa using hr.ofReal_comp

private lemma continuousOn_toFun_comp_half (h : C1Fun) :
    ContinuousOn (fun x ↦ h.toFun (x / 2)) (Set.Icc (-1 : ℝ) 2) :=
  h.continuousOn_toFun_Ioo.comp (continuous_id.div_const 2).continuousOn fun _ hx ↦ by
    have h1 := hx.1; have h2 := hx.2; exact ⟨by linarith, by linarith⟩

private lemma continuousOn_toFun_comp_half_add_half (h : C1Fun) :
    ContinuousOn (fun x ↦ h.toFun (1 / 2 + x / 2)) (Set.Icc (-1 : ℝ) 2) :=
  h.continuousOn_toFun_Ioo.comp (continuous_const.add (continuous_id.div_const 2)).continuousOn
    fun _ hx ↦ by
      have h1 := hx.1; have h2 := hx.2; exact ⟨by linarith, by linarith⟩

private def weightedTransferC1 {f₁ f₂ f₁' f₂' : ℝ → ℂ}
    (hf₁ : ∀ x ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt f₁ (f₁' x) x)
    (hf₂ : ∀ x ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt f₂ (f₂' x) x)
    (hc₁ : ContinuousOn f₁ (Set.Icc (-1 : ℝ) 2))
    (hc₂ : ContinuousOn f₂ (Set.Icc (-1 : ℝ) 2))
    (hc₁' : ContinuousOn f₁' (Set.Icc (-1 : ℝ) 2))
    (hc₂' : ContinuousOn f₂' (Set.Icc (-1 : ℝ) 2))
    (h : C1Fun) : C1Fun where
  toFun x := ((1 / 4 : ℝ) : ℂ) * (h.toFun (x / 2) * f₁ x + h.toFun (1 / 2 + x / 2) * f₂ x)
  deriv x :=
    ((1 / 4 : ℝ) : ℂ) *
      (((1 / 2 : ℝ) : ℂ) * h.deriv (x / 2) * f₁ x + h.toFun (x / 2) * f₁' x +
        ((1 / 2 : ℝ) : ℂ) * h.deriv (1 / 2 + x / 2) * f₂ x + h.toFun (1 / 2 + x / 2) * f₂' x)
  hasDerivAt x hx := by
    have hd1 := hasDerivAt_comp_half (h.hasDerivAt (x / 2) (half_mem_Ioo12 hx))
    have hd2 := hasDerivAt_comp_half_add_half
      (h.hasDerivAt (1 / 2 + x / 2) (half_add_half_mem_Ioo12 hx))
    convert ((hd1.mul (hf₁ x hx)).add (hd2.mul (hf₂ x hx))).const_mul ((1 / 4 : ℝ) : ℂ) using 1
    ring
  continuousOn_deriv :=
    ((continuousOn_const (c := ((1 / 4 : ℝ) : ℂ))).mul
      (((((continuousOn_const (c := ((1 / 2 : ℝ) : ℂ))).mul
          (continuousOn_comp_half h.continuousOn_deriv)).mul hc₁).add
        ((continuousOn_toFun_comp_half h).mul hc₁')).add
      ((((continuousOn_const (c := ((1 / 2 : ℝ) : ℂ))).mul
          (continuousOn_comp_half_add_half h.continuousOn_deriv)).mul hc₂).add
        ((continuousOn_toFun_comp_half_add_half h).mul hc₂')))).congr fun _ _ ↦ by
      simp only [Pi.mul_apply, Pi.add_apply]; ring

private def twistedOp1C1 (h : C1Fun) : C1Fun :=
  weightedTransferC1
    (fun x _ ↦ (hasDerivAt_neg_half_ofReal x).const_mul Complex.I)
    (fun x _ ↦ (hasDerivAt_one_sub_half_ofReal x).const_mul Complex.I)
    ((continuousOn_const (c := Complex.I)).mul continuousOn_neg_half_ofReal)
    ((continuousOn_const (c := Complex.I)).mul continuousOn_one_sub_half_ofReal)
    (continuousOn_const (c := Complex.I * ((-1 / 2 : ℝ) : ℂ)))
    (continuousOn_const (c := Complex.I * ((-1 / 2 : ℝ) : ℂ))) h

private def twistedOp2C1 (h : C1Fun) : C1Fun :=
  weightedTransferC1
    (fun x _ ↦ by
      have hd := ((hasDerivAt_neg_half_ofReal x).pow 2).neg.div_const (2 : ℂ)
      convert hd using 1
      simp only [Nat.cast_ofNat, Pi.neg_apply, Pi.mul_apply]
      push_cast; ring)
    (fun x _ ↦ by
      have hd := ((hasDerivAt_one_sub_half_ofReal x).pow 2).neg.div_const (2 : ℂ)
      convert hd using 1
      simp only [Nat.cast_ofNat, Pi.neg_apply, Pi.mul_apply]
      push_cast; ring)
    ((continuousOn_neg_half_ofReal.pow 2).neg.div_const (2 : ℂ))
    ((continuousOn_one_sub_half_ofReal.pow 2).neg.div_const (2 : ℂ))
    (continuousOn_neg_half_ofReal.neg.mul (continuousOn_const (c := ((-1 / 2 : ℝ) : ℂ))))
    (continuousOn_one_sub_half_ofReal.neg.mul (continuousOn_const (c := ((-1 / 2 : ℝ) : ℂ)))) h

private def twistedOp3C1 (h : C1Fun) : C1Fun :=
  weightedTransferC1
    (fun x _ ↦ by
      have hd :=
        (((hasDerivAt_neg_half_ofReal x).pow 3).const_mul (-Complex.I)).div_const (6 : ℂ)
      convert hd using 1
      simp only [Nat.cast_ofNat, Pi.mul_apply, Pi.pow_apply]
      push_cast; ring)
    (fun x _ ↦ by
      have hd :=
        (((hasDerivAt_one_sub_half_ofReal x).pow 3).const_mul (-Complex.I)).div_const (6 : ℂ)
      convert hd using 1
      simp only [Nat.cast_ofNat, Pi.mul_apply, Pi.pow_apply]
      push_cast; ring)
    (((continuousOn_const (c := -Complex.I)).mul
      (continuousOn_neg_half_ofReal.pow 3)).div_const (6 : ℂ))
    (((continuousOn_const (c := -Complex.I)).mul
      (continuousOn_one_sub_half_ofReal.pow 3)).div_const (6 : ℂ))
    ((((continuousOn_const (c := -Complex.I)).mul
      (continuousOn_neg_half_ofReal.pow 2)).mul
        (continuousOn_const (c := ((-1 / 2 : ℝ) : ℂ)))).div_const (2 : ℂ))
    ((((continuousOn_const (c := -Complex.I)).mul
      (continuousOn_one_sub_half_ofReal.pow 2)).mul
        (continuousOn_const (c := ((-1 / 2 : ℝ) : ℂ)))).div_const (2 : ℂ)) h

private def exactTwistedTransferOpC1 (z : ℝ) (h : C1Fun) : C1Fun :=
  weightedTransferC1
    (fun x _ ↦
      (((hasDerivAt_neg_half_ofReal x).const_mul (Complex.I * (z : ℂ))).cexp).const_add 1)
    (fun x _ ↦
      (((hasDerivAt_one_sub_half_ofReal x).const_mul (Complex.I * (z : ℂ))).cexp).const_add 1)
    ((continuousOn_const (c := (1 : ℂ))).add
      (Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const (c := Complex.I * (z : ℂ))).mul continuousOn_neg_half_ofReal)))
    ((continuousOn_const (c := (1 : ℂ))).add
      (Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const (c := Complex.I * (z : ℂ))).mul continuousOn_one_sub_half_ofReal)))
    (fun x hx ↦
      (Complex.continuous_exp.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.mul (continuousOn_neg_half_ofReal x hx))).mul
        continuousWithinAt_const)
    (fun x hx ↦
      (Complex.continuous_exp.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.mul (continuousOn_one_sub_half_ofReal x hx))).mul
        continuousWithinAt_const) h

private lemma iter_exactTwistedTransferOpC1_toFun (z : ℝ) (h : C1Fun) (k : ℕ) :
    ((exactTwistedTransferOpC1 z)^[k] h).toFun = (exactTwistedTransferOp z)^[k] h.toFun := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

private lemma hasDerivAt_expTail4 (w : ℂ) : HasDerivAt expTail4 (expTail3 w) w := by
  have h1 := ((Complex.hasDerivAt_exp w).sub
    (((hasDerivAt_const w (1 : ℂ)).add (hasDerivAt_id w)).add
      (((hasDerivAt_id w).pow 2).div_const (2 : ℂ)))).sub
    (((hasDerivAt_id w).pow 3).div_const (6 : ℂ))
  convert h1 using 1
  · ext y; dsimp [expTail4]; ring
  · dsimp [expTail3]; ring

private lemma continuous_expTail4 : Continuous expTail4 := by
  unfold expTail4
  fun_prop

private lemma continuous_expTail3 : Continuous expTail3 := by
  unfold expTail3
  fun_prop

private def twistedRemC1 (z : ℝ) (h : C1Fun) : C1Fun :=
  weightedTransferC1
    (fun x _ ↦ by
      have hd := (hasDerivAt_expTail4 (Complex.I * (z : ℂ) * ((-x / 2 : ℝ) : ℂ))).scomp x
        ((hasDerivAt_neg_half_ofReal x).const_mul (Complex.I * (z : ℂ)))
      convert hd using 1
      simp only [Function.comp_def, smul_eq_mul, Pi.mul_apply])
    (fun x _ ↦ by
      have hd := (hasDerivAt_expTail4 (Complex.I * (z : ℂ) * (((1 - x) / 2 : ℝ) : ℂ))).scomp x
        ((hasDerivAt_one_sub_half_ofReal x).const_mul (Complex.I * (z : ℂ)))
      convert hd using 1
      simp only [Function.comp_def, smul_eq_mul, Pi.mul_apply])
    (continuous_expTail4.comp_continuousOn
      ((continuousOn_const (c := Complex.I * (z : ℂ))).mul continuousOn_neg_half_ofReal))
    (continuous_expTail4.comp_continuousOn
      ((continuousOn_const (c := Complex.I * (z : ℂ))).mul continuousOn_one_sub_half_ofReal))
    ((continuousOn_const (c := Complex.I * (z : ℂ) * ((-1 / 2 : ℝ) : ℂ))).mul
      (continuous_expTail3.comp_continuousOn
        ((continuousOn_const (c := Complex.I * (z : ℂ))).mul continuousOn_neg_half_ofReal)))
    ((continuousOn_const (c := Complex.I * (z : ℂ) * ((-1 / 2 : ℝ) : ℂ))).mul
      (continuous_expTail3.comp_continuousOn
        ((continuousOn_const (c := Complex.I * (z : ℂ))).mul
          continuousOn_one_sub_half_ofReal))) h

private lemma twistedOp1C1_toFun (h : C1Fun) (x : ℝ) :
    (twistedOp1C1 h).toFun x = twistedOp1 h.toFun x := by
  simp only [twistedOp1C1, weightedTransferC1, twistedOp1]

private lemma twistedOp2C1_toFun (h : C1Fun) (x : ℝ) :
    (twistedOp2C1 h).toFun x = twistedOp2 h.toFun x := by
  simp only [twistedOp2C1, weightedTransferC1, twistedOp2, Pi.neg_apply, Pi.pow_apply]

private lemma twistedOp3C1_toFun (h : C1Fun) (x : ℝ) :
    (twistedOp3C1 h).toFun x = twistedOp3 h.toFun x := by
  simp only [twistedOp3C1, weightedTransferC1, twistedOp3, Pi.mul_apply, Pi.pow_apply]

private lemma twistedRemC1_toFun (z : ℝ) (h : C1Fun) (x : ℝ) :
    (twistedRemC1 z h).toFun x = twistedRem z h.toFun x := by
  simp only [twistedRemC1, weightedTransferC1, twistedRem, Function.comp_apply, Pi.mul_apply]

private lemma norm_expTail4_le {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖expTail4 w‖ ≤ ‖w‖ ^ 4 / 12 := by
  have hsum : (∑ m ∈ Finset.range 4, w ^ m / (m.factorial : ℂ)) =
      1 + w + w ^ 2 / 2 + w ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast; ring
  have hb := Complex.exp_bound' (x := w) (n := 4) (by linarith)
  rw [hsum, show ((4 : ℕ).factorial : ℝ) = 24 by norm_num] at hb
  unfold expTail4; linarith

private lemma norm_expTail3_le {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖expTail3 w‖ ≤ ‖w‖ ^ 3 / 3 := by
  have hsum : (∑ m ∈ Finset.range 3, w ^ m / (m.factorial : ℂ)) = 1 + w + w ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast; ring
  have hb := Complex.exp_bound' (x := w) (n := 3) (by linarith)
  rw [hsum, show ((3 : ℕ).factorial : ℝ) = 6 by norm_num] at hb
  unfold expTail3; linarith

private lemma c1Norm01_twistedRemC1_le {z : ℝ} (hz : |z| ≤ 1) (h : C1Fun) :
    c1Norm01 (twistedRemC1 z h) ≤ |z| ^ 4 * c1Norm01 h := by
  have hF_nonneg : 0 ≤ supNorm01 h.toFun := supNorm01_nonneg h.continuousOn_toFun
  have hD_nonneg : 0 ≤ supNorm01 h.deriv := supNorm01_nonneg h.continuousOn_deriv_Icc01
  have hw_le : ∀ {y : ℝ}, |y| ≤ 1 → ‖Complex.I * (z : ℂ) * (y : ℂ)‖ ≤ |z| := fun hy ↦ by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hy (abs_nonneg z)).trans (mul_one |z|).le
  have hw1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖Complex.I * (z : ℂ) * ((-x / 2 : ℝ) : ℂ)‖ ≤ |z| := by
    intro x hx
    have hx1 : (0 : ℝ) ≤ x := hx.1
    have hx2 : x ≤ (1 : ℝ) := hx.2
    exact hw_le (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hw2 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖Complex.I * (z : ℂ) * (((1 - x) / 2 : ℝ) : ℂ)‖ ≤ |z| := by
    intro x hx
    have hx1 : (0 : ℝ) ≤ x := hx.1
    have hx2 : x ≤ (1 : ℝ) := hx.2
    exact hw_le (abs_le.mpr ⟨by linarith, by linarith⟩)
  have he4 : ∀ {w : ℂ}, ‖w‖ ≤ |z| → ‖expTail4 w‖ ≤ |z| ^ 4 / 12 := fun hw ↦
    (norm_expTail4_le (hw.trans hz)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw 4) (by norm_num))
  have he3 : ∀ {w : ℂ}, ‖w‖ ≤ |z| → ‖expTail3 w‖ ≤ |z| ^ 3 / 3 := fun hw ↦
    (norm_expTail3_le (hw.trans hz)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw 3) (by norm_num))
  have hf_bound :
      supNorm01 (twistedRemC1 z h).toFun ≤ (1 / 24 : ℝ) * |z| ^ 4 * supNorm01 h.toFun := by
    refine supNorm01_le fun x hx ↦ ?_
    dsimp only [twistedRemC1, weightedTransferC1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have ht1 : ‖h.toFun (x / 2) * expTail4 (Complex.I * (z : ℂ) * ((-x / 2 : ℝ) : ℂ))‖ ≤
        supNorm01 h.toFun * (|z| ^ 4 / 12) := by
      rw [norm_mul]
      exact mul_le_mul (norm_le_supNorm01 h.continuousOn_toFun (half_mem_Icc01 hx))
        (he4 (hw1 x hx)) (norm_nonneg _) hF_nonneg
    have ht2 :
        ‖h.toFun (1 / 2 + x / 2) * expTail4 (Complex.I * (z : ℂ) * (((1 - x) / 2 : ℝ) : ℂ))‖ ≤
          supNorm01 h.toFun * (|z| ^ 4 / 12) := by
      rw [norm_mul]
      exact mul_le_mul (norm_le_supNorm01 h.continuousOn_toFun (half_add_half_mem_Icc01 hx))
        (he4 (hw2 x hx)) (norm_nonneg _) hF_nonneg
    simp only [Function.comp_apply, Pi.mul_apply]
    have htri := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    linarith
  have hd_bound :
      supNorm01 (twistedRemC1 z h).deriv ≤
        (1 / 48 : ℝ) * |z| ^ 4 * supNorm01 h.deriv +
          (1 / 12 : ℝ) * |z| ^ 4 * supNorm01 h.toFun := by
    refine supNorm01_le fun x hx ↦ ?_
    dsimp only [twistedRemC1, weightedTransferC1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hcoeff : ‖Complex.I * (z : ℂ) * ((-1 / 2 : ℝ) : ℂ)‖ = |z| / 2 := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      norm_num; ring
    have hb1 :
        ‖((1 / 2 : ℝ) : ℂ) * h.deriv (x / 2) *
          expTail4 (Complex.I * (z : ℂ) * ((-x / 2 : ℝ) : ℂ))‖ ≤
          (1 / 2 : ℝ) * supNorm01 h.deriv * (|z| ^ 4 / 12) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (norm_le_supNorm01 h.continuousOn_deriv_Icc01 (half_mem_Icc01 hx)) (by norm_num))
        (he4 (hw1 x hx)) (norm_nonneg _) (mul_nonneg (by norm_num) hD_nonneg)
    have hb2 :
        ‖h.toFun (x / 2) *
          (Complex.I * (z : ℂ) * ((-1 / 2 : ℝ) : ℂ) *
            expTail3 (Complex.I * (z : ℂ) * ((-x / 2 : ℝ) : ℂ)))‖ ≤
          supNorm01 h.toFun * ((|z| / 2) * (|z| ^ 3 / 3)) := by
      rw [norm_mul, norm_mul, hcoeff]
      exact mul_le_mul (norm_le_supNorm01 h.continuousOn_toFun (half_mem_Icc01 hx))
        (mul_le_mul_of_nonneg_left (he3 (hw1 x hx)) (div_nonneg (abs_nonneg z) (by norm_num)))
        (mul_nonneg (div_nonneg (abs_nonneg z) (by norm_num)) (norm_nonneg _)) hF_nonneg
    have hb3 :
        ‖((1 / 2 : ℝ) : ℂ) * h.deriv (1 / 2 + x / 2) *
          expTail4 (Complex.I * (z : ℂ) * (((1 - x) / 2 : ℝ) : ℂ))‖ ≤
          (1 / 2 : ℝ) * supNorm01 h.deriv * (|z| ^ 4 / 12) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (norm_le_supNorm01 h.continuousOn_deriv_Icc01 (half_add_half_mem_Icc01 hx)) (by norm_num))
        (he4 (hw2 x hx)) (norm_nonneg _) (mul_nonneg (by norm_num) hD_nonneg)
    have hb4 :
        ‖h.toFun (1 / 2 + x / 2) *
          (Complex.I * (z : ℂ) * ((-1 / 2 : ℝ) : ℂ) *
            expTail3 (Complex.I * (z : ℂ) * (((1 - x) / 2 : ℝ) : ℂ)))‖ ≤
          supNorm01 h.toFun * ((|z| / 2) * (|z| ^ 3 / 3)) := by
      rw [norm_mul, norm_mul, hcoeff]
      exact mul_le_mul (norm_le_supNorm01 h.continuousOn_toFun (half_add_half_mem_Icc01 hx))
        (mul_le_mul_of_nonneg_left (he3 (hw2 x hx)) (div_nonneg (abs_nonneg z) (by norm_num)))
        (mul_nonneg (div_nonneg (abs_nonneg z) (by norm_num)) (norm_nonneg _)) hF_nonneg
    simp only [Function.comp_apply, Pi.mul_apply]
    have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hb1 hb2)) hb3)) hb4)
    have h4 : |z| * |z| ^ 3 = |z| ^ 4 := by ring
    linarith [h4]
  set r : ℝ := |z| ^ 4
  have hrF : 0 ≤ r * supNorm01 h.toFun := mul_nonneg (by positivity) hF_nonneg
  have hrD : 0 ≤ r * supNorm01 h.deriv := mul_nonneg (by positivity) hD_nonneg
  rw [c1Norm01_def (twistedRemC1 z h), c1Norm01_def h]
  have hdist : r * (supNorm01 h.toFun + supNorm01 h.deriv) =
      r * supNorm01 h.toFun + r * supNorm01 h.deriv := by ring
  linarith

private lemma supNorm01_exactTwistedTransferOpC1_toFun_le (z : ℝ) (h : C1Fun) :
    supNorm01 (exactTwistedTransferOpC1 z h).toFun ≤ supNorm01 h.toFun := by
  have hF_nonneg : 0 ≤ supNorm01 h.toFun := supNorm01_nonneg h.continuousOn_toFun
  refine supNorm01_le fun x hx ↦ ?_
  dsimp only [exactTwistedTransferOpC1, weightedTransferC1]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have ha1 : Complex.I * (z : ℂ) * ((-x / 2 : ℝ) : ℂ) =
      Complex.I * ((z * (-x / 2) : ℝ) : ℂ) := by push_cast; ring
  have ha2 : Complex.I * (z : ℂ) * (((1 - x) / 2 : ℝ) : ℂ) =
      Complex.I * ((z * ((1 - x) / 2) : ℝ) : ℂ) := by push_cast; ring
  have hb1 :
      ‖h.toFun (x / 2) * (1 + Complex.exp (Complex.I * (z : ℂ) * ((-x / 2 : ℝ) : ℂ)))‖ ≤
        supNorm01 h.toFun * 2 := by
    rw [norm_mul, ha1]
    exact mul_le_mul (norm_le_supNorm01 h.continuousOn_toFun (half_mem_Icc01 hx))
      (norm_one_add_exp_I_mul_ofReal_le (z * (-x / 2))) (norm_nonneg _) hF_nonneg
  have hb2 :
      ‖h.toFun (1 / 2 + x / 2) *
        (1 + Complex.exp (Complex.I * (z : ℂ) * (((1 - x) / 2 : ℝ) : ℂ)))‖ ≤
        supNorm01 h.toFun * 2 := by
    rw [norm_mul, ha2]
    exact mul_le_mul (norm_le_supNorm01 h.continuousOn_toFun (half_add_half_mem_Icc01 hx))
      (norm_one_add_exp_I_mul_ofReal_le (z * ((1 - x) / 2))) (norm_nonneg _) hF_nonneg
  have htri := (norm_add_le _ _).trans (add_le_add hb1 hb2)
  linarith

private lemma supNorm01_exactTwistedTransferOpC1_deriv_le (z : ℝ) (h : C1Fun) :
    supNorm01 (exactTwistedTransferOpC1 z h).deriv ≤
      (1 / 2 : ℝ) * supNorm01 h.deriv + (1 / 4 : ℝ) * |z| * supNorm01 h.toFun := by
  have hD_nonneg : 0 ≤ supNorm01 h.deriv := supNorm01_nonneg h.continuousOn_deriv_Icc01
  refine supNorm01_le fun x hx ↦ ?_
  dsimp only [exactTwistedTransferOpC1, weightedTransferC1]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have ha1 : Complex.I * (z : ℂ) * ((-x / 2 : ℝ) : ℂ) =
      Complex.I * ((z * (-x / 2) : ℝ) : ℂ) := by push_cast; ring
  have ha2 : Complex.I * (z : ℂ) * (((1 - x) / 2 : ℝ) : ℂ) =
      Complex.I * ((z * ((1 - x) / 2) : ℝ) : ℂ) := by push_cast; ring
  have hcoeff : ‖Complex.I * (z : ℂ) * ((-1 / 2 : ℝ) : ℂ)‖ = |z| / 2 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num; ring
  have hb1 :
      ‖((1 / 2 : ℝ) : ℂ) * h.deriv (x / 2) *
        (1 + Complex.exp (Complex.I * (z : ℂ) * ((-x / 2 : ℝ) : ℂ)))‖ ≤ supNorm01 h.deriv := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), ha1]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left
      (norm_le_supNorm01 h.continuousOn_deriv_Icc01 (half_mem_Icc01 hx)) (by norm_num))
      (norm_one_add_exp_I_mul_ofReal_le (z * (-x / 2))) (norm_nonneg _)
      (mul_nonneg (by norm_num) hD_nonneg)).trans_eq (by ring)
  have hb2 :
      ‖h.toFun (x / 2) *
        (Complex.I * (z : ℂ) * ((-1 / 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (z : ℂ) * ((-x / 2 : ℝ) : ℂ)))‖ ≤
        supNorm01 h.toFun * (|z| / 2) := by
    rw [norm_mul, norm_mul, hcoeff, ha1, norm_exp_I_mul_ofReal, mul_one]
    exact mul_le_mul_of_nonneg_right
      (norm_le_supNorm01 h.continuousOn_toFun (half_mem_Icc01 hx))
      (div_nonneg (abs_nonneg z) (by norm_num))
  have hb3 :
      ‖((1 / 2 : ℝ) : ℂ) * h.deriv (1 / 2 + x / 2) *
        (1 + Complex.exp (Complex.I * (z : ℂ) * (((1 - x) / 2 : ℝ) : ℂ)))‖ ≤ supNorm01 h.deriv := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), ha2]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left
      (norm_le_supNorm01 h.continuousOn_deriv_Icc01 (half_add_half_mem_Icc01 hx)) (by norm_num))
      (norm_one_add_exp_I_mul_ofReal_le (z * ((1 - x) / 2))) (norm_nonneg _)
      (mul_nonneg (by norm_num) hD_nonneg)).trans_eq (by ring)
  have hb4 :
      ‖h.toFun (1 / 2 + x / 2) *
        (Complex.I * (z : ℂ) * ((-1 / 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (z : ℂ) * (((1 - x) / 2 : ℝ) : ℂ)))‖ ≤
        supNorm01 h.toFun * (|z| / 2) := by
    rw [norm_mul, norm_mul, hcoeff, ha2, norm_exp_I_mul_ofReal, mul_one]
    exact mul_le_mul_of_nonneg_right
      (norm_le_supNorm01 h.continuousOn_toFun (half_add_half_mem_Icc01 hx))
      (div_nonneg (abs_nonneg z) (by norm_num))
  have heq1 :
      h.toFun (x / 2) *
        (Complex.exp (Complex.I * (z : ℂ) * ((-x / 2 : ℝ) : ℂ)) *
          (Complex.I * (z : ℂ) * ((-1 / 2 : ℝ) : ℂ))) =
      h.toFun (x / 2) *
        (Complex.I * (z : ℂ) * ((-1 / 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (z : ℂ) * ((-x / 2 : ℝ) : ℂ))) := by ring
  have heq2 :
      h.toFun (1 / 2 + x / 2) *
        (Complex.exp (Complex.I * (z : ℂ) * (((1 - x) / 2 : ℝ) : ℂ)) *
          (Complex.I * (z : ℂ) * ((-1 / 2 : ℝ) : ℂ))) =
      h.toFun (1 / 2 + x / 2) *
        (Complex.I * (z : ℂ) * ((-1 / 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (z : ℂ) * (((1 - x) / 2 : ℝ) : ℂ))) := by ring
  rw [heq1, heq2]
  have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hb1 hb2)) hb3)) hb4)
  linarith

private lemma c1Norm01_iter_exactTwistedTransferOpC1_le {z : ℝ} (hz : |z| ≤ 1) (h : C1Fun)
    (m : ℕ) :
    c1Norm01 ((exactTwistedTransferOpC1 z)^[m] h) ≤ 2 * c1Norm01 h := by
  have hF_nonneg : 0 ≤ supNorm01 h.toFun := supNorm01_nonneg h.continuousOn_toFun
  have hD_nonneg : 0 ≤ supNorm01 h.deriv := supNorm01_nonneg h.continuousOn_deriv_Icc01
  have h_inv : ∀ k : ℕ,
      supNorm01 ((exactTwistedTransferOpC1 z)^[k] h).toFun ≤ supNorm01 h.toFun ∧
        supNorm01 ((exactTwistedTransferOpC1 z)^[k] h).deriv ≤
          supNorm01 h.deriv + (1 / 2 : ℝ) * |z| * supNorm01 h.toFun := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * |z| * supNorm01 h.toFun := by positivity
      exact ⟨le_rfl, by linarith⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have ih1 := ih.1
      have ih2 := ih.2
      refine ⟨(supNorm01_exactTwistedTransferOpC1_toFun_le z _).trans ih1, ?_⟩
      have hd := supNorm01_exactTwistedTransferOpC1_deriv_le z ((exactTwistedTransferOpC1 z)^[k] h)
      have h1 := mul_le_mul_of_nonneg_left ih1
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (abs_nonneg z))
      linarith
  obtain ⟨hf, hd⟩ := h_inv m
  have hzF : (1 / 2 : ℝ) * |z| * supNorm01 h.toFun ≤ (1 / 2 : ℝ) * 1 * supNorm01 h.toFun :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num)) hF_nonneg
  rw [c1Norm01_def, c1Norm01_def]
  linarith

private def eigenPsi1C1 : C1Fun where
  toFun x := (Complex.I / 4) * ((1 - 2 * x : ℝ) : ℂ)
  deriv _ := (Complex.I / 4) * ((-2 : ℝ) : ℂ)
  hasDerivAt x _ := by
    have hr : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2 : ℝ) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub (1 : ℝ)
    simpa using hr.ofReal_comp.const_mul (Complex.I / 4)
  continuousOn_deriv := continuousOn_const

private lemma integral_eigenPsi1C1_eq_zero :
    (∫ x in (0 : ℝ)..1, eigenPsi1C1.toFun x) = 0 := by
  have h1 : (∫ x in (0 : ℝ)..1, (1 - 2 * x : ℝ)) = 0 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((intervalIntegral.intervalIntegrable_id).const_mul 2),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  change (∫ x in (0 : ℝ)..1, (Complex.I / 4) * ((1 - 2 * x : ℝ) : ℂ)) = 0
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, h1,
    Complex.ofReal_zero, mul_zero]

private lemma eigenPsi1C1_resolvent_eq (x : ℝ) :
    eigenPsi1C1.toFun x - transferOpZero eigenPsi1C1.toFun x = twistedOp1 oneC1.toFun x := by
  simp only [transferOpZero_def, twistedOp1, oneC1_toFun, eigenPsi1C1]; push_cast; ring

private def eigenMu2 : ℂ := -(1 / 96 : ℂ)

private lemma integral_rhs2_eq_eigenMu2 :
    (∫ x in (0 : ℝ)..1, (twistedOp1 eigenPsi1C1.toFun x + twistedOp2 oneC1.toFun x)) =
      eigenMu2 := by
  have hpoly :
      (fun x : ℝ ↦ twistedOp1 eigenPsi1C1.toFun x + twistedOp2 oneC1.toFun x) =
        fun x : ℝ ↦ (((-1 / 8 : ℝ) * x ^ 2 + (1 / 8 : ℝ) * x - 1 / 32 : ℝ) : ℂ) := by
    ext x
    simp only [twistedOp1, twistedOp2, oneC1_toFun, eigenPsi1C1]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
    ring_nf; rw [hI2]; ring
  have hreal :
      (∫ x in (0 : ℝ)..1, ((-1 / 8 : ℝ) * x ^ 2 + (1 / 8 : ℝ) * x - 1 / 32 : ℝ)) =
        -(1 / 96 : ℝ) := by
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ (-1 / 8 : ℝ) * x ^ 2) MeasureTheory.volume 0 1 :=
      ((continuous_pow 2).intervalIntegrable 0 1).const_mul _
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ (1 / 8 : ℝ) * x) MeasureTheory.volume 0 1 :=
      (intervalIntegral.intervalIntegrable_id).const_mul _
    rw [intervalIntegral.integral_sub (hi1.add hi2) intervalIntegrable_const,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_pow,
      integral_id]
    norm_num
  rw [hpoly, intervalIntegral.integral_ofReal, hreal, eigenMu2]; push_cast; ring

private def rhs2C1 : C1Fun :=
  subC1 (addC1 (twistedOp1C1 eigenPsi1C1) (twistedOp2C1 oneC1)) (smulC1 eigenMu2 oneC1)

private lemma integral_rhs2C1_eq_zero :
    (∫ x in (0 : ℝ)..1, rhs2C1.toFun x) = 0 := by
  have hi1 := intervalIntegrable_Icc01
    (addC1 (twistedOp1C1 eigenPsi1C1) (twistedOp2C1 oneC1)).continuousOn_toFun
  have hsub := intervalIntegral.integral_sub hi1 (intervalIntegrable_const (c := eigenMu2))
  simp only [rhs2C1, subC1_toFun, addC1_toFun, smulC1_toFun, twistedOp1C1_toFun,
    twistedOp2C1_toFun, oneC1_toFun, mul_one] at hsub ⊢
  rw [hsub, integral_rhs2_eq_eigenMu2, intervalIntegral.integral_const]
  simp

private lemma iter_exactTwistedTransferOp_sub (z : ℝ) (h₁ h₂ : ℝ → ℂ) (m : ℕ) :
    (exactTwistedTransferOp z)^[m] h₁ - (exactTwistedTransferOp z)^[m] h₂ =
      (exactTwistedTransferOp z)^[m] (fun x ↦ h₁ x - h₂ x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext x
    have ihx := congr_fun ih
    simp only [Function.iterate_succ_apply', Pi.sub_apply] at ihx ⊢
    rw [exactTwistedTransferOp_def, exactTwistedTransferOp_def, exactTwistedTransferOp_def,
      ← ihx (x / 2), ← ihx (1 / 2 + x / 2)]
    ring

private lemma iter_exactTwistedTransferOp_telescope (z : ℝ) (v r : ℝ → ℂ) (lam : ℂ) (p : ℕ)
    (x : ℝ) (hr : ∀ y : ℝ, r y = exactTwistedTransferOp z v y - lam * v y) :
    (exactTwistedTransferOp z)^[p] v x - lam ^ p * v x =
      ∑ k ∈ Finset.range p, lam ^ (p - 1 - k) * ((exactTwistedTransferOp z)^[k] r x) := by
  induction p generalizing x with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply', Finset.sum_range_succ']
    have h_step :
        exactTwistedTransferOp z ((exactTwistedTransferOp z)^[p] v) x -
          exactTwistedTransferOp z (fun y ↦ lam ^ p * v y) x =
        ∑ k ∈ Finset.range p, lam ^ (p - 1 - k) * ((exactTwistedTransferOp z)^[k + 1] r x) := by
      have hlin :
          exactTwistedTransferOp z ((exactTwistedTransferOp z)^[p] v) x -
            exactTwistedTransferOp z (fun y ↦ lam ^ p * v y) x =
          exactTwistedTransferOp z
            (fun y ↦ (exactTwistedTransferOp z)^[p] v y - lam ^ p * v y) x := by
        rw [exactTwistedTransferOp_def, exactTwistedTransferOp_def, exactTwistedTransferOp_def]
        ring
      rw [hlin, show (fun y ↦ (exactTwistedTransferOp z)^[p] v y - lam ^ p * v y) =
        fun y ↦ ∑ k ∈ Finset.range p, lam ^ (p - 1 - k) * ((exactTwistedTransferOp z)^[k] r y) from
        funext ih]
      simp only [exactTwistedTransferOp_def, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib, Function.iterate_succ_apply']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have h_last :
        exactTwistedTransferOp z (fun y ↦ lam ^ p * v y) x - lam ^ (p + 1) * v x =
          lam ^ p * r x := by
      rw [exactTwistedTransferOp_def, hr x, exactTwistedTransferOp_def]; ring
    have h_idx : ∀ k ∈ Finset.range p,
        lam ^ (p - 1 - k) * ((exactTwistedTransferOp z)^[k + 1] r x) =
          lam ^ (p + 1 - 1 - (k + 1)) * ((exactTwistedTransferOp z)^[k + 1] r x) := by
      intro k hk
      have hklt : k < p := Finset.mem_range.mp hk
      rw [show p - 1 - k = p + 1 - 1 - (k + 1) by omega]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Function.iterate_zero, id_eq]
    calc exactTwistedTransferOp z ((exactTwistedTransferOp z)^[p] v) x - lam ^ (p + 1) * v x
        = (exactTwistedTransferOp z ((exactTwistedTransferOp z)^[p] v) x -
            exactTwistedTransferOp z (fun y ↦ lam ^ p * v y) x) +
          (exactTwistedTransferOp z (fun y ↦ lam ^ p * v y) x - lam ^ (p + 1) * v x) := by ring
      _ = (∑ k ∈ Finset.range p, lam ^ (p - 1 - k) * ((exactTwistedTransferOp z)^[k + 1] r x)) +
            lam ^ p * r x := by rw [h_step, h_last]
      _ = (∑ k ∈ Finset.range p,
            lam ^ (p + 1 - 1 - (k + 1)) * ((exactTwistedTransferOp z)^[k + 1] r x)) +
          lam ^ p * r x := by rw [Finset.sum_congr rfl h_idx]

private lemma norm_one_add_eigenMu2_add_mu3_le_one (mu3 : ℂ) {z : ℝ}
    (hz : |z| ≤ 1 / (192 * (‖mu3‖ + 1))) :
    ‖(1 : ℂ) + eigenMu2 * (z : ℂ) ^ 2 + mu3 * (z : ℂ) ^ 3‖ ≤ 1 := by
  have hden_pos : (0 : ℝ) < 192 * (‖mu3‖ + 1) := by positivity
  have hz_le1 : |z| ≤ 1 := hz.trans (div_le_one_of_le₀ (by linarith [norm_nonneg mu3])
    (le_of_lt hden_pos))
  have hz2_le : z ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hz_le1 2
  have h1 : ‖(1 : ℂ) + eigenMu2 * (z : ℂ) ^ 2‖ ≤ 1 - z ^ 2 / 96 := by
    have heq : (1 : ℂ) + eigenMu2 * (z : ℂ) ^ 2 = ((1 - z ^ 2 / 96 : ℝ) : ℂ) := by
      unfold eigenMu2; push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h2 : ‖mu3 * (z : ℂ) ^ 3‖ ≤ z ^ 2 / 192 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hmul : ‖mu3‖ * |z| ≤ 1 / 192 := by
      have h1' : |z| * (192 * (‖mu3‖ + 1)) ≤ 1 := (le_div_iff₀ hden_pos).mp hz
      nlinarith [norm_nonneg mu3, abs_nonneg z]
    calc ‖mu3‖ * |z| ^ 3 = (‖mu3‖ * |z|) * z ^ 2 := by rw [← sq_abs]; ring
      _ ≤ (1 / 192) * z ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg z)
      _ = z ^ 2 / 192 := by ring
  calc ‖(1 : ℂ) + eigenMu2 * (z : ℂ) ^ 2 + mu3 * (z : ℂ) ^ 3‖
      ≤ ‖(1 : ℂ) + eigenMu2 * (z : ℂ) ^ 2‖ + ‖mu3 * (z : ℂ) ^ 3‖ := norm_add_le _ _
    _ ≤ (1 - z ^ 2 / 96) + z ^ 2 / 192 := add_le_add h1 h2
    _ ≤ 1 := by linarith [sq_nonneg z]

private lemma tendsto_inv_sqrt_nat :
    Filter.Tendsto (fun p : ℕ ↦ (Real.sqrt p)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_eigenVal_pow_atTop (mu3 : ℂ) (ξ : ℝ) :
    Filter.Tendsto
      (fun p : ℕ ↦
        (1 + eigenMu2 * ((ξ / Real.sqrt p : ℝ) : ℂ) ^ 2 +
          mu3 * ((ξ / Real.sqrt p : ℝ) : ℂ) ^ 3) ^ p)
      Filter.atTop (nhds (Complex.exp (-(ξ : ℂ) ^ 2 / 96))) := by
  let g : ℕ → ℂ := fun p ↦
    eigenMu2 * ((ξ / Real.sqrt p : ℝ) : ℂ) ^ 2 + mu3 * ((ξ / Real.sqrt p : ℝ) : ℂ) ^ 3
  have h_eq :
      (fun p : ℕ ↦
        (1 + eigenMu2 * ((ξ / Real.sqrt p : ℝ) : ℂ) ^ 2 +
          mu3 * ((ξ / Real.sqrt p : ℝ) : ℂ) ^ 3) ^ p) =
        fun p : ℕ ↦ (1 + g p) ^ p := by
    ext p; dsimp only [g]; ring
  rw [h_eq]
  refine Complex.tendsto_one_add_pow_exp_of_tendsto ?_
  have h_lim_aux :
      Filter.Tendsto
        (fun p : ℕ ↦ eigenMu2 * (ξ : ℂ) ^ 2 + mu3 * (ξ : ℂ) ^ 3 / (Real.sqrt p : ℂ))
        Filter.atTop (nhds (-(ξ : ℂ) ^ 2 / 96)) := by
    have hdiv :
        Filter.Tendsto (fun p : ℕ ↦ mu3 * (ξ : ℂ) ^ 3 / (Real.sqrt p : ℂ))
          Filter.atTop (nhds 0) := by
      have hnorm : Filter.Tendsto (fun p : ℕ ↦ ‖mu3 * (ξ : ℂ) ^ 3 / (Real.sqrt p : ℂ)‖)
          Filter.atTop (nhds 0) := by
        have heq_norm :
            (fun p : ℕ ↦ ‖mu3 * (ξ : ℂ) ^ 3 / (Real.sqrt p : ℂ)‖) =
              fun p : ℕ ↦ ‖mu3 * (ξ : ℂ) ^ 3‖ * (Real.sqrt p)⁻¹ := by
          ext p
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg p), div_eq_mul_inv]
        rw [heq_norm]
        simpa only [mul_zero] using tendsto_inv_sqrt_nat.const_mul (‖mu3 * (ξ : ℂ) ^ 3‖)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    have hconst : eigenMu2 * (ξ : ℂ) ^ 2 + 0 = -(ξ : ℂ) ^ 2 / 96 := by unfold eigenMu2; ring
    rw [← hconst]
    exact tendsto_const_nhds.add hdiv
  refine h_lim_aux.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with p hp
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hp)
  have hsq : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hp_pos), Complex.ofReal_natCast]
  have hp_ne : (p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le zero_lt_one hp))
  have hs_ne : ((Real.sqrt p : ℝ) : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq; exact hp_ne hsq.symm
  dsimp only [g]; push_cast; field_simp [hp_ne, hs_ne]; rw [hsq]; ring

private lemma c1Norm01_eq_of_eqOn {f g : C1Fun}
    (heq : ∀ x ∈ Set.Icc (0 : ℝ) 1, f.toFun x = g.toFun x) :
    c1Norm01 f = c1Norm01 g := by
  have hderiv_oo : Set.EqOn f.deriv g.deriv (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    have hx1 : (0 : ℝ) < x := hx.1
    have hx2 : x < (1 : ℝ) := hx.2
    have hxoo : x ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by linarith, by linarith⟩
    have hev : g.toFun =ᶠ[nhds x] f.toFun := by
      filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy
      exact (heq y ⟨le_of_lt hy.1, le_of_lt hy.2⟩).symm
    exact ((f.hasDerivAt x hxoo).congr_of_eventuallyEq hev).unique (g.hasDerivAt x hxoo)
  have hderiv : Set.EqOn f.deriv g.deriv (Set.Icc (0 : ℝ) 1) :=
    hderiv_oo.of_subset_closure f.continuousOn_deriv_Icc01 g.continuousOn_deriv_Icc01
      Set.Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)])
  rw [c1Norm01_def, c1Norm01_def, supNorm01_def, supNorm01_def, supNorm01_def, supNorm01_def]
  have h1 : ((fun x ↦ ‖f.toFun x‖) '' Set.Icc (0 : ℝ) 1) =
      ((fun x ↦ ‖g.toFun x‖) '' Set.Icc (0 : ℝ) 1) := by
    ext y; simp only [Set.mem_image]
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by rw [heq x hx]⟩
  have h2 : ((fun x ↦ ‖f.deriv x‖) '' Set.Icc (0 : ℝ) 1) =
      ((fun x ↦ ‖g.deriv x‖) '' Set.Icc (0 : ℝ) 1) := by
    ext y; simp only [Set.mem_image]
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, by rw [hderiv hx]⟩
  rw [h1, h2]

/-- Spectral perturbation limit (`main.tex:903-909`):
`∫_0^1 (ℒ_{ξ / √p})^p 1 x dx → exp(-ξ^2 / 96)` as `p → ∞`. -/
theorem tendsto_integral_iter_exactTwistedTransferOp (ξ : ℝ) :
    Filter.Tendsto
      (fun p : ℕ ↦
        ∫ x in (0 : ℝ)..1, (exactTwistedTransferOp (ξ / Real.sqrt p))^[p] (fun _ ↦ 1) x)
      Filter.atTop (nhds (Complex.exp (-(ξ : ℂ) ^ 2 / 96))) := by
  obtain ⟨ψ₂, hψ₂_res, hψ₂_int⟩ := exists_resolventC1 integral_rhs2C1_eq_zero
  let g3 : C1Fun :=
    subC1 (addC1 (addC1 (twistedOp1C1 ψ₂) (twistedOp2C1 eigenPsi1C1)) (twistedOp3C1 oneC1))
      (smulC1 eigenMu2 eigenPsi1C1)
  let mu3 : ℂ := ∫ x in (0 : ℝ)..1, g3.toFun x
  have hg3_mean : (∫ x in (0 : ℝ)..1, (subC1 g3 (smulC1 mu3 oneC1)).toFun x) = 0 := by
    have hi := intervalIntegrable_Icc01 g3.continuousOn_toFun
    have hsub := intervalIntegral.integral_sub hi (intervalIntegrable_const (c := mu3))
    simp only [subC1_toFun, smulC1_toFun, oneC1_toFun, mul_one] at hsub ⊢
    rw [hsub, intervalIntegral.integral_const]
    simp [mu3]
  obtain ⟨ψ₃, hψ₃_res, hψ₃_int⟩ := exists_resolventC1 hg3_mean
  let T4 : C1Fun :=
    subC1 (subC1 (addC1 (addC1 (twistedOp1C1 ψ₃) (twistedOp2C1 ψ₂))
      (twistedOp3C1 eigenPsi1C1)) (smulC1 eigenMu2 ψ₂)) (smulC1 mu3 eigenPsi1C1)
  let T5 : C1Fun :=
    subC1 (subC1 (addC1 (twistedOp2C1 ψ₃) (twistedOp3C1 ψ₂))
      (smulC1 eigenMu2 ψ₃)) (smulC1 mu3 ψ₂)
  let T6 : C1Fun := subC1 (twistedOp3C1 ψ₃) (smulC1 mu3 ψ₃)
  let C_v : ℝ := c1Norm01 eigenPsi1C1 + c1Norm01 ψ₂ + c1Norm01 ψ₃
  let C_tot : ℝ := c1Norm01 oneC1 + C_v
  let C_eig : ℝ := C_tot + c1Norm01 T4 + c1Norm01 T5 + c1Norm01 T6
  have hC_v_nonneg : 0 ≤ C_v := by
    dsimp [C_v]; positivity [c1Norm01_nonneg eigenPsi1C1, c1Norm01_nonneg ψ₂, c1Norm01_nonneg ψ₃]
  have hC_eig_nonneg : 0 ≤ C_eig := by
    dsimp [C_eig, C_tot]
    positivity [c1Norm01_nonneg oneC1, hC_v_nonneg, c1Norm01_nonneg T4, c1Norm01_nonneg T5,
      c1Norm01_nonneg T6]
  let δ : ℝ := min 1 (1 / (192 * (‖mu3‖ + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have h_small_z : ∀ᶠ p : ℕ in Filter.atTop, |ξ / Real.sqrt p| ≤ δ := by
    have hlim : Filter.Tendsto (fun p : ℕ ↦ |ξ / Real.sqrt p|) Filter.atTop (nhds 0) := by
      have heq : (fun p : ℕ ↦ |ξ / Real.sqrt p|) = fun p : ℕ ↦ |ξ| * (Real.sqrt p)⁻¹ := by
        ext p; rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg p), div_eq_mul_inv]
      rw [heq]; simpa only [mul_zero] using tendsto_inv_sqrt_nat.const_mul |ξ|
    exact (hlim.eventually (gt_mem_nhds hδ_pos)).mono fun p hp ↦ le_of_lt hp
  let lam : ℝ → ℂ := fun z ↦ 1 + eigenMu2 * (z : ℂ) ^ 2 + mu3 * (z : ℂ) ^ 3
  let vC1 : ℝ → C1Fun := fun z ↦
    addC1 (addC1 (addC1 oneC1 (smulC1 (z : ℂ) eigenPsi1C1))
      (smulC1 ((z : ℂ) ^ 2) ψ₂)) (smulC1 ((z : ℂ) ^ 3) ψ₃)
  have h_diff_bound : ∀ᶠ p : ℕ in Filter.atTop,
      ‖(∫ x in (0 : ℝ)..1, (exactTwistedTransferOp (ξ / Real.sqrt p))^[p] (fun _ ↦ 1) x) -
          lam (ξ / Real.sqrt p) ^ p‖ ≤
        2 * C_v * |ξ / Real.sqrt p| + 2 * C_eig * |ξ| ^ 4 / (p : ℝ) := by
    filter_upwards [h_small_z, Filter.eventually_ge_atTop 1] with p hz_δ hp1
    let z : ℝ := ξ / Real.sqrt p
    have hz1 : |z| ≤ 1 := hz_δ.trans (min_le_left _ _)
    have hz2 : |z| ≤ 1 / (192 * (‖mu3‖ + 1)) := hz_δ.trans (min_le_right _ _)
    have hlam : ‖lam z‖ ≤ 1 := norm_one_add_eigenMu2_add_mu3_le_one mu3 hz2
    let rC1 : C1Fun := subC1 (exactTwistedTransferOpC1 z (vC1 z)) (smulC1 (lam z) (vC1 z))
    let polyTail : C1Fun :=
      addC1 (addC1 (addC1 (twistedRemC1 z (vC1 z)) (smulC1 ((z : ℂ) ^ 4) T4))
        (smulC1 ((z : ℂ) ^ 5) T5)) (smulC1 ((z : ℂ) ^ 6) T6)
    have h_eq_on_Icc01 : ∀ x ∈ Set.Icc (0 : ℝ) 1, rC1.toFun x = polyTail.toFun x := by
      intro x hx
      simp only [rC1, subC1_toFun, exactTwistedTransferOpC1, weightedTransferC1, smulC1_toFun]
      change exactTwistedTransferOp z (vC1 z).toFun x - lam z * (vC1 z).toFun x = polyTail.toFun x
      rw [exactTwistedTransferOp_expand]
      have hlin0 :
          transferOpZero (vC1 z).toFun x =
            transferOpZero oneC1.toFun x + (z : ℂ) * transferOpZero eigenPsi1C1.toFun x +
              (z : ℂ) ^ 2 * transferOpZero ψ₂.toFun x +
              (z : ℂ) ^ 3 * transferOpZero ψ₃.toFun x := by
        simp only [vC1, addC1_toFun, smulC1_toFun, transferOpZero_def]; ring
      have hlin1 :
          twistedOp1 (vC1 z).toFun x =
            twistedOp1 oneC1.toFun x + (z : ℂ) * twistedOp1 eigenPsi1C1.toFun x +
              (z : ℂ) ^ 2 * twistedOp1 ψ₂.toFun x + (z : ℂ) ^ 3 * twistedOp1 ψ₃.toFun x := by
        simp only [vC1, addC1_toFun, smulC1_toFun, twistedOp1]; ring
      have hlin2 :
          twistedOp2 (vC1 z).toFun x =
            twistedOp2 oneC1.toFun x + (z : ℂ) * twistedOp2 eigenPsi1C1.toFun x +
              (z : ℂ) ^ 2 * twistedOp2 ψ₂.toFun x + (z : ℂ) ^ 3 * twistedOp2 ψ₃.toFun x := by
        simp only [vC1, addC1_toFun, smulC1_toFun, twistedOp2]; ring
      have hlin3 :
          twistedOp3 (vC1 z).toFun x =
            twistedOp3 oneC1.toFun x + (z : ℂ) * twistedOp3 eigenPsi1C1.toFun x +
              (z : ℂ) ^ 2 * twistedOp3 ψ₂.toFun x + (z : ℂ) ^ 3 * twistedOp3 ψ₃.toFun x := by
        simp only [vC1, addC1_toFun, smulC1_toFun, twistedOp3]; ring
      have h0 : transferOpZero oneC1.toFun x = 1 := by
        simp only [transferOpZero_def, oneC1_toFun]; norm_num
      have h1 : transferOpZero eigenPsi1C1.toFun x + twistedOp1 oneC1.toFun x =
          eigenPsi1C1.toFun x := by
        have := eigenPsi1C1_resolvent_eq x; linear_combination -this
      have h2 :
          transferOpZero ψ₂.toFun x + twistedOp1 eigenPsi1C1.toFun x +
            twistedOp2 oneC1.toFun x = ψ₂.toFun x + eigenMu2 := by
        have hr := hψ₂_res x hx
        simp only [rhs2C1, subC1_toFun, addC1_toFun, smulC1_toFun, twistedOp1C1_toFun,
          twistedOp2C1_toFun, oneC1_toFun, mul_one] at hr ⊢
        linear_combination -hr
      have h3 :
          transferOpZero ψ₃.toFun x + twistedOp1 ψ₂.toFun x +
            twistedOp2 eigenPsi1C1.toFun x + twistedOp3 oneC1.toFun x =
            ψ₃.toFun x + eigenMu2 * eigenPsi1C1.toFun x + mu3 := by
        have hr := hψ₃_res x hx
        simp only [g3, subC1_toFun, addC1_toFun, smulC1_toFun, twistedOp1C1_toFun,
          twistedOp2C1_toFun, twistedOp3C1_toFun, oneC1_toFun, mul_one] at hr ⊢
        linear_combination -hr
      rw [hlin0, hlin1, hlin2, hlin3]
      have hval :
          lam z * (vC1 z).toFun x =
            1 + (z : ℂ) * eigenPsi1C1.toFun x +
              (z : ℂ) ^ 2 * (ψ₂.toFun x + eigenMu2) +
              (z : ℂ) ^ 3 * (ψ₃.toFun x + eigenMu2 * eigenPsi1C1.toFun x + mu3) +
              (z : ℂ) ^ 4 * (eigenMu2 * ψ₂.toFun x + mu3 * eigenPsi1C1.toFun x) +
              (z : ℂ) ^ 5 * (eigenMu2 * ψ₃.toFun x + mu3 * ψ₂.toFun x) +
              (z : ℂ) ^ 6 * (mu3 * ψ₃.toFun x) := by
        simp only [lam, vC1, addC1_toFun, smulC1_toFun, oneC1_toFun]; ring
      rw [hval]
      simp only [polyTail, addC1_toFun, smulC1_toFun, T4, T5, T6, subC1_toFun, twistedOp1C1_toFun,
        twistedOp2C1_toFun, twistedOp3C1_toFun, twistedRemC1_toFun]
      linear_combination h0 + (z : ℂ) * h1 + (z : ℂ) ^ 2 * h2 + (z : ℂ) ^ 3 * h3
    have hz_c : ‖(z : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hz1
    have hz2_c : ‖(z : ℂ) ^ 2‖ ≤ |z| := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; nlinarith [abs_nonneg z]
    have hz3_c : ‖(z : ℂ) ^ 3‖ ≤ |z| := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hz2' : |z| ^ 2 ≤ 1 := by nlinarith [abs_nonneg z]
      nlinarith [abs_nonneg z]
    have hv_diff_norm : c1Norm01 (subC1 oneC1 (vC1 z)) ≤ C_v * |z| := by
      let diff := addC1 (addC1 (smulC1 (z : ℂ) eigenPsi1C1) (smulC1 ((z : ℂ) ^ 2) ψ₂))
        (smulC1 ((z : ℂ) ^ 3) ψ₃)
      have hneg_eq : c1Norm01 (subC1 oneC1 (vC1 z)) = c1Norm01 (smulC1 (-1) diff) := by
        refine c1Norm01_eq_of_eqOn fun x _ ↦ ?_
        simp only [subC1_toFun, vC1, diff, addC1_toFun, smulC1_toFun, oneC1_toFun]; ring
      rw [hneg_eq]
      have hsmul1 : c1Norm01 (smulC1 (-1) diff) ≤ 1 * c1Norm01 diff := by
        simpa using c1Norm01_smul_le (-1) diff
      have hp1 : c1Norm01 (smulC1 (z : ℂ) eigenPsi1C1) ≤ |z| * c1Norm01 eigenPsi1C1 := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using c1Norm01_smul_le (z : ℂ) eigenPsi1C1
      have hp2 := (c1Norm01_smul_le ((z : ℂ) ^ 2) ψ₂).trans
        (mul_le_mul_of_nonneg_right hz2_c (c1Norm01_nonneg ψ₂))
      have hp3 := (c1Norm01_smul_le ((z : ℂ) ^ 3) ψ₃).trans
        (mul_le_mul_of_nonneg_right hz3_c (c1Norm01_nonneg ψ₃))
      have htri : c1Norm01 diff ≤
          c1Norm01 (smulC1 (z : ℂ) eigenPsi1C1) +
            c1Norm01 (smulC1 ((z : ℂ) ^ 2) ψ₂) +
            c1Norm01 (smulC1 ((z : ℂ) ^ 3) ψ₃) :=
        (c1Norm01_add_le (addC1 (smulC1 (z : ℂ) eigenPsi1C1) (smulC1 ((z : ℂ) ^ 2) ψ₂))
          (smulC1 ((z : ℂ) ^ 3) ψ₃)).trans
          (add_le_add (c1Norm01_add_le (smulC1 (z : ℂ) eigenPsi1C1) (smulC1 ((z : ℂ) ^ 2) ψ₂))
            le_rfl)
      dsimp [C_v]; linarith
    have hv_norm : c1Norm01 (vC1 z) ≤ C_tot := by
      have hp1 := (c1Norm01_smul_le (z : ℂ) eigenPsi1C1).trans
        (mul_le_of_le_one_left (c1Norm01_nonneg _) hz_c)
      have hp2 := (c1Norm01_smul_le ((z : ℂ) ^ 2) ψ₂).trans
        (mul_le_of_le_one_left (c1Norm01_nonneg _) (hz2_c.trans hz1))
      have hp3 := (c1Norm01_smul_le ((z : ℂ) ^ 3) ψ₃).trans
        (mul_le_of_le_one_left (c1Norm01_nonneg _) (hz3_c.trans hz1))
      have htri : c1Norm01 (vC1 z) ≤
          c1Norm01 oneC1 + c1Norm01 (smulC1 (z : ℂ) eigenPsi1C1) +
            c1Norm01 (smulC1 ((z : ℂ) ^ 2) ψ₂) +
            c1Norm01 (smulC1 ((z : ℂ) ^ 3) ψ₃) :=
        (c1Norm01_add_le
          (addC1 (addC1 oneC1 (smulC1 (z : ℂ) eigenPsi1C1)) (smulC1 ((z : ℂ) ^ 2) ψ₂))
          (smulC1 ((z : ℂ) ^ 3) ψ₃)).trans
          (add_le_add ((c1Norm01_add_le (addC1 oneC1 (smulC1 (z : ℂ) eigenPsi1C1))
            (smulC1 ((z : ℂ) ^ 2) ψ₂)).trans
            (add_le_add (c1Norm01_add_le oneC1 (smulC1 (z : ℂ) eigenPsi1C1)) le_rfl)) le_rfl)
      dsimp [C_tot, C_v]; linarith
    have hr_norm : c1Norm01 rC1 ≤ C_eig * |z| ^ 4 := by
      have hz4_nonneg : 0 ≤ |z| ^ 4 := by positivity
      have hz5 : |z| ^ 5 ≤ |z| ^ 4 :=
        (show |z| ^ 5 = |z| ^ 4 * |z| by ring) ▸
          (mul_le_mul_of_nonneg_left hz1 hz4_nonneg).trans_eq (mul_one _)
      have hz6 : |z| ^ 6 ≤ |z| ^ 4 := by
        have hz2' : |z| ^ 2 ≤ 1 := by nlinarith [abs_nonneg z]
        exact (show |z| ^ 6 = |z| ^ 4 * |z| ^ 2 by ring) ▸
          (mul_le_mul_of_nonneg_left hz2' hz4_nonneg).trans_eq (mul_one _)
      have hs4 : c1Norm01 (smulC1 ((z : ℂ) ^ 4) T4) ≤ |z| ^ 4 * c1Norm01 T4 := by
        have hb := c1Norm01_smul_le ((z : ℂ) ^ 4) T4
        rwa [norm_pow, Complex.norm_real, Real.norm_eq_abs] at hb
      have hs5 : c1Norm01 (smulC1 ((z : ℂ) ^ 5) T5) ≤ |z| ^ 5 * c1Norm01 T5 := by
        have hb := c1Norm01_smul_le ((z : ℂ) ^ 5) T5
        rwa [norm_pow, Complex.norm_real, Real.norm_eq_abs] at hb
      have hs6 : c1Norm01 (smulC1 ((z : ℂ) ^ 6) T6) ≤ |z| ^ 6 * c1Norm01 T6 := by
        have hb := c1Norm01_smul_le ((z : ℂ) ^ 6) T6
        rwa [norm_pow, Complex.norm_real, Real.norm_eq_abs] at hb
      have hrem := c1Norm01_twistedRemC1_le hz1 (vC1 z)
      have htri : c1Norm01 polyTail ≤
          c1Norm01 (twistedRemC1 z (vC1 z)) + c1Norm01 (smulC1 ((z : ℂ) ^ 4) T4) +
            c1Norm01 (smulC1 ((z : ℂ) ^ 5) T5) + c1Norm01 (smulC1 ((z : ℂ) ^ 6) T6) :=
        (c1Norm01_add_le
          (addC1 (addC1 (twistedRemC1 z (vC1 z)) (smulC1 ((z : ℂ) ^ 4) T4))
            (smulC1 ((z : ℂ) ^ 5) T5))
          (smulC1 ((z : ℂ) ^ 6) T6)).trans
          (add_le_add ((c1Norm01_add_le
            (addC1 (twistedRemC1 z (vC1 z)) (smulC1 ((z : ℂ) ^ 4) T4))
            (smulC1 ((z : ℂ) ^ 5) T5)).trans
            (add_le_add (c1Norm01_add_le (twistedRemC1 z (vC1 z))
              (smulC1 ((z : ℂ) ^ 4) T4)) le_rfl)) le_rfl)
      rw [c1Norm01_eq_of_eqOn h_eq_on_Icc01]
      calc c1Norm01 polyTail
          ≤ |z| ^ 4 * C_tot + |z| ^ 4 * c1Norm01 T4 +
              |z| ^ 4 * c1Norm01 T5 + |z| ^ 4 * c1Norm01 T6 := by
              nlinarith [c1Norm01_nonneg T5, c1Norm01_nonneg T6]
        _ = C_eig * |z| ^ 4 := by dsimp [C_eig]; ring
    have h_int_v : (∫ x in (0 : ℝ)..1, (vC1 z).toFun x) = 1 := by
      have hi0 : IntervalIntegrable oneC1.toFun MeasureTheory.volume 0 1 :=
        intervalIntegrable_Icc01 oneC1.continuousOn_toFun
      have hi1 := intervalIntegrable_Icc01 (smulC1 (z : ℂ) eigenPsi1C1).continuousOn_toFun
      have hi2 := intervalIntegrable_Icc01 (smulC1 ((z : ℂ) ^ 2) ψ₂).continuousOn_toFun
      have hi3 := intervalIntegrable_Icc01 (smulC1 ((z : ℂ) ^ 3) ψ₃).continuousOn_toFun
      have hv_eq : (vC1 z).toFun = fun x ↦
          oneC1.toFun x + (smulC1 (z : ℂ) eigenPsi1C1).toFun x +
            (smulC1 ((z : ℂ) ^ 2) ψ₂).toFun x + (smulC1 ((z : ℂ) ^ 3) ψ₃).toFun x := by
        ext x; simp only [vC1, addC1_toFun]
      rw [hv_eq, intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
        intervalIntegral.integral_add (hi0.add hi1) hi2,
        intervalIntegral.integral_add hi0 hi1]
      simp only [smulC1_toFun, intervalIntegral.integral_const_mul, integral_eigenPsi1C1_eq_zero,
        hψ₂_int, hψ₃_int, oneC1_toFun, intervalIntegral.integral_const, sub_zero,
        Complex.real_smul, Complex.ofReal_one, one_mul, add_zero, mul_zero]
    have h_int_eig :
        (∫ x in (0 : ℝ)..1, (smulC1 (lam z ^ p) (vC1 z)).toFun x) = lam z ^ p := by
      simp only [smulC1_toFun, intervalIntegral.integral_const_mul, h_int_v, mul_one]
    have hi_one : IntervalIntegrable
        (fun x ↦ (exactTwistedTransferOp z)^[p] (fun _ ↦ 1) x) MeasureTheory.volume 0 1 :=
      (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
        (measurable_iter_exactTwistedTransferOp z p).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ norm_iter_exactTwistedTransferOp_le_one z p x)
    have hi_ev := intervalIntegrable_Icc01 (smulC1 (lam z ^ p) (vC1 z)).continuousOn_toFun
    change ‖(∫ x in (0 : ℝ)..1, (exactTwistedTransferOp z)^[p] (fun _ ↦ 1) x) - lam z ^ p‖ ≤ _
    rw [← h_int_eig, ← intervalIntegral.integral_sub hi_one hi_ev]
    calc ‖∫ x in (0 : ℝ)..1,
            ((exactTwistedTransferOp z)^[p] (fun _ ↦ 1) x -
              (smulC1 (lam z ^ p) (vC1 z)).toFun x)‖
        ≤ (2 * C_v * |z| + 2 * C_eig * |ξ| ^ 4 / (p : ℝ)) * |(1 : ℝ) - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
            rw [Set.uIoc_of_le zero_le_one] at hx
            have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, hx.2⟩
            have hpart1 :
                ‖(exactTwistedTransferOp z)^[p] (fun _ ↦ 1) x -
                    (exactTwistedTransferOp z)^[p] (vC1 z).toFun x‖ ≤
                  2 * C_v * |z| := by
              have hsub1 := congr_fun (iter_exactTwistedTransferOp_sub z (fun _ ↦ 1)
                (vC1 z).toFun p) x
              rw [Pi.sub_apply] at hsub1
              have hfun_eq : (fun y ↦ (1 : ℂ) - (vC1 z).toFun y) =
                  (subC1 oneC1 (vC1 z)).toFun := by
                ext y; simp only [subC1_toFun, oneC1_toFun]
              rw [hsub1, hfun_eq,
                ← congr_fun (iter_exactTwistedTransferOpC1_toFun z (subC1 oneC1 (vC1 z)) p) x]
              calc ‖((exactTwistedTransferOpC1 z)^[p] (subC1 oneC1 (vC1 z))).toFun x‖
                  ≤ supNorm01 ((exactTwistedTransferOpC1 z)^[p] (subC1 oneC1 (vC1 z))).toFun :=
                      norm_le_supNorm01
                        ((exactTwistedTransferOpC1 z)^[p]
                          (subC1 oneC1 (vC1 z))).continuousOn_toFun hx01
                _ ≤ c1Norm01 ((exactTwistedTransferOpC1 z)^[p] (subC1 oneC1 (vC1 z))) :=
                      supNorm01_toFun_le_c1Norm01 _
                _ ≤ 2 * c1Norm01 (subC1 oneC1 (vC1 z)) :=
                      c1Norm01_iter_exactTwistedTransferOpC1_le hz1 _ p
                _ ≤ 2 * (C_v * |z|) := mul_le_mul_of_nonneg_left hv_diff_norm (by norm_num)
                _ = 2 * C_v * |z| := by ring
            have hpart2 :
                ‖(exactTwistedTransferOp z)^[p] (vC1 z).toFun x -
                    (smulC1 (lam z ^ p) (vC1 z)).toFun x‖ ≤
                  2 * C_eig * |ξ| ^ 4 / (p : ℝ) := by
              simp only [smulC1_toFun]
              rw [iter_exactTwistedTransferOp_telescope z (vC1 z).toFun rC1.toFun (lam z) p x
                (fun _ ↦ by
                  simp only [rC1, subC1_toFun, exactTwistedTransferOpC1, weightedTransferC1,
                    smulC1_toFun, exactTwistedTransferOp_def])]
              have hterm : ∀ k ∈ Finset.range p,
                  ‖lam z ^ (p - 1 - k) * ((exactTwistedTransferOp z)^[k] rC1.toFun x)‖ ≤
                    2 * C_eig * |z| ^ 4 := by
                intro k _
                rw [norm_mul, norm_pow, ← congr_fun (iter_exactTwistedTransferOpC1_toFun z rC1 k) x]
                have h_err_k : ‖((exactTwistedTransferOpC1 z)^[k] rC1).toFun x‖ ≤
                    2 * C_eig * |z| ^ 4 :=
                  (norm_le_supNorm01
                    ((exactTwistedTransferOpC1 z)^[k] rC1).continuousOn_toFun hx01).trans
                    ((supNorm01_toFun_le_c1Norm01 _).trans
                      ((c1Norm01_iter_exactTwistedTransferOpC1_le hz1 rC1 k).trans
                        ((mul_le_mul_of_nonneg_left hr_norm (by norm_num)).trans_eq (by ring))))
                exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hlam) h_err_k
                  (norm_nonneg _) zero_le_one).trans (one_mul _).le
              have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hp1)
              have hz4_eq : |z| ^ 4 = |ξ| ^ 4 / (p : ℝ) ^ 2 := by
                dsimp [z]
                rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg p), div_pow]
                have hsq4 : (Real.sqrt p) ^ 4 = (p : ℝ) ^ 2 := by
                  calc (Real.sqrt p) ^ 4 = ((Real.sqrt p) ^ 2) ^ 2 := by ring
                    _ = (p : ℝ) ^ 2 := by rw [Real.sq_sqrt (le_of_lt hp_pos)]
                rw [hsq4]
              calc ‖∑ k ∈ Finset.range p,
                      lam z ^ (p - 1 - k) * ((exactTwistedTransferOp z)^[k] rC1.toFun x)‖
                  ≤ ∑ k ∈ Finset.range p,
                      ‖lam z ^ (p - 1 - k) * ((exactTwistedTransferOp z)^[k] rC1.toFun x)‖ :=
                      norm_sum_le _ _
                _ ≤ ∑ _k ∈ Finset.range p, (2 * C_eig * |z| ^ 4) := Finset.sum_le_sum hterm
                _ = (p : ℝ) * (2 * C_eig * |z| ^ 4) := by
                      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                _ = 2 * C_eig * |ξ| ^ 4 / (p : ℝ) := by
                      rw [hz4_eq]; field_simp [ne_of_gt hp_pos]
            have htri :
                ‖(exactTwistedTransferOp z)^[p] (fun _ ↦ 1) x -
                    (smulC1 (lam z ^ p) (vC1 z)).toFun x‖ ≤
                  ‖(exactTwistedTransferOp z)^[p] (fun _ ↦ 1) x -
                      (exactTwistedTransferOp z)^[p] (vC1 z).toFun x‖ +
                    ‖(exactTwistedTransferOp z)^[p] (vC1 z).toFun x -
                      (smulC1 (lam z ^ p) (vC1 z)).toFun x‖ := by
              rw [show (exactTwistedTransferOp z)^[p] (fun _ ↦ 1) x -
                  (smulC1 (lam z ^ p) (vC1 z)).toFun x =
                ((exactTwistedTransferOp z)^[p] (fun _ ↦ 1) x -
                  (exactTwistedTransferOp z)^[p] (vC1 z).toFun x) +
                ((exactTwistedTransferOp z)^[p] (vC1 z).toFun x -
                  (smulC1 (lam z ^ p) (vC1 z)).toFun x) by ring]
              exact norm_add_le _ _
            exact htri.trans (add_le_add hpart1 hpart2)
      _ = 2 * C_v * |z| + 2 * C_eig * |ξ| ^ 4 / (p : ℝ) := by norm_num
  have h_err_lim :
      Filter.Tendsto (fun p : ℕ ↦ 2 * C_v * |ξ / Real.sqrt p| + 2 * C_eig * |ξ| ^ 4 / (p : ℝ))
        Filter.atTop (nhds 0) := by
    have hinv2 : Filter.Tendsto (fun p : ℕ ↦ (p : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 : Filter.Tendsto (fun p : ℕ ↦ 2 * C_v * |ξ / Real.sqrt p|) Filter.atTop (nhds 0) := by
      have heq : (fun p : ℕ ↦ 2 * C_v * |ξ / Real.sqrt p|) =
          fun p : ℕ ↦ (2 * C_v * |ξ|) * (Real.sqrt p)⁻¹ := by
        ext p; rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg p), div_eq_mul_inv]; ring
      rw [heq]; simpa only [mul_zero] using tendsto_inv_sqrt_nat.const_mul (2 * C_v * |ξ|)
    have h2 : Filter.Tendsto (fun p : ℕ ↦ 2 * C_eig * |ξ| ^ 4 / (p : ℝ)) Filter.atTop (nhds 0) := by
      have heq : (fun p : ℕ ↦ 2 * C_eig * |ξ| ^ 4 / (p : ℝ)) =
          fun p : ℕ ↦ (2 * C_eig * |ξ| ^ 4) * (p : ℝ)⁻¹ := by ext p; rw [div_eq_mul_inv]
      rw [heq]; simpa only [mul_zero] using hinv2.const_mul (2 * C_eig * |ξ| ^ 4)
    simpa only [add_zero] using h1.add h2
  have h_diff_zero :
      Filter.Tendsto
        (fun p : ℕ ↦
          (∫ x in (0 : ℝ)..1, (exactTwistedTransferOp (ξ / Real.sqrt p))^[p] (fun _ ↦ 1) x) -
            lam (ξ / Real.sqrt p) ^ p)
        Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) h_diff_bound h_err_lim)
  have h_sum := h_diff_zero.add (tendsto_eigenVal_pow_atTop mu3 ξ)
  rw [zero_add] at h_sum
  refine h_sum.congr fun p ↦ ?_
  dsimp only [lam]; ring

/-- Limit of the product integral `∫_0^1 u_p(ξ, x) dx → exp(-ξ^2 / 96)` (`main.tex:807-810`). -/
theorem tendsto_integral_charFunProduct (ξ : ℝ) :
    Filter.Tendsto (fun p : ℕ ↦ ∫ x in (0 : ℝ)..1, charFunProduct p ξ x)
      Filter.atTop (nhds (Complex.exp (-(ξ : ℂ) ^ 2 / 96))) := by
  simp_rw [integral_charFunProduct_eq_integral_iter_exactTwistedTransferOp]
  exact tendsto_integral_iter_exactTwistedTransferOp ξ

/-! ### Asymptotic normality of normalized dyadic deviations (Proposition 3) -/

/-- Characteristic function convergence (`main.tex:253-262`):
for every `ξ : ℝ`, `𝔼[exp(i ξ √48 E(x, t) / √p)] → exp(-ξ^2 / 2)` as `p → ∞`. -/
theorem tendsto_charFun_normalizedDeviation (ξ : ℝ) :
    Filter.Tendsto
      (fun p : ℕ ↦
        MeasureTheory.charFun ((uniformImageMeasure p).map (normalizedDeviationRV p)) ξ)
      Filter.atTop (nhds (MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 1) ξ)) := by
  have h_char_eq : ∀ p : ℕ,
      MeasureTheory.charFun ((uniformImageMeasure p).map (normalizedDeviationRV p)) ξ =
        MeasureTheory.charFun
          ((uniformImageMeasure p).map (fun ω ↦ dyadicDeviationRV p ω / Real.sqrt p))
          (Real.sqrt 48 * ξ) := by
    intro p
    rw [MeasureTheory.charFun_apply_real, MeasureTheory.charFun_apply_real,
      MeasureTheory.integral_map (Measurable.of_discrete.aemeasurable)
        (Measurable.aestronglyMeasurable (by fun_prop)),
      MeasureTheory.integral_map (Measurable.of_discrete.aemeasurable)
        (Measurable.aestronglyMeasurable (by fun_prop))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [normalizedDeviationRV_def]; push_cast; ring_nf
  have h_diff_bound : ∀ᶠ p : ℕ in Filter.atTop,
      ‖MeasureTheory.charFun ((uniformImageMeasure p).map (normalizedDeviationRV p)) ξ -
          ∫ x in (0 : ℝ)..1, charFunProduct p (Real.sqrt 48 * ξ) x‖ ≤
        |Real.sqrt 48 * ξ| / Real.sqrt p := by
    filter_upwards [Filter.eventually_ge_atTop 1] with p hp
    rw [h_char_eq p, charFun_dyadicDeviation_div_sqrt_eq_sum hp (Real.sqrt 48 * ξ), norm_sub_rev]
    exact norm_integral_charFunProduct_sub_sum_le_div_sqrt hp (Real.sqrt 48 * ξ)
  have h_riem_zero :
      Filter.Tendsto (fun p : ℕ ↦ |Real.sqrt 48 * ξ| / Real.sqrt p) Filter.atTop (nhds 0) := by
    have heq : (fun p : ℕ ↦ |Real.sqrt 48 * ξ| / Real.sqrt p) =
        fun p : ℕ ↦ |Real.sqrt 48 * ξ| * (Real.sqrt p)⁻¹ := by ext p; rw [div_eq_mul_inv]
    rw [heq]; simpa only [mul_zero] using tendsto_inv_sqrt_nat.const_mul (|Real.sqrt 48 * ξ|)
  have h_diff_zero :
      Filter.Tendsto
        (fun p : ℕ ↦
          MeasureTheory.charFun ((uniformImageMeasure p).map (normalizedDeviationRV p)) ξ -
            ∫ x in (0 : ℝ)..1, charFunProduct p (Real.sqrt 48 * ξ) x)
        Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) h_diff_bound h_riem_zero)
  have h_lim_eq :
      Complex.exp (-((Real.sqrt 48 * ξ : ℝ) : ℂ) ^ 2 / 96) =
        MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 1) ξ := by
    rw [ProbabilityTheory.charFun_gaussianReal]
    have h48 : ((Real.sqrt 48 : ℝ) : ℂ) ^ 2 = (48 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    congr 1; push_cast
    calc -(((Real.sqrt 48 : ℝ) : ℂ) * (ξ : ℂ)) ^ 2 / 96
        = -(((Real.sqrt 48 : ℝ) : ℂ) ^ 2 * (ξ : ℂ) ^ 2) / 96 := by ring
      _ = -((48 : ℂ) * (ξ : ℂ) ^ 2) / 96 := by rw [h48]
      _ = (ξ : ℂ) * (0 : ℂ) * Complex.I - ((1 : NNReal) : ℂ) * (ξ : ℂ) ^ 2 / 2 := by
            push_cast; ring
  rw [← h_lim_eq]
  simpa using h_diff_zero.add (tendsto_integral_charFunProduct (Real.sqrt 48 * ξ))

/-- Convergence in distribution of `√48 * E(x, t) / √p` to the standard normal distribution
`gaussianReal 0 1` (`\label{norm}`, `main.tex:253-262`). -/
theorem tendstoInDistribution_normalizedDeviation :
    MeasureTheory.TendstoInDistribution (fun p ↦ normalizedDeviationRV p) Filter.atTop id
      (fun p ↦ uniformImageMeasure p) (ProbabilityTheory.gaussianReal 0 1) := by
  refine MeasureTheory.TendstoInDistribution.of_tendsto_charFun
    (P := fun p ↦ uniformImageMeasure p) (P' := ProbabilityTheory.gaussianReal 0 1)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) aemeasurable_id fun ξ ↦ ?_
  simpa [MeasureTheory.Measure.map_id] using tendsto_charFun_normalizedDeviation ξ

/-- Uniform Kolmogorov convergence of the cumulative distribution functions
`sup_{a ∈ ℝ} |ℙ[√48 E(x, t) / √p ≤ a] - Φ(a)| → 0` (`\label{norm}`, `main.tex:253-262`). -/
theorem tendsto_sup_abs_cdf_sub_stdNormalCDF :
    Filter.Tendsto
      (fun p : ℕ ↦
        sSup (Set.range fun a : ℝ ↦
          |(uniformImageMeasure p).real {ω | normalizedDeviationRV p ω ≤ a} -
            ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a|))
      Filter.atTop (nhds 0) :=
  (ProbabilityTheory.tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (P := fun p ↦ uniformImageMeasure p) (P' := ProbabilityTheory.gaussianReal 0 1)
    (m := 0) (v := 1) one_ne_zero (fun _ ↦ Measurable.of_discrete.aemeasurable)
    ProbabilityTheory.HasLaw.id).mp tendstoInDistribution_normalizedDeviation

/-- Proposition 3 (`\label{norm}`, `main.tex:253-262`):
`lim_{p → ∞} sup_{a ∈ ℝ} |ℙ[√48 E(x, t) / √p < a] - Φ(a)| = 0`. -/
theorem tendsto_sup_abs_prob_lt_sub_stdNormalCDF :
    Filter.Tendsto
      (fun p : ℕ ↦
        sSup (Set.range fun a : ℝ ↦
          |(uniformImageMeasure p).real {ω | normalizedDeviationRV p ω < a} -
            ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a|))
      Filter.atTop (nhds 0) := by
  let D : ℕ → ℝ := fun p ↦
    sSup (Set.range fun b : ℝ ↦
      |(uniformImageMeasure p).real {ω | normalizedDeviationRV p ω ≤ b} -
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) b|)
  have h_pt_le : ∀ (p : ℕ) (a : ℝ),
      |(uniformImageMeasure p).real {ω | normalizedDeviationRV p ω < a} -
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a| ≤ D p := by
    intro p a
    have hbdd : BddAbove (Set.range fun b : ℝ ↦
        |(uniformImageMeasure p).real {ω | normalizedDeviationRV p ω ≤ b} -
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) b|) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨b, rfl⟩
      have h1 : (uniformImageMeasure p).real {ω | normalizedDeviationRV p ω ≤ b} ≤ 1 :=
        (MeasureTheory.measureReal_mono (Set.subset_univ _)
          (MeasureTheory.measure_ne_top _ _)).trans_eq MeasureTheory.probReal_univ
      exact ((abs_sub _ _).trans (add_le_add
        ((abs_of_nonneg MeasureTheory.measureReal_nonneg).trans_le h1)
        ((abs_of_nonneg (ProbabilityTheory.cdf_nonneg _ _)).trans_le
          (ProbabilityTheory.cdf_le_one _ _)))).trans_eq (by norm_num)
    have h_upper :
        (uniformImageMeasure p).real {ω | normalizedDeviationRV p ω < a} -
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a ≤ D p := by
      have hmono :
          (uniformImageMeasure p).real {ω | normalizedDeviationRV p ω < a} ≤
            (uniformImageMeasure p).real {ω | normalizedDeviationRV p ω ≤ a} :=
        MeasureTheory.measureReal_mono
          (fun _ (hlt : normalizedDeviationRV p _ < a) ↦ le_of_lt hlt)
          (MeasureTheory.measure_ne_top _ _)
      linarith [le_abs_self ((uniformImageMeasure p).real {ω | normalizedDeviationRV p ω ≤ a} -
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a),
        le_csSup hbdd ⟨a, rfl⟩]
    have h_lower :
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a -
          (uniformImageMeasure p).real {ω | normalizedDeviationRV p ω < a} ≤ D p := by
      let b : ℕ → ℝ := fun n ↦ a - 1 / ((n : ℝ) + 1)
      have hb_lt : ∀ n : ℕ, b n < a := fun n ↦ by
        dsimp [b]; linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have h_step : ∀ n : ℕ,
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (b n) -
            (uniformImageMeasure p).real {ω | normalizedDeviationRV p ω < a} ≤ D p := by
        intro n
        have hmono :
            (uniformImageMeasure p).real {ω | normalizedDeviationRV p ω ≤ b n} ≤
              (uniformImageMeasure p).real {ω | normalizedDeviationRV p ω < a} :=
          MeasureTheory.measureReal_mono
            (fun _ (hle : normalizedDeviationRV p _ ≤ b n) ↦ lt_of_le_of_lt hle (hb_lt n))
            (MeasureTheory.measure_ne_top _ _)
        have habs :
            ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (b n) -
              (uniformImageMeasure p).real {ω | normalizedDeviationRV p ω ≤ b n} ≤
            |(uniformImageMeasure p).real {ω | normalizedDeviationRV p ω ≤ b n} -
              ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (b n)| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith [le_csSup hbdd ⟨b n, rfl⟩]
      have hb_lim : Filter.Tendsto b Filter.atTop (nhds a) := by
        simpa [b] using
          (tendsto_const_nhds (x := a)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      have hcdf_cont :
          Continuous (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) := by
        have : MeasureTheory.NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
          ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
        exact MeasureTheory.Measure.continuous_cdf_of_noAtoms _
      have hcdf_lim :
          Filter.Tendsto
            (fun n : ℕ ↦
              ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (b n) -
                (uniformImageMeasure p).real {ω | normalizedDeviationRV p ω < a})
            Filter.atTop
            (nhds (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a -
              (uniformImageMeasure p).real {ω | normalizedDeviationRV p ω < a})) :=
        ((hcdf_cont.tendsto a).comp hb_lim).sub tendsto_const_nhds
      exact le_of_tendsto' hcdf_lim h_step
    exact abs_sub_le_iff.mpr ⟨h_upper, h_lower⟩
  have h_sup_le : ∀ p : ℕ,
      sSup (Set.range fun a : ℝ ↦
        |(uniformImageMeasure p).real {ω | normalizedDeviationRV p ω < a} -
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a|) ≤ D p := fun p ↦
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨a, rfl⟩; exact h_pt_le p a)
  have h_nonneg : ∀ p : ℕ,
      0 ≤ sSup (Set.range fun a : ℝ ↦
        |(uniformImageMeasure p).real {ω | normalizedDeviationRV p ω < a} -
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a|) := by
    intro p
    have hbdd : BddAbove (Set.range fun a : ℝ ↦
        |(uniformImageMeasure p).real {ω | normalizedDeviationRV p ω < a} -
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a|) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨a, rfl⟩
      have h1 : (uniformImageMeasure p).real {ω | normalizedDeviationRV p ω < a} ≤ 1 :=
        (MeasureTheory.measureReal_mono (Set.subset_univ _)
          (MeasureTheory.measure_ne_top _ _)).trans_eq MeasureTheory.probReal_univ
      exact ((abs_sub _ _).trans (add_le_add
        ((abs_of_nonneg MeasureTheory.measureReal_nonneg).trans_le h1)
        ((abs_of_nonneg (ProbabilityTheory.cdf_nonneg _ _)).trans_le
          (ProbabilityTheory.cdf_le_one _ _)))).trans_eq (by norm_num)
    exact (abs_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩)
  exact squeeze_zero h_nonneg h_sup_le tendsto_sup_abs_cdf_sub_stdNormalCDF

end

end Papers.arxiv_2311_10064
