module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahani Pathiraja, Wilhelm Stannat,
   "Analysis of the feedback particle filter with diffusion map based approximation of the
   gain", arXiv:2109.02761, https://arxiv.org/abs/2109.02761, DOI:
   https://doi.org/10.3934/fods.2021023. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Core Definitions for the Diffusion Map Feedback Particle Filter

This module defines the continuous (mean-field) and finite-particle diffusion map kernels,
Markov transition operators and matrices, fixed-point equations, Neumann iterates, and gain
functions for the diffusion map feedback particle filter on `EuclideanSpace ℝ (Fin d)`.

All results in this file are proved under standard Lean axioms.
-/

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2109_02761

public section
noncomputable section

variable {d N : ℕ}

/-! ### Continuous Diffusion Map Kernel, Operator, and Mean-Field Gain -/

section Continuous
variable (ε : ℝ)

/-- Unnormalized Gaussian kernel `g_ε(x, y) = exp(-(1 / (4ε)) ‖x - y‖²)`. -/
def gaussKernel (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(1 / (4 * ε)) * ‖x - y‖ ^ 2)
theorem gaussKernel_def :
    gaussKernel (d := d) ε = fun x y ↦ Real.exp (-(1 / (4 * ε)) * ‖x - y‖ ^ 2) := by rfl
@[simp] theorem gaussKernel_apply (x y : EuclideanSpace ℝ (Fin d)) :
    gaussKernel ε x y = Real.exp (-(1 / (4 * ε)) * ‖x - y‖ ^ 2) := by rfl

theorem gaussKernel_pos (x y : EuclideanSpace ℝ (Fin d)) : 0 < gaussKernel ε x y := by
  rw [gaussKernel_apply]; exact Real.exp_pos _
theorem gaussKernel_nonneg (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ gaussKernel ε x y :=
  (gaussKernel_pos ε x y).le
theorem gaussKernel_self (x : EuclideanSpace ℝ (Fin d)) : gaussKernel ε x x = 1 := by simp
theorem gaussKernel_symm (x y : EuclideanSpace ℝ (Fin d)) :
    gaussKernel ε x y = gaussKernel ε y x := by simp only [gaussKernel_apply, norm_sub_rev]

theorem continuous_gaussKernel :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussKernel ε p.1 p.2) := by
  simp only [gaussKernel_apply]
  exact Real.continuous_exp.comp
    (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2))
theorem continuous_gaussKernel_left (y : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x ↦ gaussKernel ε x y) := by
  simp only [gaussKernel_apply]
  exact Real.continuous_exp.comp
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
theorem continuous_gaussKernel_right (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun y ↦ gaussKernel ε x y) := by
  simp only [gaussKernel_apply]
  exact Real.continuous_exp.comp
    (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2))

/-- Normalized Gaussian kernel `(4πε)^(-d/2) g_ε(x, y)`. -/
def normGaussKernel (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * gaussKernel ε x y
theorem normGaussKernel_def :
    normGaussKernel (d := d) ε =
      fun x y ↦ (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * gaussKernel ε x y := by rfl
@[simp] theorem normGaussKernel_apply (x y : EuclideanSpace ℝ (Fin d)) :
    normGaussKernel ε x y = (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) * gaussKernel ε x y := by rfl
theorem normGaussKernel_symm (x y : EuclideanSpace ℝ (Fin d)) :
    normGaussKernel ε x y = normGaussKernel ε y x := by
  simp only [normGaussKernel_apply, gaussKernel_symm]
theorem continuous_normGaussKernel :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      normGaussKernel ε p.1 p.2) := by
  simp only [normGaussKernel_apply]; exact continuous_const.mul (continuous_gaussKernel ε)

variable (ρ : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Convolution of a density `ρ` with the unnormalized Gaussian kernel `g_ε`. -/
def gaussConv (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ y, gaussKernel ε x y * ρ y
theorem gaussConv_def : gaussConv ε ρ = fun x ↦ ∫ y, gaussKernel ε x y * ρ y := by rfl
@[simp] theorem gaussConv_apply (x : EuclideanSpace ℝ (Fin d)) :
    gaussConv ε ρ x = ∫ y, gaussKernel ε x y * ρ y := by rfl
/-- Square-root normalized density `ν_ε(y) = ρ(y) / √(g_ε * ρ(y))`. -/
def nuEps (y : EuclideanSpace ℝ (Fin d)) : ℝ := ρ y / Real.sqrt (gaussConv ε ρ y)
theorem nuEps_def : nuEps ε ρ = fun y ↦ ρ y / Real.sqrt (gaussConv ε ρ y) := by rfl
@[simp] theorem nuEps_apply (y : EuclideanSpace ℝ (Fin d)) :
    nuEps ε ρ y = ρ y / Real.sqrt (gaussConv ε ρ y) := by rfl
/-- Diffusion map transition density `p_ε(x, y) = g_ε(x, y) ν_ε(y) / (g_ε * ν_ε)(x)`. -/
def transDensity (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussKernel ε x y * nuEps ε ρ y / gaussConv ε (nuEps ε ρ) x
theorem transDensity_def :
    transDensity ε ρ =
      fun x y ↦ gaussKernel ε x y * nuEps ε ρ y / gaussConv ε (nuEps ε ρ) x := by rfl
@[simp] theorem transDensity_apply (x y : EuclideanSpace ℝ (Fin d)) :
    transDensity ε ρ x y =
      gaussKernel ε x y * nuEps ε ρ y / gaussConv ε (nuEps ε ρ) x := by rfl
/-- Diffusion map Markov operator `T_ε f(x) = ∫ p_ε(x, y) f(y) dy`. -/
def diffMapOp (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, transDensity ε ρ x y * f y
theorem diffMapOp_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    diffMapOp ε ρ f = fun x ↦ ∫ y, transDensity ε ρ x y * f y := by rfl
@[simp] theorem diffMapOp_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : diffMapOp ε ρ f x = ∫ y, transDensity ε ρ x y * f y := by rfl
/-- Anisotropic diffusion map kernel `k_ε(x, y)` with `α = 1/2` normalization. -/
def anisoKernel (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  normGaussKernel ε x y /
    (Real.sqrt (∫ z, normGaussKernel ε x z * ρ z) * Real.sqrt (∫ z, normGaussKernel ε y z * ρ z))
theorem anisoKernel_def :
    anisoKernel ε ρ = fun x y ↦ normGaussKernel ε x y /
      (Real.sqrt (∫ z, normGaussKernel ε x z * ρ z) *
        Real.sqrt (∫ z, normGaussKernel ε y z * ρ z)) := by rfl
@[simp] theorem anisoKernel_apply (x y : EuclideanSpace ℝ (Fin d)) :
    anisoKernel ε ρ x y = normGaussKernel ε x y /
      (Real.sqrt (∫ z, normGaussKernel ε x z * ρ z) *
        Real.sqrt (∫ z, normGaussKernel ε y z * ρ z)) := by rfl
theorem anisoKernel_symm (x y : EuclideanSpace ℝ (Fin d)) :
    anisoKernel ε ρ x y = anisoKernel ε ρ y x := by
  simp only [anisoKernel_apply, normGaussKernel_symm, mul_comm]
/-- Invariant density `π_ε` associated with the diffusion map Markov operator `T_ε`. -/
def piEps (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (nuEps ε ρ x * gaussConv ε (nuEps ε ρ) x) / ∫ z, nuEps ε ρ z * gaussConv ε (nuEps ε ρ) z
theorem piEps_def :
    piEps ε ρ = fun x ↦ (nuEps ε ρ x * gaussConv ε (nuEps ε ρ) x) /
      ∫ z, nuEps ε ρ z * gaussConv ε (nuEps ε ρ) z := by rfl
@[simp] theorem piEps_apply (x : EuclideanSpace ℝ (Fin d)) :
    piEps ε ρ x = (nuEps ε ρ x * gaussConv ε (nuEps ε ρ) x) /
      ∫ z, nuEps ε ρ z * gaussConv ε (nuEps ε ρ) z := by rfl
/-- Detailed balance of `piEps` with respect to `transDensity`. -/
theorem piEps_mul_transDensity_symm (x y : EuclideanSpace ℝ (Fin d))
    (hx : gaussConv ε (nuEps ε ρ) x ≠ 0) (hy : gaussConv ε (nuEps ε ρ) y ≠ 0) :
    piEps ε ρ x * transDensity ε ρ x y = piEps ε ρ y * transDensity ε ρ y x := by
  rw [piEps_apply, piEps_apply, transDensity_apply, transDensity_apply, gaussKernel_symm ε y x]
  field_simp [hx, hy]
/-- Mean-field fixed-point equation `φ = T_ε φ + ε (h - ∫ h π_ε)` for `φ`. -/
def IsMeanFieldFixedPoint (h φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x, φ x = diffMapOp ε ρ φ x + ε * (h x - ∫ y, h y * piEps ε ρ y)
theorem isMeanFieldFixedPoint_def (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMeanFieldFixedPoint ε ρ h =
      fun φ ↦ ∀ x, φ x = diffMapOp ε ρ φ x + ε * (h x - ∫ y, h y * piEps ε ρ y) := by rfl
@[simp] theorem isMeanFieldFixedPoint_iff (h φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMeanFieldFixedPoint ε ρ h φ ↔
      ∀ x, φ x = diffMapOp ε ρ φ x + ε * (h x - ∫ y, h y * piEps ε ρ y) := by rfl
/-- Auxiliary mean-field potential `R_ε(y) = φ(y) + ε h(y)`. -/
def meanFieldR (h φ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ y + ε * h y
theorem meanFieldR_def (h φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    meanFieldR ε h φ = fun y ↦ φ y + ε * h y := by rfl
@[simp] theorem meanFieldR_apply (h φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : meanFieldR ε h φ y = φ y + ε * h y := by rfl
/-- Mean-field diffusion map gain function `K̄_ε(x, ρ)`. -/
def meanFieldGain (h φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (2 * ε)) • ((∫ y, (meanFieldR ε h φ y * transDensity ε ρ x y) • y) -
    (∫ y, meanFieldR ε h φ y * transDensity ε ρ x y) • (∫ y, transDensity ε ρ x y • y))
theorem meanFieldGain_def (h φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    meanFieldGain ε ρ h φ = fun x ↦
      (1 / (2 * ε)) • ((∫ y, (meanFieldR ε h φ y * transDensity ε ρ x y) • y) -
        (∫ y, meanFieldR ε h φ y * transDensity ε ρ x y) •
          (∫ y, transDensity ε ρ x y • y)) := by rfl
@[simp] theorem meanFieldGain_apply (h φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    meanFieldGain ε ρ h φ x =
      (1 / (2 * ε)) • ((∫ y, (meanFieldR ε h φ y * transDensity ε ρ x y) • y) -
        (∫ y, meanFieldR ε h φ y * transDensity ε ρ x y) •
          (∫ y, transDensity ε ρ x y • y)) := by rfl

end Continuous

theorem gaussKernel_le_one {ε : ℝ} (hε : 0 ≤ ε) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussKernel ε x y ≤ 1 := by
  rw [gaussKernel_apply, Real.exp_le_one_iff]
  have h1 : 0 ≤ 1 / (4 * ε) := by positivity
  nlinarith [sq_nonneg ‖x - y‖]
theorem normGaussKernel_pos {ε : ℝ} (hε : 0 < ε) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < normGaussKernel ε x y := by
  rw [normGaussKernel_apply]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (gaussKernel_pos ε x y)

section ContinuousPos
variable {ε : ℝ} (hε : 0 < ε) (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
include hε

/-- The Gaussian normalization constant cancels in `anisoKernel` for `ε > 0`. -/
theorem anisoKernel_eq_gaussKernel (x y : EuclideanSpace ℝ (Fin d)) :
    anisoKernel ε ρ x y =
      gaussKernel ε x y / (Real.sqrt (gaussConv ε ρ x) * Real.sqrt (gaussConv ε ρ y)) := by
  set c : ℝ := (4 * Real.pi * ε) ^ (-(d : ℝ) / 2)
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hconv : ∀ u, ∫ z, normGaussKernel ε u z * ρ z = c * gaussConv ε ρ u := fun u ↦ by
    rw [gaussConv_apply, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [normGaussKernel_apply, mul_assoc]
  rw [anisoKernel_apply, hconv x, hconv y, normGaussKernel_apply,
    Real.sqrt_mul hc.le, Real.sqrt_mul hc.le, mul_mul_mul_comm, Real.mul_self_sqrt hc.le]
  exact mul_div_mul_left _ _ hc.ne'
theorem anisoKernel_mul_eq (x y : EuclideanSpace ℝ (Fin d)) :
    anisoKernel ε ρ x y * ρ y =
      (Real.sqrt (gaussConv ε ρ x))⁻¹ * (gaussKernel ε x y * nuEps ε ρ y) := by
  rw [anisoKernel_eq_gaussKernel hε, nuEps_apply]; ring
theorem integral_anisoKernel_mul (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, anisoKernel ε ρ x y * ρ y =
      (Real.sqrt (gaussConv ε ρ x))⁻¹ * gaussConv ε (nuEps ε ρ) x := by
  rw [gaussConv_apply ε (nuEps ε ρ) x, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; exact anisoKernel_mul_eq hε ρ x y
/-- Equivalence of the `anisoKernel` and `nuEps` forms of the transition density `p_ε`. -/
theorem transDensity_eq_anisoKernel (x y : EuclideanSpace ℝ (Fin d))
    (hconv : 0 < gaussConv ε ρ x) :
    (anisoKernel ε ρ x y * ρ y) / (∫ z, anisoKernel ε ρ x z * ρ z) = transDensity ε ρ x y := by
  rw [anisoKernel_mul_eq hε, integral_anisoKernel_mul hε, transDensity_apply]
  exact mul_div_mul_left _ _ (inv_ne_zero (Real.sqrt_pos.mpr hconv).ne')
/-- Equivalence of the `nuEps` and `anisoKernel` expressions for `piEps`. -/
theorem piEps_eq_anisoKernel (x : EuclideanSpace ℝ (Fin d)) :
    piEps ε ρ x =
      (ρ x * ∫ y, anisoKernel ε ρ x y * ρ y) / ∫ z, ρ z * ∫ y, anisoKernel ε ρ z y * ρ y := by
  have hpt : ∀ u, ρ u * ∫ y, anisoKernel ε ρ u y * ρ y =
      nuEps ε ρ u * gaussConv ε (nuEps ε ρ) u := fun u ↦ by
    rw [integral_anisoKernel_mul hε, nuEps_apply]; ring
  rw [piEps_apply, hpt x]; congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only; exact (hpt z).symm

end ContinuousPos

/-! ### Measure-Valued Mean-Field Diffusion Map Formulations -/

section MeasureValued
variable (ε : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))

/-- Gaussian kernel convolution against a general measure `μ`. -/
def gaussConvMeas (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ y, gaussKernel ε x y ∂μ
theorem gaussConvMeas_def : gaussConvMeas ε μ = fun x ↦ ∫ y, gaussKernel ε x y ∂μ := by rfl
@[simp] theorem gaussConvMeas_apply (x : EuclideanSpace ℝ (Fin d)) :
    gaussConvMeas ε μ x = ∫ y, gaussKernel ε x y ∂μ := by rfl
/-- Square-root normalized kernel `g_ε(x, y) / √(g_ε * μ(y))` for a general measure `μ`. -/
def qTildeMeas (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussKernel ε x y / Real.sqrt (gaussConvMeas ε μ y)
theorem qTildeMeas_def :
    qTildeMeas ε μ = fun x y ↦ gaussKernel ε x y / Real.sqrt (gaussConvMeas ε μ y) := by rfl
@[simp] theorem qTildeMeas_apply (x y : EuclideanSpace ℝ (Fin d)) :
    qTildeMeas ε μ x y = gaussKernel ε x y / Real.sqrt (gaussConvMeas ε μ y) := by rfl
/-- Normalizing integral `∫ q̃_ε(x, y) dμ(y)` for a general measure `μ`. -/
def sEpsMeas (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ y, qTildeMeas ε μ x y ∂μ
theorem sEpsMeas_def : sEpsMeas ε μ = fun x ↦ ∫ y, qTildeMeas ε μ x y ∂μ := by rfl
@[simp] theorem sEpsMeas_apply (x : EuclideanSpace ℝ (Fin d)) :
    sEpsMeas ε μ x = ∫ y, qTildeMeas ε μ x y ∂μ := by rfl
/-- Transition kernel density with respect to `μ` for the measure-valued diffusion map. -/
def transDensityMeas (x y : EuclideanSpace ℝ (Fin d)) : ℝ := qTildeMeas ε μ x y / sEpsMeas ε μ x
theorem transDensityMeas_def :
    transDensityMeas ε μ = fun x y ↦ qTildeMeas ε μ x y / sEpsMeas ε μ x := by rfl
@[simp] theorem transDensityMeas_apply (x y : EuclideanSpace ℝ (Fin d)) :
    transDensityMeas ε μ x y = qTildeMeas ε μ x y / sEpsMeas ε μ x := by rfl

/-- Diffusion map Markov operator for a general measure `μ`. -/
def diffMapOpMeas (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, transDensityMeas ε μ x y * f y ∂μ
theorem diffMapOpMeas_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    diffMapOpMeas ε μ f = fun x ↦ ∫ y, transDensityMeas ε μ x y * f y ∂μ := by rfl
@[simp] theorem diffMapOpMeas_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    diffMapOpMeas ε μ f x = ∫ y, transDensityMeas ε μ x y * f y ∂μ := by rfl
/-- Invariant density with respect to `μ` for the measure-valued diffusion map operator. -/
def piEpsMeas (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (sEpsMeas ε μ x / Real.sqrt (gaussConvMeas ε μ x)) /
    ∫ z, sEpsMeas ε μ z / Real.sqrt (gaussConvMeas ε μ z) ∂μ
theorem piEpsMeas_def :
    piEpsMeas ε μ = fun x ↦ (sEpsMeas ε μ x / Real.sqrt (gaussConvMeas ε μ x)) /
      ∫ z, sEpsMeas ε μ z / Real.sqrt (gaussConvMeas ε μ z) ∂μ := by rfl
@[simp] theorem piEpsMeas_apply (x : EuclideanSpace ℝ (Fin d)) :
    piEpsMeas ε μ x = (sEpsMeas ε μ x / Real.sqrt (gaussConvMeas ε μ x)) /
      ∫ z, sEpsMeas ε μ z / Real.sqrt (gaussConvMeas ε μ z) ∂μ := by rfl
/-- Measure-valued mean-field fixed-point equation. -/
def IsMeanFieldFixedPointMeas (h φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x, φ x = diffMapOpMeas ε μ φ x + ε * (h x - ∫ y, h y * piEpsMeas ε μ y ∂μ)
theorem isMeanFieldFixedPointMeas_def (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMeanFieldFixedPointMeas ε μ h = fun φ ↦
      ∀ x, φ x = diffMapOpMeas ε μ φ x + ε * (h x - ∫ y, h y * piEpsMeas ε μ y ∂μ) := by rfl
@[simp] theorem isMeanFieldFixedPointMeas_iff (h φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMeanFieldFixedPointMeas ε μ h φ ↔
      ∀ x, φ x = diffMapOpMeas ε μ φ x + ε * (h x - ∫ y, h y * piEpsMeas ε μ y ∂μ) := by rfl
/-- Measure-valued mean-field diffusion map gain function. -/
def meanFieldGainMeas (h φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / (2 * ε)) • ((∫ y, (meanFieldR ε h φ y * transDensityMeas ε μ x y) • y ∂μ) -
    (∫ y, meanFieldR ε h φ y * transDensityMeas ε μ x y ∂μ) •
      (∫ y, transDensityMeas ε μ x y • y ∂μ))
theorem meanFieldGainMeas_def (h φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    meanFieldGainMeas ε μ h φ = fun x ↦
      (1 / (2 * ε)) • ((∫ y, (meanFieldR ε h φ y * transDensityMeas ε μ x y) • y ∂μ) -
        (∫ y, meanFieldR ε h φ y * transDensityMeas ε μ x y ∂μ) •
          (∫ y, transDensityMeas ε μ x y • y ∂μ)) := by rfl
@[simp] theorem meanFieldGainMeas_apply (h φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    meanFieldGainMeas ε μ h φ x =
      (1 / (2 * ε)) • ((∫ y, (meanFieldR ε h φ y * transDensityMeas ε μ x y) • y ∂μ) -
        (∫ y, meanFieldR ε h φ y * transDensityMeas ε μ x y ∂μ) •
          (∫ y, transDensityMeas ε μ x y • y ∂μ)) := by rfl

end MeasureValued

section WithDensity
variable (ε : ℝ) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
  (hρm : AEMeasurable ρ volume) (hρ : ∀ y, 0 ≤ ρ y)
include hρm hρ

private lemma integral_withDensity_ofReal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ (Fin d) → F) :
    ∫ y, g y ∂(volume.withDensity (fun y ↦ ENNReal.ofReal (ρ y))) = ∫ y, ρ y • g y := by
  have hf : AEMeasurable (fun y ↦ (ρ y).toNNReal) volume :=
    measurable_real_toNNReal.comp_aemeasurable hρm
  have h1 := integral_withDensity_eq_integral_smul₀ (μ := volume) hf g
  have h2 : (fun y ↦ ((ρ y).toNNReal : ENNReal)) = fun y ↦ ENNReal.ofReal (ρ y) := rfl
  rw [h2] at h1; rw [h1]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  change ((ρ y).toNNReal : ℝ) • g y = ρ y • g y; rw [Real.coe_toNNReal _ (hρ y)]
theorem gaussConvMeas_withDensity (x : EuclideanSpace ℝ (Fin d)) :
    gaussConvMeas ε (volume.withDensity (fun y ↦ ENNReal.ofReal (ρ y))) x = gaussConv ε ρ x := by
  rw [gaussConvMeas_apply, gaussConv_apply, integral_withDensity_ofReal hρm hρ]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm]
theorem sEpsMeas_withDensity (x : EuclideanSpace ℝ (Fin d)) :
    sEpsMeas ε (volume.withDensity (fun y ↦ ENNReal.ofReal (ρ y))) x =
      gaussConv ε (nuEps ε ρ) x := by
  rw [sEpsMeas_apply, gaussConv_apply, integral_withDensity_ofReal hρm hρ]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [smul_eq_mul, qTildeMeas_apply, gaussConvMeas_withDensity ε hρm hρ, nuEps_apply]
  ring
theorem transDensityMeas_withDensity_mul (x y : EuclideanSpace ℝ (Fin d)) :
    transDensityMeas ε (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))) x y * ρ y =
      transDensity ε ρ x y := by
  rw [transDensityMeas_apply, qTildeMeas_apply, gaussConvMeas_withDensity ε hρm hρ,
    sEpsMeas_withDensity ε hρm hρ, transDensity_apply, nuEps_apply]; ring
theorem diffMapOpMeas_withDensity (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    diffMapOpMeas ε (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))) f x =
      diffMapOp ε ρ f x := by
  rw [diffMapOpMeas_apply, diffMapOp_apply, integral_withDensity_ofReal hρm hρ]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [smul_eq_mul, ← transDensityMeas_withDensity_mul ε hρm hρ x y]; ring
theorem piEpsMeas_withDensity_mul (x : EuclideanSpace ℝ (Fin d)) :
    piEpsMeas ε (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))) x * ρ x = piEps ε ρ x := by
  have hwt : ∀ u,
      (sEpsMeas ε (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))) u /
          Real.sqrt (gaussConvMeas ε (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))) u)) *
        ρ u = nuEps ε ρ u * gaussConv ε (nuEps ε ρ) u := fun u ↦ by
    rw [sEpsMeas_withDensity ε hρm hρ, gaussConvMeas_withDensity ε hρm hρ, nuEps_apply]; ring
  rw [piEpsMeas_apply, piEps_apply, div_mul_eq_mul_div, hwt x, integral_withDensity_ofReal hρm hρ]
  congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm, hwt z]
/-- `IsMeanFieldFixedPointMeas` agrees with `IsMeanFieldFixedPoint` on `volume.withDensity`. -/
theorem isMeanFieldFixedPointMeas_withDensity_iff (h φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMeanFieldFixedPointMeas ε (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))) h φ ↔
      IsMeanFieldFixedPoint ε ρ h φ := by
  have hmean :
      ∫ y, h y * piEpsMeas ε (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))) y
        ∂(volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))) = ∫ y, h y * piEps ε ρ y := by
    rw [integral_withDensity_ofReal hρm hρ]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [smul_eq_mul, ← piEpsMeas_withDensity_mul ε hρm hρ y]; ring
  simp only [isMeanFieldFixedPointMeas_iff, isMeanFieldFixedPoint_iff,
    diffMapOpMeas_withDensity ε hρm hρ, hmean]
/-- `meanFieldGainMeas` agrees with `meanFieldGain` on `volume.withDensity`. -/
theorem meanFieldGainMeas_withDensity (h φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    meanFieldGainMeas ε (volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))) h φ x =
      meanFieldGain ε ρ h φ x := by
  rw [meanFieldGainMeas_apply, meanFieldGain_apply, integral_withDensity_ofReal hρm hρ,
    integral_withDensity_ofReal hρm hρ, integral_withDensity_ofReal hρm hρ]
  congr 1; congr 1
  · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [smul_smul, ← transDensityMeas_withDensity_mul ε hρm hρ x y]; congr 1; ring
  · congr 1
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [smul_eq_mul, ← transDensityMeas_withDensity_mul ε hρm hρ x y]; ring
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [smul_smul, mul_comm, transDensityMeas_withDensity_mul ε hρm hρ x y]

end WithDensity

/-! ### Finite-Particle Diffusion Map Matrix, Iterates, and Gain -/

section FiniteN
variable (ε : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))

/-- Empirical kernel degree `∑ l, g_ε(X j, X l)` at particle `j`. -/
def empDegree (j : Fin N) : ℝ := ∑ l : Fin N, gaussKernel ε (X j) (X l)
theorem empDegree_def : empDegree ε X = fun j ↦ ∑ l, gaussKernel ε (X j) (X l) := by rfl
@[simp] theorem empDegree_apply (j : Fin N) :
    empDegree ε X j = ∑ l : Fin N, gaussKernel ε (X j) (X l) := by rfl
/-- Square-root degree-normalized empirical kernel `q̃_ε(X i, X j)`. -/
def qTilde (i j : Fin N) : ℝ := gaussKernel ε (X i) (X j) / Real.sqrt (empDegree ε X j)
theorem qTilde_def :
    qTilde ε X = fun i j ↦ gaussKernel ε (X i) (X j) / Real.sqrt (empDegree ε X j) := by rfl
@[simp] theorem qTilde_apply (i j : Fin N) :
    qTilde ε X i j = gaussKernel ε (X i) (X j) / Real.sqrt (empDegree ε X j) := by rfl
/-- Row normalization sum `s_ε^i = ∑ l, q̃_ε(X i, X l)`. -/
def sEps (i : Fin N) : ℝ := ∑ l : Fin N, qTilde ε X i l
theorem sEps_def : sEps ε X = fun i ↦ ∑ l : Fin N, qTilde ε X i l := by rfl
@[simp] theorem sEps_apply (i : Fin N) : sEps ε X i = ∑ l : Fin N, qTilde ε X i l := by rfl
/-- Symmetric empirical anisotropic kernel `k_ε^N(X i, X j)`. -/
def kEpsN (i j : Fin N) : ℝ :=
  normGaussKernel ε (X i) (X j) /
    (Real.sqrt (∑ l : Fin N, normGaussKernel ε (X j) (X l)) *
      Real.sqrt (∑ l : Fin N, normGaussKernel ε (X i) (X l)))
theorem kEpsN_def :
    kEpsN ε X = fun i j ↦ normGaussKernel ε (X i) (X j) /
      (Real.sqrt (∑ l : Fin N, normGaussKernel ε (X j) (X l)) *
        Real.sqrt (∑ l : Fin N, normGaussKernel ε (X i) (X l))) := by rfl
@[simp] theorem kEpsN_apply (i j : Fin N) :
    kEpsN ε X i j = normGaussKernel ε (X i) (X j) /
      (Real.sqrt (∑ l : Fin N, normGaussKernel ε (X j) (X l)) *
        Real.sqrt (∑ l : Fin N, normGaussKernel ε (X i) (X l))) := by rfl
/-- Finite-particle diffusion map Markov matrix `T_{ij} = q̃_ε(X i, X j) / s_ε^i`. -/
def markovMat : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ qTilde ε X i j / sEps ε X i
theorem markovMat_def :
    markovMat ε X = Matrix.of fun i j ↦ qTilde ε X i j / sEps ε X i := by rfl
@[simp] theorem markovMat_apply (i j : Fin N) :
    markovMat ε X i j = qTilde ε X i j / sEps ε X i := by rfl
/-- Unique stationary distribution `π_i ∝ s_ε^i / √(empDegree ε X i)` of `markovMat ε X`. -/
def statDist (i : Fin N) : ℝ :=
  (sEps ε X i / Real.sqrt (empDegree ε X i)) /
    ∑ j : Fin N, (sEps ε X j / Real.sqrt (empDegree ε X j))
theorem statDist_def :
    statDist ε X = fun i ↦ (sEps ε X i / Real.sqrt (empDegree ε X i)) /
      ∑ j : Fin N, (sEps ε X j / Real.sqrt (empDegree ε X j)) := by rfl
@[simp] theorem statDist_apply (i : Fin N) :
    statDist ε X i = (sEps ε X i / Real.sqrt (empDegree ε X i)) /
      ∑ j : Fin N, (sEps ε X j / Real.sqrt (empDegree ε X j)) := by rfl

/-- Stationary-distribution weighted empirical mean `∑ i, π_i h(X i)`. -/
def empMeanPi (h : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := ∑ i : Fin N, statDist ε X i * h (X i)
theorem empMeanPi_def : empMeanPi ε X = fun h ↦ ∑ i : Fin N, statDist ε X i * h (X i) := by rfl
@[simp] theorem empMeanPi_apply (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    empMeanPi ε X h = ∑ i : Fin N, statDist ε X i * h (X i) := by rfl
/-- Uniform empirical mean `N⁻¹ ∑ i, h(X i)`. -/
def empMeanUnif (h : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, h (X i)
theorem empMeanUnif_def : empMeanUnif X = fun h ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, h (X i) := by rfl
@[simp] theorem empMeanUnif_apply (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    empMeanUnif X h = (N : ℝ)⁻¹ * ∑ i : Fin N, h (X i) := by rfl
/-- Vector of observation values `i ↦ h (X i)`. -/
def hVec (h : EuclideanSpace ℝ (Fin d) → ℝ) : Fin N → ℝ := fun i ↦ h (X i)
theorem hVec_def (h : EuclideanSpace ℝ (Fin d) → ℝ) : hVec X h = fun i ↦ h (X i) := by rfl
@[simp] theorem hVec_apply (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    hVec X h i = h (X i) := by rfl
/-- Centered observation vector `i ↦ h (X i) - empMeanPi ε X h`. -/
def centeredHVec (h : EuclideanSpace ℝ (Fin d) → ℝ) : Fin N → ℝ :=
  fun i ↦ h (X i) - empMeanPi ε X h
theorem centeredHVec_def (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    centeredHVec ε X h = fun i ↦ h (X i) - empMeanPi ε X h := by rfl
@[simp] theorem centeredHVec_apply (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    centeredHVec ε X h i = h (X i) - empMeanPi ε X h := by rfl

/-- The `L`-iterate Neumann partial sum solving the discrete Poisson fixed-point equation. -/
def phiIter (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) : Fin N → ℝ :=
  fun i ↦ ε * ∑ n ∈ Finset.range (L + 1), ((markovMat ε X) ^ n).mulVec (centeredHVec ε X h) i
theorem phiIter_def (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) :
    phiIter ε X h L = fun i ↦ ε * ∑ n ∈ Finset.range (L + 1),
      ((markovMat ε X) ^ n).mulVec (centeredHVec ε X h) i := by rfl
@[simp] theorem phiIter_apply (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (i : Fin N) :
    phiIter ε X h L i = ε * ∑ n ∈ Finset.range (L + 1),
      ((markovMat ε X) ^ n).mulVec (centeredHVec ε X h) i := by rfl
/-- Exact Neumann series solution `Φ^∞` of the discrete Poisson fixed-point equation. -/
def phiInf (h : EuclideanSpace ℝ (Fin d) → ℝ) : Fin N → ℝ :=
  fun i ↦ ε * ∑' n : ℕ, ((markovMat ε X) ^ n).mulVec (centeredHVec ε X h) i
theorem phiInf_def (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    phiInf ε X h = fun i ↦
      ε * ∑' n : ℕ, ((markovMat ε X) ^ n).mulVec (centeredHVec ε X h) i := by rfl
@[simp] theorem phiInf_apply (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    phiInf ε X h i =
      ε * ∑' n : ℕ, ((markovMat ε X) ^ n).mulVec (centeredHVec ε X h) i := by rfl
/-- Finite-iterate auxiliary potential `r^{(L)}_j = Φ^{(L)}_j + ε h(X j)`. -/
def rIter (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (j : Fin N) : ℝ :=
  phiIter ε X h L j + ε * h (X j)
theorem rIter_def (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) :
    rIter ε X h L = fun j ↦ phiIter ε X h L j + ε * h (X j) := by rfl
@[simp] theorem rIter_apply (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (j : Fin N) :
    rIter ε X h L j = phiIter ε X h L j + ε * h (X j) := by rfl
/-- Exact auxiliary potential `r_j = Φ^∞_j + ε h(X j)`. -/
def rInf (h : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin N) : ℝ := phiInf ε X h j + ε * h (X j)
theorem rInf_def (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    rInf ε X h = fun j ↦ phiInf ε X h j + ε * h (X j) := by rfl
@[simp] theorem rInf_apply (h : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin N) :
    rInf ε X h j = phiInf ε X h j + ε * h (X j) := by rfl

/-- Diffusion map gain weight `s_{ij}` for a potential vector `r`. -/
def gainWeight (r : Fin N → ℝ) (i j : Fin N) : ℝ :=
  (1 / (2 * ε)) * markovMat ε X i j * ∑ k : Fin N, markovMat ε X i k * (r j - r k)
theorem gainWeight_def (r : Fin N → ℝ) :
    gainWeight ε X r = fun i j ↦
      (1 / (2 * ε)) * markovMat ε X i j * ∑ k : Fin N, markovMat ε X i k * (r j - r k) := by rfl
@[simp] theorem gainWeight_apply (r : Fin N → ℝ) (i j : Fin N) :
    gainWeight ε X r i j =
      (1 / (2 * ε)) * markovMat ε X i j * ∑ k : Fin N, markovMat ε X i k * (r j - r k) := by rfl
/-- Empirical diffusion map gain vector associated with a potential vector `r`. -/
def empGainOfR (r : Fin N → ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin N, gainWeight ε X r i j • X j
theorem empGainOfR_def (r : Fin N → ℝ) :
    empGainOfR ε X r = fun i ↦ ∑ j : Fin N, gainWeight ε X r i j • X j := by rfl
@[simp] theorem empGainOfR_apply (r : Fin N → ℝ) (i : Fin N) :
    empGainOfR ε X r i = ∑ j : Fin N, gainWeight ε X r i j • X j := by rfl
/-- Empirical gain at particle `i` using `L` Neumann iterates. -/
def empGainIter (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) := empGainOfR ε X (rIter ε X h L) i
theorem empGainIter_def (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) :
    empGainIter ε X h L = fun i ↦ empGainOfR ε X (rIter ε X h L) i := by rfl
@[simp] theorem empGainIter_apply (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (i : Fin N) :
    empGainIter ε X h L i = empGainOfR ε X (rIter ε X h L) i := by rfl
/-- Empirical gain at particle `i` using the exact Neumann series solution `Φ^∞`. -/
def empGainInf (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  empGainOfR ε X (rInf ε X h) i
theorem empGainInf_def (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    empGainInf ε X h = fun i ↦ empGainOfR ε X (rInf ε X h) i := by rfl
@[simp] theorem empGainInf_apply (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    empGainInf ε X h i = empGainOfR ε X (rInf ε X h) i := by rfl
/-- Drift coefficient for particle `i` in the `L`-iterate finite-particle FPF system. -/
def empDriftIter (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  M (X i) - ((1 / 2 : ℝ) * (h (X i) + empMeanUnif X h)) • empGainIter ε X h L i
theorem empDriftIter_def (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) :
    empDriftIter ε X M h L = fun i ↦
      M (X i) - ((1 / 2 : ℝ) * (h (X i) + empMeanUnif X h)) • empGainIter ε X h L i := by rfl
@[simp] theorem empDriftIter_apply (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (i : Fin N) :
    empDriftIter ε X M h L i =
      M (X i) - ((1 / 2 : ℝ) * (h (X i) + empMeanUnif X h)) • empGainIter ε X h L i := by rfl
/-- Drift coefficient for particle `i` in the exact finite-particle FPF system. -/
def empDriftInf (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  M (X i) - ((1 / 2 : ℝ) * (h (X i) + empMeanUnif X h)) • empGainInf ε X h i
theorem empDriftInf_def (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    empDriftInf ε X M h = fun i ↦
      M (X i) - ((1 / 2 : ℝ) * (h (X i) + empMeanUnif X h)) • empGainInf ε X h i := by rfl
@[simp] theorem empDriftInf_apply (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    empDriftInf ε X M h i =
      M (X i) - ((1 / 2 : ℝ) * (h (X i) + empMeanUnif X h)) • empGainInf ε X h i := by rfl

end FiniteN

/-! ### Stacked Particle-Vector Equivalences and Vector Fields -/

/-- Linear isometry stacking `N` particles in `ℓ²` into `EuclideanSpace ℝ (Fin (N * d))`. -/
def particleIsometryEquiv (N d : ℕ) :
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N * d)) where
  toFun X := WithLp.toLp 2 (fun k ↦ X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
  invFun v := WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun j ↦ v (finProdFinEquiv (i, j))))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := by
    ext i j; change X (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = X i j; simp
  right_inv v := by
    ext k
    change v (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)) = v k
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  norm_map' X := by
    change ‖WithLp.toLp 2 (fun k : Fin (N * d) ↦
        X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)‖ = ‖X‖
    have hsq : ‖WithLp.toLp 2 (fun k : Fin (N * d) ↦
        X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)‖ ^ 2 = ‖X‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2]
      calc ∑ k : Fin (N * d), ‖X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2‖ ^ 2
          = ∑ p : Fin N × Fin d, ‖X p.1 p.2‖ ^ 2 :=
            Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
        _ = ∑ i : Fin N, ∑ j : Fin d, ‖X i j‖ ^ 2 := Fintype.sum_prod_type _
        _ = ∑ i : Fin N, ‖X i‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ (EuclideanSpace.norm_sq_eq (X i)).symm
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun k : Fin (N * d) ↦
      X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)), norm_nonneg X]
@[simp] theorem particleIsometryEquiv_apply (N d : ℕ)
    (X : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))) (k : Fin (N * d)) :
    particleIsometryEquiv N d X k =
      X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl
@[simp] theorem particleIsometryEquiv_symm_apply (N d : ℕ)
    (v : EuclideanSpace ℝ (Fin (N * d))) (i : Fin N) (j : Fin d) :
    (particleIsometryEquiv N d).symm v i j = v (finProdFinEquiv (i, j)) := by rfl

/-- Continuous linear equivalence stacking `Fin N → EuclideanSpace ℝ (Fin d)` into
`EuclideanSpace ℝ (Fin (N * d))`. -/
def particleEquiv (N d : ℕ) :
    (Fin N → EuclideanSpace ℝ (Fin d)) ≃L[ℝ] EuclideanSpace ℝ (Fin (N * d)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))).symm.trans
    (particleIsometryEquiv N d).toContinuousLinearEquiv
theorem particleEquiv_def (N d : ℕ) :
    particleEquiv N d =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))).symm.trans
        (particleIsometryEquiv N d).toContinuousLinearEquiv := by rfl
@[simp] theorem particleEquiv_apply (N d : ℕ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin (N * d)) :
    particleEquiv N d X k = X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl
@[simp] theorem particleEquiv_symm_apply (N d : ℕ)
    (v : EuclideanSpace ℝ (Fin (N * d))) (i : Fin N) (j : Fin d) :
    (particleEquiv N d).symm v i j = v (finProdFinEquiv (i, j)) := by rfl
theorem particleEquiv_apply_coord (N d : ℕ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (j : Fin d) : particleEquiv N d X (finProdFinEquiv (i, j)) = X i j := by simp
theorem norm_sq_particleEquiv (N d : ℕ) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    ‖particleEquiv N d X‖ ^ 2 = ∑ i : Fin N, ‖X i‖ ^ 2 := by
  have h := (particleIsometryEquiv N d).norm_map (WithLp.toLp 2 X)
  change ‖particleEquiv N d X‖ = ‖WithLp.toLp 2 X‖ at h; rw [h, PiLp.norm_sq_eq_of_L2]
theorem sum_norm_sq_particleEquiv_symm (N d : ℕ) (v : EuclideanSpace ℝ (Fin (N * d))) :
    ∑ i : Fin N, ‖(particleEquiv N d).symm v i‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← norm_sq_particleEquiv, ContinuousLinearEquiv.apply_symm_apply]
theorem norm_apply_le_norm_particleEquiv (N d : ℕ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) : ‖X i‖ ≤ ‖particleEquiv N d X‖ := by
  have h1 : ‖X i‖ ^ 2 ≤ ∑ j : Fin N, ‖X j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ ‖X j‖ ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [← norm_sq_particleEquiv] at h1
  nlinarith [norm_nonneg (X i), norm_nonneg (particleEquiv N d X)]
theorem norm_particleEquiv_symm_apply_le (N d : ℕ)
    (v : EuclideanSpace ℝ (Fin (N * d))) (i : Fin N) : ‖(particleEquiv N d).symm v i‖ ≤ ‖v‖ := by
  simpa using norm_apply_le_norm_particleEquiv N d ((particleEquiv N d).symm v) i

/-- Stacked `L`-iterate empirical gain vector field on `EuclideanSpace ℝ (Fin (N * d))`. -/
def empGainVecIter (ε : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (N * d))) : EuclideanSpace ℝ (Fin (N * d)) :=
  particleEquiv N d (empGainIter ε ((particleEquiv N d).symm x) h L)
theorem empGainVecIter_def (ε : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) :
    empGainVecIter (N := N) ε h L = fun x ↦
      particleEquiv N d (empGainIter ε ((particleEquiv N d).symm x) h L) := by rfl
@[simp] theorem empGainVecIter_apply (ε : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (N * d))) :
    empGainVecIter ε h L x =
      particleEquiv N d (empGainIter ε ((particleEquiv N d).symm x) h L) := by rfl
/-- Stacked exact empirical gain vector field on `EuclideanSpace ℝ (Fin (N * d))`. -/
def empGainVecInf (ε : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin (N * d))) : EuclideanSpace ℝ (Fin (N * d)) :=
  particleEquiv N d (empGainInf ε ((particleEquiv N d).symm x) h)
theorem empGainVecInf_def (ε : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    empGainVecInf (N := N) ε h = fun x ↦
      particleEquiv N d (empGainInf ε ((particleEquiv N d).symm x) h) := by rfl
@[simp] theorem empGainVecInf_apply (ε : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin (N * d))) :
    empGainVecInf ε h x =
      particleEquiv N d (empGainInf ε ((particleEquiv N d).symm x) h) := by rfl
/-- Stacked `L`-iterate empirical drift vector field on `EuclideanSpace ℝ (Fin (N * d))`. -/
def empDriftVecIter (ε : ℝ) (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ)
    (x : EuclideanSpace ℝ (Fin (N * d))) : EuclideanSpace ℝ (Fin (N * d)) :=
  particleEquiv N d (empDriftIter ε ((particleEquiv N d).symm x) M h L)
theorem empDriftVecIter_def (ε : ℝ) (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) :
    empDriftVecIter (N := N) ε M h L = fun x ↦
      particleEquiv N d (empDriftIter ε ((particleEquiv N d).symm x) M h L) := by rfl
@[simp] theorem empDriftVecIter_apply (ε : ℝ)
    (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (x : EuclideanSpace ℝ (Fin (N * d))) :
    empDriftVecIter ε M h L x =
      particleEquiv N d (empDriftIter ε ((particleEquiv N d).symm x) M h L) := by rfl
/-- Stacked exact empirical drift vector field on `EuclideanSpace ℝ (Fin (N * d))`. -/
def empDriftVecInf (ε : ℝ) (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin (N * d))) : EuclideanSpace ℝ (Fin (N * d)) :=
  particleEquiv N d (empDriftInf ε ((particleEquiv N d).symm x) M h)
theorem empDriftVecInf_def (ε : ℝ) (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    empDriftVecInf (N := N) ε M h = fun x ↦
      particleEquiv N d (empDriftInf ε ((particleEquiv N d).symm x) M h) := by rfl
@[simp] theorem empDriftVecInf_apply (ε : ℝ)
    (M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin (N * d))) :
    empDriftVecInf ε M h x =
      particleEquiv N d (empDriftInf ε ((particleEquiv N d).symm x) M h) := by rfl

/-! ### Structural Bounds, Reversibility, Matrix Powers, and Gain Equivalences -/

section FiniteNAllEps
variable (ε : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))

theorem one_le_empDegree (j : Fin N) : 1 ≤ empDegree ε X j := by
  rw [empDegree_apply, ← gaussKernel_self ε (X j)]
  exact Finset.single_le_sum (fun l _ ↦ gaussKernel_nonneg ε (X j) (X l)) (Finset.mem_univ j)
theorem empDegree_pos (j : Fin N) : 0 < empDegree ε X j :=
  lt_of_lt_of_le zero_lt_one (one_le_empDegree ε X j)
theorem qTilde_pos (i j : Fin N) : 0 < qTilde ε X i j := by
  rw [qTilde_apply]
  exact div_pos (gaussKernel_pos ε _ _) (Real.sqrt_pos.mpr (empDegree_pos ε X j))
theorem qTilde_nonneg (i j : Fin N) : 0 ≤ qTilde ε X i j := (qTilde_pos ε X i j).le
theorem qTilde_le_gaussKernel (i j : Fin N) : qTilde ε X i j ≤ gaussKernel ε (X i) (X j) := by
  rw [qTilde_apply]
  exact div_le_self (gaussKernel_nonneg ε _ _)
    (by simpa using Real.sqrt_le_sqrt (one_le_empDegree ε X j))
theorem sEps_pos (i : Fin N) : 0 < sEps ε X i := by
  rw [sEps_apply]
  exact lt_of_lt_of_le (qTilde_pos ε X i i)
    (Finset.single_le_sum (fun l _ ↦ qTilde_nonneg ε X i l) (Finset.mem_univ i))
theorem markovMat_pos (i j : Fin N) : 0 < markovMat ε X i j := by
  rw [markovMat_apply]; exact div_pos (qTilde_pos ε X i j) (sEps_pos ε X i)
theorem markovMat_nonneg (i j : Fin N) : 0 ≤ markovMat ε X i j := (markovMat_pos ε X i j).le
theorem sum_markovMat_eq_one (i : Fin N) : ∑ j : Fin N, markovMat ε X i j = 1 := by
  simp only [markovMat_apply]
  rw [← Finset.sum_div, ← sEps_apply, div_self (sEps_pos ε X i).ne']
theorem markovMat_le_one (i j : Fin N) : markovMat ε X i j ≤ 1 := by
  rw [← sum_markovMat_eq_one ε X i]
  exact Finset.single_le_sum (fun l _ ↦ markovMat_nonneg ε X i l) (Finset.mem_univ j)
theorem kEpsN_symm (i j : Fin N) : kEpsN ε X i j = kEpsN ε X j i := by
  simp only [kEpsN_apply, normGaussKernel_symm, mul_comm]

theorem statDist_pos (i : Fin N) : 0 < statDist ε X i := by
  rw [statDist_apply]
  have hwt : ∀ j : Fin N, 0 < sEps ε X j / Real.sqrt (empDegree ε X j) := fun j ↦
    div_pos (sEps_pos ε X j) (Real.sqrt_pos.mpr (empDegree_pos ε X j))
  exact div_pos (hwt i) (lt_of_lt_of_le (hwt i)
    (Finset.single_le_sum (fun j _ ↦ (hwt j).le) (Finset.mem_univ i)))
theorem statDist_nonneg (i : Fin N) : 0 ≤ statDist ε X i := (statDist_pos ε X i).le
theorem sum_statDist_eq_one [NeZero N] : ∑ i : Fin N, statDist ε X i = 1 := by
  simp only [statDist_apply]; rw [← Finset.sum_div]
  have hwt : ∀ j : Fin N, 0 < sEps ε X j / Real.sqrt (empDegree ε X j) := fun j ↦
    div_pos (sEps_pos ε X j) (Real.sqrt_pos.mpr (empDegree_pos ε X j))
  have h0 : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  have hden : 0 < ∑ j : Fin N, sEps ε X j / Real.sqrt (empDegree ε X j) :=
    lt_of_lt_of_le (hwt h0) (Finset.single_le_sum (fun j _ ↦ (hwt j).le) (Finset.mem_univ h0))
  exact div_self hden.ne'

/-- Detailed balance (reversibility) of `markovMat ε X` with respect to `statDist ε X`. -/
theorem statDist_mul_markovMat_symm (i j : Fin N) :
    statDist ε X i * markovMat ε X i j = statDist ε X j * markovMat ε X j i := by
  rw [statDist_apply, statDist_apply, markovMat_apply, markovMat_apply,
    qTilde_apply, qTilde_apply, gaussKernel_symm ε (X j) (X i)]
  have hsi : sEps ε X i ≠ 0 := (sEps_pos ε X i).ne'
  have hsj : sEps ε X j ≠ 0 := (sEps_pos ε X j).ne'
  field_simp [hsi, hsj]
/-- `statDist ε X` is a left invariant distribution of `markovMat ε X`. -/
theorem sum_statDist_mul_markovMat (j : Fin N) :
    ∑ i : Fin N, statDist ε X i * markovMat ε X i j = statDist ε X j := by
  calc ∑ i : Fin N, statDist ε X i * markovMat ε X i j
      = ∑ i : Fin N, statDist ε X j * markovMat ε X j i :=
        Finset.sum_congr rfl fun i _ ↦ statDist_mul_markovMat_symm ε X i j
    _ = statDist ε X j * ∑ i : Fin N, markovMat ε X j i := (Finset.mul_sum _ _ _).symm
    _ = statDist ε X j := by rw [sum_markovMat_eq_one, mul_one]
theorem empMeanPi_mulVec_markovMat (v : Fin N → ℝ) :
    ∑ i : Fin N, statDist ε X i * (markovMat ε X).mulVec v i =
      ∑ i : Fin N, statDist ε X i * v i := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc ∑ i : Fin N, statDist ε X i * (markovMat ε X i j * v j)
      = (∑ i : Fin N, statDist ε X i * markovMat ε X i j) * v j := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = statDist ε X j * v j := by rw [sum_statDist_mul_markovMat]
theorem empMeanPi_mulVec_markovMat_pow (n : ℕ) (v : Fin N → ℝ) :
    ∑ i : Fin N, statDist ε X i * ((markovMat ε X) ^ n).mulVec v i =
      ∑ i : Fin N, statDist ε X i * v i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, empMeanPi_mulVec_markovMat, ih]
theorem sum_statDist_mul_centeredHVec [NeZero N] (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ i : Fin N, statDist ε X i * centeredHVec ε X h i = 0 := by
  simp only [centeredHVec_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_statDist_eq_one, one_mul, empMeanPi_apply, sub_self]

theorem markovMat_pow_nonneg (n : ℕ) (i j : Fin N) : 0 ≤ ((markovMat ε X) ^ n) i j := by
  induction n generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (markovMat_nonneg ε X i k) (ih k j)
theorem markovMat_pow_pos {n : ℕ} (hn : 0 < n) (i j : Fin N) : 0 < ((markovMat ε X) ^ n) i j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; clear hn
  induction m generalizing i j with
  | zero => simpa using markovMat_pos ε X i j
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos (markovMat_pos ε X i i) (ih i j))
      (Finset.single_le_sum (fun k _ ↦ mul_nonneg (markovMat_nonneg ε X i k)
        (markovMat_pow_nonneg ε X (m + 1) k j)) (Finset.mem_univ i))
theorem markovMat_pow_row_sum_eq_one (n : ℕ) (i : Fin N) :
    ∑ j : Fin N, ((markovMat ε X) ^ n) i j = 1 := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp only [pow_succ', Matrix.mul_apply]; rw [Finset.sum_comm]
    calc ∑ k : Fin N, ∑ j : Fin N, markovMat ε X i k * ((markovMat ε X) ^ n) k j
        = ∑ k : Fin N, markovMat ε X i k * ∑ j : Fin N, ((markovMat ε X) ^ n) k j :=
          Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ k : Fin N, markovMat ε X i k := Finset.sum_congr rfl fun k _ ↦ by rw [ih k, mul_one]
      _ = 1 := sum_markovMat_eq_one ε X i
theorem markovMat_pow_mulVec_const (n : ℕ) (c : ℝ) (i : Fin N) :
    ((markovMat ε X) ^ n).mulVec (fun _ ↦ c) i = c := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, markovMat_pow_row_sum_eq_one, one_mul]
theorem markovMat_pow_mulVec_sub_const (n : ℕ) (v : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    ((markovMat ε X) ^ n).mulVec (fun j ↦ v j - c) i = ((markovMat ε X) ^ n).mulVec v i - c := by
  have hfun : (fun j ↦ v j - c) = v - fun _ ↦ c := rfl
  rw [hfun, Matrix.mulVec_sub, Pi.sub_apply, markovMat_pow_mulVec_const]

theorem phiIter_zero (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    phiIter ε X h 0 i = ε * centeredHVec ε X h i := by simp [phiIter_apply]
theorem phiIter_succ_eq_add (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (i : Fin N) :
    phiIter ε X h (L + 1) i = phiIter ε X h L i +
      ε * ((markovMat ε X) ^ (L + 1)).mulVec (centeredHVec ε X h) i := by
  rw [phiIter_apply, phiIter_apply, Finset.sum_range_succ, mul_add]
/-- Fixed-point iteration recurrence for `phiIter`. -/
theorem phiIter_succ (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (i : Fin N) :
    phiIter ε X h (L + 1) i =
      (markovMat ε X).mulVec (phiIter ε X h L) i + ε * centeredHVec ε X h i := by
  have hmul : (markovMat ε X).mulVec (phiIter ε X h L) i =
      ε * ∑ n ∈ Finset.range (L + 1),
        ((markovMat ε X) ^ (n + 1)).mulVec (centeredHVec ε X h) i := by
    calc (markovMat ε X).mulVec (phiIter ε X h L) i
        = ε * ∑ j : Fin N, ∑ n ∈ Finset.range (L + 1),
            markovMat ε X i j * ((markovMat ε X) ^ n).mulVec (centeredHVec ε X h) j := by
          rw [Matrix.mulVec, dotProduct]; simp only [phiIter_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ mul_left_comm _ _ _
      _ = ε * ∑ n ∈ Finset.range (L + 1), ∑ j : Fin N,
            markovMat ε X i j * ((markovMat ε X) ^ n).mulVec (centeredHVec ε X h) j := by
          rw [Finset.sum_comm]
      _ = _ := by
          congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
  rw [hmul, phiIter_apply, Finset.sum_range_succ', mul_add]
  simp only [pow_zero, Matrix.one_mulVec]
/-- Difference identity for `phiIter`, eliminating the mean-centering constant. -/
theorem phiIter_sub_eq (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℕ) (i j : Fin N) :
    phiIter ε X h L j - phiIter ε X h L i = ε * (h (X j) - h (X i)) +
      ε * ∑ n ∈ Finset.Icc 1 L, (((markovMat ε X) ^ n).mulVec (hVec X h) j -
        ((markovMat ε X) ^ n).mulVec (hVec X h) i) := by
  rw [phiIter_apply, phiIter_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  have hrange : Finset.range (L + 1) = insert 0 (Finset.Icc 1 L) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 L), mul_add]
  congr 1
  · simp [centeredHVec_apply]
  · congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hch : centeredHVec ε X h = fun k ↦ hVec X h k - empMeanPi ε X h := rfl
    rw [hch, markovMat_pow_mulVec_sub_const, markovMat_pow_mulVec_sub_const]; ring

/-- The gain weights in each row sum to zero. -/
theorem sum_gainWeight_eq_zero (r : Fin N → ℝ) (i : Fin N) :
    ∑ j : Fin N, gainWeight ε X r i j = 0 := by
  simp only [gainWeight_apply, mul_assoc, ← Finset.mul_sum]
  have h0 : ∑ j : Fin N, markovMat ε X i j *
      ∑ k : Fin N, markovMat ε X i k * (r j - r k) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have hswap :
        ∑ j : Fin N, ∑ k : Fin N, markovMat ε X i j * (markovMat ε X i k * r j) =
          ∑ j : Fin N, ∑ k : Fin N, markovMat ε X i j * (markovMat ε X i k * r k) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  rw [h0, mul_zero]
/-- Weighted cross-covariance representation of `empGainOfR`. -/
theorem empGainOfR_eq_cov (r : Fin N → ℝ) (i : Fin N) :
    empGainOfR ε X r i =
      (1 / (2 * ε)) • ((∑ j : Fin N, (markovMat ε X i j * r j) • X j) -
        (∑ j : Fin N, markovMat ε X i j * r j) • (∑ j : Fin N, markovMat ε X i j • X j)) := by
  set rbar : ℝ := ∑ k : Fin N, markovMat ε X i k * r k
  have hinner : ∀ j : Fin N,
      ∑ k : Fin N, markovMat ε X i k * (r j - r k) = r j - rbar := fun j ↦ by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_markovMat_eq_one, one_mul,
      rbar]
  rw [empGainOfR_apply]
  have hpull : ∑ j : Fin N, gainWeight ε X r i j • X j =
      (1 / (2 * ε)) • ∑ j : Fin N, (markovMat ε X i j * (r j - rbar)) • X j := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gainWeight_apply, hinner, mul_assoc, mul_smul]
  rw [hpull]; congr 1
  calc ∑ j : Fin N, (markovMat ε X i j * (r j - rbar)) • X j
      = ∑ j : Fin N, ((markovMat ε X i j * r j) • X j - (rbar * markovMat ε X i j) • X j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_sub, sub_smul, mul_comm (markovMat ε X i j) rbar]
    _ = (∑ j : Fin N, (markovMat ε X i j * r j) • X j) -
          rbar • ∑ j : Fin N, markovMat ε X i j • X j := by
        rw [Finset.sum_sub_distrib, Finset.smul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_smul rbar (markovMat ε X i j) (X j)
/-- Shifted-difference representation of `empGainOfR` relative to particle `X i`. -/
theorem empGainOfR_eq_shifted (r : Fin N → ℝ) (i : Fin N) :
    empGainOfR ε X r i =
      (1 / (2 * ε)) • ∑ j : Fin N, ∑ k : Fin N,
        (markovMat ε X i j * markovMat ε X i k * (r j - r k)) • (X j - X i) := by
  have hsub : empGainOfR ε X r i = ∑ j : Fin N, gainWeight ε X r i j • (X j - X i) := by
    rw [empGainOfR_apply]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      sum_gainWeight_eq_zero, zero_smul, sub_zero]
  rw [hsub, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gainWeight_apply, mul_assoc, mul_smul]; congr 1
  rw [Finset.mul_sum, Finset.sum_smul]; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; ring
/-- Centered covariance representation of `empGainOfR`. -/
theorem empGainOfR_eq_centered (r : Fin N → ℝ) (i : Fin N) :
    empGainOfR ε X r i =
      (1 / (2 * ε)) • ∑ j : Fin N,
        (markovMat ε X i j * (r j - ∑ k : Fin N, markovMat ε X i k * r k)) •
          (X j - ∑ k : Fin N, markovMat ε X i k • X k) := by
  set rbar : ℝ := ∑ k : Fin N, markovMat ε X i k * r k
  set xbar : EuclideanSpace ℝ (Fin d) := ∑ k : Fin N, markovMat ε X i k • X k
  have hzero : ∑ j : Fin N, markovMat ε X i j * (r j - rbar) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_markovMat_eq_one, one_mul,
      rbar, sub_self]
  rw [empGainOfR_eq_cov]; congr 1
  calc (∑ j : Fin N, (markovMat ε X i j * r j) • X j) - rbar • xbar
      = ∑ j : Fin N, (markovMat ε X i j * (r j - rbar)) • X j := by
        simp only [mul_sub, sub_smul, Finset.sum_sub_distrib]
        congr 1; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
    _ = (∑ j : Fin N, (markovMat ε X i j * (r j - rbar)) • X j) -
          (∑ j : Fin N, markovMat ε X i j * (r j - rbar)) • xbar := by
        rw [hzero, zero_smul, sub_zero]
    _ = ∑ j : Fin N, (markovMat ε X i j * (r j - rbar)) • (X j - xbar) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
theorem empGainOfR_add_const (r : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    empGainOfR ε X (fun j ↦ r j + c) i = empGainOfR ε X r i := by
  simp only [empGainOfR_apply, gainWeight_apply, add_sub_add_right_eq_sub]

/-! ### Finite-`N` Dobrushin Contraction and Exact Fixed Point `phiInf` -/

private def vecOsc [NeZero N] (v : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty v - Finset.univ.inf' Finset.univ_nonempty v
private lemma vecOsc_nonneg [NeZero N] (v : Fin N → ℝ) : 0 ≤ vecOsc v := by
  unfold vecOsc; have h0 : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  linarith [Finset.inf'_le v (Finset.mem_univ h0), Finset.le_sup' v (Finset.mem_univ h0)]
private lemma abs_sub_le_vecOsc [NeZero N] (v : Fin N → ℝ) (i j : Fin N) :
    |v i - v j| ≤ vecOsc v := by
  unfold vecOsc; rw [abs_le]
  constructor <;> linarith [Finset.inf'_le v (Finset.mem_univ i),
    Finset.le_sup' v (Finset.mem_univ i), Finset.inf'_le v (Finset.mem_univ j),
    Finset.le_sup' v (Finset.mem_univ j)]
private def markovMin [NeZero N] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p : Fin N × Fin N ↦ markovMat ε X p.1 p.2)
private lemma markovMin_pos [NeZero N] : 0 < markovMin ε X := by
  unfold markovMin; rw [Finset.lt_inf'_iff]; exact fun p _ ↦ markovMat_pos ε X p.1 p.2
private lemma markovMin_le [NeZero N] (i j : Fin N) : markovMin ε X ≤ markovMat ε X i j :=
  Finset.inf'_le (fun p : Fin N × Fin N ↦ markovMat ε X p.1 p.2) (Finset.mem_univ (i, j))
private lemma markovContraction_nonneg [NeZero N] : 0 ≤ 1 - (N : ℝ) * markovMin ε X := by
  have h0 : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  have hsum : ∑ k : Fin N, (markovMat ε X h0 k - markovMin ε X) =
      1 - (N : ℝ) * markovMin ε X := by rw [Finset.sum_sub_distrib, sum_markovMat_eq_one]; simp
  rw [← hsum]; exact Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (markovMin_le ε X h0 k)
private lemma markovContraction_lt_one [NeZero N] : 1 - (N : ℝ) * markovMin ε X < 1 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  nlinarith [markovMin_pos ε X]
private lemma vecOsc_mulVec_markovMat_le [NeZero N] (v : Fin N → ℝ) :
    vecOsc ((markovMat ε X).mulVec v) ≤ (1 - (N : ℝ) * markovMin ε X) * vecOsc v := by
  set m := markovMin ε X; set Mv := Finset.univ.sup' Finset.univ_nonempty v
  set mv := Finset.univ.inf' Finset.univ_nonempty v
  have hrow : ∀ i : Fin N, ∑ k : Fin N, (markovMat ε X i k - m) = 1 - (N : ℝ) * m := fun i ↦ by
    rw [Finset.sum_sub_distrib, sum_markovMat_eq_one]; simp
  have hpair : ∀ i j : Fin N,
      (markovMat ε X).mulVec v i - (markovMat ε X).mulVec v j ≤
        (1 - (N : ℝ) * m) * (Mv - mv) := fun i j ↦ by
    have hup : ∑ k : Fin N, (markovMat ε X i k - m) * v k ≤ (1 - (N : ℝ) * m) * Mv := by
      rw [← hrow i, Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' v (Finset.mem_univ k)) (sub_nonneg.mpr (markovMin_le ε X i k))
    have hlo : (1 - (N : ℝ) * m) * mv ≤ ∑ k : Fin N, (markovMat ε X j k - m) * v k := by
      rw [← hrow j, Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (Finset.inf'_le v (Finset.mem_univ k)) (sub_nonneg.mpr (markovMin_le ε X j k))
    have heq : (markovMat ε X).mulVec v i - (markovMat ε X).mulVec v j =
        (∑ k : Fin N, (markovMat ε X i k - m) * v k) -
          ∑ k : Fin N, (markovMat ε X j k - m) * v k := by
      simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]; ring
    rw [heq]; linarith
  have hsup : Finset.univ.sup' Finset.univ_nonempty ((markovMat ε X).mulVec v) ≤
      Finset.univ.inf' Finset.univ_nonempty ((markovMat ε X).mulVec v) +
        (1 - (N : ℝ) * m) * (Mv - mv) := by
    rw [Finset.sup'_le_iff]; intro i _
    have hle : (markovMat ε X).mulVec v i - (1 - (N : ℝ) * m) * (Mv - mv) ≤
        Finset.univ.inf' Finset.univ_nonempty ((markovMat ε X).mulVec v) := by
      rw [Finset.le_inf'_iff]; exact fun j _ ↦ by linarith [hpair i j]
    linarith
  unfold vecOsc; linarith
private lemma vecOsc_mulVec_markovMat_pow_le [NeZero N] (n : ℕ) (v : Fin N → ℝ) :
    vecOsc (((markovMat ε X) ^ n).mulVec v) ≤ (1 - (N : ℝ) * markovMin ε X) ^ n * vecOsc v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc vecOsc ((markovMat ε X).mulVec (((markovMat ε X) ^ n).mulVec v))
        ≤ (1 - (N : ℝ) * markovMin ε X) * vecOsc (((markovMat ε X) ^ n).mulVec v) :=
          vecOsc_mulVec_markovMat_le ε X _
      _ ≤ (1 - (N : ℝ) * markovMin ε X) * ((1 - (N : ℝ) * markovMin ε X) ^ n * vecOsc v) :=
          mul_le_mul_of_nonneg_left ih (markovContraction_nonneg ε X)
      _ = (1 - (N : ℝ) * markovMin ε X) ^ (n + 1) * vecOsc v := by rw [pow_succ', mul_assoc]
private lemma abs_le_vecOsc_of_mean_zero [NeZero N] {w : Fin N → ℝ}
    (hw : ∑ k : Fin N, statDist ε X k * w k = 0) (i : Fin N) : |w i| ≤ vecOsc w := by
  have hrepr : w i = ∑ k : Fin N, statDist ε X k * (w i - w k) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_statDist_eq_one, one_mul, hw, sub_zero]
  rw [hrepr]
  calc |∑ k : Fin N, statDist ε X k * (w i - w k)|
      ≤ ∑ k : Fin N, |statDist ε X k * (w i - w k)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin N, statDist ε X k * |w i - w k| :=
        Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (statDist_nonneg ε X k)]
    _ ≤ ∑ k : Fin N, statDist ε X k * vecOsc w := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (abs_sub_le_vecOsc w i k) (statDist_nonneg ε X k)
    _ = vecOsc w := by rw [← Finset.sum_mul, sum_statDist_eq_one, one_mul]

/-- The Neumann series defining `phiInf` is summable at every particle index `i`. -/
theorem summable_markovMat_pow_mulVec_centeredHVec [NeZero N]
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    Summable (fun n : ℕ ↦ ((markovMat ε X) ^ n).mulVec (centeredHVec ε X h) i) := by
  have hgeom : Summable (fun n : ℕ ↦
      (1 - (N : ℝ) * markovMin ε X) ^ n * vecOsc (centeredHVec ε X h)) :=
    (summable_geometric_of_lt_one (markovContraction_nonneg ε X)
      (markovContraction_lt_one ε X)).mul_right _
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [Real.norm_eq_abs]
  have hmean : ∑ k : Fin N, statDist ε X k *
      ((markovMat ε X) ^ n).mulVec (centeredHVec ε X h) k = 0 := by
    rw [empMeanPi_mulVec_markovMat_pow, sum_statDist_mul_centeredHVec]
  exact (abs_le_vecOsc_of_mean_zero ε X hmean i).trans
    (vecOsc_mulVec_markovMat_pow_le ε X n (centeredHVec ε X h))
/-- The finite Neumann iterates `phiIter ε X h L` converge to `phiInf ε X h` as `L → ∞`. -/
theorem tendsto_phiIter_phiInf [NeZero N] (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    Filter.Tendsto (fun L : ℕ ↦ phiIter ε X h L i) Filter.atTop (nhds (phiInf ε X h i)) := by
  have hsum := (summable_markovMat_pow_mulVec_centeredHVec ε X h i).hasSum
  simpa only [Function.comp_def, phiIter_apply, phiInf_apply] using
    (hsum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).const_mul ε
/-- Pointwise fixed-point equation satisfied by `phiInf`. -/
theorem phiInf_fixedPoint_apply [NeZero N] (h : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin N) :
    phiInf ε X h i = (markovMat ε X).mulVec (phiInf ε X h) i + ε * centeredHVec ε X h i := by
  have hsm : ∀ j : Fin N, Summable (fun n : ℕ ↦ markovMat ε X i j *
      ((markovMat ε X) ^ n).mulVec (centeredHVec ε X h) j) :=
    fun j ↦ (summable_markovMat_pow_mulVec_centeredHVec ε X h j).mul_left _
  have hmul : (markovMat ε X).mulVec (phiInf ε X h) i =
      ε * ∑' n : ℕ, ((markovMat ε X) ^ (n + 1)).mulVec (centeredHVec ε X h) i := by
    calc (markovMat ε X).mulVec (phiInf ε X h) i
        = ∑ j : Fin N, markovMat ε X i j *
            (ε * ∑' n : ℕ, ((markovMat ε X) ^ n).mulVec (centeredHVec ε X h) j) := by
          simp only [Matrix.mulVec, dotProduct, phiInf_apply]
      _ = ε * ∑ j : Fin N, ∑' n : ℕ, markovMat ε X i j *
            ((markovMat ε X) ^ n).mulVec (centeredHVec ε X h) j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, mul_comm (markovMat ε X i j) ε, mul_assoc, tsum_mul_left]
      _ = ε * ∑' n : ℕ, ∑ j : Fin N, markovMat ε X i j *
            ((markovMat ε X) ^ n).mulVec (centeredHVec ε X h) j := by
          rw [Summable.tsum_finsetSum (fun j _ ↦ hsm j)]
      _ = _ := by
          congr 1; refine tsum_congr fun n ↦ ?_
          rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
  rw [hmul, phiInf_apply,
    (summable_markovMat_pow_mulVec_centeredHVec ε X h i).tsum_eq_zero_add, mul_add]
  simp only [pow_zero, Matrix.one_mulVec, add_comm]
/-- Vector form of the discrete fixed-point equation satisfied by `phiInf`. -/
theorem phiInf_fixedPoint [NeZero N] (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    phiInf ε X h = (markovMat ε X).mulVec (phiInf ε X h) + ε • centeredHVec ε X h := by
  ext i; simpa using phiInf_fixedPoint_apply ε X h i
/-- Series representation of differences `Φ^∞_j - Φ^∞_i` for the exact Neumann solution. -/
theorem phiInf_sub_eq [NeZero N] (h : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin N) :
    phiInf ε X h j - phiInf ε X h i = ε * (h (X j) - h (X i)) +
      ε * ∑' n : ℕ, (((markovMat ε X) ^ (n + 1)).mulVec (hVec X h) j -
        ((markovMat ε X) ^ (n + 1)).mulVec (hVec X h) i) := by
  have hj := summable_markovMat_pow_mulVec_centeredHVec ε X h j
  have hi := summable_markovMat_pow_mulVec_centeredHVec ε X h i
  rw [phiInf_apply, phiInf_apply, ← mul_sub, ← hj.tsum_sub hi, (hj.sub hi).tsum_eq_zero_add,
    mul_add]
  congr 1
  · simp [centeredHVec_apply]
  · congr 1; refine tsum_congr fun n ↦ ?_
    have hch : centeredHVec ε X h = fun k ↦ hVec X h k - empMeanPi ε X h := rfl
    rw [hch, markovMat_pow_mulVec_sub_const, markovMat_pow_mulVec_sub_const]; ring
/-- The exact Neumann solution `phiInf` has zero mean under `statDist ε X`. -/
theorem sum_statDist_mul_phiInf [NeZero N] (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ i : Fin N, statDist ε X i * phiInf ε X h i = 0 := by
  have hsm : ∀ i : Fin N, Summable (fun n : ℕ ↦ statDist ε X i *
      ((markovMat ε X) ^ n).mulVec (centeredHVec ε X h) i) :=
    fun i ↦ (summable_markovMat_pow_mulVec_centeredHVec ε X h i).mul_left _
  calc ∑ i : Fin N, statDist ε X i * phiInf ε X h i
      = ε * ∑ i : Fin N, ∑' n : ℕ, statDist ε X i *
          ((markovMat ε X) ^ n).mulVec (centeredHVec ε X h) i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [phiInf_apply, ← mul_assoc, mul_comm (statDist ε X i) ε, mul_assoc, tsum_mul_left]
    _ = ε * ∑' n : ℕ, ∑ i : Fin N, statDist ε X i *
          ((markovMat ε X) ^ n).mulVec (centeredHVec ε X h) i := by
        rw [Summable.tsum_finsetSum (fun i _ ↦ hsm i)]
    _ = ε * ∑' _n : ℕ, (0 : ℝ) := by
        congr 1; refine tsum_congr fun n ↦ ?_
        rw [empMeanPi_mulVec_markovMat_pow, sum_statDist_mul_centeredHVec]
    _ = 0 := by simp
/-- Any mean-zero solution of the discrete fixed-point equation equals `phiInf`. -/
theorem phiInf_eq_of_fixedPoint [NeZero N] (h : EuclideanSpace ℝ (Fin d) → ℝ) {Φ : Fin N → ℝ}
    (hfp : Φ = (markovMat ε X).mulVec Φ + ε • centeredHVec ε X h)
    (hmean : ∑ i : Fin N, statDist ε X i * Φ i = 0) : Φ = phiInf ε X h := by
  set w : Fin N → ℝ := Φ - phiInf ε X h
  have hw_fix : (markovMat ε X).mulVec w = w := by
    have hdiff : Φ - phiInf ε X h =
        (markovMat ε X).mulVec Φ - (markovMat ε X).mulVec (phiInf ε X h) := by
      conv_lhs => rw [hfp, phiInf_fixedPoint ε X h]
      abel
    rw [Matrix.mulVec_sub]; exact hdiff.symm
  have hw_mean : ∑ i : Fin N, statDist ε X i * w i = 0 := by
    simp only [w, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
      hmean, sum_statDist_mul_phiInf, sub_self]
  have hw_osc : vecOsc w = 0 := by
    have hle := vecOsc_mulVec_markovMat_le ε X w; rw [hw_fix] at hle
    nlinarith [markovContraction_lt_one ε X, vecOsc_nonneg w]
  ext i
  have habs : |w i| ≤ 0 := by simpa [hw_osc] using abs_le_vecOsc_of_mean_zero ε X hw_mean i
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)

end FiniteNAllEps

/-! ### Nonnegative and Positive Bandwidth Bounds -/

section FiniteNNonnegEps
variable {ε : ℝ} (hε : 0 ≤ ε) (X : Fin N → EuclideanSpace ℝ (Fin d))
include hε

theorem empDegree_le_card (j : Fin N) : empDegree ε X j ≤ (N : ℝ) := by
  rw [empDegree_apply]
  calc ∑ l : Fin N, gaussKernel ε (X j) (X l)
      ≤ ∑ _l : Fin N, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦ gaussKernel_le_one hε _ _
    _ = (N : ℝ) := by simp
theorem qTilde_le_one (i j : Fin N) : qTilde ε X i j ≤ 1 :=
  (qTilde_le_gaussKernel ε X i j).trans (gaussKernel_le_one hε _ _)
theorem inv_sqrt_card_mul_gaussKernel_le_qTilde (i j : Fin N) :
    (Real.sqrt (N : ℝ))⁻¹ * gaussKernel ε (X i) (X j) ≤ qTilde ε X i j := by
  rw [qTilde_apply, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (gaussKernel_nonneg ε _ _)
    (Real.sqrt_pos.mpr (empDegree_pos ε X j)) (Real.sqrt_le_sqrt (empDegree_le_card hε X j))
theorem inv_sqrt_le_sEps (i : Fin N) : (Real.sqrt (N : ℝ))⁻¹ ≤ sEps ε X i := by
  have h1 : (Real.sqrt (N : ℝ))⁻¹ ≤ qTilde ε X i i := by
    simpa [gaussKernel_self] using inv_sqrt_card_mul_gaussKernel_le_qTilde hε X i i
  rw [sEps_apply]
  exact h1.trans (Finset.single_le_sum (fun l _ ↦ qTilde_nonneg ε X i l) (Finset.mem_univ i))
theorem sEps_le_card (i : Fin N) : sEps ε X i ≤ (N : ℝ) := by
  rw [sEps_apply]
  calc ∑ l : Fin N, qTilde ε X i l
      ≤ ∑ _l : Fin N, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦ qTilde_le_one hε X i l
    _ = (N : ℝ) := by simp
theorem markovMat_le_sqrt_mul_gaussKernel (i j : Fin N) :
    markovMat ε X i j ≤ Real.sqrt (N : ℝ) * gaussKernel ε (X i) (X j) := by
  have hinv : 0 < (Real.sqrt (N : ℝ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fin.pos i)))
  rw [markovMat_apply]
  calc qTilde ε X i j / sEps ε X i
      ≤ gaussKernel ε (X i) (X j) / (Real.sqrt (N : ℝ))⁻¹ :=
        div_le_div₀ (gaussKernel_nonneg ε _ _) (qTilde_le_gaussKernel ε X i j) hinv
          (inv_sqrt_le_sEps hε X i)
    _ = Real.sqrt (N : ℝ) * gaussKernel ε (X i) (X j) := by rw [div_inv_eq_mul, mul_comm]
theorem markovMat_le_card_mul_gaussKernel (i j : Fin N) :
    markovMat ε X i j ≤ (N : ℝ) * gaussKernel ε (X i) (X j) := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.pos i)
  have hsqrt : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ)), Real.sqrt_nonneg (N : ℝ)]
  exact (markovMat_le_sqrt_mul_gaussKernel hε X i j).trans
    (mul_le_mul_of_nonneg_right hsqrt (gaussKernel_nonneg ε _ _))

end FiniteNNonnegEps

section FiniteNPosEps
variable {ε : ℝ} (hε : 0 < ε) (X : Fin N → EuclideanSpace ℝ (Fin d))
include hε

theorem kEpsN_eq_qTilde_div_sqrt (i j : Fin N) :
    kEpsN ε X i j = qTilde ε X i j / Real.sqrt (empDegree ε X i) := by
  set c : ℝ := (4 * Real.pi * ε) ^ (-(d : ℝ) / 2)
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hsum : ∀ u, ∑ l : Fin N, normGaussKernel ε (X u) (X l) = c * empDegree ε X u := fun u ↦ by
    simp only [normGaussKernel_apply, empDegree_apply, ← Finset.mul_sum]; rfl
  rw [kEpsN_apply, hsum j, hsum i, normGaussKernel_apply, qTilde_apply,
    Real.sqrt_mul hc.le, Real.sqrt_mul hc.le, mul_mul_mul_comm, Real.mul_self_sqrt hc.le,
    mul_div_mul_left _ _ hc.ne', div_div]
theorem sum_kEpsN_eq (i : Fin N) :
    ∑ l : Fin N, kEpsN ε X i l = sEps ε X i / Real.sqrt (empDegree ε X i) := by
  simp_rw [kEpsN_eq_qTilde_div_sqrt hε]; rw [← Finset.sum_div, ← sEps_apply]
/-- Equivalence between the `kEpsN` and `qTilde` normalizations of `markovMat`. -/
theorem kEpsN_div_sum_eq_markovMat (i j : Fin N) :
    kEpsN ε X i j / (∑ l : Fin N, kEpsN ε X i l) = markovMat ε X i j := by
  rw [kEpsN_eq_qTilde_div_sqrt hε, sum_kEpsN_eq hε, markovMat_apply]
  exact div_div_div_cancel_right₀ (Real.sqrt_pos.mpr (empDegree_pos ε X i)).ne' _ _
/-- For `0 < ε`, `statDist` is the normalized row sum of the symmetric matrix `kEpsN`. -/
theorem statDist_eq_kEpsN (i : Fin N) :
    statDist ε X i = (∑ l : Fin N, kEpsN ε X i l) / ∑ j : Fin N, ∑ l : Fin N, kEpsN ε X j l := by
  simp_rw [statDist_apply, sum_kEpsN_eq hε]

end FiniteNPosEps

end
end

end Papers.arxiv_2109_02761
