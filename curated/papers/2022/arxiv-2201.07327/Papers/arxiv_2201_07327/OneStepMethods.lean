module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harsh Sharma, Mayuresh Patil, and Craig Woolsey,
"Hermite-based, One-step, Variational and Galerkin Time Integrators for Mechanical Systems",
arXiv:2201.07327 (v1), https://arxiv.org/abs/2201.07327. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.TwoPointHermite
public import Papers.arxiv_2201_07327.Background

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cubic Hermite One-Step Variational and Petrov–Galerkin Time Integrators

Formalization of Section 3 (, Subsections 3.1–3.3; Subsection 3.4 is formalized in
`Papers.arxiv_2201_07327.HigherOrderMethods`) of Harsh Sharma, Mayuresh Patil, and Craig Woolsey,
*Hermite-based, One-step, Variational and Galerkin Time Integrators for Mechanical Systems*
(`arXiv:2201.07327v1`, `main.tex`, lines 198–299), under standard
Lean axioms.

## Main declarations

* **3.1**: `cubicHermiteN1_zero`–`N4_self`, `deriv_cubicHermiteN1`–`N4`,
  `deriv_cubicHermiteN1_zero`–`N4_self`, `integral_inner_deriv_panelCubicHermite_self`,
  `integral_inner_panelCubicHermite_self`, `integral_panelCubicHermite_sq`,
  `integral_panelCubicHermite`, `integral_p1_smul_panelCubicHermite`,
  `integral_deriv_panelCubicHermite`, `integral_p1_smul_deriv_panelCubicHermite`,
  `integral_iteratedDeriv_two_panelCubicHermite`,
  `integral_p1_smul_iteratedDeriv_two_panelCubicHermite`.
* **3.2**: `oneStepDiscreteAction`, `oneStepForcePlus`, `oneStepForceMinus`,
  `oneStepVelForcePlus`, `oneStepVelForceMinus`, `virtualWork_panelCubicHermite_eq`,
  `eval_integral_basis_clm`, `hasFDerivAt_autonomousAction_along`,
  `hasDerivAt_autonomousAction_basis_sum`, `fderiv_oneStepDiscreteAction_v0`,
  `fderiv_oneStepDiscreteAction_v1`, `deriv_oneStepDiscreteAction_v0`,
  `deriv_oneStepDiscreteAction_v1`, `hasDerivAt_oneStepDiscreteAction`,
  `IsOneStepVariationalStep`, `oneStepLagrangeDAlembert_iff_isOneStepVariationalStep`,
  `IsScalarOneStepVariationalStep`, `isOneStepVariationalStep_real_iff_scalar`,
  `IsOneStepVariationalTrajectory`, `contDiffOn_uniformHermiteSpline_of_variational`.
* **3.3**: `IsOneStepGalerkinStep`, `isOneStepGalerkinStep_iff_shiftedLegendre`,
  `IsScalarOneStepGalerkinStep`, `isOneStepGalerkinStep_real_iff_scalar`,
  `IsOneStepGalerkinTrajectory`, `contDiffOn_uniformHermiteSpline_of_galerkin`,
  `constantForce_parabola_solves_variational_and_galerkin`.

## Source correspondence

* , Eq. (17) (, lines 201–222): cubic Hermite basis & panel
  integrals.
* , Eqs. (18)–(24) (lines 224–279): one-step discrete action, discrete forces,
  Lagrange–d'Alembert (`↔`), and global `C¹` trajectories.
* Subsection 3.3, Eq. (25) (lines 281–299): shifted-Legendre $P_0, P_1$ Petrov–Galerkin step &
  exact parabola reproduction.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace

namespace Papers.arxiv_2201_07327

open NumericalAnalysis VariationalIntegrator

/-! ### 1. Cubic Hermite Discretization and Exact Panel Integrals (Subsection 3.1) -/

section CubicHermitePanel
@[simp, grind =] theorem cubicHermiteN1_zero {dt : ℝ} (hdt : dt ≠ 0) :
    cubicHermiteN1 dt 0 = 1 := by
  rw [cubicHermiteN1_eq_hermiteBasisLeft]
  simpa using iteratedDeriv_hermiteBasisLeft_zero (n := 2) (j := 0) (k := 0) hdt
    (by omega) (by omega)
@[simp, grind =] theorem cubicHermiteN2_zero {dt : ℝ} (hdt : dt ≠ 0) :
    cubicHermiteN2 dt 0 = 0 := by
  rw [cubicHermiteN2_eq_hermiteBasisLeft]
  simpa using iteratedDeriv_hermiteBasisLeft_zero (n := 2) (j := 1) (k := 0) hdt
    (by omega) (by omega)
@[simp, grind =] theorem cubicHermiteN3_zero {dt : ℝ} (hdt : dt ≠ 0) :
    cubicHermiteN3 dt 0 = 0 := by
  rw [cubicHermiteN3_eq_hermiteBasisRight hdt]
  simpa using iteratedDeriv_hermiteBasisRight_zero (n := 2) 0 (k := 0) hdt (by omega)
@[simp, grind =] theorem cubicHermiteN4_zero {dt : ℝ} (hdt : dt ≠ 0) :
    cubicHermiteN4 dt 0 = 0 := by
  rw [cubicHermiteN4_eq_hermiteBasisRight hdt]
  simpa using iteratedDeriv_hermiteBasisRight_zero (n := 2) 1 (k := 0) hdt (by omega)
@[simp, grind =] theorem cubicHermiteN1_self {dt : ℝ} (hdt : dt ≠ 0) :
    cubicHermiteN1 dt dt = 0 := by rw [cubicHermiteN1_def, div_self hdt]; norm_num
@[simp, grind =] theorem cubicHermiteN2_self {dt : ℝ} (hdt : dt ≠ 0) :
    cubicHermiteN2 dt dt = 0 := by rw [cubicHermiteN2_def, div_self hdt]; norm_num
@[simp, grind =] theorem cubicHermiteN3_self {dt : ℝ} (hdt : dt ≠ 0) :
    cubicHermiteN3 dt dt = 1 := by rw [cubicHermiteN3_def, div_self hdt]; norm_num
@[simp, grind =] theorem cubicHermiteN4_self {dt : ℝ} (hdt : dt ≠ 0) :
    cubicHermiteN4 dt dt = 0 := by rw [cubicHermiteN4_def, div_self hdt]; norm_num

private theorem deriv_hermite_eval {dt : ℝ} (hdt : dt ≠ 0) (q₀ v₀ q₁ v₁ : ℝ) (N : ℝ → ℝ)
    (hN : N = panelCubicHermite dt q₀ v₀ q₁ v₁) (t : ℝ) :
    deriv N t = (6 * ((t / dt) ^ 2 - t / dt) / dt) * q₀ +
      (3 * (t / dt) ^ 2 - 4 * (t / dt) + 1) * v₀ +
      (6 * (t / dt - (t / dt) ^ 2) / dt) * q₁ + (3 * (t / dt) ^ 2 - 2 * (t / dt)) * v₁ := by
  simpa [hN, smul_eq_mul] using deriv_panelCubicHermite (E := ℝ) hdt q₀ v₀ q₁ v₁ t

theorem deriv_cubicHermiteN1 {dt : ℝ} (hdt : dt ≠ 0) (t : ℝ) :
    deriv (cubicHermiteN1 dt) t = 6 * ((t / dt) ^ 2 - t / dt) / dt := by
  rw [deriv_hermite_eval hdt 1 0 0 0 _ (funext fun _ ↦ by simp [panelCubicHermite_def])]; ring
theorem deriv_cubicHermiteN2 {dt : ℝ} (hdt : dt ≠ 0) (t : ℝ) :
    deriv (cubicHermiteN2 dt) t = 3 * (t / dt) ^ 2 - 4 * (t / dt) + 1 := by
  rw [deriv_hermite_eval hdt 0 1 0 0 _ (funext fun _ ↦ by simp [panelCubicHermite_def])]; ring
theorem deriv_cubicHermiteN3 {dt : ℝ} (hdt : dt ≠ 0) (t : ℝ) :
    deriv (cubicHermiteN3 dt) t = 6 * (t / dt - (t / dt) ^ 2) / dt := by
  rw [deriv_hermite_eval hdt 0 0 1 0 _ (funext fun _ ↦ by simp [panelCubicHermite_def])]; ring
theorem deriv_cubicHermiteN4 {dt : ℝ} (hdt : dt ≠ 0) (t : ℝ) :
    deriv (cubicHermiteN4 dt) t = 3 * (t / dt) ^ 2 - 2 * (t / dt) := by
  rw [deriv_hermite_eval hdt 0 0 0 1 _ (funext fun _ ↦ by simp [panelCubicHermite_def])]; ring

@[simp, grind =] theorem deriv_cubicHermiteN1_zero {dt : ℝ} (hdt : dt ≠ 0) :
    deriv (cubicHermiteN1 dt) 0 = 0 := by simp [deriv_cubicHermiteN1 hdt]
@[simp, grind =] theorem deriv_cubicHermiteN2_zero {dt : ℝ} (hdt : dt ≠ 0) :
    deriv (cubicHermiteN2 dt) 0 = 1 := by simp [deriv_cubicHermiteN2 hdt]
@[simp, grind =] theorem deriv_cubicHermiteN3_zero {dt : ℝ} (hdt : dt ≠ 0) :
    deriv (cubicHermiteN3 dt) 0 = 0 := by simp [deriv_cubicHermiteN3 hdt]
@[simp, grind =] theorem deriv_cubicHermiteN4_zero {dt : ℝ} (hdt : dt ≠ 0) :
    deriv (cubicHermiteN4 dt) 0 = 0 := by simp [deriv_cubicHermiteN4 hdt]
@[simp, grind =] theorem deriv_cubicHermiteN1_self {dt : ℝ} (hdt : dt ≠ 0) :
    deriv (cubicHermiteN1 dt) dt = 0 := by simp [deriv_cubicHermiteN1 hdt, div_self hdt]
@[simp, grind =] theorem deriv_cubicHermiteN2_self {dt : ℝ} (hdt : dt ≠ 0) :
    deriv (cubicHermiteN2 dt) dt = 0 := by rw [deriv_cubicHermiteN2 hdt, div_self hdt]; norm_num
@[simp, grind =] theorem deriv_cubicHermiteN3_self {dt : ℝ} (hdt : dt ≠ 0) :
    deriv (cubicHermiteN3 dt) dt = 0 := by simp [deriv_cubicHermiteN3 hdt, div_self hdt]
@[simp, grind =] theorem deriv_cubicHermiteN4_self {dt : ℝ} (hdt : dt ≠ 0) :
    deriv (cubicHermiteN4 dt) dt = 1 := by rw [deriv_cubicHermiteN4 hdt, div_self hdt]; norm_num

private theorem integral_unit_poly_pow (n : ℕ) {dt : ℝ} (hdt : dt ≠ 0) :
    ∫ t in (0 : ℝ)..dt, (t / dt) ^ n = dt / (n + 1 : ℝ) := by
  rw [intervalIntegral.integral_comp_div (fun x : ℝ ↦ x ^ n) hdt, zero_div, div_self hdt,
    integral_pow, zero_pow (Nat.succ_ne_zero n), one_pow, sub_zero, smul_eq_mul]; ring
private theorem integral_unit_basis_poly {dt : ℝ} (hdt : dt ≠ 0) (c : ℕ → ℝ) (m : ℕ) :
    (∫ t in (0 : ℝ)..dt, ∑ k ∈ Finset.range m, c k * (t / dt) ^ k) =
      dt * ∑ k ∈ Finset.range m, c k / (k + 1 : ℝ) := by
  rw [intervalIntegral.integral_finsetSum fun _ _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 dt]
  simp_rw [intervalIntegral.integral_const_mul, integral_unit_poly_pow _ hdt, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem integral_unit_poly_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {dt : ℝ} (hdt : dt ≠ 0) (w : ℕ → E) (m : ℕ) :
    (∫ t in (0 : ℝ)..dt, ∑ k ∈ Finset.range m, (t / dt) ^ k • w k) =
      ∑ k ∈ Finset.range m, (dt / (k + 1 : ℝ)) • w k := by
  rw [intervalIntegral.integral_finsetSum fun _ _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 dt]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [intervalIntegral.integral_smul_const, integral_unit_poly_pow k hdt]

/-- Exact kinetic inner-product panel integral on `0..dt` (`dt ≠ 0`). -/
theorem integral_inner_deriv_panelCubicHermite_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {dt : ℝ} (hdt : dt ≠ 0) (q₀ v₀ q₁ v₁ : E) :
    ∫ t in (0 : ℝ)..dt, ⟪deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t,
      deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t⟫_ℝ =
      (6 / (5 * dt)) * ⟪q₀ - q₁, q₀ - q₁⟫_ℝ + (1 / 5 : ℝ) * ⟪q₀ - q₁, v₀ + v₁⟫_ℝ +
        (2 * dt / 15) * (⟪v₀, v₀⟫_ℝ + ⟪v₁, v₁⟫_ℝ) - (dt / 15) * ⟪v₀, v₁⟫_ℝ := by
  let d := q₀ - q₁; let dd := ⟪d, d⟫_ℝ; let dv0 := ⟪d, v₀⟫_ℝ; let dv1 := ⟪d, v₁⟫_ℝ
  let v00 := ⟪v₀, v₀⟫_ℝ; let v01 := ⟪v₀, v₁⟫_ℝ; let v11 := ⟪v₁, v₁⟫_ℝ
  let c : ℕ → ℝ := fun
    | 0 => v00 | 1 => -(12 / dt) * dv0 - 8 * v00 - 4 * v01
    | 2 => (36 / dt ^ 2) * dd + (60 / dt) * dv0 + (24 / dt) * dv1 + 22 * v00 + 22 * v01 + 4 * v11
    | 3 => -(72 / dt ^ 2) * dd - (84 / dt) * dv0 - (60 / dt) * dv1 - 24 * v00 - 36 * v01 - 12 * v11
    | _ => (36 / dt ^ 2) * dd + (36 / dt) * dv0 + (36 / dt) * dv1 + 9 * v00 + 18 * v01 + 9 * v11
  have heq : (fun t ↦ ⟪deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t,
      deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t⟫_ℝ) =
      fun t ↦ ∑ k ∈ Finset.range 5, c k * (t / dt) ^ k := by
    ext t; rw [deriv_panelCubicHermite hdt]
    have hlin : (6 * ((t / dt) ^ 2 - t / dt) / dt) • q₀ +
        (3 * (t / dt) ^ 2 - 4 * (t / dt) + 1) • v₀ +
        (6 * (t / dt - (t / dt) ^ 2) / dt) • q₁ + (3 * (t / dt) ^ 2 - 2 * (t / dt)) • v₁ =
        (6 * ((t / dt) ^ 2 - t / dt) / dt) • d + (3 * (t / dt) ^ 2 - 4 * (t / dt) + 1) • v₀ +
        (3 * (t / dt) ^ 2 - 2 * (t / dt)) • v₁ := by dsimp only [d]; module
    rw [hlin]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c,
      dd, dv0, dv1, v00, v01, v11, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm v₁ v₀, real_inner_comm v₀ d, real_inner_comm v₁ d]
    ring
  rw [heq, integral_unit_basis_poly hdt c 5]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c, d, dd, dv0,
    dv1, v00, v01, v11, inner_add_right]; field_simp [hdt]; ring

/-- Exact mass inner-product panel integral on `0..dt` (`dt ≠ 0`). -/
theorem integral_inner_panelCubicHermite_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {dt : ℝ} (hdt : dt ≠ 0) (q₀ v₀ q₁ v₁ : E) :
    ∫ t in (0 : ℝ)..dt, ⟪panelCubicHermite dt q₀ v₀ q₁ v₁ t,
      panelCubicHermite dt q₀ v₀ q₁ v₁ t⟫_ℝ =
      (13 * dt / 35) * (⟪q₀, q₀⟫_ℝ + ⟪q₁, q₁⟫_ℝ) + (9 * dt / 35) * ⟪q₀, q₁⟫_ℝ +
        (11 * dt ^ 2 / 105) * (⟪q₀, v₀⟫_ℝ - ⟪q₁, v₁⟫_ℝ) +
        (13 * dt ^ 2 / 210) * (⟪q₁, v₀⟫_ℝ - ⟪q₀, v₁⟫_ℝ) +
        (dt ^ 3 / 105) * (⟪v₀, v₀⟫_ℝ + ⟪v₁, v₁⟫_ℝ) - (dt ^ 3 / 70) * ⟪v₀, v₁⟫_ℝ := by
  let a00 := ⟪q₀, q₀⟫_ℝ; let a01 := ⟪q₀, q₁⟫_ℝ; let a11 := ⟪q₁, q₁⟫_ℝ
  let b00 := ⟪q₀, v₀⟫_ℝ; let b01 := ⟪q₀, v₁⟫_ℝ; let b10 := ⟪q₁, v₀⟫_ℝ; let b11 := ⟪q₁, v₁⟫_ℝ
  let d00 := ⟪v₀, v₀⟫_ℝ; let d01 := ⟪v₀, v₁⟫_ℝ; let d11 := ⟪v₁, v₁⟫_ℝ
  let c : ℕ → ℝ := fun
    | 0 => a00 | 1 => 2 * dt * b00
    | 2 => -6 * a00 + 6 * a01 - 4 * dt * b00 - 2 * dt * b01 + dt ^ 2 * d00
    | 3 => 4 * a00 - 4 * a01 - 4 * dt * b00 + 2 * dt * b01 + 6 * dt * b10 -
        4 * dt ^ 2 * d00 - 2 * dt ^ 2 * d01
    | 4 => 9 * a00 - 18 * a01 + 16 * dt * b00 + 6 * dt * b01 + 9 * a11 - 16 * dt * b10 -
        6 * dt * b11 + 6 * dt ^ 2 * d00 + 6 * dt ^ 2 * d01 + dt ^ 2 * d11
    | 5 => -12 * a00 + 24 * a01 - 14 * dt * b00 - 10 * dt * b01 - 12 * a11 + 14 * dt * b10 +
        10 * dt * b11 - 4 * dt ^ 2 * d00 - 6 * dt ^ 2 * d01 - 2 * dt ^ 2 * d11
    | _ => 4 * a00 - 8 * a01 + 4 * dt * b00 + 4 * dt * b01 + 4 * a11 - 4 * dt * b10 -
        4 * dt * b11 + dt ^ 2 * d00 + 2 * dt ^ 2 * d01 + dt ^ 2 * d11
  have heq : (fun t ↦ ⟪panelCubicHermite dt q₀ v₀ q₁ v₁ t,
      panelCubicHermite dt q₀ v₀ q₁ v₁ t⟫_ℝ) =
      fun t ↦ ∑ k ∈ Finset.range 7, c k * (t / dt) ^ k := by
    ext t; simp only [panelCubicHermite_def, cubicHermiteN1_def, cubicHermiteN2_def,
      cubicHermiteN3_def, cubicHermiteN4_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, c, a00, a01, a11, b00, b01, b10, b11, d00, d01, d11,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm q₁ q₀, real_inner_comm v₀ q₀, real_inner_comm v₁ q₀, real_inner_comm v₀ q₁,
      real_inner_comm v₁ q₁, real_inner_comm v₁ v₀]; ring
  rw [heq, integral_unit_basis_poly hdt c 7]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, c, a00, a01,
    a11, b00, b01, b10, b11, d00, d01, d11]; ring

theorem integral_panelCubicHermite_sq {dt : ℝ} (hdt : dt ≠ 0) (q₀ v₀ q₁ v₁ : ℝ) :
    ∫ t in (0 : ℝ)..dt, (panelCubicHermite dt q₀ v₀ q₁ v₁ t) ^ 2 =
      (13 * dt / 35) * (q₀ ^ 2 + q₁ ^ 2) + (9 * dt / 35) * q₀ * q₁ +
        (11 * dt ^ 2 / 105) * (q₀ * v₀ - q₁ * v₁) + (13 * dt ^ 2 / 210) * (q₁ * v₀ - q₀ * v₁) +
        (dt ^ 3 / 105) * (v₀ ^ 2 + v₁ ^ 2) - (dt ^ 3 / 70) * v₀ * v₁ := by
  have h := integral_inner_panelCubicHermite_self hdt q₀ v₀ q₁ v₁
  simp only [RCLike.inner_apply, conj_trivial] at h; simp_rw [sq]; rw [h]; ring

section VectorIntegrals
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem integral_panelCubicHermite {dt : ℝ} (hdt : dt ≠ 0) (q₀ v₀ q₁ v₁ : E) :
    ∫ t in (0 : ℝ)..dt, panelCubicHermite dt q₀ v₀ q₁ v₁ t =
      (dt / 2) • (q₀ + q₁) + (dt ^ 2 / 12) • (v₀ - v₁) := by
  let w : ℕ → E := fun
    | 0 => q₀ | 1 => dt • v₀
    | 2 => (-3 : ℝ) • q₀ + (-2 * dt) • v₀ + (3 : ℝ) • q₁ + (-dt) • v₁
    | _ => (2 : ℝ) • q₀ + dt • v₀ + (-2 : ℝ) • q₁ + dt • v₁
  have heq : panelCubicHermite dt q₀ v₀ q₁ v₁ =
      fun t ↦ ∑ k ∈ Finset.range 4, (t / dt) ^ k • w k := by
    ext t; simp only [panelCubicHermite_def, cubicHermiteN1_def, cubicHermiteN2_def,
      cubicHermiteN3_def, cubicHermiteN4_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, w, smul_add, smul_smul]; module
  rw [heq, integral_unit_poly_vec hdt w 4]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, w, smul_add,
    smul_smul]; module

theorem integral_p1_smul_panelCubicHermite {dt : ℝ} (hdt : dt ≠ 0) (q₀ v₀ q₁ v₁ : E) :
    ∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) • panelCubicHermite dt q₀ v₀ q₁ v₁ t =
      (dt / 5) • (q₁ - q₀) - (dt ^ 2 / 60) • (v₀ + v₁) := by
  let w : ℕ → E := fun
    | 0 => -q₀ | 1 => (2 : ℝ) • q₀ + (-dt) • v₀
    | 2 => (3 : ℝ) • q₀ + (4 * dt) • v₀ + (-3 : ℝ) • q₁ + dt • v₁
    | 3 => (-8 : ℝ) • q₀ + (-5 * dt) • v₀ + (8 : ℝ) • q₁ + (-3 * dt) • v₁
    | _ => (4 : ℝ) • q₀ + (2 * dt) • v₀ + (-4 : ℝ) • q₁ + (2 * dt) • v₁
  have heq : (fun t ↦ ((2 * t - dt) / dt) • panelCubicHermite dt q₀ v₀ q₁ v₁ t) =
      fun t ↦ ∑ k ∈ Finset.range 5, (t / dt) ^ k • w k := by
    ext t; rw [show (2 * t - dt) / dt = 2 * (t / dt) - 1 from (by field_simp [hdt])]
    simp only [panelCubicHermite_def, cubicHermiteN1_def, cubicHermiteN2_def,
      cubicHermiteN3_def, cubicHermiteN4_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, w, smul_add, smul_smul]; module
  rw [heq, integral_unit_poly_vec hdt w 5]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, w, smul_add,
    smul_smul]; module

private theorem integral_p1_smul_deriv {dt : ℝ} (hdt : dt ≠ 0) {f : ℝ → E} (hf : ContDiff ℝ 1 f) :
    ∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) • deriv f t =
      (f dt + f 0) - (2 / dt) • ∫ t in (0 : ℝ)..dt, f t := by
  have hp₁ (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (2 * s - dt) / dt) (2 / dt) t :=
    ((((hasDerivAt_id t).const_mul 2).sub_const dt).div_const dt).congr_deriv (by ring)
  have h1 : IntervalIntegrable (fun t ↦ ((2 * t - dt) / dt) • deriv f t) volume 0 dt :=
    (((continuous_id.const_mul 2 |>.sub continuous_const).div_const dt).smul
      (hf.continuous_deriv le_rfl)).intervalIntegrable 0 dt
  have h2 : IntervalIntegrable (fun t ↦ (2 / dt) • f t) volume 0 dt :=
    (continuous_const.smul hf.continuous).intervalIntegrable 0 dt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hp₁ t).fun_smul ((hf.differentiable one_ne_zero t).hasDerivAt)) (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_smul,
    show (2 * dt - dt) / dt = 1 from (by field_simp [hdt]; ring),
    show (2 * 0 - dt) / dt = -1 from (by field_simp [hdt]; ring),
    one_smul, neg_one_smul, sub_neg_eq_add] at hftc
  exact eq_sub_of_add_eq hftc

omit [CompleteSpace E] in
private theorem contDiff_one_deriv_cubicHermite (dt : ℝ) (q₀ v₀ q₁ v₁ : E) :
    ContDiff ℝ 1 (deriv (panelCubicHermite dt q₀ v₀ q₁ v₁)) :=
  ((contDiff_succ_iff_deriv (n := 1)).1
    ((contDiff_panelCubicHermite dt q₀ v₀ q₁ v₁).of_le (by simp))).2.2

theorem integral_deriv_panelCubicHermite {dt : ℝ} (hdt : dt ≠ 0) (q₀ v₀ q₁ v₁ : E) :
    ∫ t in (0 : ℝ)..dt, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t = q₁ - q₀ := by
  have hc := contDiff_panelCubicHermite (E := E) dt q₀ v₀ q₁ v₁
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hc.differentiable (by simp) t).hasDerivAt)
    ((hc.continuous_deriv (by simp)).intervalIntegrable 0 dt),
    panelCubicHermite_right hdt, panelCubicHermite_zero hdt]

theorem integral_p1_smul_deriv_panelCubicHermite {dt : ℝ} (hdt : dt ≠ 0) (q₀ v₀ q₁ v₁ : E) :
    ∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) • deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t =
      (dt / 6) • (v₁ - v₀) := by
  rw [integral_p1_smul_deriv hdt ((contDiff_panelCubicHermite dt q₀ v₀ q₁ v₁).of_le le_top),
    panelCubicHermite_right hdt, panelCubicHermite_zero hdt, integral_panelCubicHermite hdt,
    smul_add, smul_smul, smul_smul, show 2 / dt * (dt / 2) = 1 from (by field_simp [hdt]),
    show 2 / dt * (dt ^ 2 / 12) = dt / 6 from (by field_simp [hdt]; ring)]; module

theorem integral_iteratedDeriv_two_panelCubicHermite {dt : ℝ} (hdt : dt ≠ 0) (q₀ v₀ q₁ v₁ : E) :
    ∫ t in (0 : ℝ)..dt, iteratedDeriv 2 (panelCubicHermite dt q₀ v₀ q₁ v₁) t = v₁ - v₀ := by
  have hc' := contDiff_one_deriv_cubicHermite dt q₀ v₀ q₁ v₁
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hc'.differentiable one_ne_zero t).hasDerivAt)
    (((hc'.continuous_deriv le_rfl).congr fun t ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]).intervalIntegrable 0 dt),
    deriv_panelCubicHermite_right hdt, deriv_panelCubicHermite_zero hdt]

theorem integral_p1_smul_iteratedDeriv_two_panelCubicHermite {dt : ℝ} (hdt : dt ≠ 0)
    (q₀ v₀ q₁ v₁ : E) : ∫ t in (0 : ℝ)..dt,
      ((2 * t - dt) / dt) • iteratedDeriv 2 (panelCubicHermite dt q₀ v₀ q₁ v₁) t =
      (2 / dt) • (q₀ - q₁) + v₀ + v₁ := by
  have h2 : (fun t ↦ ((2 * t - dt) / dt) • iteratedDeriv 2 (panelCubicHermite dt q₀ v₀ q₁ v₁) t) =
      fun t ↦ ((2 * t - dt) / dt) • deriv (deriv (panelCubicHermite dt q₀ v₀ q₁ v₁)) t := by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2, integral_p1_smul_deriv hdt (contDiff_one_deriv_cubicHermite dt q₀ v₀ q₁ v₁),
    deriv_panelCubicHermite_right hdt, deriv_panelCubicHermite_zero hdt,
    integral_deriv_panelCubicHermite hdt]; module
end VectorIntegrals
end CubicHermitePanel

/-! ### 2. One-Step Variational Methods (Subsection 3.2) -/

section OneStepVariational
section CoreDefs
variable {E : Type*} [NormedAddCommGroup E]
/-- One-step cubic Hermite discrete action $S_{\mathrm{d}}(\mathbf{q}_0, \mathbf{v}_0,
\mathbf{q}_1, \mathbf{v}_1)$. -/
@[expose] noncomputable def oneStepDiscreteAction [InnerProductSpace ℝ E] (L : E × E → ℝ) (dt : ℝ)
    (q₀ v₀ q₁ v₁ : E) : ℝ := autonomousAction L (panelCubicHermite dt q₀ v₀ q₁ v₁) 0 dt
theorem oneStepDiscreteAction_def [InnerProductSpace ℝ E] (L : E × E → ℝ) (dt : ℝ)
    (q₀ v₀ q₁ v₁ : E) : oneStepDiscreteAction L dt q₀ v₀ q₁ v₁ = ∫ t in (0 : ℝ)..dt,
      L (panelCubicHermite dt q₀ v₀ q₁ v₁ t, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t) :=
  autonomousAction_def L (panelCubicHermite dt q₀ v₀ q₁ v₁) 0 dt
@[simp, grind =] theorem oneStepDiscreteAction_zero_dt [InnerProductSpace ℝ E] (L : E × E → ℝ)
    (q₀ v₀ q₁ v₁ : E) : oneStepDiscreteAction L 0 q₀ v₀ q₁ v₁ = 0 := by
  simp [oneStepDiscreteAction_def]
@[simp, grind =] theorem oneStepDiscreteAction_zero_lagrangian [InnerProductSpace ℝ E] (dt : ℝ)
    (q₀ v₀ q₁ v₁ : E) : oneStepDiscreteAction (0 : E × E → ℝ) dt q₀ v₀ q₁ v₁ = 0 := by
  simp [oneStepDiscreteAction_def]

section Forces
variable [NormedSpace ℝ E]
/-- Right configuration discrete force $\mathbf{f}_{\mathrm{d}}^+$. -/
@[expose] noncomputable def oneStepForcePlus (fL : E × E → E) (dt : ℝ) (q₀ v₀ q₁ v₁ : E) : E :=
  ∫ t in (0 : ℝ)..dt, cubicHermiteN3 dt t •
    fL (panelCubicHermite dt q₀ v₀ q₁ v₁ t, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)
theorem oneStepForcePlus_def (fL : E × E → E) (dt : ℝ) (q₀ v₀ q₁ v₁ : E) :
    oneStepForcePlus fL dt q₀ v₀ q₁ v₁ = ∫ t in (0 : ℝ)..dt, cubicHermiteN3 dt t •
      fL (panelCubicHermite dt q₀ v₀ q₁ v₁ t, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t) := rfl
@[simp, grind =] theorem oneStepForcePlus_zero_dt (fL : E × E → E) (q₀ v₀ q₁ v₁ : E) :
    oneStepForcePlus fL 0 q₀ v₀ q₁ v₁ = 0 := by simp [oneStepForcePlus_def]
@[simp, grind =] theorem oneStepForcePlus_zero_force (dt : ℝ) (q₀ v₀ q₁ v₁ : E) :
    oneStepForcePlus (0 : E × E → E) dt q₀ v₀ q₁ v₁ = 0 := by simp [oneStepForcePlus_def]
/-- Left configuration discrete force $\mathbf{f}_{\mathrm{d}}^-$. -/
@[expose] noncomputable def oneStepForceMinus (fL : E × E → E) (dt : ℝ) (q₀ v₀ q₁ v₁ : E) : E :=
  ∫ t in (0 : ℝ)..dt, cubicHermiteN1 dt t •
    fL (panelCubicHermite dt q₀ v₀ q₁ v₁ t, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)
theorem oneStepForceMinus_def (fL : E × E → E) (dt : ℝ) (q₀ v₀ q₁ v₁ : E) :
    oneStepForceMinus fL dt q₀ v₀ q₁ v₁ = ∫ t in (0 : ℝ)..dt, cubicHermiteN1 dt t •
      fL (panelCubicHermite dt q₀ v₀ q₁ v₁ t, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t) := rfl
@[simp, grind =] theorem oneStepForceMinus_zero_dt (fL : E × E → E) (q₀ v₀ q₁ v₁ : E) :
    oneStepForceMinus fL 0 q₀ v₀ q₁ v₁ = 0 := by simp [oneStepForceMinus_def]
@[simp, grind =] theorem oneStepForceMinus_zero_force (dt : ℝ) (q₀ v₀ q₁ v₁ : E) :
    oneStepForceMinus (0 : E × E → E) dt q₀ v₀ q₁ v₁ = 0 := by simp [oneStepForceMinus_def]
/-- Right velocity discrete force $\mathbf{g}_{\mathrm{d}}^+$. -/
@[expose] noncomputable def oneStepVelForcePlus (fL : E × E → E) (dt : ℝ) (q₀ v₀ q₁ v₁ : E) : E :=
  ∫ t in (0 : ℝ)..dt, cubicHermiteN4 dt t •
    fL (panelCubicHermite dt q₀ v₀ q₁ v₁ t, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)
theorem oneStepVelForcePlus_def (fL : E × E → E) (dt : ℝ) (q₀ v₀ q₁ v₁ : E) :
    oneStepVelForcePlus fL dt q₀ v₀ q₁ v₁ = ∫ t in (0 : ℝ)..dt, cubicHermiteN4 dt t •
      fL (panelCubicHermite dt q₀ v₀ q₁ v₁ t, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t) := rfl
@[simp, grind =] theorem oneStepVelForcePlus_zero_dt (fL : E × E → E) (q₀ v₀ q₁ v₁ : E) :
    oneStepVelForcePlus fL 0 q₀ v₀ q₁ v₁ = 0 := by simp [oneStepVelForcePlus_def]
@[simp, grind =] theorem oneStepVelForcePlus_zero_force (dt : ℝ) (q₀ v₀ q₁ v₁ : E) :
    oneStepVelForcePlus (0 : E × E → E) dt q₀ v₀ q₁ v₁ = 0 := by simp [oneStepVelForcePlus_def]
/-- Left velocity discrete force $\mathbf{g}_{\mathrm{d}}^-$. -/
@[expose] noncomputable def oneStepVelForceMinus (fL : E × E → E) (dt : ℝ) (q₀ v₀ q₁ v₁ : E) : E :=
  ∫ t in (0 : ℝ)..dt, cubicHermiteN2 dt t •
    fL (panelCubicHermite dt q₀ v₀ q₁ v₁ t, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)
theorem oneStepVelForceMinus_def (fL : E × E → E) (dt : ℝ) (q₀ v₀ q₁ v₁ : E) :
    oneStepVelForceMinus fL dt q₀ v₀ q₁ v₁ = ∫ t in (0 : ℝ)..dt, cubicHermiteN2 dt t •
      fL (panelCubicHermite dt q₀ v₀ q₁ v₁ t, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t) := rfl
@[simp, grind =] theorem oneStepVelForceMinus_zero_dt (fL : E × E → E) (q₀ v₀ q₁ v₁ : E) :
    oneStepVelForceMinus fL 0 q₀ v₀ q₁ v₁ = 0 := by simp [oneStepVelForceMinus_def]
@[simp, grind =] theorem oneStepVelForceMinus_zero_force (dt : ℝ) (q₀ v₀ q₁ v₁ : E) :
    oneStepVelForceMinus (0 : E × E → E) dt q₀ v₀ q₁ v₁ = 0 := by simp [oneStepVelForceMinus_def]
end Forces
end CoreDefs

section VirtualWorkAndVariations
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[reducible] private noncomputable def hermiteBasis4 (dt : ℝ) : Fin 4 → ℝ → ℝ
  | 0 => cubicHermiteN1 dt | 1 => cubicHermiteN2 dt
  | 2 => cubicHermiteN3 dt | 3 => cubicHermiteN4 dt

private theorem contDiff_hermiteBasis4 (i : Fin 4) (dt : ℝ) :
    ContDiff ℝ 1 (hermiteBasis4 dt i) := by
  fin_cases i <;> dsimp [hermiteBasis4]
  · rw [funext (cubicHermiteN1_def dt)]; fun_prop
  · rw [funext (cubicHermiteN2_def dt)]; fun_prop
  · rw [funext (cubicHermiteN3_def dt)]; fun_prop
  · rw [funext (cubicHermiteN4_def dt)]; fun_prop

/-- Exact one-step virtual work decomposition along a cubic Hermite variation. -/
theorem virtualWork_panelCubicHermite_eq [CompleteSpace E] (fL : E × E → E) {dt : ℝ}
    (q₀ v₀ q₁ v₁ δq₀ δv₀ δq₁ δv₁ : E)
    (hfL : ContinuousOn (fun t ↦ fL (panelCubicHermite dt q₀ v₀ q₁ v₁ t,
      deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)) (uIcc 0 dt)) :
    virtualWork fL (panelCubicHermite dt q₀ v₀ q₁ v₁)
        (panelCubicHermite dt δq₀ δv₀ δq₁ δv₁) 0 dt =
      ⟪oneStepForcePlus fL dt q₀ v₀ q₁ v₁, δq₁⟫_ℝ + ⟪oneStepForceMinus fL dt q₀ v₀ q₁ v₁, δq₀⟫_ℝ +
        ⟪oneStepVelForcePlus fL dt q₀ v₀ q₁ v₁, δv₁⟫_ℝ +
        ⟪oneStepVelForceMinus fL dt q₀ v₀ q₁ v₁, δv₀⟫_ℝ := by
  let F : ℝ → E := fun t ↦
    fL (panelCubicHermite dt q₀ v₀ q₁ v₁ t, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)
  have hc (i : Fin 4) := (contDiff_hermiteBasis4 i dt).continuous
  have hpair (N : ℝ → ℝ) (hN : Continuous N) (δ : E) :
      ⟪∫ t in (0 : ℝ)..dt, N t • F t, δ⟫_ℝ = ∫ t in (0 : ℝ)..dt, N t * ⟪F t, δ⟫_ℝ := by
    have hcom := (innerSL ℝ δ).intervalIntegral_comp_comm
      ((hN.continuousOn.smul hfL).intervalIntegrable (μ := volume) :
        IntervalIntegrable (fun t ↦ N t • F t) volume 0 dt)
    simp only [innerSL_apply_apply] at hcom
    refine (real_inner_comm _ _).trans (hcom.symm.trans (intervalIntegral.integral_congr fun _ _ ↦
      by simp [F, real_inner_smul_right, real_inner_comm]))
  have hi' (N : ℝ → ℝ) (hN : Continuous N) (δ : E) :
      IntervalIntegrable (fun t ↦ N t * ⟪F t, δ⟫_ℝ) volume 0 dt :=
    (hN.continuousOn.mul (hfL.inner continuousOn_const)).intervalIntegrable
  rw [oneStepForcePlus_def, oneStepForceMinus_def, oneStepVelForcePlus_def,
    oneStepVelForceMinus_def, hpair _ (hc 2) δq₁, hpair _ (hc 0) δq₀, hpair _ (hc 3) δv₁,
    hpair _ (hc 1) δv₀, virtualWork_def,
    ← intervalIntegral.integral_add (hi' _ (hc 2) δq₁) (hi' _ (hc 0) δq₀),
    ← intervalIntegral.integral_add ((hi' _ (hc 2) δq₁).add (hi' _ (hc 0) δq₀)) (hi' _ (hc 3) δv₁),
    ← intervalIntegral.integral_add (((hi' _ (hc 2) δq₁).add (hi' _ (hc 0) δq₀)).add
      (hi' _ (hc 3) δv₁)) (hi' _ (hc 1) δv₀)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [F]; rw [panelCubicHermite_def dt δq₀ δv₀ δq₁ δv₁ t]
  simp only [inner_add_right, real_inner_smul_right]; ring

private theorem cont_sum {X M : Type*} [TopologicalSpace X] [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {ι : Type*} (s : Finset ι) {f : ι → X → M} (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous fun x ↦ ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem fderiv_prod_split {L : E × E → ℝ} {q₀ v₀ : E} (hL : DifferentiableAt ℝ L (q₀, v₀))
    (δq δv : E) : fderiv ℝ L (q₀, v₀) (δq, δv) =
      fderiv ℝ (fun x ↦ L (x, v₀)) q₀ δq + fderiv ℝ (fun v ↦ L (q₀, v)) v₀ δv := by
  have h1 : HasFDerivAt (fun x ↦ L (x, v₀)) ((fderiv ℝ L (q₀, v₀)).comp (inl ℝ E E)) q₀ :=
    hL.hasFDerivAt.comp q₀ ((hasFDerivAt_id (𝕜 := ℝ) q₀).prodMk (hasFDerivAt_const v₀ q₀))
  have h2 : HasFDerivAt (fun v ↦ L (q₀, v)) ((fderiv ℝ L (q₀, v₀)).comp (inr ℝ E E)) v₀ :=
    hL.hasFDerivAt.comp v₀ ((hasFDerivAt_const q₀ v₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) v₀))
  rw [h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    inl_apply, inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem cont_fderiv_L_jet {X : Type*} [TopologicalSpace X] {L : E × E → ℝ}
    (hL : ContDiff ℝ 1 L) {g₁ g₂ : X → E} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (right : Bool) : Continuous fun x ↦
      if right then fderiv ℝ (fun v ↦ L (g₁ x, v)) (g₂ x)
      else fderiv ℝ (fun y ↦ L (y, g₂ x)) (g₁ x) := by
  have hc := ((compL ℝ E (E × E) ℝ).flip (if right then inr ℝ E E else inl ℝ E E)).continuous.comp
    (hL.continuous_fderiv one_ne_zero)
  refine (hc.comp (hg₁.prodMk hg₂)).congr fun x ↦ ?_
  cases right
  · exact ((hL.differentiable one_ne_zero _).hasFDerivAt.comp (g₁ x)
      ((hasFDerivAt_id (𝕜 := ℝ) (g₁ x)).prodMk (hasFDerivAt_const (g₂ x) (g₁ x)))).fderiv.symm
  · exact ((hL.differentiable one_ne_zero _).hasFDerivAt.comp (g₂ x)
      ((hasFDerivAt_const (g₁ x) (g₂ x)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (g₂ x)))).fderiv.symm

/-- Pointwise evaluation of a Bochner-integrated Lagrangian partial-derivative covector along a
`C¹` scalar basis function `b`. -/
theorem eval_integral_basis_clm {L : E × E → ℝ} (hL : ContDiff ℝ 1 L) (dt : ℝ)
    {qd : ℝ → E} (hqd : ContDiff ℝ 1 qd) {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (δ : E) :
    (∫ t in (0 : ℝ)..dt, b t • fderiv ℝ (fun x ↦ L (x, deriv qd t)) (qd t) +
      deriv b t • fderiv ℝ (fun v ↦ L (qd t, v)) (deriv qd t)) δ =
    ∫ t in (0 : ℝ)..dt, b t * fderiv ℝ (fun x ↦ L (x, deriv qd t)) (qd t) δ +
      deriv b t * fderiv ℝ (fun v ↦ L (qd t, v)) (deriv qd t) δ := by
  have hi : IntervalIntegrable (fun t ↦ b t • fderiv ℝ (fun x ↦ L (x, deriv qd t)) (qd t) +
      deriv b t • fderiv ℝ (fun v ↦ L (qd t, v)) (deriv qd t)) volume 0 dt :=
    ((hb.continuous.smul (cont_fderiv_L_jet hL hqd.continuous (hqd.continuous_deriv le_rfl)
      false)).add ((hb.continuous_deriv le_rfl).smul (cont_fderiv_L_jet hL hqd.continuous
      (hqd.continuous_deriv le_rfl) true))).intervalIntegrable 0 dt
  simpa [Function.comp_def, ContinuousLinearMap.apply_apply] using
    ((ContinuousLinearMap.apply ℝ ℝ δ).intervalIntegral_comp_comm hi).symm

private theorem hasFDerivAt_autonomousAction_sum {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {L : E × E → ℝ} (hL : ContDiff ℝ 1 L) (dt : ℝ) {qd : ℝ → E}
    (hqd : ContDiff ℝ 1 qd) {ι : Type*} (s : Finset ι) (b : ι → ℝ → ℝ)
    (hb : ∀ j ∈ s, ContDiff ℝ 1 (b j)) (φ : ι → V →L[ℝ] E) (w₀ : V) :
    HasFDerivAt (fun w : V ↦
        autonomousAction L (fun t ↦ qd t + ∑ j ∈ s, b j t • φ j (w - w₀)) 0 dt)
      (∫ t in (0 : ℝ)..dt, ∑ j ∈ s,
        (b j t • (fderiv ℝ (fun x ↦ L (x, deriv qd t)) (qd t)).comp (φ j) +
         deriv (b j) t • (fderiv ℝ (fun v ↦ L (qd t, v)) (deriv qd t)).comp (φ j))) w₀ := by
  let q_w (w : V) (t : ℝ) : E := qd t + ∑ j ∈ s, b j t • φ j (w - w₀)
  have hq_d (w : V) (t : ℝ) :
      deriv (q_w w) t = deriv qd t + ∑ j ∈ s, deriv (b j) t • φ j (w - w₀) :=
    (((hqd.differentiable one_ne_zero t).hasDerivAt).fun_add (HasDerivAt.fun_sum fun j hj ↦
      ((hb j hj).differentiable one_ne_zero t).hasDerivAt.smul_const (φ j (w - w₀)))).deriv
  let K (w : V) (t : ℝ) : ℝ := L (q_w w t, deriv (q_w w) t)
  let A (w : V) (t : ℝ) : StrongDual ℝ V := ∑ j ∈ s,
    (b j t • (fderiv ℝ (fun x ↦ L (x, deriv (q_w w) t)) (q_w w t)).comp (φ j) +
     deriv (b j) t • (fderiv ℝ (fun v ↦ L (q_w w t, v)) (deriv (q_w w) t)).comp (φ j))
  have hq_cont : Continuous fun wt : V × ℝ ↦ q_w wt.1 wt.2 :=
    (hqd.continuous.comp continuous_snd).add (cont_sum s fun j hj ↦
      ((hb j hj).continuous.comp continuous_snd).smul
        ((φ j).continuous.comp (continuous_fst.sub continuous_const)))
  have hv_cont : Continuous fun wt : V × ℝ ↦ deriv (q_w wt.1) wt.2 :=
    (((hqd.continuous_deriv le_rfl).comp continuous_snd).add (cont_sum s fun j hj ↦
      (((hb j hj).continuous_deriv le_rfl).comp continuous_snd).smul
        ((φ j).continuous.comp (continuous_fst.sub continuous_const)))).congr
      fun wt ↦ (hq_d wt.1 wt.2).symm
  have hA_cont : Continuous A.uncurry := cont_sum s fun j hj ↦
    (((hb j hj).continuous.comp continuous_snd).smul (((compL ℝ V E ℝ).flip (φ j)).continuous.comp
      (cont_fderiv_L_jet hL hq_cont hv_cont false))).add
    ((((hb j hj).continuous_deriv le_rfl).comp continuous_snd).smul
      (((compL ℝ V E ℝ).flip (φ j)).continuous.comp (cont_fderiv_L_jet hL hq_cont hv_cont true)))
  have hdiff (t : ℝ) (w : V) : HasFDerivAt (fun y ↦ K y t) (A w t) w := by
    have hsub : HasFDerivAt (fun y : V ↦ y - w₀) (ContinuousLinearMap.id ℝ V) w :=
      (hasFDerivAt_id w).sub_const w₀
    have hq_diff : HasFDerivAt (fun y ↦ q_w y t) (∑ j ∈ s, b j t • φ j) w := by
      simpa [q_w] using (HasFDerivAt.sum fun j (_ : j ∈ s) ↦
        ((φ j).hasFDerivAt.comp w hsub).const_smul (b j t)).const_add (qd t)
    have hv_diff : HasFDerivAt (fun y ↦ deriv (q_w y) t) (∑ j ∈ s, deriv (b j) t • φ j) w := by
      have hd : HasFDerivAt (fun y ↦ deriv qd t + ∑ j ∈ s, deriv (b j) t • φ j (y - w₀))
          (∑ j ∈ s, deriv (b j) t • φ j) w := by
        simpa using (HasFDerivAt.sum fun j (_ : j ∈ s) ↦
          ((φ j).hasFDerivAt.comp w hsub).const_smul (deriv (b j) t)).const_add (deriv qd t)
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ hq_d y t)
    refine ((hL.differentiable one_ne_zero _).hasFDerivAt.comp w
      (hq_diff.prodMk hv_diff)).congr_fderiv ?_
    ext u; dsimp only [A]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, sum_apply,
      smul_apply, add_apply]
    rw [fderiv_prod_split (hL.differentiable one_ne_zero _) _ _]
    simp only [map_sum, map_smul, smul_eq_mul, ← Finset.sum_add_distrib]
  have hres := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := volume) (a := 0) (b := dt) (u := univ) (f := K) (x₀ := w₀) Filter.univ_mem
    (hL.continuous.comp (hq_cont.prodMk hv_cont)).continuousOn
    (fun t _ w _ ↦ (hdiff t w).differentiableAt.differentiableWithinAt)
    (hA_cont.continuousOn.congr fun wt _ ↦ (hdiff wt.2 wt.1).fderiv)
  have hact : (fun w ↦ ∫ t in (0 : ℝ)..dt, K w t) =
      fun w ↦ autonomousAction L (fun t ↦ qd t + ∑ j ∈ s, b j t • φ j (w - w₀)) 0 dt := by
    ext w; rw [autonomousAction_def]
  rw [hact] at hres; refine hres.congr_fderiv (intervalIntegral.integral_congr fun t _ ↦ ?_)
  have hq0 : q_w w₀ = qd := by ext r; simp [q_w]
  rw [(hdiff t w₀).fderiv]; simp [A, hq0]

/-- Fréchet derivative of `autonomousAction` on `0..dt` along a single `C¹` scalar basis function
`δb`. -/
theorem hasFDerivAt_autonomousAction_along {L : E × E → ℝ} (hL : ContDiff ℝ 1 L) (dt : ℝ)
    {qd : ℝ → E} (hqd : ContDiff ℝ 1 qd) {δb : ℝ → ℝ} (hδb : ContDiff ℝ 1 δb) (w₀ : E) :
    HasFDerivAt (fun w : E ↦ autonomousAction L (fun t ↦ qd t + δb t • (w - w₀)) 0 dt)
      (∫ t in (0 : ℝ)..dt, δb t • fderiv ℝ (fun x ↦ L (x, deriv qd t)) (qd t) +
        deriv δb t • fderiv ℝ (fun v ↦ L (qd t, v)) (deriv qd t)) w₀ := by
  simpa [ContinuousLinearMap.comp_id] using hasFDerivAt_autonomousAction_sum hL dt hqd {()}
    (fun _ ↦ δb) (fun _ _ ↦ hδb) (fun _ ↦ ContinuousLinearMap.id ℝ E) w₀

/-- Directional first variation of `autonomousAction` on `0..dt` along a finite linear combination
of `C¹` scalar basis functions. -/
theorem hasDerivAt_autonomousAction_basis_sum {L : E × E → ℝ} (hL : ContDiff ℝ 1 L)
    (dt : ℝ) {qd : ℝ → E} (hqd : ContDiff ℝ 1 qd) {ι : Type*} (s : Finset ι) (b : ι → ℝ → ℝ)
    (hb : ∀ j ∈ s, ContDiff ℝ 1 (b j)) (δ : ι → E) :
    HasDerivAt (fun ε : ℝ ↦ autonomousAction L (fun t ↦ qd t + ε • ∑ j ∈ s, b j t • δ j) 0 dt)
      (∑ j ∈ s, (∫ t in (0 : ℝ)..dt, b j t • fderiv ℝ (fun x ↦ L (x, deriv qd t)) (qd t) +
        deriv (b j) t • fderiv ℝ (fun v ↦ L (qd t, v)) (deriv qd t)) (δ j)) 0 := by
  let φ (j : ι) : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (δ j)
  have hf := (hasFDerivAt_autonomousAction_sum hL dt hqd s b hb φ 0).hasDerivAt
  have hfn : (fun w : ℝ ↦ autonomousAction L (fun t ↦ qd t + ∑ j ∈ s, b j t • φ j (w - 0)) 0 dt) =
      fun ε : ℝ ↦ autonomousAction L (fun t ↦ qd t + ε • ∑ j ∈ s, b j t • δ j) 0 dt := by
    ext ε; congr 1; ext t; simp only [φ, sub_zero, smulRight_apply, id_apply, Finset.smul_sum]
    exact congrArg (qd t + ·) (Finset.sum_congr rfl fun j _ ↦ smul_comm (b j t) ε (δ j))
  rw [hfn] at hf; refine hf.congr_deriv ?_
  have hi (j : ι) (hj : j ∈ s) : IntervalIntegrable (fun t ↦
      b j t • (fderiv ℝ (fun x ↦ L (x, deriv qd t)) (qd t)).comp (φ j) +
      deriv (b j) t • (fderiv ℝ (fun v ↦ L (qd t, v)) (deriv qd t)).comp (φ j)) volume 0 dt :=
    (((hb j hj).continuous.smul (((compL ℝ ℝ E ℝ).flip (φ j)).continuous.comp
      (cont_fderiv_L_jet hL hqd.continuous (hqd.continuous_deriv le_rfl) false))).add
      (((hb j hj).continuous_deriv le_rfl).smul (((compL ℝ ℝ E ℝ).flip (φ j)).continuous.comp
        (cont_fderiv_L_jet hL hqd.continuous (hqd.continuous_deriv le_rfl)
          true)))).intervalIntegrable 0 dt
  rw [intervalIntegral.integral_finsetSum hi, sum_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hcomm := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm (hi j hj)).symm
  simp only [ContinuousLinearMap.apply_apply] at hcomm
  rw [hcomm, eval_integral_basis_clm hL dt hqd (hb j hj) (δ j)]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp [φ]

private theorem partial_fderiv_oneStepDiscreteAction_basis {L : E × E → ℝ} (hL : ContDiff ℝ 1 L)
    (dt : ℝ) (q₀ v₀ q₁ v₁ : E) (i : Fin 4) (g : E → ℝ)
    (hg : g = match i with
      | 0 => fun w ↦ oneStepDiscreteAction L dt w v₀ q₁ v₁
      | 1 => fun w ↦ oneStepDiscreteAction L dt q₀ w q₁ v₁
      | 2 => fun w ↦ oneStepDiscreteAction L dt q₀ v₀ w v₁
      | 3 => fun w ↦ oneStepDiscreteAction L dt q₀ v₀ q₁ w)
    (w₀ : E) (hw₀ : w₀ = (![q₀, v₀, q₁, v₁] : Fin 4 → E) i) :
    HasFDerivAt g (∫ t in (0 : ℝ)..dt,
      hermiteBasis4 dt i t • fderiv ℝ (fun x ↦ L (x, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t))
        (panelCubicHermite dt q₀ v₀ q₁ v₁ t) +
      deriv (hermiteBasis4 dt i) t • fderiv ℝ (fun v ↦ L (panelCubicHermite dt q₀ v₀ q₁ v₁ t, v))
        (deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)) w₀ := by
  let qd := panelCubicHermite dt q₀ v₀ q₁ v₁
  have hres := hasFDerivAt_autonomousAction_along hL dt
    ((contDiff_panelCubicHermite dt q₀ v₀ q₁ v₁).of_le le_top) (contDiff_hermiteBasis4 i dt) w₀
  have hg_eq : g = fun w ↦
      autonomousAction L (fun t ↦ qd t + hermiteBasis4 dt i t • (w - w₀)) 0 dt := by
    ext w; fin_cases i <;> rw [hg] <;> dsimp only [oneStepDiscreteAction, qd, hermiteBasis4] <;>
      congr 1 <;> refine funext fun t ↦ ?_ <;> simp [panelCubicHermite_def, hw₀, smul_sub] <;> abel
  rw [← hg_eq] at hres; exact hres

theorem fderiv_oneStepDiscreteAction_v0 {L : E × E → ℝ} (hL : ContDiff ℝ 1 L) (dt : ℝ)
    (q₀ v₀ q₁ v₁ : E) : fderiv ℝ (fun w₀ ↦ oneStepDiscreteAction L dt q₀ w₀ q₁ v₁) v₀ =
      ∫ t in (0 : ℝ)..dt, cubicHermiteN2 dt t •
          fderiv ℝ (fun x ↦ L (x, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t))
            (panelCubicHermite dt q₀ v₀ q₁ v₁ t) +
        deriv (cubicHermiteN2 dt) t •
          fderiv ℝ (fun v ↦ L (panelCubicHermite dt q₀ v₀ q₁ v₁ t, v))
            (deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t) :=
  (partial_fderiv_oneStepDiscreteAction_basis hL dt q₀ v₀ q₁ v₁ 1 _ rfl v₀ rfl).fderiv

theorem fderiv_oneStepDiscreteAction_v1 {L : E × E → ℝ} (hL : ContDiff ℝ 1 L) (dt : ℝ)
    (q₀ v₀ q₁ v₁ : E) : fderiv ℝ (fun w₁ ↦ oneStepDiscreteAction L dt q₀ v₀ q₁ w₁) v₁ =
      ∫ t in (0 : ℝ)..dt, cubicHermiteN4 dt t •
          fderiv ℝ (fun x ↦ L (x, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t))
            (panelCubicHermite dt q₀ v₀ q₁ v₁ t) +
        deriv (cubicHermiteN4 dt) t •
          fderiv ℝ (fun v ↦ L (panelCubicHermite dt q₀ v₀ q₁ v₁ t, v))
            (deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t) :=
  (partial_fderiv_oneStepDiscreteAction_basis hL dt q₀ v₀ q₁ v₁ 3 _ rfl v₁ rfl).fderiv

theorem deriv_oneStepDiscreteAction_v0 {L : ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L) (dt : ℝ)
    (q₀ v₀ q₁ v₁ : ℝ) : deriv (fun w₀ ↦ oneStepDiscreteAction L dt q₀ w₀ q₁ v₁) v₀ =
      ∫ t in (0 : ℝ)..dt, cubicHermiteN2 dt t *
          deriv (fun x ↦ L (x, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t))
            (panelCubicHermite dt q₀ v₀ q₁ v₁ t) +
        deriv (cubicHermiteN2 dt) t *
          deriv (fun v ↦ L (panelCubicHermite dt q₀ v₀ q₁ v₁ t, v))
            (deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t) := by
  rw [← fderiv_apply_one_eq_deriv, fderiv_oneStepDiscreteAction_v0 hL dt q₀ v₀ q₁ v₁,
    eval_integral_basis_clm hL dt ((contDiff_panelCubicHermite dt q₀ v₀ q₁ v₁).of_le le_top)
      (contDiff_hermiteBasis4 1 dt) 1]
  simp_rw [fderiv_apply_one_eq_deriv]

theorem deriv_oneStepDiscreteAction_v1 {L : ℝ × ℝ → ℝ} (hL : ContDiff ℝ 1 L) (dt : ℝ)
    (q₀ v₀ q₁ v₁ : ℝ) : deriv (fun w₁ ↦ oneStepDiscreteAction L dt q₀ v₀ q₁ w₁) v₁ =
      ∫ t in (0 : ℝ)..dt, cubicHermiteN4 dt t *
          deriv (fun x ↦ L (x, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t))
            (panelCubicHermite dt q₀ v₀ q₁ v₁ t) +
        deriv (cubicHermiteN4 dt) t *
          deriv (fun v ↦ L (panelCubicHermite dt q₀ v₀ q₁ v₁ t, v))
            (deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t) := by
  rw [← fderiv_apply_one_eq_deriv, fderiv_oneStepDiscreteAction_v1 hL dt q₀ v₀ q₁ v₁,
    eval_integral_basis_clm hL dt ((contDiff_panelCubicHermite dt q₀ v₀ q₁ v₁).of_le le_top)
      (contDiff_hermiteBasis4 3 dt) 1]
  simp_rw [fderiv_apply_one_eq_deriv]

/-- Joint four-endpoint first variation of `oneStepDiscreteAction`. -/
theorem hasDerivAt_oneStepDiscreteAction {L : E × E → ℝ} (hL : ContDiff ℝ 1 L) (dt : ℝ)
    (q₀ v₀ q₁ v₁ δq₀ δv₀ δq₁ δv₁ : E) :
    HasDerivAt (fun ε : ℝ ↦
        oneStepDiscreteAction L dt (q₀ + ε • δq₀) (v₀ + ε • δv₀) (q₁ + ε • δq₁) (v₁ + ε • δv₁))
      (fderiv ℝ (fun x₀ ↦ oneStepDiscreteAction L dt x₀ v₀ q₁ v₁) q₀ δq₀ +
        fderiv ℝ (fun w₀ ↦ oneStepDiscreteAction L dt q₀ w₀ q₁ v₁) v₀ δv₀ +
        fderiv ℝ (fun x₁ ↦ oneStepDiscreteAction L dt q₀ v₀ x₁ v₁) q₁ δq₁ +
        fderiv ℝ (fun w₁ ↦ oneStepDiscreteAction L dt q₀ v₀ q₁ w₁) v₁ δv₁) 0 := by
  let δ : Fin 4 → E := ![δq₀, δv₀, δq₁, δv₁]
  have hsum := hasDerivAt_autonomousAction_basis_sum hL dt
    ((contDiff_panelCubicHermite dt q₀ v₀ q₁ v₁).of_le le_top) Finset.univ (hermiteBasis4 dt)
    (fun i _ ↦ contDiff_hermiteBasis4 i dt) δ
  have hact : (fun ε : ℝ ↦ autonomousAction L (fun t ↦
        panelCubicHermite dt q₀ v₀ q₁ v₁ t + ε • ∑ j : Fin 4, hermiteBasis4 dt j t • δ j) 0 dt) =
      fun ε ↦ oneStepDiscreteAction L dt
        (q₀ + ε • δq₀) (v₀ + ε • δv₀) (q₁ + ε • δq₁) (v₁ + ε • δv₁) := by
    ext ε; dsimp only [oneStepDiscreteAction]; congr 1; refine funext fun t ↦ ?_
    simp [Fin.sum_univ_four, hermiteBasis4, δ, panelCubicHermite_def, smul_add]; module
  rw [hact] at hsum; refine hsum.congr_deriv ?_
  rw [(partial_fderiv_oneStepDiscreteAction_basis hL dt q₀ v₀ q₁ v₁ 0 _ rfl q₀ rfl).fderiv,
    (partial_fderiv_oneStepDiscreteAction_basis hL dt q₀ v₀ q₁ v₁ 1 _ rfl v₀ rfl).fderiv,
    (partial_fderiv_oneStepDiscreteAction_basis hL dt q₀ v₀ q₁ v₁ 2 _ rfl q₁ rfl).fderiv,
    (partial_fderiv_oneStepDiscreteAction_basis hL dt q₀ v₀ q₁ v₁ 3 _ rfl v₁ rfl).fderiv,
    Fin.sum_univ_four]; simp [δ, add_assoc]

/-- Coupled one-step cubic Hermite variational velocity-variation equations. -/
@[expose] def IsOneStepVariationalStep (L : E × E → ℝ) (fL : E × E → E) (dt : ℝ)
    (q₀ v₀ q₁ v₁ : E) : Prop :=
  fderiv ℝ (fun w₀ ↦ oneStepDiscreteAction L dt q₀ w₀ q₁ v₁) v₀ +
      innerSL ℝ (oneStepVelForceMinus fL dt q₀ v₀ q₁ v₁) = 0 ∧
    fderiv ℝ (fun w₁ ↦ oneStepDiscreteAction L dt q₀ v₀ q₁ w₁) v₁ +
      innerSL ℝ (oneStepVelForcePlus fL dt q₀ v₀ q₁ v₁) = 0
@[simp, grind =] theorem isOneStepVariationalStep_iff {L : E × E → ℝ} {fL : E × E → E} {dt : ℝ}
    {q₀ v₀ q₁ v₁ : E} : IsOneStepVariationalStep L fL dt q₀ v₀ q₁ v₁ ↔
      fderiv ℝ (fun w₀ ↦ oneStepDiscreteAction L dt q₀ w₀ q₁ v₁) v₀ +
          innerSL ℝ (oneStepVelForceMinus fL dt q₀ v₀ q₁ v₁) = 0 ∧
        fderiv ℝ (fun w₁ ↦ oneStepDiscreteAction L dt q₀ v₀ q₁ w₁) v₁ +
          innerSL ℝ (oneStepVelForcePlus fL dt q₀ v₀ q₁ v₁) = 0 := Iff.rfl
@[grind =] theorem isOneStepVariationalStep_zero_force {L : E × E → ℝ} {dt : ℝ}
    {q₀ v₀ q₁ v₁ : E} : IsOneStepVariationalStep L 0 dt q₀ v₀ q₁ v₁ ↔
      fderiv ℝ (fun w₀ ↦ oneStepDiscreteAction L dt q₀ w₀ q₁ v₁) v₀ = 0 ∧
        fderiv ℝ (fun w₁ ↦ oneStepDiscreteAction L dt q₀ v₀ q₁ w₁) v₁ = 0 := by
  simp [isOneStepVariationalStep_iff]

/-- One-step discrete Lagrange–d'Alembert Principle (`↔`): fixed-endpoint velocity stationarity
with virtual work holds iff `IsOneStepVariationalStep`. -/
theorem oneStepLagrangeDAlembert_iff_isOneStepVariationalStep {L : E × E → ℝ}
    (hL : ContDiff ℝ 1 L) (fL : E × E → E) (dt : ℝ) (q₀ v₀ q₁ v₁ : E) :
    (∀ δv₀ δv₁ : E,
      deriv (fun ε : ℝ ↦ oneStepDiscreteAction L dt q₀ (v₀ + ε • δv₀) q₁ (v₁ + ε • δv₁)) 0 +
        ⟪oneStepVelForceMinus fL dt q₀ v₀ q₁ v₁, δv₀⟫_ℝ +
        ⟪oneStepVelForcePlus fL dt q₀ v₀ q₁ v₁, δv₁⟫_ℝ = 0) ↔
      IsOneStepVariationalStep L fL dt q₀ v₀ q₁ v₁ := by
  have hvar (δv₀ δv₁ : E) :
      deriv (fun ε : ℝ ↦ oneStepDiscreteAction L dt q₀ (v₀ + ε • δv₀) q₁ (v₁ + ε • δv₁)) 0 =
        fderiv ℝ (fun w₀ ↦ oneStepDiscreteAction L dt q₀ w₀ q₁ v₁) v₀ δv₀ +
        fderiv ℝ (fun w₁ ↦ oneStepDiscreteAction L dt q₀ v₀ q₁ w₁) v₁ δv₁ := by
    simpa only [smul_zero, add_zero, map_zero, zero_add] using
      (hasDerivAt_oneStepDiscreteAction hL dt q₀ v₀ q₁ v₁ 0 δv₀ 0 δv₁).deriv
  rw [isOneStepVariationalStep_iff]; constructor
  · intro h; refine ⟨ContinuousLinearMap.ext fun δv₀ ↦ ?_, ContinuousLinearMap.ext fun δv₁ ↦ ?_⟩
    · have h0 := h δv₀ 0; rw [hvar δv₀ 0, map_zero, inner_zero_right] at h0
      simpa [add_apply, innerSL_apply_apply] using h0
    · have h1 := h 0 δv₁; rw [hvar 0 δv₁, map_zero, inner_zero_right] at h1
      simpa [add_apply, innerSL_apply_apply] using h1
  · rintro ⟨h0, h1⟩ δv₀ δv₁
    have ha := DFunLike.congr_fun h0 δv₀; have hb := DFunLike.congr_fun h1 δv₁
    simp only [add_apply, innerSL_apply_apply, zero_apply] at ha hb; rw [hvar δv₀ δv₁]; linarith
end VirtualWorkAndVariations

section ScalarAndTrajectory
/-- Scalar `ℝ` specialization of the coupled one-step variational equations. -/
@[expose] def IsScalarOneStepVariationalStep (L fL : ℝ × ℝ → ℝ) (dt q₀ v₀ q₁ v₁ : ℝ) : Prop :=
  deriv (fun w₀ ↦ oneStepDiscreteAction L dt q₀ w₀ q₁ v₁) v₀ +
      oneStepVelForceMinus fL dt q₀ v₀ q₁ v₁ = 0 ∧
    deriv (fun w₁ ↦ oneStepDiscreteAction L dt q₀ v₀ q₁ w₁) v₁ +
      oneStepVelForcePlus fL dt q₀ v₀ q₁ v₁ = 0
@[simp, grind =] theorem isScalarOneStepVariationalStep_iff {L fL : ℝ × ℝ → ℝ}
    {dt q₀ v₀ q₁ v₁ : ℝ} : IsScalarOneStepVariationalStep L fL dt q₀ v₀ q₁ v₁ ↔
      deriv (fun w₀ ↦ oneStepDiscreteAction L dt q₀ w₀ q₁ v₁) v₀ +
          oneStepVelForceMinus fL dt q₀ v₀ q₁ v₁ = 0 ∧
        deriv (fun w₁ ↦ oneStepDiscreteAction L dt q₀ v₀ q₁ w₁) v₁ +
          oneStepVelForcePlus fL dt q₀ v₀ q₁ v₁ = 0 := Iff.rfl
@[grind =] theorem isScalarOneStepVariationalStep_zero_force {L : ℝ × ℝ → ℝ}
    {dt q₀ v₀ q₁ v₁ : ℝ} : IsScalarOneStepVariationalStep L 0 dt q₀ v₀ q₁ v₁ ↔
      deriv (fun w₀ ↦ oneStepDiscreteAction L dt q₀ w₀ q₁ v₁) v₀ = 0 ∧
        deriv (fun w₁ ↦ oneStepDiscreteAction L dt q₀ v₀ q₁ w₁) v₁ = 0 := by
  simp [isScalarOneStepVariationalStep_iff]

theorem isOneStepVariationalStep_real_iff_scalar (L fL : ℝ × ℝ → ℝ) (dt q₀ v₀ q₁ v₁ : ℝ) :
    IsOneStepVariationalStep L fL dt q₀ v₀ q₁ v₁ ↔
      IsScalarOneStepVariationalStep L fL dt q₀ v₀ q₁ v₁ := by
  rw [isOneStepVariationalStep_iff, isScalarOneStepVariationalStep_iff]; constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by simpa [fderiv_apply_one_eq_deriv, innerSL_apply_apply] using DFunLike.congr_fun h0 1,
      by simpa [fderiv_apply_one_eq_deriv, innerSL_apply_apply] using DFunLike.congr_fun h1 1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨ContinuousLinearMap.ext_ring
        (by simpa [fderiv_apply_one_eq_deriv, innerSL_apply_apply] using h0),
      ContinuousLinearMap.ext_ring
        (by simpa [fderiv_apply_one_eq_deriv, innerSL_apply_apply] using h1)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Multi-step trajectory predicate requiring every panel `k < N` to satisfy
`IsOneStepVariationalStep`. -/
@[expose] def IsOneStepVariationalTrajectory (L : E × E → ℝ) (fL : E × E → E) (dt : ℝ) (N : ℕ)
    (q v : ℕ → E) : Prop :=
  ∀ k < N, IsOneStepVariationalStep L fL dt (q k) (v k) (q (k + 1)) (v (k + 1))
@[simp, grind =] theorem isOneStepVariationalTrajectory_iff {L : E × E → ℝ} {fL : E × E → E}
    {dt : ℝ} {N : ℕ} {q v : ℕ → E} : IsOneStepVariationalTrajectory L fL dt N q v ↔
      ∀ k < N, IsOneStepVariationalStep L fL dt (q k) (v k) (q (k + 1)) (v (k + 1)) := Iff.rfl

theorem contDiffOn_uniformHermiteSpline_of_variational {L : E × E → ℝ} {fL : E × E → E}
    {dt : ℝ} (hdt : 0 < dt) {N : ℕ} (hN : 1 ≤ N) (t₀ : ℝ) {q v : ℕ → E}
    (h : IsOneStepVariationalTrajectory L fL dt N q v) :
    let Q := uniformHermiteSpline N t₀ dt q v; let S := Icc t₀ (t₀ + (N : ℝ) * dt)
    ContDiffOn ℝ 1 Q S ∧ (∀ k ≤ N, Q (t₀ + (k : ℝ) * dt) = q k) ∧
      (∀ k ≤ N, derivWithin Q S (t₀ + (k : ℝ) * dt) = v k) ∧
      ∀ k < N, IsOneStepVariationalStep L fL dt
        (Q (t₀ + (k : ℝ) * dt)) (derivWithin Q S (t₀ + (k : ℝ) * dt))
        (Q (t₀ + ((k + 1 : ℕ) : ℝ) * dt)) (derivWithin Q S (t₀ + ((k + 1 : ℕ) : ℝ) * dt)) := by
  have hq (k : ℕ) (hk : k ≤ N) := uniformHermiteSpline_node hN hk t₀ hdt q v
  have hv (k : ℕ) (hk : k ≤ N) := derivWithin_uniformHermiteSpline_node hN hk t₀ hdt q v
  refine ⟨contDiffOn_uniformHermiteSpline N t₀ hdt q v, hq, hv, fun k hk ↦ ?_⟩
  rw [hq k (by omega), hv k (by omega), hq (k + 1) (by omega), hv (k + 1) (by omega)]; exact h k hk
end ScalarAndTrajectory
end OneStepVariational

/-! ### 3. One-Step Petrov–Galerkin Methods (Subsection 3.3) -/

section OneStepGalerkin
section GalerkinDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- One-step cubic Hermite Petrov–Galerkin weighted-residual equations against $P_0, P_1$. -/
@[expose] def IsOneStepGalerkinStep (Meq : E → E → E → E) (dt : ℝ) (q₀ v₀ q₁ v₁ : E) : Prop :=
  (∫ t in (0 : ℝ)..dt, Meq (panelCubicHermite dt q₀ v₀ q₁ v₁ t)
      (deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)
      (iteratedDeriv 2 (panelCubicHermite dt q₀ v₀ q₁ v₁) t)) = 0 ∧
    (∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) • Meq (panelCubicHermite dt q₀ v₀ q₁ v₁ t)
      (deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)
      (iteratedDeriv 2 (panelCubicHermite dt q₀ v₀ q₁ v₁) t)) = 0
@[simp, grind =] theorem isOneStepGalerkinStep_iff {Meq : E → E → E → E} {dt : ℝ}
    {q₀ v₀ q₁ v₁ : E} : IsOneStepGalerkinStep Meq dt q₀ v₀ q₁ v₁ ↔
      (∫ t in (0 : ℝ)..dt, Meq (panelCubicHermite dt q₀ v₀ q₁ v₁ t)
          (deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)
          (iteratedDeriv 2 (panelCubicHermite dt q₀ v₀ q₁ v₁) t)) = 0 ∧
        (∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) • Meq (panelCubicHermite dt q₀ v₀ q₁ v₁ t)
          (deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)
          (iteratedDeriv 2 (panelCubicHermite dt q₀ v₀ q₁ v₁) t)) = 0 := Iff.rfl

theorem isOneStepGalerkinStep_iff_shiftedLegendre (Meq : E → E → E → E) {dt : ℝ} (hdt : dt ≠ 0)
    (q₀ v₀ q₁ v₁ : E) : IsOneStepGalerkinStep Meq dt q₀ v₀ q₁ v₁ ↔
      let R : ℝ → E := fun t ↦ Meq (panelCubicHermite dt q₀ v₀ q₁ v₁ t)
        (deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)
        (iteratedDeriv 2 (panelCubicHermite dt q₀ v₀ q₁ v₁) t)
      subintervalPairing R (intervalShiftedLegendre 0 dt) 0 dt = 0 ∧
        subintervalPairing R (intervalShiftedLegendre 1 dt) 0 dt = 0 := by
  simp only [isOneStepGalerkinStep_iff, subintervalPairing_def, intervalShiftedLegendre_zero,
    intervalShiftedLegendre_one hdt, one_smul]

/-- Scalar `ℝ` specialization of `IsOneStepGalerkinStep`. -/
@[expose] def IsScalarOneStepGalerkinStep (Meq : ℝ → ℝ → ℝ → ℝ) (dt q₀ v₀ q₁ v₁ : ℝ) : Prop :=
  IsOneStepGalerkinStep Meq dt q₀ v₀ q₁ v₁
@[simp, grind =] theorem isScalarOneStepGalerkinStep_iff {Meq : ℝ → ℝ → ℝ → ℝ}
    {dt q₀ v₀ q₁ v₁ : ℝ} : IsScalarOneStepGalerkinStep Meq dt q₀ v₀ q₁ v₁ ↔
      (∫ t in (0 : ℝ)..dt, Meq (panelCubicHermite dt q₀ v₀ q₁ v₁ t)
          (deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)
          (iteratedDeriv 2 (panelCubicHermite dt q₀ v₀ q₁ v₁) t)) = 0 ∧
        (∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) * Meq (panelCubicHermite dt q₀ v₀ q₁ v₁ t)
          (deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)
          (iteratedDeriv 2 (panelCubicHermite dt q₀ v₀ q₁ v₁) t)) = 0 := by
  simp [IsScalarOneStepGalerkinStep, isOneStepGalerkinStep_iff, smul_eq_mul]
theorem isOneStepGalerkinStep_real_iff_scalar (Meq : ℝ → ℝ → ℝ → ℝ) (dt q₀ v₀ q₁ v₁ : ℝ) :
    IsOneStepGalerkinStep Meq dt q₀ v₀ q₁ v₁ ↔
      IsScalarOneStepGalerkinStep Meq dt q₀ v₀ q₁ v₁ := Iff.rfl

/-- Multi-step trajectory predicate requiring every panel `k < N` to satisfy
`IsOneStepGalerkinStep`. -/
@[expose] def IsOneStepGalerkinTrajectory (Meq : E → E → E → E) (dt : ℝ) (N : ℕ)
    (q v : ℕ → E) : Prop :=
  ∀ k < N, IsOneStepGalerkinStep Meq dt (q k) (v k) (q (k + 1)) (v (k + 1))
@[simp, grind =] theorem isOneStepGalerkinTrajectory_iff {Meq : E → E → E → E} {dt : ℝ} {N : ℕ}
    {q v : ℕ → E} : IsOneStepGalerkinTrajectory Meq dt N q v ↔
      ∀ k < N, IsOneStepGalerkinStep Meq dt (q k) (v k) (q (k + 1)) (v (k + 1)) := Iff.rfl

theorem contDiffOn_uniformHermiteSpline_of_galerkin {Meq : E → E → E → E} {dt : ℝ} (hdt : 0 < dt)
    {N : ℕ} (hN : 1 ≤ N) (t₀ : ℝ) {q v : ℕ → E} (h : IsOneStepGalerkinTrajectory Meq dt N q v) :
    let Q := uniformHermiteSpline N t₀ dt q v; let S := Icc t₀ (t₀ + (N : ℝ) * dt)
    ContDiffOn ℝ 1 Q S ∧ (∀ k ≤ N, Q (t₀ + (k : ℝ) * dt) = q k) ∧
      (∀ k ≤ N, derivWithin Q S (t₀ + (k : ℝ) * dt) = v k) ∧
      ∀ k < N, IsOneStepGalerkinStep Meq dt
        (Q (t₀ + (k : ℝ) * dt)) (derivWithin Q S (t₀ + (k : ℝ) * dt))
        (Q (t₀ + ((k + 1 : ℕ) : ℝ) * dt)) (derivWithin Q S (t₀ + ((k + 1 : ℕ) : ℝ) * dt)) := by
  have hq (k : ℕ) (hk : k ≤ N) := uniformHermiteSpline_node hN hk t₀ hdt q v
  have hv (k : ℕ) (hk : k ≤ N) := derivWithin_uniformHermiteSpline_node hN hk t₀ hdt q v
  refine ⟨contDiffOn_uniformHermiteSpline N t₀ hdt q v, hq, hv, fun k hk ↦ ?_⟩
  rw [hq k (by omega), hv k (by omega), hq (k + 1) (by omega), hv (k + 1) (by omega)]; exact h k hk
end GalerkinDefs

section NonVacuityBenchmark
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- Non-vacuity exactness benchmark: exact parabolic motion under constant force `F` (`m ≠ 0`,
`dt ≠ 0`) simultaneously satisfies `IsOneStepVariationalStep` and `IsOneStepGalerkinStep`. -/
theorem constantForce_parabola_solves_variational_and_galerkin {m dt : ℝ} (hm : m ≠ 0)
    (hdt : dt ≠ 0) (q₀ v₀ F : E) :
    let L : E × E → ℝ := fun qv ↦ (1 / 2 : ℝ) * m * ⟪qv.2, qv.2⟫_ℝ
    let fL : E × E → E := fun _ ↦ F; let Meq : E → E → E → E := fun _ _ q'' ↦ m • q'' - F
    let a : E := (1 / m) • F; let q₁ : E := q₀ + dt • v₀ + (dt ^ 2 / 2) • a
    let v₁ : E := v₀ + dt • a
    IsOneStepVariationalStep L fL dt q₀ v₀ q₁ v₁ ∧ IsOneStepGalerkinStep Meq dt q₀ v₀ q₁ v₁ := by
  intro L fL Meq a q₁ v₁
  have hqd (t : ℝ) : panelCubicHermite dt q₀ v₀ q₁ v₁ t = q₀ + t • v₀ + (t ^ 2 / 2) • a := by
    have h1 : q₀ = (cubicHermiteN1 dt t + cubicHermiteN3 dt t) • q₀ := by
      rw [cubicHermiteN1_add_cubicHermiteN3 hdt, one_smul]
    have h2 : t • v₀ = (cubicHermiteN2 dt t + dt * cubicHermiteN3 dt t + cubicHermiteN4 dt t) •
        v₀ := congrArg (· • v₀) (by
      simp only [cubicHermiteN2_def, cubicHermiteN3_def, cubicHermiteN4_def]
      field_simp [hdt]; ring)
    have h3 : (t ^ 2 / 2) • a = ((dt ^ 2 / 2) * cubicHermiteN3 dt t + dt * cubicHermiteN4 dt t) •
        a := congrArg (· • a) (by
      simp only [cubicHermiteN3_def, cubicHermiteN4_def]; field_simp [hdt]; ring)
    conv_rhs => rw [h1, h2, h3]
    rw [panelCubicHermite_def]; dsimp only [q₁, v₁]; module
  have hqd' (t : ℝ) : deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t = v₀ + t • a := by
    rw [funext hqd]
    have hlin : HasDerivAt (fun s : ℝ ↦ q₀ + s • v₀) v₀ t := by
      simpa using ((hasDerivAt_id' t).smul_const v₀).const_add q₀
    exact (hlin.add ((((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)).smul_const a)).deriv
  have hqd'' (t : ℝ) : iteratedDeriv 2 (panelCubicHermite dt q₀ v₀ q₁ v₁) t = a := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hqd']
    simpa using (((hasDerivAt_id' t).smul_const a).const_add v₀).deriv
  have hL_c1 : ContDiff ℝ 1 L :=
    (contDiff_const.mul (contDiff_snd.inner ℝ contDiff_snd)).of_le le_top
  have hf_x (t : ℝ) (x : E) :
      fderiv ℝ (fun y ↦ L (y, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)) x = 0 :=
    (hasFDerivAt_const (L (x, deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)) x).fderiv
  have hf_v (x v : E) : fderiv ℝ (fun w ↦ L (x, w)) v = m • innerSL ℝ v := by
    refine ((((hasFDerivAt_id (𝕜 := ℝ) v).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) v)).const_mul
      ((1 / 2 : ℝ) * m)).congr_fderiv ?_).fderiv
    ext u; simp [real_inner_comm v u]; ring
  have hN_int : ∫ t in (0 : ℝ)..dt, cubicHermiteN2 dt t = dt ^ 2 / 12 ∧
      ∫ t in (0 : ℝ)..dt, cubicHermiteN4 dt t = -dt ^ 2 / 12 :=
    ⟨by simpa [panelCubicHermite_def] using integral_panelCubicHermite (E := ℝ) hdt 0 1 0 0,
     by simpa [panelCubicHermite_def, neg_div] using
       integral_panelCubicHermite (E := ℝ) hdt (0 : ℝ) 0 0 1⟩
  have hftc_van (N : ℝ → ℝ) (hN1 : ContDiff ℝ 1 N) (h0 : N 0 = 0) (hdt0 : N dt = 0) :
      ∫ t in (0 : ℝ)..dt, deriv N t = 0 ∧
        ∫ t in (0 : ℝ)..dt, deriv N t * t = -∫ t in (0 : ℝ)..dt, N t := by
    have hd1 : ∀ t ∈ uIcc (0 : ℝ) dt, HasDerivAt N (deriv N t) t := fun t _ ↦
      (hN1.differentiable one_ne_zero t).hasDerivAt
    have hd2 : ∀ t ∈ uIcc (0 : ℝ) dt, HasDerivAt (fun s ↦ N s * s) (deriv N t * t + N t) t :=
      fun t ht ↦ ((hd1 t ht).fun_mul (hasDerivAt_id' t)).congr_deriv (by ring)
    have hi1 : IntervalIntegrable (fun y ↦ deriv N y * y) volume 0 dt :=
      ((hN1.continuous_deriv le_rfl).mul continuous_id').intervalIntegrable 0 dt
    have hi2 : IntervalIntegrable N volume 0 dt := hN1.continuous.intervalIntegrable 0 dt
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
      ((hN1.continuous_deriv le_rfl).intervalIntegrable 0 dt)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hi1.add hi2)
    rw [h0, hdt0, sub_zero] at h1; simp only [hdt0, h0, zero_mul, sub_self] at h2
    rw [intervalIntegral.integral_add hi1 hi2] at h2; exact ⟨h1, eq_neg_of_add_eq_zero_left h2⟩
  have h2_van := hftc_van _ (contDiff_hermiteBasis4 1 dt) (cubicHermiteN2_zero hdt)
    (cubicHermiteN2_self hdt)
  have h4_van := hftc_van _ (contDiff_hermiteBasis4 3 dt) (cubicHermiteN4_zero hdt)
    (cubicHermiteN4_self hdt)
  refine ⟨?_, ?_⟩
  · rw [isOneStepVariationalStep_iff, fderiv_oneStepDiscreteAction_v0 hL_c1,
      fderiv_oneStepDiscreteAction_v1 hL_c1, oneStepVelForceMinus_def, oneStepVelForcePlus_def]
    simp_rw [hf_x, smul_zero, zero_add, hf_v, hqd', fL]
    have hterm (N : ℝ → ℝ) (hNc : Continuous (deriv N)) :
        (∫ t in (0 : ℝ)..dt, deriv N t • (m • innerSL ℝ (v₀ + t • a))) =
          (∫ t in (0 : ℝ)..dt, deriv N t) • (m • innerSL ℝ v₀) +
            (∫ t in (0 : ℝ)..dt, deriv N t * t) • (m • innerSL ℝ a) := by
      have hfn : (fun t ↦ deriv N t • (m • innerSL ℝ (v₀ + t • a))) =
          fun t ↦ deriv N t • (m • innerSL ℝ v₀) + (deriv N t * t) • (m • innerSL ℝ a) := by
        ext t w; simp only [add_apply, smul_apply, map_add, map_smul, innerSL_apply_apply,
          smul_eq_mul]; ring
      rw [hfn, intervalIntegral.integral_add (f := fun t ↦ deriv N t • (m • innerSL ℝ v₀))
          (g := fun t ↦ (deriv N t * t) • (m • innerSL ℝ a))
          ((hNc.smul continuous_const).intervalIntegrable 0 dt)
          (((hNc.mul continuous_id).smul continuous_const).intervalIntegrable 0 dt),
        intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
    rw [hterm _ ((contDiff_hermiteBasis4 1 dt).continuous_deriv le_rfl),
      hterm _ ((contDiff_hermiteBasis4 3 dt).continuous_deriv le_rfl),
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
      h2_van.1, h2_van.2, hN_int.1, h4_van.1, h4_van.2, hN_int.2]
    constructor <;> ext w <;> simp only [add_apply, zero_smul, zero_add, smul_apply,
      innerSL_apply_apply, smul_eq_mul, zero_apply, a, real_inner_smul_left] <;>
      field_simp [hm] <;> ring
  · rw [isOneStepGalerkinStep_iff]
    have hzero (t : ℝ) : Meq (panelCubicHermite dt q₀ v₀ q₁ v₁ t)
        (deriv (panelCubicHermite dt q₀ v₀ q₁ v₁) t)
        (iteratedDeriv 2 (panelCubicHermite dt q₀ v₀ q₁ v₁) t) = 0 := by
      dsimp only [Meq, a]; rw [hqd'' t, smul_smul, mul_one_div_cancel hm, one_smul, sub_self]
    simp [hzero]
end NonVacuityBenchmark
end OneStepGalerkin


end Papers.arxiv_2201_07327
