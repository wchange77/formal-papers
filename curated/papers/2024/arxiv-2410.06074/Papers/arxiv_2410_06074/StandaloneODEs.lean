module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Dingling Yao, Adeel Pervez, Dan
   Alistarh, Francesco Locatello, "Scalable Mechanistic Neural Networks for Differential
   Equations and Machine Learning", arXiv:2410.06074 (v1), https://arxiv.org/abs/2410.06074v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Standalone Validation ODEs and Polynomial Taylor Smoothness

Closed-form solutions, derivative identities, initial-value verifications, ODE satisfaction,
and benchmark specializations for the six linear ODE initial-value problems used in standalone
validation, together with exact forward and backward Taylor smoothness identities for
polynomials of degree at most `R` and the inverse property of homogeneous Taylor transition
blocks.

## Main declarations

- `rcCircuitSol`, `rcCircuitSol_ode`, `rcCircuitSol_benchmark`: RC-circuit charging capacitor
- `popGrowthSol`, `popGrowthSol_ode`, `popGrowthSol_benchmark`: exponential population growth
- `langDeathSol`, `langDeathSol_ode`, `langDeathSol_benchmark`: two-language death model
- `harmonicUndampedSol`, `harmonicUndampedSol_ode`, `harmonicUndampedSol_benchmark`:
  undamped harmonic oscillator
- `harmonicDampedSol`, `harmonicDampedSol_ode`, `harmonicDampedSol_benchmark`:
  damped harmonic oscillator
- `thirdOrderOdesSol`, `thirdOrderOdesSol_ode`, `thirdOrderOdesSol_benchmark`:
  third-order linear ODE
- `poly_forward_smoothness`, `poly_backward_smoothness`: exact Taylor smoothness for
  polynomials of degree at most `R`
- `taylorStepMatrix`, `polyJet`, `taylorStepMatrix_mul_neg`,
  `taylorStepMatrix_mulVec_polyJet`: homogeneous Taylor transition matrices and matrix-vector
  jet evolution

## Source correspondence

Formalizes `arXiv:2410.06074v1`:
- Section 3.1, forward and backward Taylor smoothness constraints
- Appendix A.1, homogeneous Taylor smoothness matrix blocks
- Appendix B.1, standalone validation ODEs

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_06074

open Polynomial
open scoped Nat Matrix

private noncomputable def dampedWave (a w p q t : ℝ) : ℝ :=
  Real.exp (a * t) * (p * Real.cos (w * t) + q * Real.sin (w * t))

private lemma hasDerivAt_dampedWave (a w p q t : ℝ) :
    HasDerivAt (dampedWave a w p q)
      (dampedWave a w (a * p + w * q) (a * q - w * p) t) t := by
  have hexp : HasDerivAt (fun x ↦ Real.exp (a * x)) (Real.exp (a * t) * a) t := by
    simpa [mul_comm, mul_one] using ((hasDerivAt_id t).const_mul a).exp
  have hcos : HasDerivAt (fun x ↦ Real.cos (w * x)) (-Real.sin (w * t) * w) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul w).cos
  have hsin : HasDerivAt (fun x ↦ Real.sin (w * x)) (Real.cos (w * t) * w) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul w).sin
  refine (hexp.mul ((hcos.const_mul p).add (hsin.const_mul q))).congr_deriv ?_
  simp only [dampedWave, Pi.add_apply]
  ring

private lemma deriv_dampedWave (a w p q : ℝ) :
    deriv (dampedWave a w p q) = dampedWave a w (a * p + w * q) (a * q - w * p) :=
  funext fun t ↦ (hasDerivAt_dampedWave a w p q t).deriv

/-! ### 1. RC-circuit (charging capacitor) -/

/-- Closed-form solution of the RC-circuit charging capacitor linear ODE with parameters
`c₀`, `c₁`, `c₂` and initial value `u₀`. -/
noncomputable def rcCircuitSol (c₀ c₁ c₂ u₀ t : ℝ) : ℝ :=
  c₀ * c₁ + (u₀ - c₀ * c₁) * Real.exp (-t / (c₁ * c₂))

/-- Definition of `rcCircuitSol` as a function of time. -/
theorem rcCircuitSol_def :
    rcCircuitSol = fun c₀ c₁ c₂ u₀ t ↦
      c₀ * c₁ + (u₀ - c₀ * c₁) * Real.exp (-t / (c₁ * c₂)) := by
  ext c₀ c₁ c₂ u₀ t
  rw [rcCircuitSol]

@[simp]
theorem rcCircuitSol_apply (c₀ c₁ c₂ u₀ t : ℝ) :
    rcCircuitSol c₀ c₁ c₂ u₀ t =
      c₀ * c₁ + (u₀ - c₀ * c₁) * Real.exp (-t / (c₁ * c₂)) := by
  rw [rcCircuitSol]

/-- Initial condition `y(0) = u₀` for `rcCircuitSol`. -/
theorem rcCircuitSol_zero (c₀ c₁ c₂ u₀ : ℝ) : rcCircuitSol c₀ c₁ c₂ u₀ 0 = u₀ := by simp

/-- Pointwise derivative `HasDerivAt` of `rcCircuitSol`. -/
theorem hasDerivAt_rcCircuitSol (c₀ c₁ c₂ u₀ t : ℝ) :
    HasDerivAt (rcCircuitSol c₀ c₁ c₂ u₀)
      (-(u₀ - c₀ * c₁) / (c₁ * c₂) * Real.exp (-t / (c₁ * c₂))) t := by
  have hlin : HasDerivAt (fun x ↦ -x / (c₁ * c₂)) (-1 / (c₁ * c₂)) t := by
    simpa using (hasDerivAt_id t).neg.div_const (c₁ * c₂)
  rw [rcCircuitSol_def]
  refine ((hlin.exp.const_mul (u₀ - c₀ * c₁)).const_add (c₀ * c₁)).congr_deriv ?_
  ring

/-- Derivative formula for `rcCircuitSol`. -/
theorem deriv_rcCircuitSol (c₀ c₁ c₂ u₀ t : ℝ) :
    deriv (rcCircuitSol c₀ c₁ c₂ u₀) t =
      -(u₀ - c₀ * c₁) / (c₁ * c₂) * Real.exp (-t / (c₁ * c₂)) :=
  (hasDerivAt_rcCircuitSol c₀ c₁ c₂ u₀ t).deriv

/-- For `c₁ ≠ 0` and `c₂ ≠ 0`, `rcCircuitSol c₀ c₁ c₂ u₀` solves `y / c₁ + c₂ * y' = c₀`. -/
theorem rcCircuitSol_ode {c₀ c₁ c₂ u₀ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (t : ℝ) :
    rcCircuitSol c₀ c₁ c₂ u₀ t / c₁ + c₂ * deriv (rcCircuitSol c₀ c₁ c₂ u₀) t = c₀ := by
  rw [deriv_rcCircuitSol, rcCircuitSol_apply]
  field_simp
  ring

/-- Benchmark specialization of `rcCircuitSol` at `(c₀, c₁, c₂, u₀) = (0.7, 1.2, 2.31, 10)`. -/
theorem rcCircuitSol_benchmark (t : ℝ) :
    rcCircuitSol 0.7 1.2 2.31 10 0 = 10 ∧
      rcCircuitSol 0.7 1.2 2.31 10 t / 1.2 +
        2.31 * deriv (rcCircuitSol 0.7 1.2 2.31 10) t = 0.7 :=
  ⟨rcCircuitSol_zero 0.7 1.2 2.31 10, rcCircuitSol_ode (by norm_num) (by norm_num) t⟩

/-! ### 2. Population growth (naive) -/

/-- Closed-form solution of the naive population growth ODE with rate `c₀` and initial value
`u₀`. -/
noncomputable def popGrowthSol (c₀ u₀ t : ℝ) : ℝ :=
  u₀ * Real.exp (c₀ * t)

/-- Definition of `popGrowthSol` as a function of time. -/
theorem popGrowthSol_def :
    popGrowthSol = fun c₀ u₀ t ↦ u₀ * Real.exp (c₀ * t) := by
  ext c₀ u₀ t
  rw [popGrowthSol]

@[simp]
theorem popGrowthSol_apply (c₀ u₀ t : ℝ) :
    popGrowthSol c₀ u₀ t = u₀ * Real.exp (c₀ * t) := by
  rw [popGrowthSol]

/-- Initial condition `y(0) = u₀` for `popGrowthSol`. -/
theorem popGrowthSol_zero (c₀ u₀ : ℝ) : popGrowthSol c₀ u₀ 0 = u₀ := by simp

/-- Pointwise derivative `HasDerivAt` of `popGrowthSol`. -/
theorem hasDerivAt_popGrowthSol (c₀ u₀ t : ℝ) :
    HasDerivAt (popGrowthSol c₀ u₀) (c₀ * popGrowthSol c₀ u₀ t) t := by
  have hlin : HasDerivAt (fun x ↦ c₀ * x) c₀ t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul c₀
  rw [popGrowthSol_def]
  refine (hlin.exp.const_mul u₀).congr_deriv ?_
  ring

/-- Derivative formula for `popGrowthSol`. -/
theorem deriv_popGrowthSol (c₀ u₀ t : ℝ) :
    deriv (popGrowthSol c₀ u₀) t = c₀ * popGrowthSol c₀ u₀ t :=
  (hasDerivAt_popGrowthSol c₀ u₀ t).deriv

/-- For all `c₀, u₀ : ℝ`, `popGrowthSol c₀ u₀` solves `c₀ * y - y' = 0`. -/
theorem popGrowthSol_ode (c₀ u₀ t : ℝ) :
    c₀ * popGrowthSol c₀ u₀ t - deriv (popGrowthSol c₀ u₀) t = 0 := by
  rw [deriv_popGrowthSol]
  ring

/-- Benchmark specialization of `popGrowthSol` at `(c₀, u₀) = (0.23, 4.78)`. -/
theorem popGrowthSol_benchmark (t : ℝ) :
    popGrowthSol 0.23 4.78 0 = 4.78 ∧
      0.23 * popGrowthSol 0.23 4.78 t - deriv (popGrowthSol 0.23 4.78) t = 0 :=
  ⟨popGrowthSol_zero 0.23 4.78, popGrowthSol_ode 0.23 4.78 t⟩

/-! ### 3. Language death model for two languages -/

/-- Closed-form solution of the two-language death linear ODE with parameters `c₀`, `c₁` and
initial value `u₀`. -/
noncomputable def langDeathSol (c₀ c₁ u₀ t : ℝ) : ℝ :=
  c₀ / (c₀ + c₁) - (c₀ / (c₀ + c₁) - u₀) * Real.exp (-(c₀ + c₁) * t)

/-- Definition of `langDeathSol` as a function of time. -/
theorem langDeathSol_def :
    langDeathSol = fun c₀ c₁ u₀ t ↦
      c₀ / (c₀ + c₁) - (c₀ / (c₀ + c₁) - u₀) * Real.exp (-(c₀ + c₁) * t) := by
  ext c₀ c₁ u₀ t
  rw [langDeathSol]

@[simp]
theorem langDeathSol_apply (c₀ c₁ u₀ t : ℝ) :
    langDeathSol c₀ c₁ u₀ t =
      c₀ / (c₀ + c₁) - (c₀ / (c₀ + c₁) - u₀) * Real.exp (-(c₀ + c₁) * t) := by
  rw [langDeathSol]

/-- Initial condition `y(0) = u₀` for `langDeathSol`. -/
theorem langDeathSol_zero (c₀ c₁ u₀ : ℝ) : langDeathSol c₀ c₁ u₀ 0 = u₀ := by simp

/-- Pointwise derivative `HasDerivAt` of `langDeathSol`. -/
theorem hasDerivAt_langDeathSol (c₀ c₁ u₀ t : ℝ) :
    HasDerivAt (langDeathSol c₀ c₁ u₀)
      ((c₀ + c₁) * (c₀ / (c₀ + c₁) - u₀) * Real.exp (-(c₀ + c₁) * t)) t := by
  have hlin : HasDerivAt (fun x ↦ -(c₀ + c₁) * x) (-(c₀ + c₁)) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (-(c₀ + c₁))
  rw [langDeathSol_def]
  refine ((hlin.exp.const_mul (c₀ / (c₀ + c₁) - u₀)).const_sub
    (c₀ / (c₀ + c₁))).congr_deriv ?_
  ring

/-- Derivative formula for `langDeathSol`. -/
theorem deriv_langDeathSol (c₀ c₁ u₀ t : ℝ) :
    deriv (langDeathSol c₀ c₁ u₀) t =
      (c₀ + c₁) * (c₀ / (c₀ + c₁) - u₀) * Real.exp (-(c₀ + c₁) * t) :=
  (hasDerivAt_langDeathSol c₀ c₁ u₀ t).deriv

/-- For `c₀ + c₁ ≠ 0`, `langDeathSol c₀ c₁ u₀` solves `(c₀ + c₁) * y + y' = c₀`. -/
theorem langDeathSol_ode {c₀ c₁ u₀ : ℝ} (hc : c₀ + c₁ ≠ 0) (t : ℝ) :
    (c₀ + c₁) * langDeathSol c₀ c₁ u₀ t + deriv (langDeathSol c₀ c₁ u₀) t = c₀ := by
  rw [deriv_langDeathSol, langDeathSol_apply]
  field_simp
  ring

/-- Benchmark specialization of `langDeathSol` at `(c₀, c₁, u₀) = (0.32, 0.28, 0.14)`. -/
theorem langDeathSol_benchmark (t : ℝ) :
    langDeathSol 0.32 0.28 0.14 0 = 0.14 ∧
      (0.32 + 0.28) * langDeathSol 0.32 0.28 0.14 t +
        deriv (langDeathSol 0.32 0.28 0.14) t = 0.32 :=
  ⟨langDeathSol_zero 0.32 0.28 0.14, langDeathSol_ode (by norm_num) t⟩

/-! ### 4. Harmonic oscillator without damping -/

/-- Closed-form solution of the undamped harmonic oscillator ODE with stiffness `c₀` and
initial conditions `u₀ = y(0)` and `u₁ = y'(0)`. -/
noncomputable def harmonicUndampedSol (c₀ u₀ u₁ t : ℝ) : ℝ :=
  u₀ * Real.cos (t * Real.sqrt c₀) + (u₁ / Real.sqrt c₀) * Real.sin (t * Real.sqrt c₀)

/-- Definition of `harmonicUndampedSol` as a function of time. -/
theorem harmonicUndampedSol_def :
    harmonicUndampedSol = fun c₀ u₀ u₁ t ↦
      u₀ * Real.cos (t * Real.sqrt c₀) +
        (u₁ / Real.sqrt c₀) * Real.sin (t * Real.sqrt c₀) := by
  ext c₀ u₀ u₁ t
  rw [harmonicUndampedSol]

@[simp]
theorem harmonicUndampedSol_apply (c₀ u₀ u₁ t : ℝ) :
    harmonicUndampedSol c₀ u₀ u₁ t =
      u₀ * Real.cos (t * Real.sqrt c₀) +
        (u₁ / Real.sqrt c₀) * Real.sin (t * Real.sqrt c₀) := by
  rw [harmonicUndampedSol]

/-- Initial value `y(0) = u₀` for `harmonicUndampedSol`. -/
theorem harmonicUndampedSol_zero (c₀ u₀ u₁ : ℝ) :
    harmonicUndampedSol c₀ u₀ u₁ 0 = u₀ := by simp

/-- Pointwise first derivative `HasDerivAt` of `harmonicUndampedSol` for `0 < c₀`. -/
theorem hasDerivAt_harmonicUndampedSol {c₀ : ℝ} (hc₀ : 0 < c₀) (u₀ u₁ t : ℝ) :
    HasDerivAt (harmonicUndampedSol c₀ u₀ u₁)
      (-u₀ * Real.sqrt c₀ * Real.sin (t * Real.sqrt c₀) +
        u₁ * Real.cos (t * Real.sqrt c₀)) t := by
  have hsqrt : Real.sqrt c₀ ≠ 0 := (Real.sqrt_pos.mpr hc₀).ne'
  have harg : HasDerivAt (fun x ↦ x * Real.sqrt c₀) (Real.sqrt c₀) t := by
    simpa [one_mul] using (hasDerivAt_id t).mul_const (Real.sqrt c₀)
  rw [harmonicUndampedSol_def]
  refine ((harg.cos.const_mul u₀).add (harg.sin.const_mul (u₁ / Real.sqrt c₀))).congr_deriv ?_
  field_simp

/-- First derivative function of `harmonicUndampedSol` for `0 < c₀`. -/
theorem deriv_harmonicUndampedSol {c₀ : ℝ} (hc₀ : 0 < c₀) (u₀ u₁ : ℝ) :
    deriv (harmonicUndampedSol c₀ u₀ u₁) = fun t ↦
      -u₀ * Real.sqrt c₀ * Real.sin (t * Real.sqrt c₀) + u₁ * Real.cos (t * Real.sqrt c₀) :=
  funext fun t ↦ (hasDerivAt_harmonicUndampedSol hc₀ u₀ u₁ t).deriv

/-- Initial velocity `y'(0) = u₁` for `harmonicUndampedSol` when `0 < c₀`. -/
theorem deriv_harmonicUndampedSol_zero {c₀ : ℝ} (hc₀ : 0 < c₀) (u₀ u₁ : ℝ) :
    deriv (harmonicUndampedSol c₀ u₀ u₁) 0 = u₁ := by
  rw [deriv_harmonicUndampedSol hc₀]
  simp

/-- Pointwise second derivative `HasDerivAt` of `deriv (harmonicUndampedSol c₀ u₀ u₁)` for
`0 < c₀`. -/
theorem hasDerivAt_deriv_harmonicUndampedSol {c₀ : ℝ} (hc₀ : 0 < c₀) (u₀ u₁ t : ℝ) :
    HasDerivAt (deriv (harmonicUndampedSol c₀ u₀ u₁))
      (-c₀ * harmonicUndampedSol c₀ u₀ u₁ t) t := by
  rw [deriv_harmonicUndampedSol hc₀]
  have hsqrt_ne : Real.sqrt c₀ ≠ 0 := (Real.sqrt_pos.mpr hc₀).ne'
  have hsqrt_sq : Real.sqrt c₀ * Real.sqrt c₀ = c₀ := Real.mul_self_sqrt hc₀.le
  have harg : HasDerivAt (fun x ↦ x * Real.sqrt c₀) (Real.sqrt c₀) t := by
    simpa [one_mul] using (hasDerivAt_id t).mul_const (Real.sqrt c₀)
  refine ((harg.sin.const_mul (-u₀ * Real.sqrt c₀)).add
    (harg.cos.const_mul u₁)).congr_deriv ?_
  calc
    ((-u₀ * Real.sqrt c₀) * (Real.cos (t * Real.sqrt c₀) * Real.sqrt c₀) +
        u₁ * (-Real.sin (t * Real.sqrt c₀) * Real.sqrt c₀))
      = -(Real.sqrt c₀ * Real.sqrt c₀) * u₀ * Real.cos (t * Real.sqrt c₀) -
          ((Real.sqrt c₀ * Real.sqrt c₀) * (u₁ / Real.sqrt c₀)) *
            Real.sin (t * Real.sqrt c₀) := by
        field_simp
        ring
    _ = -c₀ * harmonicUndampedSol c₀ u₀ u₁ t := by
        rw [hsqrt_sq, harmonicUndampedSol_apply]
        ring

/-- For `0 < c₀`, `harmonicUndampedSol c₀ u₀ u₁` solves `c₀ * y + y'' = 0`. -/
theorem harmonicUndampedSol_ode {c₀ : ℝ} (hc₀ : 0 < c₀) (u₀ u₁ t : ℝ) :
    c₀ * harmonicUndampedSol c₀ u₀ u₁ t +
      deriv (deriv (harmonicUndampedSol c₀ u₀ u₁)) t = 0 := by
  rw [(hasDerivAt_deriv_harmonicUndampedSol hc₀ u₀ u₁ t).deriv]
  ring

/-- Benchmark specialization of `harmonicUndampedSol` at `(c₀, u₀, u₁) = (2.1, 0.4, -0.03)`. -/
theorem harmonicUndampedSol_benchmark (t : ℝ) :
    harmonicUndampedSol 2.1 0.4 (-0.03) 0 = 0.4 ∧
      deriv (harmonicUndampedSol 2.1 0.4 (-0.03)) 0 = -0.03 ∧
      2.1 * harmonicUndampedSol 2.1 0.4 (-0.03) t +
        deriv (deriv (harmonicUndampedSol 2.1 0.4 (-0.03))) t = 0 :=
  ⟨harmonicUndampedSol_zero 2.1 0.4 (-0.03),
    deriv_harmonicUndampedSol_zero (by norm_num) 0.4 (-0.03),
    harmonicUndampedSol_ode (by norm_num) 0.4 (-0.03) t⟩

/-! ### 5. Harmonic oscillator with damping -/

/-- Closed-form solution of the underdamped harmonic oscillator ODE with stiffness `c₀`,
damping `c₁`, and initial conditions `u₀ = y(0)` and `u₁ = y'(0)`. -/
noncomputable def harmonicDampedSol (c₀ c₁ u₀ u₁ t : ℝ) : ℝ :=
  Real.exp (-(c₁ / 2) * t) *
    (u₀ * Real.cos (t / 2 * Real.sqrt (4 * c₀ - c₁ ^ 2)) +
      ((c₁ * u₀ + 2 * u₁) / Real.sqrt (4 * c₀ - c₁ ^ 2)) *
        Real.sin (t / 2 * Real.sqrt (4 * c₀ - c₁ ^ 2)))

/-- Definition of `harmonicDampedSol` as a function of time. -/
theorem harmonicDampedSol_def :
    harmonicDampedSol = fun c₀ c₁ u₀ u₁ t ↦
      Real.exp (-(c₁ / 2) * t) *
        (u₀ * Real.cos (t / 2 * Real.sqrt (4 * c₀ - c₁ ^ 2)) +
          ((c₁ * u₀ + 2 * u₁) / Real.sqrt (4 * c₀ - c₁ ^ 2)) *
            Real.sin (t / 2 * Real.sqrt (4 * c₀ - c₁ ^ 2))) := by
  ext c₀ c₁ u₀ u₁ t
  rw [harmonicDampedSol]

@[simp]
theorem harmonicDampedSol_apply (c₀ c₁ u₀ u₁ t : ℝ) :
    harmonicDampedSol c₀ c₁ u₀ u₁ t =
      Real.exp (-(c₁ / 2) * t) *
        (u₀ * Real.cos (t / 2 * Real.sqrt (4 * c₀ - c₁ ^ 2)) +
          ((c₁ * u₀ + 2 * u₁) / Real.sqrt (4 * c₀ - c₁ ^ 2)) *
            Real.sin (t / 2 * Real.sqrt (4 * c₀ - c₁ ^ 2))) := by
  rw [harmonicDampedSol]

private lemma harmonicDampedSol_eq_dampedWave (c₀ c₁ u₀ u₁ : ℝ) :
    harmonicDampedSol c₀ c₁ u₀ u₁ =
      dampedWave (-(c₁ / 2)) (Real.sqrt (4 * c₀ - c₁ ^ 2) / 2) u₀
        ((c₁ * u₀ + 2 * u₁) / Real.sqrt (4 * c₀ - c₁ ^ 2)) := by
  ext t
  simp only [harmonicDampedSol_apply, dampedWave]
  rw [show t / 2 * Real.sqrt (4 * c₀ - c₁ ^ 2) =
    Real.sqrt (4 * c₀ - c₁ ^ 2) / 2 * t by ring]

/-- Initial value `y(0) = u₀` for `harmonicDampedSol`. -/
theorem harmonicDampedSol_zero (c₀ c₁ u₀ u₁ : ℝ) :
    harmonicDampedSol c₀ c₁ u₀ u₁ 0 = u₀ := by simp

/-- Pointwise first derivative `HasDerivAt` of `harmonicDampedSol` under `c₁ ^ 2 < 4 * c₀`. -/
theorem hasDerivAt_harmonicDampedSol {c₀ c₁ : ℝ} (hc : c₁ ^ 2 < 4 * c₀) (u₀ u₁ t : ℝ) :
    HasDerivAt (harmonicDampedSol c₀ c₁ u₀ u₁)
      (Real.exp (-(c₁ / 2) * t) *
        (u₁ * Real.cos (t / 2 * Real.sqrt (4 * c₀ - c₁ ^ 2)) -
          ((2 * c₀ * u₀ + c₁ * u₁) / Real.sqrt (4 * c₀ - c₁ ^ 2)) *
            Real.sin (t / 2 * Real.sqrt (4 * c₀ - c₁ ^ 2)))) t := by
  have hdisc : 0 < 4 * c₀ - c₁ ^ 2 := sub_pos.mpr hc
  have hsqrt_ne : Real.sqrt (4 * c₀ - c₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hdisc).ne'
  have hsqrt_sq : Real.sqrt (4 * c₀ - c₁ ^ 2) * Real.sqrt (4 * c₀ - c₁ ^ 2) = 4 * c₀ - c₁ ^ 2 :=
    Real.mul_self_sqrt hdisc.le
  rw [harmonicDampedSol_eq_dampedWave]
  refine (hasDerivAt_dampedWave (-(c₁ / 2)) (Real.sqrt (4 * c₀ - c₁ ^ 2) / 2) u₀
    ((c₁ * u₀ + 2 * u₁) / Real.sqrt (4 * c₀ - c₁ ^ 2)) t).congr_deriv ?_
  simp only [dampedWave]
  rw [show Real.sqrt (4 * c₀ - c₁ ^ 2) / 2 * t =
    t / 2 * Real.sqrt (4 * c₀ - c₁ ^ 2) by ring]
  have hc1 : -(c₁ / 2) * u₀ + Real.sqrt (4 * c₀ - c₁ ^ 2) / 2 *
      ((c₁ * u₀ + 2 * u₁) / Real.sqrt (4 * c₀ - c₁ ^ 2)) = u₁ := by
    field_simp; ring
  have hc2 : -(c₁ / 2) * ((c₁ * u₀ + 2 * u₁) / Real.sqrt (4 * c₀ - c₁ ^ 2)) -
      Real.sqrt (4 * c₀ - c₁ ^ 2) / 2 * u₀ =
      -((2 * c₀ * u₀ + c₁ * u₁) / Real.sqrt (4 * c₀ - c₁ ^ 2)) := by
    field_simp; linear_combination -u₀ * hsqrt_sq
  rw [hc1, hc2]
  ring

/-- Initial velocity `y'(0) = u₁` for `harmonicDampedSol` under `c₁ ^ 2 < 4 * c₀`. -/
theorem deriv_harmonicDampedSol_zero {c₀ c₁ : ℝ} (hc : c₁ ^ 2 < 4 * c₀) (u₀ u₁ : ℝ) :
    deriv (harmonicDampedSol c₀ c₁ u₀ u₁) 0 = u₁ := by
  rw [(hasDerivAt_harmonicDampedSol hc u₀ u₁ 0).deriv]
  simp

/-- Pointwise second derivative `HasDerivAt` of `deriv (harmonicDampedSol c₀ c₁ u₀ u₁)` under
`c₁ ^ 2 < 4 * c₀`. -/
theorem hasDerivAt_deriv_harmonicDampedSol {c₀ c₁ : ℝ} (hc : c₁ ^ 2 < 4 * c₀)
    (u₀ u₁ t : ℝ) :
    HasDerivAt (deriv (harmonicDampedSol c₀ c₁ u₀ u₁))
      (-c₀ * harmonicDampedSol c₀ c₁ u₀ u₁ t -
        c₁ * deriv (harmonicDampedSol c₀ c₁ u₀ u₁) t) t := by
  have hdisc : 0 < 4 * c₀ - c₁ ^ 2 := sub_pos.mpr hc
  have hsqrt_sq : Real.sqrt (4 * c₀ - c₁ ^ 2) * Real.sqrt (4 * c₀ - c₁ ^ 2) = 4 * c₀ - c₁ ^ 2 :=
    Real.mul_self_sqrt hdisc.le
  let a : ℝ := -(c₁ / 2)
  let w : ℝ := Real.sqrt (4 * c₀ - c₁ ^ 2) / 2
  let p : ℝ := u₀
  let q : ℝ := (c₁ * u₀ + 2 * u₁) / Real.sqrt (4 * c₀ - c₁ ^ 2)
  have hsol : harmonicDampedSol c₀ c₁ u₀ u₁ = dampedWave a w p q :=
    harmonicDampedSol_eq_dampedWave c₀ c₁ u₀ u₁
  have hder1 : deriv (harmonicDampedSol c₀ c₁ u₀ u₁) =
      dampedWave a w (a * p + w * q) (a * q - w * p) := by
    rw [hsol, deriv_dampedWave]
  rw [hder1]
  refine (hasDerivAt_dampedWave a w (a * p + w * q) (a * q - w * p) t).congr_deriv ?_
  rw [hsol]
  simp only [dampedWave]
  have haw : a ^ 2 + w ^ 2 = c₀ := by
    dsimp [a, w]; linear_combination (1 / 4 : ℝ) * hsqrt_sq
  have hp2 : a * (a * p + w * q) + w * (a * q - w * p) =
      -c₀ * p - c₁ * (a * p + w * q) := by
    dsimp [a]; linear_combination -p * haw
  have hq2 : a * (a * q - w * p) - w * (a * p + w * q) =
      -c₀ * q - c₁ * (a * q - w * p) := by
    dsimp [a]; linear_combination -q * haw
  rw [hp2, hq2]
  ring

/-- For `c₁ ^ 2 < 4 * c₀`, `harmonicDampedSol c₀ c₁ u₀ u₁` solves
`c₀ * y + c₁ * y' + y'' = 0`. -/
theorem harmonicDampedSol_ode {c₀ c₁ : ℝ} (hc : c₁ ^ 2 < 4 * c₀) (u₀ u₁ t : ℝ) :
    c₀ * harmonicDampedSol c₀ c₁ u₀ u₁ t +
      c₁ * deriv (harmonicDampedSol c₀ c₁ u₀ u₁) t +
      deriv (deriv (harmonicDampedSol c₀ c₁ u₀ u₁)) t = 0 := by
  rw [(hasDerivAt_deriv_harmonicDampedSol hc u₀ u₁ t).deriv]
  ring

/-- Benchmark specialization of `harmonicDampedSol` at
`(c₀, c₁, u₀, u₁) = (4.5, 0.43, 0.12, 0.043)`. -/
theorem harmonicDampedSol_benchmark (t : ℝ) :
    harmonicDampedSol 4.5 0.43 0.12 0.043 0 = 0.12 ∧
      deriv (harmonicDampedSol 4.5 0.43 0.12 0.043) 0 = 0.043 ∧
      4.5 * harmonicDampedSol 4.5 0.43 0.12 0.043 t +
        0.43 * deriv (harmonicDampedSol 4.5 0.43 0.12 0.043) t +
        deriv (deriv (harmonicDampedSol 4.5 0.43 0.12 0.043)) t = 0 :=
  ⟨harmonicDampedSol_zero 4.5 0.43 0.12 0.043,
    deriv_harmonicDampedSol_zero (by norm_num) 0.12 0.043,
    harmonicDampedSol_ode (by norm_num) 0.12 0.043 t⟩

/-! ### 6. Additional third-order ODE -/

/-- Closed-form solution of the third-order linear ODE `y' + y'' + y''' = 0` with initial
conditions `u₀ = y(0)`, `u₁ = y'(0)`, and `u₂ = y''(0)`. -/
noncomputable def thirdOrderOdesSol (u₀ u₁ u₂ t : ℝ) : ℝ :=
  u₀ + u₁ + u₂ +
    Real.exp (-t / 2) *
      (-(u₁ + u₂) * Real.cos (Real.sqrt 3 / 2 * t) +
        (Real.sqrt 3 / 3 * (u₁ - u₂)) * Real.sin (Real.sqrt 3 / 2 * t))

/-- Definition of `thirdOrderOdesSol` as a function of time. -/
theorem thirdOrderOdesSol_def :
    thirdOrderOdesSol = fun u₀ u₁ u₂ t ↦
      u₀ + u₁ + u₂ +
        Real.exp (-t / 2) *
          (-(u₁ + u₂) * Real.cos (Real.sqrt 3 / 2 * t) +
            (Real.sqrt 3 / 3 * (u₁ - u₂)) * Real.sin (Real.sqrt 3 / 2 * t)) := by
  ext u₀ u₁ u₂ t
  rw [thirdOrderOdesSol]

@[simp]
theorem thirdOrderOdesSol_apply (u₀ u₁ u₂ t : ℝ) :
    thirdOrderOdesSol u₀ u₁ u₂ t =
      u₀ + u₁ + u₂ +
        Real.exp (-t / 2) *
          (-(u₁ + u₂) * Real.cos (Real.sqrt 3 / 2 * t) +
            (Real.sqrt 3 / 3 * (u₁ - u₂)) * Real.sin (Real.sqrt 3 / 2 * t)) := by
  rw [thirdOrderOdesSol]

private lemma thirdOrderOdesSol_eq_add_dampedWave (u₀ u₁ u₂ : ℝ) :
    thirdOrderOdesSol u₀ u₁ u₂ = fun t ↦
      (u₀ + u₁ + u₂) +
        dampedWave (-(1 / 2)) (Real.sqrt 3 / 2) (-(u₁ + u₂))
          (Real.sqrt 3 / 3 * (u₁ - u₂)) t := by
  ext t
  simp only [thirdOrderOdesSol_apply, dampedWave, show -t / 2 = -(1 / 2) * t by ring]

private lemma sqrt3_mul_self : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

/-- Initial value `y(0) = u₀` for `thirdOrderOdesSol`. -/
theorem thirdOrderOdesSol_zero (u₀ u₁ u₂ : ℝ) :
    thirdOrderOdesSol u₀ u₁ u₂ 0 = u₀ := by simp

/-- Pointwise first derivative `HasDerivAt` of `thirdOrderOdesSol`. -/
theorem hasDerivAt_thirdOrderOdesSol (u₀ u₁ u₂ t : ℝ) :
    HasDerivAt (thirdOrderOdesSol u₀ u₁ u₂)
      (Real.exp (-t / 2) *
        (u₁ * Real.cos (Real.sqrt 3 / 2 * t) +
          (Real.sqrt 3 / 3 * (u₁ + 2 * u₂)) * Real.sin (Real.sqrt 3 / 2 * t))) t := by
  rw [thirdOrderOdesSol_eq_add_dampedWave]
  refine ((hasDerivAt_dampedWave (-(1 / 2)) (Real.sqrt 3 / 2) (-(u₁ + u₂))
    (Real.sqrt 3 / 3 * (u₁ - u₂)) t).const_add (u₀ + u₁ + u₂)).congr_deriv ?_
  simp only [dampedWave, show -(1 / 2 : ℝ) * t = -t / 2 by ring]
  have hp1 : -(1 / 2 : ℝ) * -(u₁ + u₂) +
      Real.sqrt 3 / 2 * (Real.sqrt 3 / 3 * (u₁ - u₂)) = u₁ := by
    linear_combination (1 / 6 : ℝ) * (u₁ - u₂) * sqrt3_mul_self
  have hq1 : -(1 / 2 : ℝ) * (Real.sqrt 3 / 3 * (u₁ - u₂)) -
      Real.sqrt 3 / 2 * -(u₁ + u₂) = Real.sqrt 3 / 3 * (u₁ + 2 * u₂) := by ring
  rw [hp1, hq1]

private lemma deriv_thirdOrderOdesSol_eq_dampedWave (u₀ u₁ u₂ : ℝ) :
    deriv (thirdOrderOdesSol u₀ u₁ u₂) =
      dampedWave (-(1 / 2)) (Real.sqrt 3 / 2) u₁ (Real.sqrt 3 / 3 * (u₁ + 2 * u₂)) := by
  ext t
  rw [(hasDerivAt_thirdOrderOdesSol u₀ u₁ u₂ t).deriv]
  simp only [dampedWave, show -t / 2 = -(1 / 2) * t by ring]

/-- Initial velocity `y'(0) = u₁` for `thirdOrderOdesSol`. -/
theorem deriv_thirdOrderOdesSol_zero (u₀ u₁ u₂ : ℝ) :
    deriv (thirdOrderOdesSol u₀ u₁ u₂) 0 = u₁ := by
  rw [(hasDerivAt_thirdOrderOdesSol u₀ u₁ u₂ 0).deriv]
  simp

/-- Pointwise second derivative `HasDerivAt` of `deriv (thirdOrderOdesSol u₀ u₁ u₂)`. -/
theorem hasDerivAt_deriv_thirdOrderOdesSol (u₀ u₁ u₂ t : ℝ) :
    HasDerivAt (deriv (thirdOrderOdesSol u₀ u₁ u₂))
      (Real.exp (-t / 2) *
        (u₂ * Real.cos (Real.sqrt 3 / 2 * t) -
          (Real.sqrt 3 / 3 * (2 * u₁ + u₂)) * Real.sin (Real.sqrt 3 / 2 * t))) t := by
  rw [deriv_thirdOrderOdesSol_eq_dampedWave]
  refine (hasDerivAt_dampedWave (-(1 / 2)) (Real.sqrt 3 / 2) u₁
    (Real.sqrt 3 / 3 * (u₁ + 2 * u₂)) t).congr_deriv ?_
  simp only [dampedWave, show -(1 / 2 : ℝ) * t = -t / 2 by ring]
  have hp2 : -(1 / 2 : ℝ) * u₁ +
      Real.sqrt 3 / 2 * (Real.sqrt 3 / 3 * (u₁ + 2 * u₂)) = u₂ := by
    linear_combination (1 / 6 : ℝ) * (u₁ + 2 * u₂) * sqrt3_mul_self
  have hq2 : -(1 / 2 : ℝ) * (Real.sqrt 3 / 3 * (u₁ + 2 * u₂)) -
      Real.sqrt 3 / 2 * u₁ = -(Real.sqrt 3 / 3 * (2 * u₁ + u₂)) := by ring
  rw [hp2, hq2]
  ring

private lemma deriv_deriv_thirdOrderOdesSol_eq_dampedWave (u₀ u₁ u₂ : ℝ) :
    deriv (deriv (thirdOrderOdesSol u₀ u₁ u₂)) =
      dampedWave (-(1 / 2)) (Real.sqrt 3 / 2) u₂ (-(Real.sqrt 3 / 3 * (2 * u₁ + u₂))) := by
  ext t
  rw [(hasDerivAt_deriv_thirdOrderOdesSol u₀ u₁ u₂ t).deriv]
  simp only [dampedWave, show -t / 2 = -(1 / 2) * t by ring]
  ring

/-- Initial second derivative `y''(0) = u₂` for `thirdOrderOdesSol`. -/
theorem deriv_deriv_thirdOrderOdesSol_zero (u₀ u₁ u₂ : ℝ) :
    deriv (deriv (thirdOrderOdesSol u₀ u₁ u₂)) 0 = u₂ := by
  rw [(hasDerivAt_deriv_thirdOrderOdesSol u₀ u₁ u₂ 0).deriv]
  simp

/-- Pointwise third derivative `HasDerivAt` of `deriv (deriv (thirdOrderOdesSol u₀ u₁ u₂))`. -/
theorem hasDerivAt_deriv_deriv_thirdOrderOdesSol (u₀ u₁ u₂ t : ℝ) :
    HasDerivAt (deriv (deriv (thirdOrderOdesSol u₀ u₁ u₂)))
      (-deriv (thirdOrderOdesSol u₀ u₁ u₂) t -
        deriv (deriv (thirdOrderOdesSol u₀ u₁ u₂)) t) t := by
  rw [deriv_deriv_thirdOrderOdesSol_eq_dampedWave]
  refine (hasDerivAt_dampedWave (-(1 / 2)) (Real.sqrt 3 / 2) u₂
    (-(Real.sqrt 3 / 3 * (2 * u₁ + u₂))) t).congr_deriv ?_
  rw [deriv_thirdOrderOdesSol_eq_dampedWave]
  simp only [dampedWave]
  have hp3 : -(1 / 2 : ℝ) * u₂ +
      Real.sqrt 3 / 2 * -(Real.sqrt 3 / 3 * (2 * u₁ + u₂)) = -(u₁ + u₂) := by
    linear_combination -(1 / 6 : ℝ) * (2 * u₁ + u₂) * sqrt3_mul_self
  have hq3 : -(1 / 2 : ℝ) * -(Real.sqrt 3 / 3 * (2 * u₁ + u₂)) -
      Real.sqrt 3 / 2 * u₂ = Real.sqrt 3 / 3 * (u₁ - u₂) := by ring
  rw [hp3, hq3]
  ring

/-- For all `u₀, u₁, u₂ : ℝ`, `thirdOrderOdesSol u₀ u₁ u₂` solves `y' + y'' + y''' = 0`. -/
theorem thirdOrderOdesSol_ode (u₀ u₁ u₂ t : ℝ) :
    deriv (thirdOrderOdesSol u₀ u₁ u₂) t +
      deriv (deriv (thirdOrderOdesSol u₀ u₁ u₂)) t +
      deriv (deriv (deriv (thirdOrderOdesSol u₀ u₁ u₂))) t = 0 := by
  rw [(hasDerivAt_deriv_deriv_thirdOrderOdesSol u₀ u₁ u₂ t).deriv]
  ring

/-- Benchmark specialization of `thirdOrderOdesSol` at `(u₀, u₁, u₂) = (0, -1, 1)`. -/
theorem thirdOrderOdesSol_benchmark (t : ℝ) :
    thirdOrderOdesSol 0 (-1) 1 0 = 0 ∧
      deriv (thirdOrderOdesSol 0 (-1) 1) 0 = -1 ∧
      deriv (deriv (thirdOrderOdesSol 0 (-1) 1)) 0 = 1 ∧
      deriv (thirdOrderOdesSol 0 (-1) 1) t +
        deriv (deriv (thirdOrderOdesSol 0 (-1) 1)) t +
        deriv (deriv (deriv (thirdOrderOdesSol 0 (-1) 1))) t = 0 :=
  ⟨thirdOrderOdesSol_zero 0 (-1) 1, deriv_thirdOrderOdesSol_zero 0 (-1) 1,
    deriv_deriv_thirdOrderOdesSol_zero 0 (-1) 1, thirdOrderOdesSol_ode 0 (-1) 1 t⟩

/-! ### 7. Exactness of Taylor Smoothness Constraints for Degree-`≤ R` Polynomials -/

private lemma iteratedDeriv_poly_eval (p : ℝ[X]) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x ↦ p.eval x) t = (Polynomial.derivative^[k] p).eval t := by
  induction k generalizing p with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hder : deriv (fun x ↦ p.eval x) = fun x ↦ p.derivative.eval x :=
      funext fun _ ↦ Polynomial.deriv p
    rw [hder, ih p.derivative, Function.iterate_succ_apply]

private lemma iteratedDeriv_poly_eval_eq_hasseDeriv (p : ℝ[X]) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x ↦ p.eval x) t =
      (k ! : ℝ) * (Polynomial.hasseDeriv k p).eval t := by
  rw [iteratedDeriv_poly_eval]
  have h := congrArg (fun f ↦ (f p).eval t) (Polynomial.factorial_smul_hasseDeriv (R := ℝ) k)
  rw [LinearMap.smul_apply, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast] at h
  exact h.symm

/-- Exact forward Taylor smoothness relation for any polynomial `p` with `p.natDegree ≤ R`
and any derivative order `r ≤ R`. -/
theorem poly_forward_smoothness {R : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ R)
    {r : ℕ} (hr : r ≤ R) (t s : ℝ) :
    iteratedDeriv r (fun x ↦ p.eval x) (t + s) =
      ∑ r' ∈ Finset.Icc r R,
        s ^ (r' - r) / ((r' - r)! : ℝ) * iteratedDeriv r' (fun x ↦ p.eval x) t := by
  rw [iteratedDeriv_poly_eval_eq_hasseDeriv, add_comm t s,
    ← Polynomial.taylor_eval t (Polynomial.hasseDeriv r p) s]
  have hdeg : ((Polynomial.hasseDeriv r p).taylor t).natDegree < R - r + 1 := by
    rw [Polynomial.natDegree_taylor]
    exact Nat.lt_succ_of_le
      ((Polynomial.natDegree_hasseDeriv_le p r).trans (Nat.sub_le_sub_right hp r))
  rw [Polynomial.eval_eq_sum_range' hdeg s, Finset.mul_sum]
  refine Finset.sum_bij (fun k _ ↦ r + k)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right r k, by
      have hk' := Finset.mem_range.mp hk; omega⟩)
    (fun _ _ _ _ h ↦ Nat.add_left_cancel h)
    (fun r' hr' ↦ ⟨r' - r, Finset.mem_range.mpr (by
      rcases Finset.mem_Icc.mp hr' with ⟨_, hr2⟩; omega), by
      rcases Finset.mem_Icc.mp hr' with ⟨hr1, _⟩; omega⟩)
    (fun k _ ↦ ?_)
  simp only [Nat.add_sub_cancel_left]
  rw [iteratedDeriv_poly_eval_eq_hasseDeriv, Polynomial.taylor_coeff,
    ← LinearMap.comp_apply (Polynomial.hasseDeriv k) (Polynomial.hasseDeriv r) p,
    Polynomial.hasseDeriv_comp, LinearMap.smul_apply, nsmul_eq_mul,
    Polynomial.eval_mul, Polynomial.eval_natCast]
  have hchoose : (r ! : ℝ) * (((k + r).choose k : ℕ) : ℝ) * (k ! : ℝ) = ((r + k)! : ℝ) := by
    exact_mod_cast (by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k r)
      rw [Nat.add_sub_cancel_left] at h
      calc
        r ! * (k + r).choose k * k ! = (k + r).choose k * k ! * r ! := by ring
        _ = (k + r)! := h
        _ = (r + k)! := by rw [add_comm])
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [add_comm r k]
  calc
    (r ! : ℝ) * (↑((k + r).choose k) * (Polynomial.hasseDeriv (k + r) p).eval t * s ^ k)
      = s ^ k * ((r ! : ℝ) * ↑((k + r).choose k)) *
          (Polynomial.hasseDeriv (k + r) p).eval t := by ring
    _ = s ^ k * (((k + r)! : ℝ) / (k ! : ℝ)) * (Polynomial.hasseDeriv (k + r) p).eval t := by
          congr 2
          rw [eq_div_iff hk_ne]
          calc
            (r ! : ℝ) * ↑((k + r).choose k) * (k ! : ℝ) = ((r + k)! : ℝ) := hchoose
            _ = ((k + r)! : ℝ) := by rw [add_comm]
    _ = s ^ k / (k ! : ℝ) * (((k + r)! : ℝ) * (Polynomial.hasseDeriv (k + r) p).eval t) := by
          ring

/-- Residual form of the forward Taylor smoothness equation for polynomials of degree at most
`R`. -/
theorem poly_forward_smoothness_residual {R : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ R)
    {r : ℕ} (hr : r ≤ R) (t s : ℝ) :
    iteratedDeriv r (fun x ↦ p.eval x) (t + s) -
      ∑ r' ∈ Finset.Icc r R,
        s ^ (r' - r) / ((r' - r)! : ℝ) * iteratedDeriv r' (fun x ↦ p.eval x) t = 0 :=
  sub_eq_zero.mpr (poly_forward_smoothness hp hr t s)

/-- Exact backward Taylor smoothness relation for any polynomial `p` with `p.natDegree ≤ R`
and any derivative order `r ≤ R`. -/
theorem poly_backward_smoothness {R : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ R)
    {r : ℕ} (hr : r ≤ R) (t s : ℝ) :
    iteratedDeriv r (fun x ↦ p.eval x) t =
      ∑ r' ∈ Finset.Icc r R,
        (-s) ^ (r' - r) / ((r' - r)! : ℝ) * iteratedDeriv r' (fun x ↦ p.eval x) (t + s) := by
  simpa [add_neg_cancel_right] using poly_forward_smoothness hp hr (t + s) (-s)

/-- Residual form of the backward Taylor smoothness equation for polynomials of degree at most
`R`. -/
theorem poly_backward_smoothness_residual {R : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ R)
    {r : ℕ} (hr : r ≤ R) (t s : ℝ) :
    iteratedDeriv r (fun x ↦ p.eval x) t -
      ∑ r' ∈ Finset.Icc r R,
        (-s) ^ (r' - r) / ((r' - r)! : ℝ) * iteratedDeriv r' (fun x ↦ p.eval x) (t + s) = 0 :=
  sub_eq_zero.mpr (poly_backward_smoothness hp hr t s)

/-- Homogeneous `(R + 1) × (R + 1)` Taylor step matrix block with step size `s` (for forward
step `hatA^+ s` use `s`, and for backward step `hatA^- s` use `-s`). -/
noncomputable def taylorStepMatrix (R : ℕ) (s : ℝ) :
    Matrix (Fin (R + 1)) (Fin (R + 1)) ℝ :=
  Matrix.of fun i j : Fin (R + 1) ↦
    if i ≤ j then s ^ ((j : ℕ) - (i : ℕ)) / (((j : ℕ) - (i : ℕ))! : ℝ) else 0

/-- Definition of `taylorStepMatrix`. -/
theorem taylorStepMatrix_def (R : ℕ) (s : ℝ) :
    taylorStepMatrix R s = Matrix.of fun i j : Fin (R + 1) ↦
      if i ≤ j then s ^ ((j : ℕ) - (i : ℕ)) / (((j : ℕ) - (i : ℕ))! : ℝ) else 0 := by
  ext i j
  rw [taylorStepMatrix]

@[simp]
theorem taylorStepMatrix_apply (R : ℕ) (s : ℝ) (i j : Fin (R + 1)) :
    taylorStepMatrix R s i j =
      if i ≤ j then s ^ ((j : ℕ) - (i : ℕ)) / (((j : ℕ) - (i : ℕ))! : ℝ) else 0 := by
  rw [taylorStepMatrix]
  rfl

/-- Zero-step Taylor matrix equals the identity matrix. -/
theorem taylorStepMatrix_zero (R : ℕ) : taylorStepMatrix R 0 = 1 := by
  ext i j
  rw [taylorStepMatrix_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases hle : i ≤ j
    · have hpos : (j : ℕ) - (i : ℕ) ≠ 0 := by
        intro hsub
        exact hij (Fin.ext (by
          have hle' : (i : ℕ) ≤ (j : ℕ) := hle
          omega))
      simp [hij, hle, zero_pow hpos]
    · simp [hij, hle]

/-- Semigroup law for homogeneous Taylor step matrices:
`taylorStepMatrix R s₁ * taylorStepMatrix R s₂ = taylorStepMatrix R (s₁ + s₂)`. -/
theorem taylorStepMatrix_mul_taylorStepMatrix (R : ℕ) (s₁ s₂ : ℝ) :
    taylorStepMatrix R s₁ * taylorStepMatrix R s₂ = taylorStepMatrix R (s₁ + s₂) := by
  ext i j
  rw [Matrix.mul_apply, taylorStepMatrix_apply]
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte]
    have hsplit :
        (∑ k : Fin (R + 1), taylorStepMatrix R s₁ i k * taylorStepMatrix R s₂ k j) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (R + 1) ↦ i ≤ k ∧ k ≤ j),
            s₁ ^ ((k : ℕ) - (i : ℕ)) / (((k : ℕ) - (i : ℕ))! : ℝ) *
              (s₂ ^ ((j : ℕ) - (k : ℕ)) / (((j : ℕ) - (k : ℕ))! : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hik : i ≤ k <;> by_cases hkj : k ≤ j <;> simp [hik, hkj]
    rw [hsplit]
    let n : ℕ := (j : ℕ) - (i : ℕ)
    have hsum :
        (∑ k ∈ Finset.univ.filter (fun k : Fin (R + 1) ↦ i ≤ k ∧ k ≤ j),
            s₁ ^ ((k : ℕ) - (i : ℕ)) / (((k : ℕ) - (i : ℕ))! : ℝ) *
              (s₂ ^ ((j : ℕ) - (k : ℕ)) / (((j : ℕ) - (k : ℕ))! : ℝ))) =
          ∑ a ∈ Finset.range (n + 1),
            s₁ ^ a / (a ! : ℝ) * (s₂ ^ (n - a) / ((n - a)! : ℝ)) := by
      symm
      refine Finset.sum_bij
        (fun a ha ↦ ⟨(i : ℕ) + a, by
          have ha' := Finset.mem_range.mp ha
          have hjlt : (j : ℕ) < R + 1 := j.isLt
          have hij' : (i : ℕ) ≤ (j : ℕ) := hij
          omega⟩)
        (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.mk_le_mk.mpr (Nat.le_add_right _ _),
          Fin.mk_le_mk.mpr (by
            have ha' := Finset.mem_range.mp ha
            have hij' : (i : ℕ) ≤ (j : ℕ) := hij
            omega)⟩)
        (fun _ _ _ _ h ↦ Nat.add_left_cancel (Fin.mk.inj h))
        (fun k hk ↦ ?_)
        (fun a _ ↦ ?_)
      · rcases (Finset.mem_filter.mp hk).2 with ⟨hik, hkj⟩
        have hik' : (i : ℕ) ≤ (k : ℕ) := hik
        have hkj' : (k : ℕ) ≤ (j : ℕ) := hkj
        exact ⟨(k : ℕ) - (i : ℕ), Finset.mem_range.mpr (by omega), Fin.ext (by simp; omega)⟩
      · simp only [Nat.add_sub_cancel_left]
        rw [show (j : ℕ) - ((i : ℕ) + a) = n - a by omega]
    rw [hsum, add_pow s₁ s₂ n, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hfac : (n.choose a : ℝ) * (a ! : ℝ) * ((n - a)! : ℝ) = (n ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha_le
    have ha_ne : (a ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hna_ne : ((n - a)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - a))
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
    rw [show (j : ℕ) - (i : ℕ) = n from rfl, ← hfac]
    ring
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i ≤ k
    · have hkj : ¬ k ≤ j := fun h ↦ hij (hik.trans h)
      simp [hik, hkj]
    · simp [hik]

/-- The forward and backward homogeneous Taylor smoothness matrices `hatA^+ s` and `hatA^- s`
are right inverses. -/
theorem taylorStepMatrix_mul_neg (R : ℕ) (s : ℝ) :
    taylorStepMatrix R s * taylorStepMatrix R (-s) = 1 := by
  rw [taylorStepMatrix_mul_taylorStepMatrix, add_neg_cancel, taylorStepMatrix_zero]

/-- The backward and forward homogeneous Taylor smoothness matrices `hatA^- s` and `hatA^+ s`
are left inverses. -/
theorem taylorStepMatrix_neg_mul (R : ℕ) (s : ℝ) :
    taylorStepMatrix R (-s) * taylorStepMatrix R s = 1 := by
  rw [taylorStepMatrix_mul_taylorStepMatrix, neg_add_cancel, taylorStepMatrix_zero]

/-- Every homogeneous Taylor step matrix `taylorStepMatrix R s` is a unit in the matrix
ring. -/
theorem isUnit_taylorStepMatrix (R : ℕ) (s : ℝ) :
    IsUnit (taylorStepMatrix R s) :=
  ⟨⟨taylorStepMatrix R s, taylorStepMatrix R (-s),
    taylorStepMatrix_mul_neg R s, taylorStepMatrix_neg_mul R s⟩, rfl⟩

/-- Matrix inverse of `taylorStepMatrix R s` is `taylorStepMatrix R (-s)`. -/
theorem taylorStepMatrix_inv (R : ℕ) (s : ℝ) :
    (taylorStepMatrix R s)⁻¹ = taylorStepMatrix R (-s) := by
  have hdet : IsUnit (taylorStepMatrix R s).det :=
    Matrix.isUnit_det_of_right_inverse (taylorStepMatrix_mul_neg R s)
  calc
    (taylorStepMatrix R s)⁻¹ =
        (taylorStepMatrix R s)⁻¹ * (taylorStepMatrix R s * taylorStepMatrix R (-s)) := by
      rw [taylorStepMatrix_mul_neg, mul_one]
    _ = taylorStepMatrix R (-s) :=
      Matrix.nonsing_inv_mul_cancel_left (taylorStepMatrix R s) (taylorStepMatrix R (-s)) hdet

/-- Derivative jet vector `(y(t), y'(t), ..., y^(R)(t))` of a polynomial `p` at `t`. -/
noncomputable def polyJet (R : ℕ) (p : ℝ[X]) (t : ℝ) : Fin (R + 1) → ℝ :=
  fun r : Fin (R + 1) ↦ iteratedDeriv (r : ℕ) (fun x ↦ p.eval x) t

/-- Definition of `polyJet`. -/
theorem polyJet_def (R : ℕ) (p : ℝ[X]) (t : ℝ) :
    polyJet R p t = fun r : Fin (R + 1) ↦ iteratedDeriv (r : ℕ) (fun x ↦ p.eval x) t := by
  ext r
  rw [polyJet]

@[simp]
theorem polyJet_apply (R : ℕ) (p : ℝ[X]) (t : ℝ) (r : Fin (R + 1)) :
    polyJet R p t r = iteratedDeriv (r : ℕ) (fun x ↦ p.eval x) t := by
  rw [polyJet]

/-- Matrix-vector form of the forward Taylor smoothness constraint for polynomials of degree at
most `R`. -/
theorem taylorStepMatrix_mulVec_polyJet {R : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ R)
    (t s : ℝ) :
    taylorStepMatrix R s *ᵥ polyJet R p t = polyJet R p (t + s) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, polyJet_apply]
  rw [poly_forward_smoothness hp (Nat.lt_succ_iff.mp r.isLt) t s]
  have hfilter :
      (∑ r' : Fin (R + 1), taylorStepMatrix R s r r' *
        iteratedDeriv (r' : ℕ) (fun x ↦ p.eval x) t) =
        ∑ r' ∈ Finset.univ.filter (fun r' : Fin (R + 1) ↦ r ≤ r'),
          s ^ ((r' : ℕ) - (r : ℕ)) / (((r' : ℕ) - (r : ℕ))! : ℝ) *
            iteratedDeriv (r' : ℕ) (fun x ↦ p.eval x) t := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    by_cases hrr' : r ≤ r' <;> simp [hrr']
  rw [hfilter]
  refine Finset.sum_bij (fun r' _ ↦ (r' : ℕ))
    (fun r' hr' ↦ Finset.mem_Icc.mpr
      ⟨(Finset.mem_filter.mp hr').2, Nat.lt_succ_iff.mp r'.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Icc.mp hk).1⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Matrix-vector form of the backward Taylor smoothness constraint for polynomials of degree at
most `R`. -/
theorem taylorStepMatrix_neg_mulVec_polyJet {R : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ R)
    (t s : ℝ) :
    taylorStepMatrix R (-s) *ᵥ polyJet R p (t + s) = polyJet R p t := by
  rw [← taylorStepMatrix_mulVec_polyJet hp t s, Matrix.mulVec_mulVec,
    taylorStepMatrix_neg_mul, Matrix.one_mulVec]

end Papers.arxiv_2410_06074
