module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Pozza and Niel Van Buggenhout,
   "A \star-product solver with spectral accuracy for non-autonomous ordinary differential
   equations", arXiv:2209.15533 (v1, text.tex), https://arxiv.org/abs/2209.15533. Original paper
   copyright (c) 2022 Stefano Pozza and Niel Van Buggenhout, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Autonomous ODEs, Causal Kernels, and the $\star$-Product Algebra

Formalizes Sections 1 and 2 of Stefano Pozza and Niel Van Buggenhout,
*"A $\star$-product solver with spectral accuracy for non-autonomous ordinary differential
equations"*, `arXiv:2209.15533v1`:

1. **Non-autonomous scalar and matrix ODEs (`\eqref{eq:ODE}`)**: initial value problems
   `IsScalarODE f u` on `[-1, 1]`, exact exponential solution `scalarODESol f t`, existence and
   uniqueness (`isScalarODE_scalarODESol`, `eqOn_scalarODESol`), and the matrix ODE `IsMatrixODE`
   with NMR skew-Hermitian Hamiltonian generator `nmrHamiltonianGenerator`.
2. **Causal bivariate kernels and the $\star$-product (`\eqref{eq:starProd}`)**: Heaviside step
   function `heaviside`, causal kernel predicate `IsCausalKernel`, embedding `causalKernel f` into
   `C^\infty_\Theta`, the Volterra $\star$-product
   `starProd K L t s = ∫ τ in (-1)..1, K t τ * L τ s`, reduction to `∫ τ in s..t`, closure on
   causal kernels, bilinearity, and discrepancy witness `printedStarProd` for the printed
   expression `∫ τ in (-1)..1, L t τ * K τ t`.
3. **Iterated $\star$-powers, $\star$-resolvent, and bivariate ODE (`\eqref{eq:ODE_bivariate}`)**:
   inductive Volterra evaluation of iterated $\star$-powers `starPow` (`starPow_causalKernel_eq`,
   `heavisideStarPow_eq`), the Volterra Neumann resolvent action `bivariateODESol`, closed-form
   evaluation `bivariateODESol f t s = exp(∫ τ in s..t, f τ) Θ(t - s)`, verification of
   `\eqref{eq:ODE_bivariate}` (`hasDerivAt_bivariateODESol`, `bivariateODESol_self_eq_one`,
   `bivariateODESol_eq_one_add_integral`), and recovery of the scalar ODE solution at `s = -1`
   (`bivariateODESol_neg_one_eq_scalarODESol`).

## Main declarations

* **Section 1**: `IsScalarODE`, `scalarODESol`, `hasDerivAt_scalarODESol`,
  `isScalarODE_scalarODESol`, `eqOn_scalarODESol`, `IsMatrixODE`, `nmrHamiltonianGenerator`.
* **Section 2 ($\star$-product)**: `heaviside`, `heavisideC`, `IsCausalKernel`, `causalKernel`,
  `starProd`, `printedStarProd`, `printedStarProd_causalKernel_eq_zero`,
  `starProd_eq_integral_Icc`, `isCausalKernel_starProd_on_Icc`, `starProd_causalKernel_eq`.
* **Section 2 ($\star$-resolvent & bivariate ODE)**: `starPow`, `starPow_causalKernel_eq`,
  `heavisideStarPow`, `heavisideStarPow_eq`, `bivariateODESol`, `bivariateODESol_eq_exp`,
  `hasDerivAt_bivariateODESol`, `bivariateODESol_self_eq_one`,
  `bivariateODESol_eq_one_add_integral`, `bivariateODESol_neg_one_eq_scalarODESol`.

## Source correspondence

* `text.tex` (`arXiv:2209.15533v1`, Sections 1 and 2):
  - Equation `\eqref{eq:ODE}` (lines 79–81) and matrix ODE / NMR Hamiltonian (lines 83–89):
    `IsScalarODE` through `nmrHamiltonianGenerator`.
  - Heaviside function `\Theta(t - s)` and `C^\infty_\Theta` (lines 107–110): `heaviside`,
    `heavisideC`, `IsCausalKernel`, and `causalKernel`.
  - Equation `\eqref{eq:starProd}` and Table 1 (`\label{table:starAlgebra}`, lines 112–134, 287):
    `starProd`, `printedStarProd`, `starProd_eq_integral_Icc`, `isCausalKernel_starProd_on_Icc`,
    and `starProd_causalKernel_eq`.
  - Equation `\eqref{eq:ODE_bivariate}` (lines 104–106) and $\star$-resolvent solution formula
    `u(t, s) = \Theta(t - s) \star R_\star(\tilde{f}(t)\Theta(t - s))`,
    `\tilde{u}(t) = u(t, -1)` (lines 137–139): `starPow` through
    `bivariateODESol_neg_one_eq_scalarODESol`.

## Formalization Notes

* **Section 2 (`\eqref{eq:starProd}` and Table 1, `text.tex` lines 113 & 126,
  `arXiv:2209.15533v1`)**: the display formula defines
  `f(t, s) \star g(t, s) := \int_{-1}^1 g(t, \tau) f(\tau, t)\,d\tau` (with `f(\tau, t)` instead of
  `f(\tau, s)` and reversed factor order, whereas Section 3.4 line 287 writes
  `\int_{-1}^1 f(t, \tau) g(\tau, s)\,d\tau`). For every pair of causal kernels
  `f(t, s) = \tilde{f}(t)\Theta(t - s)` and `g(t, s) = \tilde{g}(t)\Theta(t - s)`, the literal
  expression in line 113 vanishes identically (`printedStarProd_causalKernel_eq_zero`), whereas
  `starProd` evaluates to `\tilde{f}(t) (\int_s^t \tilde{g}(\tau)\,d\tau) \Theta(t - s)`
  (`starProd_causalKernel_eq`) and corresponds to the matrix product `F_M G_M` in Section 3.4.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Nat

namespace Papers.arxiv_2209_15533

private lemma hasDerivAt_integral_of_continuous {f : ℝ → ℂ} (hf : Continuous f) (s t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∫ τ in s..x, f τ) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable s t)
    (hf.stronglyMeasurableAtFilter volume (nhds t))
    hf.continuousAt

private lemma hasDerivAt_integral_left_of_continuous {f : ℝ → ℂ} (hf : Continuous f) (s t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∫ τ in x..t, f τ) (-f s) s :=
  intervalIntegral.integral_hasDerivAt_left
    (hf.intervalIntegrable s t)
    (hf.stronglyMeasurableAtFilter volume (nhds s))
    hf.continuousAt

private lemma continuous_integral_of_continuous {f : ℝ → ℂ} (hf : Continuous f) (s : ℝ) :
    Continuous (fun x : ℝ ↦ ∫ τ in s..x, f τ) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_integral_of_continuous hf s x).continuousAt

private lemma continuous_integral_left_of_continuous {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    Continuous (fun x : ℝ ↦ ∫ τ in x..t, f τ) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_integral_left_of_continuous hf x t).continuousAt

/-! ### 1. Non-Autonomous Scalar and Matrix Ordinary Differential Equations -/

section NonAutonomousODE

/-- Predicate asserting that `u : ℝ → ℂ` solves the non-autonomous scalar initial value problem
`u'(t) = f(t) u(t)` on `[-1, 1]` with `u(-1) = 1` (`\eqref{eq:ODE}`). -/
def IsScalarODE (f u : ℝ → ℂ) : Prop :=
  (∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt u (f t * u t) t) ∧ u (-1) = 1

/-- Definitional expansion of `IsScalarODE`. -/
theorem isScalarODE_def (f u : ℝ → ℂ) :
    IsScalarODE f u ↔ (∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt u (f t * u t) t) ∧ u (-1) = 1 :=
  Iff.rfl

/-- Exact exponential solution `ũ(t) = exp(∫_{-1}^t f̃(τ) dτ)` of the scalar non-autonomous IVP
`\eqref{eq:ODE}`. -/
def scalarODESol (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (∫ τ in (-1 : ℝ)..t, f τ)

/-- Definitional expansion of `scalarODESol`. -/
theorem scalarODESol_def (f : ℝ → ℂ) :
    scalarODESol f = fun t ↦ Complex.exp (∫ τ in (-1 : ℝ)..t, f τ) := (rfl)

/-- Pointwise evaluation of `scalarODESol`. -/
theorem scalarODESol_apply (f : ℝ → ℂ) (t : ℝ) :
    scalarODESol f t = Complex.exp (∫ τ in (-1 : ℝ)..t, f τ) := (rfl)

/-- Initial condition `scalarODESol f (-1) = 1`. -/
@[simp]
theorem scalarODESol_neg_one (f : ℝ → ℂ) : scalarODESol f (-1) = 1 := by
  simp [scalarODESol_apply]

/-- Derivative of `scalarODESol f` for continuous `f : ℝ → ℂ`. -/
theorem hasDerivAt_scalarODESol {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (scalarODESol f) (f t * scalarODESol f t) t := by
  have hint := hasDerivAt_integral_of_continuous hf (-1) t
  simpa [scalarODESol_def, mul_comm] using hint.cexp

/-- For every continuous `f : ℝ → ℂ`, `scalarODESol f` solves `IsScalarODE f`. -/
theorem isScalarODE_scalarODESol {f : ℝ → ℂ} (hf : Continuous f) :
    IsScalarODE f (scalarODESol f) :=
  ⟨fun t _ ↦ hasDerivAt_scalarODESol hf t, scalarODESol_neg_one f⟩

/-- Uniqueness of solutions to `IsScalarODE f` on `[-1, 1]` for continuous `f : ℝ → ℂ`. -/
theorem eqOn_scalarODESol {f u : ℝ → ℂ} (hf : Continuous f) (hu : IsScalarODE f u) :
    EqOn u (scalarODESol f) (Icc (-1 : ℝ) 1) := by
  let g : ℝ → ℂ := fun t ↦ u t * Complex.exp (-∫ τ in (-1 : ℝ)..t, f τ)
  have hg_deriv : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have hint := hasDerivAt_integral_of_continuous hf (-1) t
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-∫ τ in (-1 : ℝ)..x, f τ))
        (Complex.exp (-∫ τ in (-1 : ℝ)..t, f τ) * (-f t)) t :=
      hint.neg.cexp
    have hprod := (hu.1 t ht).mul hexp
    have hzero : f t * u t * Complex.exp (-∫ τ in (-1 : ℝ)..t, f τ) +
        u t * (Complex.exp (-∫ τ in (-1 : ℝ)..t, f τ) * -f t) = 0 := by ring
    convert hprod using 1
    exact hzero.symm
  intro t ht
  have hbound := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun x hx ↦ (hg_deriv x hx).hasDerivWithinAt)
    (fun _ _ ↦ by simp)
    (left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hbound
  have hg0 : g (-1) = 1 := by simp [g, hu.2]
  have hval : g t = 1 := hbound.trans hg0
  calc
    u t = g t * scalarODESol f t := by
      simp only [g, scalarODESol_apply, mul_assoc, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, mul_one]
    _ = 1 * scalarODESol f t := by rw [hval]
    _ = scalarODESol f t := one_mul _

/-- Predicate asserting that `U : ℝ → Matrix (Fin n) (Fin n) ℂ` solves the non-autonomous matrix
initial value problem `U'(t) = A(t) U(t)` on `[-1, 1]` with `U(-1) = I` (Section 1). -/
def IsMatrixODE {n : ℕ} (A U : ℝ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt U (A t * U t) t) ∧ U (-1) = 1

/-- NMR spin-dynamics generator `Ã(t) = -2π i H(t)` (Section 1, line 88). -/
def nmrHamiltonianGenerator {n : ℕ} (H : ℝ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (-2 * (Real.pi : ℂ) * Complex.I) • H t

/-- Definitional expansion of `nmrHamiltonianGenerator`. -/
theorem nmrHamiltonianGenerator_def {n : ℕ} (H : ℝ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    nmrHamiltonianGenerator H t = (-2 * (Real.pi : ℂ) * Complex.I) • H t := (rfl)

end NonAutonomousODE

/-! ### 2. Heaviside Step Function, Causal Kernels, and the $\star$-Product -/

section StarProduct

/-- Heaviside step function `Θ(x) = 1` if `0 ≤ x` and `0` if `x < 0` (Section 2, line 107). -/
def heaviside (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else 0

/-- Complex-valued Heaviside step function `Θ(x) : ℂ`. -/
def heavisideC (x : ℝ) : ℂ :=
  if 0 ≤ x then 1 else 0

@[simp]
theorem heaviside_of_nonneg {x : ℝ} (hx : 0 ≤ x) : heaviside x = 1 :=
  ite_eq_left hx

@[simp]
theorem heaviside_of_neg {x : ℝ} (hx : x < 0) : heaviside x = 0 :=
  ite_eq_right (not_le.mpr hx)

theorem heaviside_zero : heaviside 0 = 1 :=
  heaviside_of_nonneg le_rfl

@[simp]
theorem heavisideC_of_nonneg {x : ℝ} (hx : 0 ≤ x) : heavisideC x = 1 :=
  ite_eq_left hx

@[simp]
theorem heavisideC_of_neg {x : ℝ} (hx : x < 0) : heavisideC x = 0 :=
  ite_eq_right (not_le.mpr hx)

theorem heavisideC_zero : heavisideC 0 = 1 :=
  heavisideC_of_nonneg le_rfl

theorem ofReal_heaviside (x : ℝ) : ((heaviside x : ℝ) : ℂ) = heavisideC x := by
  by_cases hx : 0 ≤ x <;> simp [heaviside, heavisideC, hx]

/-- A bivariate kernel `K : ℝ → ℝ → ℂ` is *causal* if `K(t, s) = 0` whenever `t < s` (supported on
the lower triangle `s ≤ t`, modeling the regular part of `𝒟([-1, 1])`). -/
def IsCausalKernel (K : ℝ → ℝ → ℂ) : Prop :=
  ∀ t s : ℝ, t < s → K t s = 0

/-- Canonical embedding of a univariate function `f : ℝ → ℂ` into `C^\infty_\Theta` via
`f(t, s) = f(t) Θ(t - s)` (Section 2, line 110). -/
def causalKernel (f : ℝ → ℂ) (t s : ℝ) : ℂ :=
  f t * heavisideC (t - s)

/-- Definitional expansion of `causalKernel`. -/
theorem causalKernel_def (f : ℝ → ℂ) (t s : ℝ) :
    causalKernel f t s = f t * heavisideC (t - s) := (rfl)

theorem causalKernel_of_le {f : ℝ → ℂ} {t s : ℝ} (hst : s ≤ t) :
    causalKernel f t s = f t := by
  simp [causalKernel_def, sub_nonneg.mpr hst]

theorem causalKernel_of_lt {f : ℝ → ℂ} {t s : ℝ} (hts : t < s) :
    causalKernel f t s = 0 := by
  simp [causalKernel_def, sub_neg.mpr hts]

theorem isCausalKernel_causalKernel (f : ℝ → ℂ) : IsCausalKernel (causalKernel f) :=
  fun _ _ hts ↦ causalKernel_of_lt hts

/-- The Volterra $\star$-product `(K ⋆ L)(t, s) = ∫ τ in (-1)..1, K(t, τ) L(τ, s)`
(Section 2, `\eqref{eq:starProd}`, and Section 3.4, line 287). -/
def starProd (K L : ℝ → ℝ → ℂ) (t s : ℝ) : ℂ :=
  ∫ τ in (-1 : ℝ)..1, K t τ * L τ s

/-- Definitional expansion of `starProd`. -/
theorem starProd_def (K L : ℝ → ℝ → ℂ) (t s : ℝ) :
    starProd K L t s = ∫ τ in (-1 : ℝ)..1, K t τ * L τ s := (rfl)

/-- Literal printed expression in `text.tex` lines 113 & 126:
`∫ τ in (-1)..1, L(t, τ) K(τ, t)`. -/
def printedStarProd (K L : ℝ → ℝ → ℂ) (t _s : ℝ) : ℂ :=
  ∫ τ in (-1 : ℝ)..1, L t τ * K τ t

/-- Discrepancy witness for `text.tex` lines 113 & 126: for every pair of causal kernels `K, L`,
the literal printed integral `∫ τ in (-1)..1, L(t, τ) K(τ, t)` vanishes identically (since the
integrand is nonzero at most at the single point `τ = t`). -/
theorem printedStarProd_causalKernel_eq_zero (f g : ℝ → ℂ) (t s : ℝ) :
    printedStarProd (causalKernel f) (causalKernel g) t s = 0 := by
  rw [printedStarProd, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_eq_zero_of_ae]
  have hne : ∀ᵐ τ ∂volume, τ ≠ t := compl_mem_ae_iff.mpr (measure_singleton t)
  filter_upwards [ae_restrict_of_ae hne] with τ hτ
  rcases lt_or_gt_of_ne hτ with hlt | hgt
  · simp [causalKernel_of_lt hlt]
  · simp [causalKernel_of_lt hgt]

/-- For causal kernels `K, L` and `-1 ≤ s ≤ t ≤ 1`, `starProd K L t s` reduces to the Volterra
integral `∫ τ in s..t, K t τ * L τ s`. -/
theorem starProd_eq_integral_Icc {K L : ℝ → ℝ → ℂ} (hK : IsCausalKernel K) (hL : IsCausalKernel L)
    {t s : ℝ} (hs : -1 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hint : IntervalIntegrable (fun τ ↦ K t τ * L τ s) volume (-1) 1) :
    starProd K L t s = ∫ τ in s..t, K t τ * L τ s := by
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨hs, hst.trans ht⟩)))
    (hint.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc ⟨hs, hst.trans ht⟩)))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ⟨hs, hst.trans ht⟩)
      (Icc_subset_uIcc ⟨hs.trans hst, ht⟩)))
    (hint.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc ⟨hs.trans hst, ht⟩)))
  have hleft : (∫ τ in (-1 : ℝ)..s, K t τ * L τ s) = 0 := by
    rw [intervalIntegral.integral_of_le hs, integral_eq_zero_of_ae]
    have hae : ∀ᵐ τ ∂volume.restrict (Ioc (-1 : ℝ) s), τ ≠ s :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton s))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with τ hτ hne
    rw [hL τ s (lt_of_le_of_ne hτ.2 hne), mul_zero]
    rfl
  have hright : (∫ τ in t..1, K t τ * L τ s) = 0 := by
    rw [intervalIntegral.integral_of_le ht, integral_eq_zero_of_ae]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    rw [hK t τ hτ.1, zero_mul]
    rfl
  rw [starProd_def, ← hsplit1, ← hsplit2, hleft, hright, zero_add, add_zero]

/-- Closure of causal kernels under the $\star$-product: if `K, L` are causal and `t < s`, then
`(K ⋆ L)(t, s) = 0`. -/
theorem isCausalKernel_starProd {K L : ℝ → ℝ → ℂ} (hK : IsCausalKernel K)
    (hL : IsCausalKernel L) : IsCausalKernel (starProd K L) := by
  intro t s hts
  rw [starProd_def, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_eq_zero_of_ae]
  have hae : ∀ᵐ τ ∂volume.restrict (Ioc (-1 : ℝ) 1), τ ≠ t :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))
  filter_upwards [hae] with τ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [hL τ s (hlt.trans hts), mul_zero]; rfl
  · rw [hK t τ hgt, zero_mul]; rfl

/-- Explicit evaluation of `starProd` on `C^\infty_\Theta` kernels `f(t) Θ(t - s)` and
`g(t) Θ(t - s)` for `-1 ≤ s ≤ t ≤ 1`. -/
theorem starProd_causalKernel_eq (f : ℝ → ℂ) {g : ℝ → ℂ} (hg : Continuous g)
    {t s : ℝ} (hs : -1 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    starProd (causalKernel f) (causalKernel g) t s =
      f t * (∫ τ in s..t, g τ) * heavisideC (t - s) := by
  have hint :
      IntervalIntegrable (fun τ ↦ causalKernel f t τ * causalKernel g τ s) volume (-1) 1 := by
    have hcont : Continuous (fun τ : ℝ ↦ f t * g τ) := hg.const_mul (f t)
    have hint_occ : IntegrableOn ((Icc s t).indicator (fun τ ↦ f t * g τ)) (Ioc (-1 : ℝ) 1) :=
      (hcont.integrableOn_Icc.indicator measurableSet_Icc).mono_set Ioc_subset_Icc_self
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine hint_occ.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioc
    by_cases hstau : s ≤ τ
    · by_cases htaut : τ ≤ t
      · rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hstau, htaut⟩), causalKernel_of_le htaut,
          causalKernel_of_le hstau]
      · rw [Set.indicator_of_notMem (fun h ↦ htaut (Set.mem_Icc.mp h).2),
          causalKernel_of_lt (not_le.mp htaut), zero_mul]
    · rw [Set.indicator_of_notMem (fun h ↦ hstau (Set.mem_Icc.mp h).1),
        causalKernel_of_lt (not_le.mp hstau), mul_zero]
  rw [starProd_eq_integral_Icc (isCausalKernel_causalKernel f) (isCausalKernel_causalKernel g)
    hs hst ht hint, heavisideC_of_nonneg (sub_nonneg.mpr hst), mul_one]
  have hcongr : ∀ τ ∈ uIcc s t, causalKernel f t τ * causalKernel g τ s = f t * g τ := by
    intro τ hτ
    rw [uIcc_of_le hst] at hτ
    rw [causalKernel_of_le hτ.2, causalKernel_of_le hτ.1]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]

/-- Left additivity of `starProd`. -/
theorem starProd_add_left {K₁ K₂ L : ℝ → ℝ → ℂ} (t s : ℝ)
    (h1 : IntervalIntegrable (fun τ ↦ K₁ t τ * L τ s) volume (-1) 1)
    (h2 : IntervalIntegrable (fun τ ↦ K₂ t τ * L τ s) volume (-1) 1) :
    starProd (fun a b ↦ K₁ a b + K₂ a b) L t s = starProd K₁ L t s + starProd K₂ L t s := by
  simp only [starProd_def, add_mul]
  exact intervalIntegral.integral_add h1 h2

/-- Right additivity of `starProd`. -/
theorem starProd_add_right {K L₁ L₂ : ℝ → ℝ → ℂ} (t s : ℝ)
    (h1 : IntervalIntegrable (fun τ ↦ K t τ * L₁ τ s) volume (-1) 1)
    (h2 : IntervalIntegrable (fun τ ↦ K t τ * L₂ τ s) volume (-1) 1) :
    starProd K (fun a b ↦ L₁ a b + L₂ a b) t s = starProd K L₁ t s + starProd K L₂ t s := by
  simp only [starProd_def, mul_add]
  exact intervalIntegral.integral_add h1 h2

/-- Left scalar linearity of `starProd`. -/
theorem starProd_smul_left (c : ℂ) (K L : ℝ → ℝ → ℂ) (t s : ℝ) :
    starProd (fun a b ↦ c * K a b) L t s = c * starProd K L t s := by
  simp only [starProd_def, mul_assoc]
  exact intervalIntegral.integral_const_mul c _

/-- Right scalar linearity of `starProd`. -/
theorem starProd_smul_right (c : ℂ) (K L : ℝ → ℝ → ℂ) (t s : ℝ) :
    starProd K (fun a b ↦ c * L a b) t s = c * starProd K L t s := by
  have hfun : (fun τ ↦ K t τ * (c * L τ s)) = fun τ ↦ c * (K t τ * L τ s) := by
    ext τ; ring
  simp only [starProd_def, hfun]
  exact intervalIntegral.integral_const_mul c _

end StarProduct

/-! ### 3. Iterated $\star$-Powers, $\star$-Resolvent, and Bivariate ODE Solution -/

section StarResolventAndBivariateODE

/-- Iterated $\star$-product action `(Θ ⋆ f^{\star k})(t, s)` defined inductively for `k : ℕ`:
`heavisideStarPow f 0 t s = Θ(t - s)` and
`heavisideStarPow f (k + 1) = starProd (heavisideStarPow f k) (causalKernel f)`. -/
def heavisideStarPow (f : ℝ → ℂ) : ℕ → ℝ → ℝ → ℂ
  | 0 => fun t s ↦ heavisideC (t - s)
  | k + 1 => starProd (heavisideStarPow f k) (causalKernel f)

/-- Iterated $\star$-powers `f^{\star (k + 1)}` (`k ≥ 0`) of `causalKernel f`:
`starPow f 0 = causalKernel f` (`f^{\star 1}`) and
`starPow f (k + 1) = starProd (starPow f k) (causalKernel f)` (`f^{\star (k + 2)}`). -/
def starPow (f : ℝ → ℂ) : ℕ → ℝ → ℝ → ℂ
  | 0 => causalKernel f
  | k + 1 => starProd (starPow f k) (causalKernel f)

private lemma isCausalKernel_heavisideStarPow (f : ℝ → ℂ) (k : ℕ) :
    IsCausalKernel (heavisideStarPow f k) := by
  induction k with
  | zero =>
    intro a b hab
    simp [heavisideStarPow, heavisideC_of_neg (sub_neg.mpr hab)]
  | succ k ih =>
    exact isCausalKernel_starProd ih (isCausalKernel_causalKernel f)

private lemma isCausalKernel_starPow (f : ℝ → ℂ) (k : ℕ) :
    IsCausalKernel (starPow f k) := by
  induction k with
  | zero => exact isCausalKernel_causalKernel f
  | succ k ih => exact isCausalKernel_starProd ih (isCausalKernel_causalKernel f)

/-- Closed-form Volterra evaluation of `(Θ ⋆ f^{\star k})(t, s)` for continuous `f : ℝ → ℂ` and
`-1 ≤ s ≤ t ≤ 1`:
`(Θ ⋆ f^{\star k})(t, s) = (∫ u in s..t, f u)^k / k! * Θ(t - s)`. -/
theorem heavisideStarPow_eq {f : ℝ → ℂ} (hf : Continuous f) (k : ℕ) {t s : ℝ}
    (hs : -1 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    heavisideStarPow f k t s =
      ((∫ u in s..t, f u) ^ k / (k.factorial : ℂ)) * heavisideC (t - s) := by
  induction k generalizing t s with
  | zero =>
    simp [heavisideStarPow]
  | succ k ih =>
    rw [heavisideStarPow]
    have hint : IntervalIntegrable
        (fun τ ↦ heavisideStarPow f k t τ * causalKernel f τ s) volume (-1) 1 := by
      have hcongr : ∀ τ ∈ Ioc (-1 : ℝ) 1,
          heavisideStarPow f k t τ * causalKernel f τ s =
            (Icc s t).indicator
              (fun τ ↦ ((∫ u in τ..t, f u) ^ k / (k.factorial : ℂ)) * f τ) τ := by
        intro τ _
        by_cases hstau : s ≤ τ
        · by_cases htaut : τ ≤ t
          · rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hstau, htaut⟩),
              ih (hs.trans hstau) htaut ht,
              heavisideC_of_nonneg (sub_nonneg.mpr htaut), mul_one, causalKernel_of_le hstau]
          · have hlt : t < τ := not_le.mp htaut
            rw [Set.indicator_of_notMem (fun h ↦ htaut (Set.mem_Icc.mp h).2),
              isCausalKernel_heavisideStarPow f k t τ hlt, zero_mul]
        · have hlt : τ < s := not_le.mp hstau
          rw [Set.indicator_of_notMem (fun h ↦ hstau (Set.mem_Icc.mp h).1),
            causalKernel_of_lt hlt, mul_zero]
      have hcont_ind : Continuous (fun τ : ℝ ↦
          ((∫ u in τ..t, f u) ^ k / (k.factorial : ℂ)) * f τ) :=
        (((continuous_integral_left_of_continuous hf t).pow k).div_const _).mul hf
      have hint_occ : IntegrableOn
          ((Icc s t).indicator (fun τ ↦ ((∫ u in τ..t, f u) ^ k / (k.factorial : ℂ)) * f τ))
          (Ioc (-1 : ℝ) 1) :=
        (hcont_ind.integrableOn_Icc.indicator measurableSet_Icc).mono_set Ioc_subset_Icc_self
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact hint_occ.congr_fun (fun τ hτ ↦ (hcongr τ hτ).symm) measurableSet_Ioc
    rw [starProd_eq_integral_Icc (isCausalKernel_heavisideStarPow f k)
      (isCausalKernel_causalKernel f) hs hst ht hint]
    have hcongr2 : ∀ τ ∈ uIcc s t,
        heavisideStarPow f k t τ * causalKernel f τ s =
          ((∫ u in τ..t, f u) ^ k / (k.factorial : ℂ)) * f τ := by
      intro τ hτ
      rw [uIcc_of_le hst] at hτ
      rw [ih (hs.trans hτ.1) hτ.2 ht,
        heavisideC_of_nonneg (sub_nonneg.mpr hτ.2), mul_one, causalKernel_of_le hτ.1]
    rw [intervalIntegral.integral_congr hcongr2]
    let F : ℝ → ℂ := fun x ↦ -((∫ u in x..t, f u) ^ (k + 1) / ((k + 1).factorial : ℂ))
    have hF_deriv : ∀ x ∈ uIcc s t,
        HasDerivAt F (((∫ u in x..t, f u) ^ k / (k.factorial : ℂ)) * f x) x := by
      intro x _
      have hint_d := hasDerivAt_integral_left_of_continuous hf x t
      have hdiv_d := ((hint_d.pow (k + 1)).div_const (((k + 1).factorial : ℂ))).neg
      have hfac : ((k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsimp : -(((k + 1 : ℕ) : ℂ) * (∫ u in x..t, f u) ^ k * -f x /
            ((k + 1).factorial : ℂ)) =
          ((∫ u in x..t, f u) ^ k / (k.factorial : ℂ)) * f x := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        field_simp [hfac]
      convert hdiv_d using 1
      exact hsimp.symm
    have hcont_G : Continuous (fun x : ℝ ↦ ((∫ u in x..t, f u) ^ k / (k.factorial : ℂ)) * f x) :=
      (((continuous_integral_left_of_continuous hf t).pow k).div_const _).mul hf
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hcont_G.intervalIntegrable s t)
    have hFt : F t = 0 := by simp [F]
    rw [hftc, hFt, zero_sub]
    dsimp only [F]
    rw [neg_neg, heavisideC_of_nonneg (sub_nonneg.mpr hst), mul_one]

/-- Closed-form Volterra evaluation of `starPow f k` (`f^{\star (k + 1)}`) for continuous
`f : ℝ → ℂ` and `-1 ≤ s ≤ t ≤ 1`:
`f^{\star (k + 1)}(t, s) = f(t) * (∫ u in s..t, f u)^k / k! * Θ(t - s)`. -/
theorem starPow_causalKernel_eq {f : ℝ → ℂ} (hf : Continuous f) (k : ℕ) {t s : ℝ}
    (hs : -1 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    starPow f k t s =
      f t * ((∫ u in s..t, f u) ^ k / (k.factorial : ℂ)) * heavisideC (t - s) := by
  induction k generalizing t s with
  | zero =>
    simp [starPow, causalKernel_def]
  | succ k ih =>
    rw [starPow]
    have hint : IntervalIntegrable
        (fun τ ↦ starPow f k t τ * causalKernel f τ s) volume (-1) 1 := by
      have hcongr : ∀ τ ∈ Ioc (-1 : ℝ) 1,
          starPow f k t τ * causalKernel f τ s =
            (Icc s t).indicator
              (fun τ ↦ f t * (((∫ u in τ..t, f u) ^ k / (k.factorial : ℂ)) * f τ)) τ := by
        intro τ _
        by_cases hstau : s ≤ τ
        · by_cases htaut : τ ≤ t
          · rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hstau, htaut⟩),
              ih (hs.trans hstau) htaut ht,
              heavisideC_of_nonneg (sub_nonneg.mpr htaut), mul_one, causalKernel_of_le hstau]
            ring
          · have hlt : t < τ := not_le.mp htaut
            rw [Set.indicator_of_notMem (fun h ↦ htaut (Set.mem_Icc.mp h).2),
              isCausalKernel_starPow f k t τ hlt, zero_mul]
        · have hlt : τ < s := not_le.mp hstau
          rw [Set.indicator_of_notMem (fun h ↦ hstau (Set.mem_Icc.mp h).1),
            causalKernel_of_lt hlt, mul_zero]
      have hcont_ind : Continuous (fun τ : ℝ ↦
          f t * (((∫ u in τ..t, f u) ^ k / (k.factorial : ℂ)) * f τ)) :=
        ((((continuous_integral_left_of_continuous hf t).pow k).div_const _).mul hf).const_mul (f t)
      have hint_occ : IntegrableOn
          ((Icc s t).indicator
            (fun τ ↦ f t * (((∫ u in τ..t, f u) ^ k / (k.factorial : ℂ)) * f τ)))
          (Ioc (-1 : ℝ) 1) :=
        (hcont_ind.integrableOn_Icc.indicator measurableSet_Icc).mono_set Ioc_subset_Icc_self
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact hint_occ.congr_fun (fun τ hτ ↦ (hcongr τ hτ).symm) measurableSet_Ioc
    rw [starProd_eq_integral_Icc (isCausalKernel_starPow f k)
      (isCausalKernel_causalKernel f) hs hst ht hint]
    have hcongr2 : ∀ τ ∈ uIcc s t,
        starPow f k t τ * causalKernel f τ s =
          f t * (((∫ u in τ..t, f u) ^ k / (k.factorial : ℂ)) * f τ) := by
      intro τ hτ
      rw [uIcc_of_le hst] at hτ
      rw [ih (hs.trans hτ.1) hτ.2 ht,
        heavisideC_of_nonneg (sub_nonneg.mpr hτ.2), mul_one, causalKernel_of_le hτ.1]
      ring
    rw [intervalIntegral.integral_congr hcongr2, intervalIntegral.integral_const_mul]
    let F : ℝ → ℂ := fun x ↦ -((∫ u in x..t, f u) ^ (k + 1) / ((k + 1).factorial : ℂ))
    have hF_deriv : ∀ x ∈ uIcc s t,
        HasDerivAt F (((∫ u in x..t, f u) ^ k / (k.factorial : ℂ)) * f x) x := by
      intro x _
      have hint_d := hasDerivAt_integral_left_of_continuous hf x t
      have hdiv_d := ((hint_d.pow (k + 1)).div_const (((k + 1).factorial : ℂ))).neg
      have hfac : ((k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsimp : -(((k + 1 : ℕ) : ℂ) * (∫ u in x..t, f u) ^ k * -f x /
            ((k + 1).factorial : ℂ)) =
          ((∫ u in x..t, f u) ^ k / (k.factorial : ℂ)) * f x := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        field_simp [hfac]
      convert hdiv_d using 1
      exact hsimp.symm
    have hcont_G : Continuous (fun x : ℝ ↦ ((∫ u in x..t, f u) ^ k / (k.factorial : ℂ)) * f x) :=
      (((continuous_integral_left_of_continuous hf t).pow k).div_const _).mul hf
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hcont_G.intervalIntegrable s t)
    have hFt : F t = 0 := by simp [F]
    rw [hftc, hFt, zero_sub]
    dsimp only [F]
    rw [neg_neg, heavisideC_of_nonneg (sub_nonneg.mpr hst), mul_one]

/-- The $\star$-resolvent Neumann series
`u(t, s) = (Θ ⋆ R_⋆(f))(t, s) = ∑_{k=0}^∞ (Θ ⋆ f^{\star k})(t, s)`
representing the bivariate ODE solution in the $\star$-algebra (Section 2, line 138). -/
def bivariateODESol (f : ℝ → ℂ) (t s : ℝ) : ℂ :=
  ∑' k : ℕ, heavisideStarPow f k t s

/-- Definitional expansion of `bivariateODESol`. -/
theorem bivariateODESol_def (f : ℝ → ℂ) (t s : ℝ) :
    bivariateODESol f t s = ∑' k : ℕ, heavisideStarPow f k t s := (rfl)

/-- **Closed-form evaluation of the $\star$-resolvent solution `u(t, s) = Θ(t - s) ⋆ R_⋆(f)`**:
for continuous `f : ℝ → ℂ` and `-1 ≤ s ≤ t ≤ 1`,
`bivariateODESol f t s = exp(∫ u in s..t, f u) Θ(t - s)`. -/
theorem bivariateODESol_eq_exp {f : ℝ → ℂ} (hf : Continuous f) {t s : ℝ}
    (hs : -1 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    bivariateODESol f t s = Complex.exp (∫ u in s..t, f u) * heavisideC (t - s) := by
  rw [bivariateODESol_def, Complex.exp_eq_exp_ℂ]
  have hterm : ∀ k : ℕ, heavisideStarPow f k t s =
      ((∫ u in s..t, f u) ^ k / (k.factorial : ℂ)) * heavisideC (t - s) :=
    fun k ↦ heavisideStarPow_eq hf k hs hst ht
  simp_rw [hterm]
  exact ((NormedSpace.expSeries_div_hasSum_exp (∫ u in s..t, f u)).mul_right
    (heavisideC (t - s))).tsum_eq

/-- Initial diagonal condition `u(s, s) = 1` for `-1 ≤ s ≤ 1` (`\eqref{eq:ODE_bivariate}`). -/
theorem bivariateODESol_self_eq_one {f : ℝ → ℂ} (hf : Continuous f) {s : ℝ}
    (hs0 : -1 ≤ s) (hs1 : s ≤ 1) :
    bivariateODESol f s s = 1 := by
  rw [bivariateODESol_eq_exp hf hs0 le_rfl hs1]
  simp

/-- Volterra integral equation satisfied by `u(t, s) = (Θ ⋆ R_⋆(f))(t, s)` on `-1 ≤ s ≤ t ≤ 1`:
`u(t, s) = 1 + ∫ τ in s..t, f(τ) u(τ, s)`. -/
theorem bivariateODESol_eq_one_add_integral {f : ℝ → ℂ} (hf : Continuous f) {t s : ℝ}
    (hs : -1 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    bivariateODESol f t s = 1 + ∫ τ in s..t, f τ * bivariateODESol f τ s := by
  rw [bivariateODESol_eq_exp hf hs hst ht, heavisideC_of_nonneg (sub_nonneg.mpr hst), mul_one]
  have hcongr : ∀ τ ∈ uIcc s t,
      f τ * bivariateODESol f τ s = f τ * Complex.exp (∫ u in s..τ, f u) := by
    intro τ hτ
    rw [uIcc_of_le hst] at hτ
    rw [bivariateODESol_eq_exp hf hs hτ.1 (hτ.2.trans ht),
      heavisideC_of_nonneg (sub_nonneg.mpr hτ.1), mul_one]
  rw [intervalIntegral.integral_congr hcongr]
  let G : ℝ → ℂ := fun x ↦ Complex.exp (∫ u in s..x, f u)
  have hG_deriv : ∀ x ∈ uIcc s t, HasDerivAt G (f x * Complex.exp (∫ u in s..x, f u)) x := by
    intro x _
    have hint_d := hasDerivAt_integral_of_continuous hf s x
    simpa [G, mul_comm] using hint_d.cexp
  have hcont_G : Continuous (fun τ : ℝ ↦ f τ * Complex.exp (∫ u in s..τ, f u)) :=
    hf.mul (Complex.continuous_exp.comp (continuous_integral_of_continuous hf s))
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcont_G.intervalIntegrable s t)
  have hGs : G s = 1 := by simp [G]
  rw [hftc, hGs]
  ring

/-- **Bivariate ODE `\eqref{eq:ODE_bivariate}`**: for every `s ∈ [-1, 1]` and `t ∈ (s, 1)`,
`∂/∂t u(t, s) = f(t, s) u(t, s)` where `f(t, s) = f̃(t) Θ(t - s)`. -/
theorem hasDerivAt_bivariateODESol {f : ℝ → ℂ} (hf : Continuous f) {s t : ℝ}
    (hs : -1 ≤ s) (hst : s < t) (ht : t < 1) :
    HasDerivAt (fun x ↦ bivariateODESol f x s)
      (causalKernel f t s * bivariateODESol f t s) t := by
  have hev : (fun x ↦ bivariateODESol f x s) =ᶠ[nhds t]
      (fun x ↦ Complex.exp (∫ u in s..x, f u)) := by
    filter_upwards [Ioo_mem_nhds hst ht] with x hx
    rw [bivariateODESol_eq_exp hf hs (le_of_lt hx.1) (le_of_lt hx.2),
      heavisideC_of_nonneg (sub_nonneg.mpr (le_of_lt hx.1)), mul_one]
  have hderiv : HasDerivAt (fun x ↦ Complex.exp (∫ u in s..x, f u))
      (f t * Complex.exp (∫ u in s..t, f u)) t := by
    have hint_d := hasDerivAt_integral_of_continuous hf s t
    simpa [mul_comm] using hint_d.cexp
  refine (hderiv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [causalKernel_of_le (le_of_lt hst),
    bivariateODESol_eq_exp hf hs (le_of_lt hst) (le_of_lt ht),
    heavisideC_of_nonneg (sub_nonneg.mpr (le_of_lt hst)), mul_one]

/-- **Scalar ODE recovery at `s = -1` (Section 2, line 138)**:
evaluating the bivariate $\star$-resolvent solution `u(t, s) = Θ(t - s) ⋆ R_⋆(f)` at `s = -1`
recovers the scalar ODE solution `ũ(t) = scalarODESol f t` for every `t ∈ [-1, 1]`. -/
theorem bivariateODESol_neg_one_eq_scalarODESol {f : ℝ → ℂ} (hf : Continuous f) {t : ℝ}
    (ht0 : -1 ≤ t) (ht1 : t ≤ 1) :
    bivariateODESol f t (-1) = scalarODESol f t := by
  rw [bivariateODESol_eq_exp hf le_rfl ht0 ht1, heavisideC_of_nonneg (sub_nonneg.mpr ht0),
    mul_one, scalarODESol_apply]

end StarResolventAndBivariateODE

end Papers.arxiv_2209_15533
