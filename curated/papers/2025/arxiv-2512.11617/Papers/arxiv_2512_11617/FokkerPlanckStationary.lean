module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sasha Glendinning, Susana N. Gomes,
   Marie-Therese Wolfram, "What is the optimal way to lie? From microscopic to kinetic
   descriptions of consensus control", arXiv:2512.11617, https://arxiv.org/abs/2512.11617v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11617.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stationary Fokker–Planck Solutions (`sec:fokker-planck-easyP`)

Formalizes the stationary Fokker–Planck differential equations and exact equilibrium distributions
in Section 4.4 (`sec:fokker-planck-easyP`, `main.tex:786–858`) of Glendinning, Gomes, and Wolfram
(`arXiv:2512.11617`), for constant interaction kernel `P(x) = P₀` (both general diffusion `D(x)`
and `D(x) = 1 - x^2`) and quadratic kernel `P(x) = D(x) = 1 - x^2`, their `κ → +∞` limits, and
the `ρ`-factor statement discrepancy counterexample (`fpStationaryQuadP_line850_counterexample`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_11617

open Filter Topology

/-! ### 1. Constant Interaction Kernel `P(x) = P₀` (`eq:FP-constantP`, `eq:stead-state-P-const`) -/

/-- Effective exponent `A` for the constant-`P` stationary Fokker–Planck density
(`eq:constant-stationary-solution`, line 812). -/
def fpConstPExponent (P₀ κ ζ ρ cT cL : ℝ) : ℝ :=
  P₀ / ζ + (P₀ ^ 2 / (κ * ζ)) * (ρ / (cL / cT + ρ))

lemma fpConstPExponent_def (P₀ κ ζ ρ cT cL : ℝ) :
    fpConstPExponent P₀ κ ζ ρ cT cL =
      P₀ / ζ + (P₀ ^ 2 / (κ * ζ)) * (ρ / (cL / cT + ρ)) := rfl

/-- Stationary Fokker–Planck density `f_∞^A(x)` for constant interaction kernel `P(x) = P₀` and
diffusion `D(x) = 1 - x^2` (line 816). -/
def fpStationaryConstP (C A xd x : ℝ) : ℝ :=
  (C / (1 - x ^ 2) ^ 2) * ((1 + x) / (1 - x)) ^ (A * xd / 2) *
    Real.exp (-A * (1 - xd * x) / (1 - x ^ 2))

lemma fpStationaryConstP_def (C A xd x : ℝ) :
    fpStationaryConstP C A xd x =
      (C / (1 - x ^ 2) ^ 2) * ((1 + x) / (1 - x)) ^ (A * xd / 2) *
        Real.exp (-A * (1 - xd * x) / (1 - x ^ 2)) := rfl

/-- Uncontrolled `κ → ∞` limiting stationary density `f_∞^{P₀, ζ}(x)` for constant `P(x) = P₀`
(`eq:stead-state-P-const`, line 822). -/
def fpStationaryConstPLimit (C P₀ ζ xd x : ℝ) : ℝ :=
  (C / (1 - x ^ 2) ^ 2) * ((1 + x) / (1 - x)) ^ (P₀ * xd / (2 * ζ)) *
    Real.exp (-P₀ * (1 - xd * x) / (ζ * (1 - x ^ 2)))

lemma fpStationaryConstPLimit_def (C P₀ ζ xd x : ℝ) :
    fpStationaryConstPLimit C P₀ ζ xd x =
      (C / (1 - x ^ 2) ^ 2) * ((1 + x) / (1 - x)) ^ (P₀ * xd / (2 * ζ)) *
        Real.exp (-P₀ * (1 - xd * x) / (ζ * (1 - x ^ 2))) := rfl

private lemma one_sub_sq_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < 1 - x ^ 2 := by
  have := hx.1; have := hx.2; nlinarith

private lemma one_add_div_one_sub_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < (1 + x) / (1 - x) := by
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have h2 : 0 < 1 + x := by linarith [hx.1]
  positivity

private lemma rpow_sub_one_eq_div {a q : ℝ} (ha : 0 < a) : a ^ (q - 1) = a ^ q / a := by
  refine eq_div_of_mul_eq ha.ne' ?_
  conv_rhs => rw [show q = (q - 1) + 1 by ring]
  rw [Real.rpow_add ha, Real.rpow_one]

private lemma hasDerivAt_one_add_div_one_sub {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y : ℝ ↦ (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
  have h1 : 1 - x ≠ 0 := by linarith [hx.2]
  have hnum : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add (1 : ℝ)
  have hden : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  convert hnum.div hden h1 using 1
  field_simp [h1]; ring

private lemma hasDerivAt_cayley_rpow {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (q : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ((1 + y) / (1 - y)) ^ q)
      ((2 / (1 - x) ^ 2) * q * ((1 + x) / (1 - x)) ^ (q - 1)) x :=
  (hasDerivAt_one_add_div_one_sub hx).rpow_const
    (Or.inl (one_add_div_one_sub_pos_of_mem_Ioo hx).ne')

private lemma hasDerivAt_one_sub_sq_rpow {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (p : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 - y ^ 2) ^ p) ((-2 * x) * p * (1 - x ^ 2) ^ (p - 1)) x := by
  have hbase : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
  exact hbase.rpow_const (Or.inl (one_sub_sq_pos_of_mem_Ioo hx).ne')

/-- General-`D` stationary Fokker–Planck solution (`main.tex:804–808`): if `D` is nonvanishing on
`(-1, 1)` and `G` is an antiderivative of `(xd - s) / D(s)^2`, then
`f(x) = (C / D(x)^2) * exp(2 * A * G(x))` solves `eq:FP-constantP`. -/
theorem fpStationaryConstP_generalD_ode {D G : ℝ → ℝ} {C P₀ κ ζ ρ cT cL xd x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hζ : 0 < ζ) (hcT : 0 < cT) (hcL : 0 < cL) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hD : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, D y ≠ 0)
    (hG : HasDerivAt G ((xd - x) / D x ^ 2) x) :
    let A := fpConstPExponent P₀ κ ζ ρ cT cL
    let f : ℝ → ℝ := fun y ↦ (C / D y ^ 2) * Real.exp (2 * A * G y)
    HasDerivAt
      (fun y : ℝ ↦ ((1 / cT) + (ρ / cL)) * (ζ / 2) * (D y ^ 2 * f y))
      (((1 / cT) + (ρ / cL) * (1 + P₀ / κ)) * P₀ * (xd - x) * f x) x := by
  intro A f
  have hDx : D x ≠ 0 := hD x hx
  have hcTrho : cL / cT + ρ ≠ 0 := by positivity
  have hexp0 : HasDerivAt (fun y : ℝ ↦ Real.exp (2 * A * G y))
      (Real.exp (2 * A * G x) * (2 * A * ((xd - x) / D x ^ 2))) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (2 * A * G x)).comp x (hG.const_mul (2 * A))
  have hcongr :
      (fun y : ℝ ↦ ((1 / cT) + (ρ / cL)) * (ζ / 2) * (D y ^ 2 * f y)) =ᶠ[nhds x]
      (fun y : ℝ ↦ ((1 / cT) + (ρ / cL)) * (ζ / 2) * (C * Real.exp (2 * A * G y))) := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo hx] with y hy
    dsimp only [f]; field_simp [hD y hy]
  refine ((hexp0.const_mul C).const_mul (((1 / cT) + (ρ / cL)) * (ζ / 2))).congr_of_eventuallyEq
    hcongr |>.congr_deriv ?_
  dsimp only [f, A, fpConstPExponent]
  field_simp [hDx, hζ.ne', hcT.ne', hcL.ne', hκ.ne', hcTrho]; ring

/-- `fpStationaryConstP` satisfies the stationary Fokker–Planck differential equation
(`eq:FP-constantP`, line 804) on `(-1, 1)` for `D(x) = 1 - x^2`. -/
theorem fpStationaryConstP_ode {C P₀ κ ζ ρ cT cL xd x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hζ : 0 < ζ) (hcT : 0 < cT) (hcL : 0 < cL) (hρ : 0 < ρ) (hκ : 0 < κ) :
    let A := fpConstPExponent P₀ κ ζ ρ cT cL
    HasDerivAt
      (fun y : ℝ ↦ ((1 / cT) + (ρ / cL)) * (ζ / 2) *
        ((1 - y ^ 2) ^ 2 * fpStationaryConstP C A xd y))
      (((1 / cT) + (ρ / cL) * (1 + P₀ / κ)) * P₀ * (xd - x) *
        fpStationaryConstP C A xd x) x := by
  intro A
  have h1x : 1 - x ≠ 0 := by linarith [hx.2]
  have h1x_plus : 1 + x ≠ 0 := by linarith [hx.1]
  have h1x2_pos : 0 < 1 - x ^ 2 := one_sub_sq_pos_of_mem_Ioo hx
  have hquot_pos : 0 < (1 + x) / (1 - x) := one_add_div_one_sub_pos_of_mem_Ioo hx
  have hcTrho : cL / cT + ρ ≠ 0 := by positivity
  have hexp_arg : HasDerivAt (fun y : ℝ ↦ -A * (1 - xd * y) / (1 - y ^ 2))
      ((-A * (-xd) * (1 - x ^ 2) - (-A * (1 - xd * x)) * (-2 * x)) / (1 - x ^ 2) ^ 2) x := by
    have hn : HasDerivAt (fun y : ℝ ↦ -A * (1 - xd * y)) (-A * (-xd)) x := by
      simpa using (((hasDerivAt_id x).const_mul xd).const_sub (1 : ℝ)).const_mul (-A)
    exact hn.div (by simpa using (hasDerivAt_pow 2 x).const_sub (1 : ℝ)) h1x2_pos.ne'
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-A * (1 - xd * y) / (1 - y ^ 2)))
      (Real.exp (-A * (1 - xd * x) / (1 - x ^ 2)) *
        ((-A * (-xd) * (1 - x ^ 2) - (-A * (1 - xd * x)) * (-2 * x)) / (1 - x ^ 2) ^ 2)) x :=
    (Real.hasDerivAt_exp _).comp x hexp_arg
  have hprod := ((hasDerivAt_cayley_rpow hx (A * xd / 2)).mul hexp).const_mul C
  have hcongr :
      (fun y : ℝ ↦ ((1 / cT) + (ρ / cL)) * (ζ / 2) *
        ((1 - y ^ 2) ^ 2 * fpStationaryConstP C A xd y)) =ᶠ[nhds x]
      (fun y : ℝ ↦ ((1 / cT) + (ρ / cL)) * (ζ / 2) *
        (C * (((1 + y) / (1 - y)) ^ (A * xd / 2) *
          Real.exp (-A * (1 - xd * y) / (1 - y ^ 2))))) := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo hx] with y hy
    have hy1 : 1 - y ^ 2 ≠ 0 := (one_sub_sq_pos_of_mem_Ioo hy).ne'
    rw [fpStationaryConstP_def]; field_simp [pow_ne_zero 2 hy1, hy1]
  refine (hprod.const_mul (((1 / cT) + (ρ / cL)) * (ζ / 2))).congr_of_eventuallyEq hcongr
    |>.congr_deriv ?_
  rw [fpStationaryConstP_def, rpow_sub_one_eq_div hquot_pos]
  dsimp only [A, fpConstPExponent, Pi.mul_apply]
  rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
  field_simp [h1x, h1x_plus, hζ.ne', hcT.ne', hcL.ne', hκ.ne', hcTrho]; ring

/-- `fpStationaryConstP` satisfies the second-order stationary Fokker–Planck equation
(`main.tex:800`) on `(-1, 1)` for `P(x) = P₀` and `D(x) = 1 - x^2`. -/
theorem fpStationaryConstP_second_order_ode {C P₀ κ ζ ρ cT cL xd x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hζ : 0 < ζ) (hcT : 0 < cT) (hcL : 0 < cL) (hρ : 0 < ρ) (hκ : 0 < κ) :
    let A := fpConstPExponent P₀ κ ζ ρ cT cL
    let f := fpStationaryConstP C A xd
    deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ ((1 / cT) + (ρ / cL)) * (ζ / 2) *
        ((1 - z ^ 2) ^ 2 * f z)) y) x =
      deriv (fun y : ℝ ↦ (1 / cT) * (P₀ * (xd - y) * f y) +
        (ρ / cL) * (P₀ * (1 + P₀ / κ) * (xd - y) * f y)) x := by
  intro A f
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [IsOpen.mem_nhds isOpen_Ioo hx] with y hy
  rw [(fpStationaryConstP_ode hy hζ hcT hcL hρ hκ).deriv]
  dsimp only [f]; ring

/-- Pointwise convergence of `fpStationaryConstP` as `κ → +∞` to `fpStationaryConstPLimit`
(`eq:stead-state-P-const`, line 822). -/
theorem fpStationaryConstP_tendsto_atTop {C P₀ ζ ρ cT cL xd x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hζ : 0 < ζ) :
    Tendsto (fun κ : ℝ ↦ fpStationaryConstP C (fpConstPExponent P₀ κ ζ ρ cT cL) xd x)
      atTop (nhds (fpStationaryConstPLimit C P₀ ζ xd x)) := by
  have hquot_ne : (1 + x) / (1 - x) ≠ 0 := (one_add_div_one_sub_pos_of_mem_Ioo hx).ne'
  have hA : Tendsto (fun κ : ℝ ↦ fpConstPExponent P₀ κ ζ ρ cT cL) atTop (nhds (P₀ / ζ)) := by
    have hinv : Tendsto (fun κ : ℝ ↦ (P₀ ^ 2 / (κ * ζ)) * (ρ / (cL / cT + ρ))) atTop (nhds 0) := by
      have h1 := tendsto_inv_atTop_zero.const_mul (P₀ ^ 2 / ζ * (ρ / (cL / cT + ρ)))
      rw [mul_zero] at h1; exact h1.congr fun κ ↦ by ring
    simpa [fpConstPExponent_def] using hinv.const_add (P₀ / ζ)
  have hpow : Tendsto (fun κ : ℝ ↦ ((1 + x) / (1 - x)) ^ (fpConstPExponent P₀ κ ζ ρ cT cL * xd / 2))
      atTop (nhds (((1 + x) / (1 - x)) ^ ((P₀ / ζ) * xd / 2))) :=
    (Real.continuousAt_const_rpow hquot_ne).tendsto.comp ((hA.mul_const xd).div_const 2)
  have hexp : Tendsto
      (fun κ : ℝ ↦ Real.exp (-fpConstPExponent P₀ κ ζ ρ cT cL * (1 - xd * x) / (1 - x ^ 2)))
      atTop (nhds (Real.exp (-(P₀ / ζ) * (1 - xd * x) / (1 - x ^ 2)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      ((hA.neg.mul_const (1 - xd * x)).div_const (1 - x ^ 2))
  have hfull := (hpow.const_mul (C / (1 - x ^ 2) ^ 2)).mul hexp
  have hlim_eq :
      (C / (1 - x ^ 2) ^ 2) * ((1 + x) / (1 - x)) ^ ((P₀ / ζ) * xd / 2) *
        Real.exp (-(P₀ / ζ) * (1 - xd * x) / (1 - x ^ 2)) =
        fpStationaryConstPLimit C P₀ ζ xd x := by
    rw [fpStationaryConstPLimit_def, show (P₀ / ζ) * xd / 2 = P₀ * xd / (2 * ζ) by ring,
      show -(P₀ / ζ) * (1 - xd * x) / (1 - x ^ 2) = -P₀ * (1 - xd * x) / (ζ * (1 - x ^ 2)) by
        field_simp [hζ.ne']]
  rwa [hlim_eq] at hfull

/-! ### 2. Quadratic Interaction Kernel `P(x) = D(x) = 1 - x^2` (`main.tex:844–857`) -/

/-- Stationary Fokker–Planck density `f_∞^{κ, ζ}(x)` for quadratic kernel `P(x) = 1 - x^2` and
diffusion `D(x) = 1 - x^2` (line 850, with the required `ρ` factor in the exponential). -/
def fpStationaryQuadP (C B cL ρ κ ζ xd x : ℝ) : ℝ :=
  (C / (1 - x ^ 2) ^ (2 - 1 / ζ)) * ((1 + x) / (1 - x)) ^ (xd / ζ) *
    Real.exp (-(ρ / (B * cL * κ * ζ)) * (x ^ 2 - 2 * xd * x))

lemma fpStationaryQuadP_def (C B cL ρ κ ζ xd x : ℝ) :
    fpStationaryQuadP C B cL ρ κ ζ xd x =
      (C / (1 - x ^ 2) ^ (2 - 1 / ζ)) * ((1 + x) / (1 - x)) ^ (xd / ζ) *
        Real.exp (-(ρ / (B * cL * κ * ζ)) * (x ^ 2 - 2 * xd * x)) := rfl

/-- Uncontrolled `κ → ∞` limiting stationary density `f_∞^ζ(x)` for `P(x) = D(x) = 1 - x^2`
(line 856). -/
def fpStationaryQuadPLimit (C ζ xd x : ℝ) : ℝ :=
  (C / (1 - x ^ 2) ^ (2 - 1 / ζ)) * ((1 + x) / (1 - x)) ^ (xd / ζ)

lemma fpStationaryQuadPLimit_def (C ζ xd x : ℝ) :
    fpStationaryQuadPLimit C ζ xd x =
      (C / (1 - x ^ 2) ^ (2 - 1 / ζ)) * ((1 + x) / (1 - x)) ^ (xd / ζ) := rfl

/-- `fpStationaryQuadP` satisfies the stationary Fokker–Planck differential equation (line 846)
on `(-1, 1)` for `P(x) = D(x) = 1 - x^2`. -/
theorem fpStationaryQuadP_ode {C cT cL ρ κ ζ xd x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hζ : 0 < ζ) (hcT : 0 < cT) (hcL : 0 < cL) (hρ : 0 < ρ) (hκ : 0 < κ) :
    let B := 1 / cT + ρ / cL
    HasDerivAt
      (fun y : ℝ ↦ ((1 / cT) + (ρ / cL)) * (ζ / 2) *
        ((1 - y ^ 2) ^ 2 * fpStationaryQuadP C B cL ρ κ ζ xd y))
      (((1 / cT) + (ρ / cL) * (1 + (1 - x ^ 2) / κ)) * (1 - x ^ 2) * (xd - x) *
        fpStationaryQuadP C B cL ρ κ ζ xd x) x := by
  intro B
  have h1x : 1 - x ≠ 0 := by linarith [hx.2]
  have h1x_plus : 1 + x ≠ 0 := by linarith [hx.1]
  have h1x2_pos : 0 < 1 - x ^ 2 := one_sub_sq_pos_of_mem_Ioo hx
  have hquot_pos : 0 < (1 + x) / (1 - x) := one_add_div_one_sub_pos_of_mem_Ioo hx
  have hB_pos : 0 < B := by positivity
  have hexp_arg : HasDerivAt (fun y : ℝ ↦ -(ρ / (B * cL * κ * ζ)) * (y ^ 2 - 2 * xd * y))
      (-(ρ / (B * cL * κ * ζ)) * (2 * x - 2 * xd)) x := by
    simpa using ((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul (2 * xd))).const_mul
      (-(ρ / (B * cL * κ * ζ)))
  have hexp : HasDerivAt
      (fun y : ℝ ↦ Real.exp (-(ρ / (B * cL * κ * ζ)) * (y ^ 2 - 2 * xd * y)))
      (Real.exp (-(ρ / (B * cL * κ * ζ)) * (x ^ 2 - 2 * xd * x)) *
        (-(ρ / (B * cL * κ * ζ)) * (2 * x - 2 * xd))) x :=
    (Real.hasDerivAt_exp _).comp x hexp_arg
  have hprod :=
    (((hasDerivAt_one_sub_sq_rpow hx (1 / ζ)).mul (hasDerivAt_cayley_rpow hx (xd / ζ))).mul
      hexp).const_mul C
  have hcongr :
      (fun y : ℝ ↦ ((1 / cT) + (ρ / cL)) * (ζ / 2) *
        ((1 - y ^ 2) ^ 2 * fpStationaryQuadP C B cL ρ κ ζ xd y)) =ᶠ[nhds x]
      (fun y : ℝ ↦ ((1 / cT) + (ρ / cL)) * (ζ / 2) *
        (C * (((1 - y ^ 2) ^ (1 / ζ) * ((1 + y) / (1 - y)) ^ (xd / ζ)) *
          Real.exp (-(ρ / (B * cL * κ * ζ)) * (y ^ 2 - 2 * xd * y))))) := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo hx] with y hy
    have hy_pos : 0 < 1 - y ^ 2 := one_sub_sq_pos_of_mem_Ioo hy
    rw [fpStationaryQuadP_def]
    have hpow_rel : (1 - y ^ 2) ^ 2 / (1 - y ^ 2) ^ (2 - 1 / ζ) = (1 - y ^ 2) ^ (1 / ζ) := by
      rw [← Real.rpow_natCast (1 - y ^ 2) 2, ← Real.rpow_sub hy_pos]; norm_num
    calc ((1 / cT) + (ρ / cL)) * (ζ / 2) * ((1 - y ^ 2) ^ 2 *
          ((C / (1 - y ^ 2) ^ (2 - 1 / ζ)) * ((1 + y) / (1 - y)) ^ (xd / ζ) *
            Real.exp (-(ρ / (B * cL * κ * ζ)) * (y ^ 2 - 2 * xd * y))))
        = ((1 / cT) + (ρ / cL)) * (ζ / 2) * (C * ((((1 - y ^ 2) ^ 2 / (1 - y ^ 2) ^ (2 - 1 / ζ)) *
            ((1 + y) / (1 - y)) ^ (xd / ζ)) *
            Real.exp (-(ρ / (B * cL * κ * ζ)) * (y ^ 2 - 2 * xd * y)))) := by ring
      _ = ((1 / cT) + (ρ / cL)) * (ζ / 2) * (C * (((1 - y ^ 2) ^ (1 / ζ) *
            ((1 + y) / (1 - y)) ^ (xd / ζ)) *
            Real.exp (-(ρ / (B * cL * κ * ζ)) * (y ^ 2 - 2 * xd * y)))) := by rw [hpow_rel]
  refine (hprod.const_mul (((1 / cT) + (ρ / cL)) * (ζ / 2))).congr_of_eventuallyEq hcongr
    |>.congr_deriv ?_
  have hrpow3 : (1 - x ^ 2) ^ (2 - 1 / ζ) = (1 - x ^ 2) ^ 2 / (1 - x ^ 2) ^ (1 / ζ) := by
    rw [← Real.rpow_natCast (1 - x ^ 2) 2, ← Real.rpow_sub h1x2_pos]; norm_num
  rw [fpStationaryQuadP_def, rpow_sub_one_eq_div h1x2_pos, rpow_sub_one_eq_div hquot_pos, hrpow3]
  dsimp only [B, Pi.mul_apply]
  have hp1 : (1 - x ^ 2) ^ (1 / ζ) ≠ 0 := (Real.rpow_pos_of_pos h1x2_pos _).ne'
  have hp2 : ((1 + x) / (1 - x)) ^ (xd / ζ) ≠ 0 := (Real.rpow_pos_of_pos hquot_pos _).ne'
  rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
  field_simp [h1x, h1x_plus, hζ.ne', hcT.ne', hcL.ne', hκ.ne', hB_pos.ne', hp1, hp2]; ring

/-- `fpStationaryQuadP` satisfies the second-order stationary Fokker–Planck equation
(`main.tex:787`, steady state) on `(-1, 1)` for `P(x) = D(x) = 1 - x^2`. -/
theorem fpStationaryQuadP_second_order_ode {C cT cL ρ κ ζ xd x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hζ : 0 < ζ) (hcT : 0 < cT) (hcL : 0 < cL) (hρ : 0 < ρ) (hκ : 0 < κ) :
    let B := 1 / cT + ρ / cL
    let f := fpStationaryQuadP C B cL ρ κ ζ xd
    deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ ((1 / cT) + (ρ / cL)) * (ζ / 2) *
        ((1 - z ^ 2) ^ 2 * f z)) y) x =
      deriv (fun y : ℝ ↦ (1 / cT) * ((1 - y ^ 2) * (xd - y) * f y) +
        (ρ / cL) * ((1 - y ^ 2) * (1 + (1 - y ^ 2) / κ) * (xd - y) * f y)) x := by
  intro B f
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [IsOpen.mem_nhds isOpen_Ioo hx] with y hy
  rw [(fpStationaryQuadP_ode hy hζ hcT hcL hρ hκ).deriv]
  ring

/-- Counterexample showing that the literal line-850 formula without the factor `ρ` in the
exponential numerator does not satisfy the stationary Fokker–Planck ODE (line 846) when `ρ ≠ 1`. -/
theorem fpStationaryQuadP_line850_counterexample :
    let C : ℝ := 1; let cT : ℝ := 1; let cL : ℝ := 1; let ρ : ℝ := 1 / 2
    let κ : ℝ := 1; let ζ : ℝ := 1; let xd : ℝ := 0; let x : ℝ := 1 / 2
    let B : ℝ := 1 / cT + ρ / cL
    let f_literal : ℝ → ℝ := fun y ↦
      (C / (1 - y ^ 2) ^ (2 - 1 / ζ)) * ((1 + y) / (1 - y)) ^ (xd / ζ) *
        Real.exp (-(1 / (B * cL * κ * ζ)) * (y ^ 2 - 2 * xd * y))
    HasDerivAt (fun y ↦ ((1 / cT) + (ρ / cL)) * (ζ / 2) * ((1 - y ^ 2) ^ 2 * f_literal y))
      (-(9 / 8) * Real.exp (-(1 / 6))) x ∧
      -(9 / 8) * Real.exp (-(1 / 6)) ≠
        ((1 / cT) + (ρ / cL) * (1 + (1 - x ^ 2) / κ)) * (1 - x ^ 2) * (xd - x) * f_literal x := by
  intro C cT cL ρ κ ζ xd x B f_literal
  have hx : x ∈ Set.Ioo (-1 : ℝ) 1 := by dsimp only [x]; norm_num
  have hode := fpStationaryQuadP_ode (C := 1) (cT := 2) (cL := 1) (ρ := 1) (κ := 1)
    (ζ := 1) (xd := 0) hx zero_lt_one (by norm_num) zero_lt_one zero_lt_one zero_lt_one
  refine ⟨?_, ?_⟩
  · have hcongr :
        (fun y ↦ ((1 / cT) + (ρ / cL)) * (ζ / 2) * ((1 - y ^ 2) ^ 2 * f_literal y)) =
        (fun y ↦ ((1 / 2) + (1 / 1)) * (1 / 2) *
          ((1 - y ^ 2) ^ 2 * fpStationaryQuadP 1 (1 / 2 + 1 / 1) 1 1 1 1 0 y)) := by
      ext y; dsimp only [f_literal, fpStationaryQuadP, C, cT, cL, ρ, κ, ζ, xd, B]; norm_num
    rw [hcongr]; refine hode.congr_deriv ?_; dsimp only [fpStationaryQuadP, x]; norm_num; ring
  · dsimp only [f_literal, C, cT, cL, ρ, κ, ζ, xd, x, B]; norm_num
    intro h; apply Real.exp_ne_zero (-(1 / 6 : ℝ)); linarith

/-- Pointwise convergence of `fpStationaryQuadP` as `κ → +∞` to `fpStationaryQuadPLimit`
(line 856). -/
theorem fpStationaryQuadP_tendsto_atTop {C cT cL ρ ζ xd x : ℝ}
    (hcT : 0 < cT) (hcL : 0 < cL) (hρ : 0 ≤ ρ) :
    Tendsto (fun κ : ℝ ↦ fpStationaryQuadP C (1 / cT + ρ / cL) cL ρ κ ζ xd x)
      atTop (nhds (fpStationaryQuadPLimit C ζ xd x)) := by
  set B := 1 / cT + ρ / cL
  have hB : 0 < B := by positivity
  have harg : Tendsto (fun κ : ℝ ↦ -(ρ / (B * cL * κ * ζ)) * (x ^ 2 - 2 * xd * x))
      atTop (nhds 0) := by
    have h1 := tendsto_inv_atTop_zero.const_mul (-(ρ * (x ^ 2 - 2 * xd * x)) / (B * cL * ζ))
    rw [mul_zero] at h1; exact h1.congr fun κ ↦ by simp only [div_eq_mul_inv, mul_inv]; ring
  have hexp : Tendsto (fun κ : ℝ ↦ Real.exp (-(ρ / (B * cL * κ * ζ)) * (x ^ 2 - 2 * xd * x)))
      atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp harg
  simpa only [mul_one, fpStationaryQuadP_def, fpStationaryQuadPLimit_def] using
    hexp.const_mul ((C / (1 - x ^ 2) ^ (2 - 1 / ζ)) * ((1 + x) / (1 - x)) ^ (xd / ζ))

/-- Unconditional non-vacuity witness instantiating both `fpStationaryConstP_ode` and
`fpStationaryQuadP_ode` at `x = 0 ∈ (-1, 1)` with `C = 1`, `P₀ = 1`, `κ = 1`, `ζ = 1/4`,
`ρ = 1/2`, `cT = 1`, `cL = 1`, and `x_d = 1/2`. -/
theorem fokkerPlanckStationary_witness :
    let A := fpConstPExponent 1 1 (1 / 4) (1 / 2) 1 1
    let B : ℝ := 1 / 1 + (1 / 2) / 1
    HasDerivAt
        (fun y : ℝ ↦ ((1 / 1) + (1 / 2) / 1) * ((1 / 4) / 2) *
          ((1 - y ^ 2) ^ 2 * fpStationaryConstP 1 A (1 / 2) y))
        (((1 / 1) + ((1 / 2) / 1) * (1 + 1 / 1)) * 1 * (1 / 2 - 0) *
          fpStationaryConstP 1 A (1 / 2) 0) 0 ∧
      HasDerivAt
        (fun y : ℝ ↦ ((1 / 1) + (1 / 2) / 1) * ((1 / 4) / 2) *
          ((1 - y ^ 2) ^ 2 * fpStationaryQuadP 1 B 1 (1 / 2) 1 (1 / 4) (1 / 2) y))
        (((1 / 1) + ((1 / 2) / 1) * (1 + (1 - 0 ^ 2) / 1)) * (1 - 0 ^ 2) * (1 / 2 - 0) *
          fpStationaryQuadP 1 B 1 (1 / 2) 1 (1 / 4) (1 / 2) 0) 0 := by
  have hx : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  exact ⟨fpStationaryConstP_ode hx (by norm_num) one_pos one_pos (by norm_num) one_pos,
    fpStationaryQuadP_ode hx (by norm_num) one_pos one_pos (by norm_num) one_pos⟩

end Papers.arxiv_2512_11617
