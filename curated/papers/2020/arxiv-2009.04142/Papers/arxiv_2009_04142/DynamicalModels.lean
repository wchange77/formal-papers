module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofir Lindenbaum, Amir Sagiv, Gal Mishne,
   Ronen Talmon, "Kernel-based parameter estimation of dynamical systems with unknown
   observation functions", arXiv:2009.04142 (v1), https://arxiv.org/abs/2009.04142v1, DOI:
   https://doi.org/10.1063/5.0044529. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Papers.arxiv_2009_04142.Identifiability
public import Papers.arxiv_2009_04142.LinearMLE

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Dynamical System Models, Baselines, Error Metrics, and End-to-End Instantiation

Formalizes the performance metrics, linear baseline estimators, exponential-decay attractor
non-identifiability example, double pendulum Lagrangian and Euler–Lagrange ODEs, Lorenz '63 ODEs
and Legendre polynomial lifting maps, and an end-to-end non-degenerate autonomous ODE
instantiation of the kernel parameter-estimation framework.

## Main declarations

- `Papers.arxiv_2009_04142.estimationError`,
  `Papers.arxiv_2009_04142.predictionError`,
  `Papers.arxiv_2009_04142.linearBaselineScore1`,
  `Papers.arxiv_2009_04142.linearBaselineScore2`: relative parameter error, normalized
  trajectory MSE, and linear baseline scores with universal `[0, 1]` / `[-1, 1]` bounds.
- `Papers.arxiv_2009_04142.expDecayTraj`,
  `Papers.arxiv_2009_04142.isAutonomousODESolution_expDecay`,
  `Papers.arxiv_2009_04142.tendsto_dist_expDecayTraj`: exponential attractor example
  `x'(t) = -x(t)` with vanishing asymptotic parameter separation.
- `Papers.arxiv_2009_04142.doublePendulumKineticLagrangian`,
  `Papers.arxiv_2009_04142.doublePendulumField`,
  `Papers.arxiv_2009_04142.doublePendulumField_mass_scale_invariant`,
  `Papers.arxiv_2009_04142.doublePendulumCartesian`: double pendulum dynamics, mass-ratio
  invariance, and rigid rod-length invariants.
- `Papers.arxiv_2009_04142.lorenzField`, `Papers.arxiv_2009_04142.legendreGridVec`,
  `Papers.arxiv_2009_04142.lorenzPolyObs`, `Papers.arxiv_2009_04142.lorenzPartialObs`:
  Lorenz '63 vector field, equilibrium points, and Legendre polynomial embeddings.
- `Papers.arxiv_2009_04142.harmonicOscillator_endToEnd_cka_instantiation`: non-degenerate
  autonomous planar oscillator instantiation connecting ODE solution, isometric observation,
  and CKA identifiability.

## Source correspondence

Formalizes Section 5 (`sec:results`: Eqs. `eq:estimation_err`, `eq:lin1`, `eq:lin2`,
`eq:prediction_err`, `eq:lorenz`, `eq:lorenz_high`, `eq:partialy`, and `sec:length`) and Appendix C
(`ap:double`) of `main.tex` (`arXiv:2009.04142v1`).

## Formalization Notes

In `main.tex:466`, the double pendulum Lagrangian omits the gravitational potential energy term
even though `g` appears in Appendix C (`ap:double`); in `main.tex:775`, the fourth vector-field
component repeats `g₁(θ)` instead of `g₂(θ)`; in Eq. `eq:partialy` (`main.tex:681`), `u₄` is
repeated in the final term instead of `u₅`. All results hold under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2009_04142

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Error Metrics and Linear Baseline Scores (Section 4.1 & Section 5.1) -/

section MetricsAndBaselines

/-- Coordinate-wise normalized parameter estimation error `|ω̂ j - ω* j| / ω* j`
(`eq:estimation_err`). -/
def estimationError {m : ℕ} (ωHat ωStar : Fin m → ℝ) (j : Fin m) : ℝ :=
  |ωHat j - ωStar j| / ωStar j

/-- Definitional formula for `estimationError`. -/
theorem estimationError_def {m : ℕ} (ωHat ωStar : Fin m → ℝ) (j : Fin m) :
    estimationError ωHat ωStar j = |ωHat j - ωStar j| / ωStar j := by rfl

/-- `estimationError` is nonnegative whenever `0 < ωStar j`. -/
theorem estimationError_nonneg {m : ℕ} {ωHat ωStar : Fin m → ℝ} {j : Fin m}
    (hpos : 0 < ωStar j) : 0 ≤ estimationError ωHat ωStar j :=
  div_nonneg (abs_nonneg _) hpos.le

/-- `estimationError` vanishes iff `ωHat j = ωStar j` (when `ωStar j ≠ 0`). -/
theorem estimationError_eq_zero_iff {m : ℕ} {ωHat ωStar : Fin m → ℝ} {j : Fin m}
    (hne : ωStar j ≠ 0) : estimationError ωHat ωStar j = 0 ↔ ωHat j = ωStar j := by
  simp [estimationError_def, hne, sub_eq_zero]

/-- Normalized continuous-time trajectory prediction error (`eq:prediction_err`):
`(∫ t in 0..tf, ‖xHat t - xStar t‖ ^ 2) / (∫ t in 0..tf, ‖xHat t‖ ^ 2)`. -/
def predictionError {d : ℕ} (xHat xStar : ℝ → EuclideanSpace ℝ (Fin d)) (tf : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..tf, ‖xHat t - xStar t‖ ^ 2) / (∫ t in (0 : ℝ)..tf, ‖xHat t‖ ^ 2)

/-- Definitional formula for `predictionError`. -/
theorem predictionError_def {d : ℕ} (xHat xStar : ℝ → EuclideanSpace ℝ (Fin d)) (tf : ℝ) :
    predictionError xHat xStar tf =
      (∫ t in (0 : ℝ)..tf, ‖xHat t - xStar t‖ ^ 2) /
        (∫ t in (0 : ℝ)..tf, ‖xHat t‖ ^ 2) := by rfl

/-- `predictionError` is nonnegative for `0 ≤ tf`. -/
theorem predictionError_nonneg {d : ℕ} (xHat xStar : ℝ → EuclideanSpace ℝ (Fin d)) {tf : ℝ}
    (htf : 0 ≤ tf) :
    0 ≤ predictionError xHat xStar tf := by
  rw [predictionError_def]
  refine div_nonneg ?_ ?_
  · exact intervalIntegral.integral_nonneg htf fun t _ ↦ sq_nonneg _
  · exact intervalIntegral.integral_nonneg htf fun t _ ↦ sq_nonneg _

/-- Exact recovery yields zero `predictionError`. -/
theorem predictionError_self {d : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin d)) (tf : ℝ) :
    predictionError x x tf = 0 := by
  simp [predictionError_def]

/-- Linear baseline score 1 (`eq:lin1`): `‖X̄ * Ȳᵀ‖_F / (‖X̄‖_F * ‖Ȳ‖_F)` where `X̄ = X * H`
and `Ȳ = Y * H`. -/
def linearBaselineScore1 {d D N : ℕ} (X : Matrix (Fin d) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : ℝ :=
  let H := Matrix.consensusProjMatrix (Fin N)
  ‖(X * H) * (Y * H)ᵀ‖ / (‖X * H‖ * ‖Y * H‖)

/-- Definitional formula for `linearBaselineScore1`. -/
theorem linearBaselineScore1_def {d D N : ℕ} (X : Matrix (Fin d) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) :
    linearBaselineScore1 X Y =
      ‖(X * Matrix.consensusProjMatrix (Fin N)) *
        (Y * Matrix.consensusProjMatrix (Fin N))ᵀ‖ /
        (‖X * Matrix.consensusProjMatrix (Fin N)‖ *
          ‖Y * Matrix.consensusProjMatrix (Fin N)‖) := by rfl

/-- `linearBaselineScore1` lies in `[0, 1]` by Frobenius submultiplicativity. -/
theorem linearBaselineScore1_nonneg {d D N : ℕ} (X : Matrix (Fin d) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : 0 ≤ linearBaselineScore1 X Y := by
  rw [linearBaselineScore1_def]
  positivity

/-- `linearBaselineScore1` is universally bounded above by `1`. -/
theorem linearBaselineScore1_le_one {d D N : ℕ} (X : Matrix (Fin d) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : linearBaselineScore1 X Y ≤ 1 := by
  rw [linearBaselineScore1_def]
  by_cases hden : ‖X * Matrix.consensusProjMatrix (Fin N)‖ *
      ‖Y * Matrix.consensusProjMatrix (Fin N)‖ = 0
  · simp [hden]
  · have hpos : 0 < ‖X * Matrix.consensusProjMatrix (Fin N)‖ *
        ‖Y * Matrix.consensusProjMatrix (Fin N)‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hden)
    rw [div_le_one hpos]
    calc
      ‖(X * Matrix.consensusProjMatrix (Fin N)) *
          (Y * Matrix.consensusProjMatrix (Fin N))ᵀ‖
        ≤ ‖X * Matrix.consensusProjMatrix (Fin N)‖ *
            ‖(Y * Matrix.consensusProjMatrix (Fin N))ᵀ‖ :=
          Matrix.frobenius_norm_mul _ _
      _ = ‖X * Matrix.consensusProjMatrix (Fin N)‖ *
            ‖Y * Matrix.consensusProjMatrix (Fin N)‖ := by
          rw [Matrix.frobenius_norm_transpose]

/-- Linear baseline score 2 (`eq:lin2`): `kernelScore (Xᵀ * X) (Yᵀ * Y)` using linear Gram
matrices in place of Gaussian kernels. -/
def linearBaselineScore2 {d D N : ℕ} (X : Matrix (Fin d) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : ℝ :=
  kernelScore (Xᵀ * X) (Yᵀ * Y)

/-- Definitional formula for `linearBaselineScore2`. -/
theorem linearBaselineScore2_def {d D N : ℕ} (X : Matrix (Fin d) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) :
    linearBaselineScore2 X Y = kernelScore (Xᵀ * X) (Yᵀ * Y) := by rfl

/-- `|linearBaselineScore2 X Y| ≤ 1` universally. -/
theorem abs_linearBaselineScore2_le_one {d D N : ℕ} (X : Matrix (Fin d) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : |linearBaselineScore2 X Y| ≤ 1 := by
  rw [linearBaselineScore2_def]
  refine abs_kernelScore_le_one ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

end MetricsAndBaselines

/-! ### 2. Exponential-Decay Attractor Non-Identifiability Example (Section 5.2) -/

section AttractorExample

/-- Exact trajectory `x(t; ω) = ω * exp (-t)` in `ℝ¹` for the attractor example (`sec:length`). -/
def expDecayTraj (ω t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![ω * Real.exp (-t)]

/-- Definitional formula for `expDecayTraj`. -/
theorem expDecayTraj_def (ω t : ℝ) :
    expDecayTraj ω t = WithLp.toLp 2 ![ω * Real.exp (-t)] := by rfl

/-- Vector field `f(x) = -x` on `EuclideanSpace ℝ (Fin 1)`. -/
def expDecayField (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := -x

/-- Definitional formula for `expDecayField`. -/
theorem expDecayField_def (x : EuclideanSpace ℝ (Fin 1)) : expDecayField x = -x := by rfl

/-- `expDecayTraj ω` solves `x'(t) = -x(t)` with `x(0) = ![ω]`. -/
theorem isAutonomousODESolution_expDecay (ω : ℝ) :
    IsAutonomousODESolution expDecayField (WithLp.toLp 2 ![ω]) (expDecayTraj ω) := by
  rw [isAutonomousODESolution_iff]
  constructor
  · ext i; fin_cases i; simp [expDecayTraj_def]
  · intro t _
    have hcoord : HasDerivAt (fun s : ℝ ↦ ω * Real.exp (-s)) (-(ω * Real.exp (-t))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * -1) t :=
        (Real.hasDerivAt_exp (-t)).comp t h1
      have h3 : HasDerivAt (fun s : ℝ ↦ ω * Real.exp (-s)) (ω * (Real.exp (-t) * -1)) t :=
        h2.const_mul ω
      rwa [show ω * (Real.exp (-t) * -1) = -(ω * Real.exp (-t)) by ring] at h3
    let e := (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hderiv_pi : HasDerivAt (fun s (_ : Fin 1) ↦ ω * Real.exp (-s))
        (fun _ ↦ -(ω * Real.exp (-t))) t :=
      hasDerivAt_pi.mpr fun _ ↦ hcoord
    have hderiv := e.hasFDerivAt.comp_hasDerivAt t hderiv_pi
    have heq : (e ∘ fun s (_ : Fin 1) ↦ ω * Real.exp (-s)) = expDecayTraj ω := by
      funext s; ext i; fin_cases i; simp [e, expDecayTraj_def]
    have hderiv_val : e (fun _ ↦ -(ω * Real.exp (-t))) = expDecayField (expDecayTraj ω t) := by
      ext i; fin_cases i; simp [e, expDecayField_def, expDecayTraj_def]
    rw [heq, hderiv_val] at hderiv
    exact hderiv

/-- Distance between two attractor trajectories decays exponentially: `|ω₁ - ω₂| * exp (-t)`. -/
theorem dist_expDecayTraj_eq (ω₁ ω₂ t : ℝ) :
    dist (expDecayTraj ω₁ t) (expDecayTraj ω₂ t) = |ω₁ - ω₂| * Real.exp (-t) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, PiLp.sub_apply, expDecayTraj_def, Matrix.cons_val_zero,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Asymptotic trajectory collapse: `dist (expDecayTraj ω₁ t) (expDecayTraj ω₂ t) → 0`
as `t → ∞` regardless of `ω₁, ω₂`. -/
theorem tendsto_dist_expDecayTraj (ω₁ ω₂ : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ dist (expDecayTraj ω₁ t) (expDecayTraj ω₂ t))
      Filter.atTop (nhds 0) := by
  simp_rw [dist_expDecayTraj_eq]
  have h0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  simpa using h0.const_mul |ω₁ - ω₂|

end AttractorExample

/-! ### 3. Double Pendulum Lagrangian, Euler–Lagrange ODEs, and Mass-Ratio Invariance -/

section DoublePendulum

/-- Kinetic Lagrangian of the double pendulum (`sec:pend`, `main.tex:466`). -/
def doublePendulumKineticLagrangian (m₁ m₂ l₁ l₂ θ₁ θ₂ θDot₁ θDot₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (m₁ + m₂) * l₁ ^ 2 * θDot₁ ^ 2 +
    (1 / 2 : ℝ) * m₂ * l₂ ^ 2 * θDot₂ ^ 2 +
    m₂ * l₁ * l₂ * θDot₁ * θDot₂ * Real.cos (θ₁ - θ₂)

/-- Definitional formula for `doublePendulumKineticLagrangian`. -/
theorem doublePendulumKineticLagrangian_def (m₁ m₂ l₁ l₂ θ₁ θ₂ θDot₁ θDot₂ : ℝ) :
    doublePendulumKineticLagrangian m₁ m₂ l₁ l₂ θ₁ θ₂ θDot₁ θDot₂ =
      (1 / 2 : ℝ) * (m₁ + m₂) * l₁ ^ 2 * θDot₁ ^ 2 +
        (1 / 2 : ℝ) * m₂ * l₂ ^ 2 * θDot₂ ^ 2 +
        m₂ * l₁ * l₂ * θDot₁ * θDot₂ * Real.cos (θ₁ - θ₂) := by rfl

/-- Dimensionless mass ratio `μ = 1 + m₁ / m₂` (`ap:double`, `main.tex:781`). -/
def doublePendulumMassRatio (m₁ m₂ : ℝ) : ℝ := 1 + m₁ / m₂

/-- Definitional formula for `doublePendulumMassRatio`. -/
theorem doublePendulumMassRatio_def (m₁ m₂ : ℝ) :
    doublePendulumMassRatio m₁ m₂ = 1 + m₁ / m₂ := by rfl

/-- First angular acceleration `g₁(θ)` (`ap:double`, `main.tex:778`). -/
def doublePendulumAccel₁ (g m₁ m₂ l₁ l₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  let Δ := θ 0 - θ 1
  let μ := doublePendulumMassRatio m₁ m₂
  (g * (Real.sin (θ 1) * Real.cos Δ - μ * Real.sin (θ 0)) -
    (l₂ * θ 3 ^ 2 + l₁ * θ 2 ^ 2 * Real.cos Δ) * Real.sin Δ) /
    (l₁ * (μ - Real.cos Δ ^ 2))

/-- Definitional formula for `doublePendulumAccel₁`. -/
theorem doublePendulumAccel₁_def (g m₁ m₂ l₁ l₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    doublePendulumAccel₁ g m₁ m₂ l₁ l₂ θ =
      (g * (Real.sin (θ 1) * Real.cos (θ 0 - θ 1) -
        doublePendulumMassRatio m₁ m₂ * Real.sin (θ 0)) -
        (l₂ * θ 3 ^ 2 + l₁ * θ 2 ^ 2 * Real.cos (θ 0 - θ 1)) * Real.sin (θ 0 - θ 1)) /
        (l₁ * (doublePendulumMassRatio m₁ m₂ - Real.cos (θ 0 - θ 1) ^ 2)) := by rfl

/-- Second angular acceleration `g₂(θ)` (`ap:double`, `main.tex:779`). -/
def doublePendulumAccel₂ (g m₁ m₂ l₁ l₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  let Δ := θ 0 - θ 1
  let μ := doublePendulumMassRatio m₁ m₂
  (g * μ * (Real.sin (θ 0) * Real.cos Δ - Real.sin (θ 1)) +
    (μ * l₁ * θ 2 ^ 2 + l₂ * θ 3 ^ 2 * Real.cos Δ) * Real.sin Δ) /
    (l₂ * (μ - Real.cos Δ ^ 2))

/-- Definitional formula for `doublePendulumAccel₂`. -/
theorem doublePendulumAccel₂_def (g m₁ m₂ l₁ l₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    doublePendulumAccel₂ g m₁ m₂ l₁ l₂ θ =
      (g * doublePendulumMassRatio m₁ m₂ *
        (Real.sin (θ 0) * Real.cos (θ 0 - θ 1) - Real.sin (θ 1)) +
        (doublePendulumMassRatio m₁ m₂ * l₁ * θ 2 ^ 2 +
          l₂ * θ 3 ^ 2 * Real.cos (θ 0 - θ 1)) * Real.sin (θ 0 - θ 1)) /
        (l₂ * (doublePendulumMassRatio m₁ m₂ - Real.cos (θ 0 - θ 1) ^ 2)) := by rfl

/-- Four-dimensional first-order Euler–Lagrange ODE vector field for the double pendulum
(`ap:double`, using `doublePendulumAccel₂` in component `3`). -/
def doublePendulumField (g m₁ m₂ l₁ l₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![θ 2, θ 3, doublePendulumAccel₁ g m₁ m₂ l₁ l₂ θ,
    doublePendulumAccel₂ g m₁ m₂ l₁ l₂ θ]

/-- Definitional formula for `doublePendulumField`. -/
theorem doublePendulumField_def (g m₁ m₂ l₁ l₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    doublePendulumField g m₁ m₂ l₁ l₂ θ =
      WithLp.toLp 2 ![θ 2, θ 3, doublePendulumAccel₁ g m₁ m₂ l₁ l₂ θ,
        doublePendulumAccel₂ g m₁ m₂ l₁ l₂ θ] := by rfl

/-- Mass-ratio invariance (`main.tex:495`): scaling `(m₁, m₂)` by any `c ≠ 0` leaves
`doublePendulumField` unchanged. -/
theorem doublePendulumField_mass_scale_invariant (g m₁ m₂ l₁ l₂ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    doublePendulumField g (c * m₁) (c * m₂) l₁ l₂ = doublePendulumField g m₁ m₂ l₁ l₂ := by
  have hμ : doublePendulumMassRatio (c * m₁) (c * m₂) = doublePendulumMassRatio m₁ m₂ := by
    simp only [doublePendulumMassRatio_def]
    rw [mul_div_mul_left m₁ m₂ hc]
  funext θ
  simp only [doublePendulumField_def, doublePendulumAccel₁_def, doublePendulumAccel₂_def, hμ]

/-- Cartesian bob coordinates `(x₁, y₁, x₂, y₂)` of the double pendulum (`sec:pend`). -/
def doublePendulumCartesian (l₁ l₂ θ₁ θ₂ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![l₁ * Real.sin θ₁, -l₁ * Real.cos θ₁,
    l₁ * Real.sin θ₁ + l₂ * Real.sin θ₂, -l₁ * Real.cos θ₁ - l₂ * Real.cos θ₂]

/-- Definitional formula for `doublePendulumCartesian`. -/
theorem doublePendulumCartesian_def (l₁ l₂ θ₁ θ₂ : ℝ) :
    doublePendulumCartesian l₁ l₂ θ₁ θ₂ =
      WithLp.toLp 2 ![l₁ * Real.sin θ₁, -l₁ * Real.cos θ₁,
        l₁ * Real.sin θ₁ + l₂ * Real.sin θ₂, -l₁ * Real.cos θ₁ - l₂ * Real.cos θ₂] := by rfl

/-- Rigid rod-length identities for the two bobs of `doublePendulumCartesian`. -/
theorem doublePendulumCartesian_rod_lengths (l₁ l₂ θ₁ θ₂ : ℝ) :
    (doublePendulumCartesian l₁ l₂ θ₁ θ₂ 0) ^ 2 +
      (doublePendulumCartesian l₁ l₂ θ₁ θ₂ 1) ^ 2 = l₁ ^ 2 ∧
    (doublePendulumCartesian l₁ l₂ θ₁ θ₂ 2 - doublePendulumCartesian l₁ l₂ θ₁ θ₂ 0) ^ 2 +
      (doublePendulumCartesian l₁ l₂ θ₁ θ₂ 3 - doublePendulumCartesian l₁ l₂ θ₁ θ₂ 1) ^ 2 =
      l₂ ^ 2 := by
  simp only [doublePendulumCartesian_def, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons]
  constructor
  · calc
      (l₁ * Real.sin θ₁) ^ 2 + (-l₁ * Real.cos θ₁) ^ 2
        = l₁ ^ 2 * (Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2) := by ring
      _ = l₁ ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
      _ = l₁ ^ 2 := mul_one _
  · calc
      (l₁ * Real.sin θ₁ + l₂ * Real.sin θ₂ - l₁ * Real.sin θ₁) ^ 2 +
          (-l₁ * Real.cos θ₁ - l₂ * Real.cos θ₂ - -l₁ * Real.cos θ₁) ^ 2
        = l₂ ^ 2 * (Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2) := by ring
      _ = l₂ ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
      _ = l₂ ^ 2 := mul_one _

end DoublePendulum

/-! ### 4. Lorenz '63 ODE System and Legendre Lifting Embeddings (Sections 5.3–5.4) -/

section Lorenz63

/-- Lorenz '63 autonomous ODE vector field (`eq:lorenz`):
`(σ(x₂ - x₁), x₁(ρ - x₃) - x₂, x₁ x₂ - β x₃)`. -/
def lorenzField (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![σ * (x 1 - x 0), x 0 * (ρ - x 2) - x 1, x 0 * x 1 - β * x 2]

/-- Definitional formula for `lorenzField`. -/
theorem lorenzField_def (σ ρ β : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ ρ β x =
      WithLp.toLp 2 ![σ * (x 1 - x 0), x 0 * (ρ - x 2) - x 1, x 0 * x 1 - β * x 2] := by rfl

/-- The origin `0` is always an equilibrium of the Lorenz '63 vector field. -/
theorem lorenzField_zero (σ ρ β : ℝ) : lorenzField σ ρ β 0 = 0 := by
  ext i; fin_cases i <;> simp [lorenzField_def]

/-- Nontrivial convective equilibria `(±√(β(ρ - 1)), ±√(β(ρ - 1)), ρ - 1)` when
`0 ≤ β * (ρ - 1)`. -/
theorem lorenzField_convective_equilibrium (σ ρ β : ℝ) (hbp : 0 ≤ β * (ρ - 1)) (s : ℝ)
    (hs : s ^ 2 = 1) :
    lorenzField σ ρ β
      (WithLp.toLp 2 ![s * Real.sqrt (β * (ρ - 1)), s * Real.sqrt (β * (ρ - 1)), ρ - 1]) =
      0 := by
  ext i
  fin_cases i
  · change σ * (s * Real.sqrt (β * (ρ - 1)) - s * Real.sqrt (β * (ρ - 1))) = 0
    ring
  · change s * Real.sqrt (β * (ρ - 1)) * (ρ - (ρ - 1)) - s * Real.sqrt (β * (ρ - 1)) = 0
    ring
  · change s * Real.sqrt (β * (ρ - 1)) * (s * Real.sqrt (β * (ρ - 1))) - β * (ρ - 1) = 0
    calc
      s * Real.sqrt (β * (ρ - 1)) * (s * Real.sqrt (β * (ρ - 1))) - β * (ρ - 1)
        = s ^ 2 * (Real.sqrt (β * (ρ - 1))) ^ 2 - β * (ρ - 1) := by ring
      _ = 1 * (β * (ρ - 1)) - β * (ρ - 1) := by rw [hs, Real.sq_sqrt hbp]
      _ = 0 := by ring

/-- Uniform grid of 128 points in `[-1, 1]` (`sec:lorenz`, `main.tex:622`). -/
def legendreGridPoint (k : Fin 128) : ℝ := -1 + 2 * (k : ℝ) / 127

/-- Definitional formula for `legendreGridPoint`. -/
theorem legendreGridPoint_def (k : Fin 128) :
    legendreGridPoint k = -1 + 2 * (k : ℝ) / 127 := by rfl

/-- All 128 grid points lie in `[-1, 1]`. -/
theorem legendreGridPoint_mem_Icc (k : Fin 128) : legendreGridPoint k ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [legendreGridPoint_def, Set.mem_Icc]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk1 : (k : ℝ) ≤ 127 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  constructor <;> linarith

section
open PaperLib

/-- `j`-th Legendre polynomial evaluated on the 128 uniform grid points in `[-1, 1]`,
reusing `Polynomial.legendre` from `PaperLib`. -/
def legendreGridVec (n : ℕ) : EuclideanSpace ℝ (Fin 128) :=
  WithLp.toLp 2 fun k ↦ Polynomial.aeval (legendreGridPoint k) (Polynomial.legendre n)

/-- Definitional formula for `legendreGridVec`. -/
theorem legendreGridVec_def (n : ℕ) :
    legendreGridVec n =
      WithLp.toLp 2 fun k ↦ Polynomial.aeval (legendreGridPoint k) (Polynomial.legendre n) := by
  rfl

end

/-- Full nonlinear Legendre polynomial embedding (`eq:lorenz_high`) from `ℝ³` to `ℝ¹²⁸`. -/
def lorenzPolyObs (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 128) :=
  x 0 • legendreGridVec 1 + x 1 • legendreGridVec 2 + x 2 • legendreGridVec 3 +
    (x 0 ^ 2) • legendreGridVec 4 + (x 1 ^ 2) • legendreGridVec 5 +
    (x 2 ^ 2) • legendreGridVec 6

/-- Definitional formula for `lorenzPolyObs`. -/
theorem lorenzPolyObs_def (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzPolyObs x =
      x 0 • legendreGridVec 1 + x 1 • legendreGridVec 2 + x 2 • legendreGridVec 3 +
        (x 0 ^ 2) • legendreGridVec 4 + (x 1 ^ 2) • legendreGridVec 5 +
        (x 2 ^ 2) • legendreGridVec 6 := by rfl

/-- Partial two-coordinate nonlinear Legendre embedding (`eq:partialy` using `u₅` on `x₂²`). -/
def lorenzPartialObs (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 128) :=
  x 0 • legendreGridVec 1 + x 1 • legendreGridVec 2 +
    (x 0 ^ 2) • legendreGridVec 4 + (x 1 ^ 2) • legendreGridVec 5

/-- Definitional formula for `lorenzPartialObs`. -/
theorem lorenzPartialObs_def (x : EuclideanSpace ℝ (Fin 3)) :
    lorenzPartialObs x =
      x 0 • legendreGridVec 1 + x 1 • legendreGridVec 2 +
        (x 0 ^ 2) • legendreGridVec 4 + (x 1 ^ 2) • legendreGridVec 5 := by rfl

end Lorenz63

/-! ### 5. End-to-End Intended-Domain Instantiation -/

section EndToEndInstantiation

/-- Planar harmonic oscillator vector field `x'(t) = (-ω x₂, ω x₁)`. -/
def oscillatorField (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-ω * x 1, ω * x 0]

/-- Exact circular trajectory `(cos (ω t), sin (ω t))`. -/
def oscillatorTraj (ω t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (ω * t), Real.sin (ω * t)]

/-- `oscillatorTraj ω` is a forward autonomous ODE solution of `oscillatorField ω`. -/
theorem isAutonomousODESolution_oscillator (ω : ℝ) :
    IsAutonomousODESolution (oscillatorField ω) (WithLp.toLp 2 ![1, 0]) (oscillatorTraj ω) := by
  rw [isAutonomousODESolution_iff]
  constructor
  · ext i; fin_cases i <;> simp [oscillatorTraj]
  · intro t _
    have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
        (Real.hasDerivAt_cos (ω * t)).comp t h1
      rwa [show -Real.sin (ω * t) * ω = -ω * Real.sin (ω * t) by ring] at h2
    have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
        (Real.hasDerivAt_sin (ω * t)).comp t h1
      rwa [show Real.cos (ω * t) * ω = ω * Real.cos (ω * t) by ring] at h2
    let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hpi : HasDerivAt (fun s : ℝ ↦ ![Real.cos (ω * s), Real.sin (ω * s)])
        ![-ω * Real.sin (ω * t), ω * Real.cos (ω * t)] t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · exact hc
      · exact hs
    have hderiv := e.hasFDerivAt.comp_hasDerivAt t hpi
    have heq : (e ∘ fun s : ℝ ↦ ![Real.cos (ω * s), Real.sin (ω * s)]) = oscillatorTraj ω := by
      funext s; ext i; fin_cases i <;> simp [e, oscillatorTraj]
    have hderiv_val : e ![-ω * Real.sin (ω * t), ω * Real.cos (ω * t)] =
        oscillatorField ω (oscillatorTraj ω t) := by
      ext i; fin_cases i <;> simp [e, oscillatorField, oscillatorTraj]
    rw [heq, hderiv_val] at hderiv
    exact hderiv

/-- Isometric lifting `ℝ² → ℝ⁴` embedding planar coordinates into the first two ambient axes. -/
def planarLiftIsometry (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 0, x 1, 0, 0]

/-- `planarLiftIsometry` is a genuine Euclidean `Isometry`. -/
theorem isometry_planarLiftIsometry : Isometry planarLiftIsometry := by
  refine Isometry.of_dist_eq fun a b ↦ ?_
  simp only [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four, PiLp.sub_apply,
    planarLiftIsometry, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Fin.sum_univ_two]

/-- End-to-end instantiation on the planar harmonic oscillator (`ω* = 1`, `Δt = π / 2`, `N = 3`,
`ε = 1`): the lifted observations `y = noisyObservation` have non-degenerate doubly-centered
Gaussian kernel, achieve `ckaScore = 1` at `ω*`, and recover isometry equivalence for any
norm-matched candidate parameter `ω`. -/
theorem harmonicOscillator_endToEnd_cka_instantiation :
    let Δt : ℝ := Real.pi / 2
    let xStar : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ oscillatorTraj 1 (sampleTimes Δt j)
    let y : Fin 3 → EuclideanSpace ℝ (Fin 4) :=
      noisyObservation (Z := Unit) (fun x _ ↦ planarLiftIsometry x) (oscillatorTraj 1)
        (fun _ ↦ ()) Δt
    Matrix.consensusProjMatrix (Fin 3) * gaussianGram y 1 *
        Matrix.consensusProjMatrix (Fin 3) ≠ 0 ∧
      ckaScore (gaussianGram xStar 1) (gaussianGram y 1) = 1 ∧
      ∀ (ω : ℝ),
        let xCand : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
          fun j ↦ oscillatorTraj ω (sampleTimes Δt j)
        ‖Matrix.consensusProjMatrix (Fin 3) * gaussianGram xCand 1 *
            Matrix.consensusProjMatrix (Fin 3)‖ =
          ‖Matrix.consensusProjMatrix (Fin 3) * gaussianGram y 1 *
            Matrix.consensusProjMatrix (Fin 3)‖ →
        (ckaScore (gaussianGram xCand 1) (gaussianGram y 1) = 1 ↔
          ∃ T : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
            ∀ j : Fin 3, T (xStar j) = xCand j) := by
  intro Δt xStar y
  have hy_eq : y = planarLiftIsometry ∘ xStar := by
    funext j
    simp [y, xStar]
  have hx0 : xStar 0 = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [xStar, oscillatorTraj]
  have hx1 : xStar 1 = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp [xStar, oscillatorTraj, Δt, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
  have hx2 : xStar 2 = WithLp.toLp 2 ![-1, 0] := by
    have h2pi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    ext i
    fin_cases i <;> simp [xStar, oscillatorTraj, Δt, h2pi]
  have hdist01 : dist (xStar 0) (xStar 1) ^ 2 = 2 := by
    rw [hx0, hx1, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two]; norm_num
  have hdist02 : dist (xStar 0) (xStar 2) ^ 2 = 4 := by
    rw [hx0, hx2, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two]; norm_num
  have hHK : Matrix.consensusProjMatrix (Fin 3) * gaussianGram y 1 *
      Matrix.consensusProjMatrix (Fin 3) ≠ 0 := by
    intro h0
    have hy_gram : gaussianGram y 1 = gaussianGram xStar 1 := by
      rw [hy_eq]
      exact gaussianGram_comp_isometry isometry_planarLiftIsometry xStar 1
    rw [hy_gram] at h0
    have hc := eq_const_of_consensusProj_mul_eq_zero (isSymm_gaussianGram xStar 1) h0
      (gaussianGram_diag xStar 1) 0 1
    simp only [gaussianGram_apply, hdist01] at hc
    norm_num at hc
  have hopt := ckaScore_isometry_opt_eq_one (G := planarLiftIsometry)
    isometry_planarLiftIsometry (xStar := xStar) (ε := 1) (by
      rwa [hy_eq, gaussianGram_comp_isometry isometry_planarLiftIsometry] at hHK)
  rw [← hy_eq] at hopt
  refine ⟨hHK, hopt.1, fun ω hnorm ↦ ?_⟩
  rw [hy_eq] at hnorm ⊢
  exact ckaScore_isometry_eq_one_iff_isometry_of_norm_eq
    (G := planarLiftIsometry) isometry_planarLiftIsometry (xStar := xStar)
    (z := fun j ↦ oscillatorTraj ω (sampleTimes Δt j))
    (ε := 1) one_pos (by simpa [hy_eq] using hHK) hnorm

end EndToEndInstantiation

end Papers.arxiv_2009_04142
