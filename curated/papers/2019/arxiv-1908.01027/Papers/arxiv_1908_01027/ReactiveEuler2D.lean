module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Weifeng Zhao and Juntao Huang, "Boundary treatment of implicit-explicit Runge-Kutta method for
hyperbolic systems with source terms", arXiv:1908.01027 (v1), https://arxiv.org/abs/1908.01027
(DOI: 10.1016/j.jcp.2020.109828). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Dimensional Reactive Euler Equations and Normal–Tangent Rotational Covariance

Formalization of the 2D reactive Euler equations with Arrhenius kinetics and local normal–tangent
rotational symmetry from Section 5 (Eqs. (5.1), (5.4)) and Section 6.2
(Eq. (6.9)) of Weifeng Zhao and Juntao Huang,
*Boundary treatment of implicit-explicit Runge-Kutta method for hyperbolic systems with source
terms* (`arXiv:1908.01027v1`).

## Main declarations

- Conservative and primitive reactive Euler variables, fluxes, and Arrhenius source
  (Eq. (5.1)): `Papers.arxiv_1908_01027.eulerTotalEnergy`,
  `Papers.arxiv_1908_01027.eulerConservativeState`, `Papers.arxiv_1908_01027.eulerDensity`,
  `eulerVelX`, `eulerVelY`, `eulerMassFrac`,
  `Papers.arxiv_1908_01027.eulerPressure`, `Papers.arxiv_1908_01027.eulerTemperature`,
  `Papers.arxiv_1908_01027.eulerFluxX`, `Papers.arxiv_1908_01027.eulerFluxY`,
  `Papers.arxiv_1908_01027.arrheniusRate`, `Papers.arxiv_1908_01027.eulerArrheniusSource`,
  `Papers.arxiv_1908_01027.eulerConservativeState_reconstruct`,
  `IsReactiveEulerSolution2D`, `reactiveEulerWave2D`,
  `Papers.arxiv_1908_01027.isReactiveEulerSolution2D_reactiveEulerWave2D`.
- Smoothness of reactive Euler fluxes and source: `contDiffAt_eulerPressure`,
  `Papers.arxiv_1908_01027.contDiffAt_eulerFluxX`, `Papers.arxiv_1908_01027.contDiffAt_eulerFluxY`,
  `Papers.arxiv_1908_01027.contDiffAt_arrheniusRate`,
  `Papers.arxiv_1908_01027.contDiffAt_eulerArrheniusSource`.
- Local normal–tangent rotation matrices and rotational covariance (Eq. (5.4)):
  `Papers.arxiv_1908_01027.coordRotMatrix`, `Papers.arxiv_1908_01027.stateRotMatrix`,
  `eulerVel_stateRotMatrix`, `eulerVel_inv_coordRotMatrix`,
  `eulerFluxX_stateRotMatrix`, `eulerFluxY_stateRotMatrix`,
  `Papers.arxiv_1908_01027.eulerArrheniusSource_stateRotMatrix`,
  `Papers.arxiv_1908_01027.rotatedSpatialField`, `Papers.arxiv_1908_01027.rotatedEulerField`,
  `Papers.arxiv_1908_01027.eulerFluxDiv_rotatedSpatialField`,
  `Papers.arxiv_1908_01027.reactiveEulerResidual2D_rotatedEulerField`,
  `Papers.arxiv_1908_01027.isReactiveEulerSolution2D_univ_rotatedEulerField_iff`,
  `Papers.arxiv_1908_01027.isReactiveEulerSolution2D_rotatedEulerField_image_iff`.

## Source correspondence

- `BC_HRS.tex`, Section 5 & Section 6.2 (`arXiv:1908.01027v1`):
  - Eq. (5.1) (lines 620–641) and Eq. (6.9) (line 1036).
  - Eq. (5.4) (lines 655–701, 750–765).
-/

public section

namespace Papers.arxiv_1908_01027

open scoped Matrix Topology

/-! ### 1. Two-Dimensional Reactive Euler System with Arrhenius Kinetics -/

section ReactiveEulerState

/-- Total energy density `E = (1 / 2) ρ (u^2 + v^2) + p / (γ - 1) + ρ q Y` for a two-dimensional
ideal reactive gas with specific heat ratio `γ` and specific heat release `q`. -/
noncomputable def eulerTotalEnergy (γ q ρ u v p Y : ℝ) : ℝ :=
  (1 / 2) * ρ * (u ^ 2 + v ^ 2) + p / (γ - 1) + ρ * q * Y

lemma eulerTotalEnergy_def (γ q ρ u v p Y : ℝ) :
    eulerTotalEnergy γ q ρ u v p Y =
      (1 / 2) * ρ * (u ^ 2 + v ^ 2) + p / (γ - 1) + ρ * q * Y := by rfl

@[grind =] lemma eulerTotalEnergy_apply (γ q ρ u v p Y : ℝ) :
    eulerTotalEnergy γ q ρ u v p Y =
      (1 / 2) * ρ * (u ^ 2 + v ^ 2) + p / (γ - 1) + ρ * q * Y := by rfl

/-- Conservative state vector `U = (ρ, ρ u, ρ v, E, ρ Y)^T : Fin 5 → ℝ` built from primitive
variables `(ρ, u, v, p, Y)` with parameters `(γ, q)`. -/
noncomputable def eulerConservativeState (γ q ρ u v p Y : ℝ) : Fin 5 → ℝ :=
  ![ρ, ρ * u, ρ * v, eulerTotalEnergy γ q ρ u v p Y, ρ * Y]

lemma eulerConservativeState_def (γ q ρ u v p Y : ℝ) :
    eulerConservativeState γ q ρ u v p Y =
      ![ρ, ρ * u, ρ * v, eulerTotalEnergy γ q ρ u v p Y, ρ * Y] := by rfl

@[simp, grind =] lemma eulerConservativeState_zero (γ q ρ u v p Y : ℝ) :
    eulerConservativeState γ q ρ u v p Y 0 = ρ := by rfl
@[simp, grind =] lemma eulerConservativeState_one (γ q ρ u v p Y : ℝ) :
    eulerConservativeState γ q ρ u v p Y 1 = ρ * u := by rfl
@[simp, grind =] lemma eulerConservativeState_two (γ q ρ u v p Y : ℝ) :
    eulerConservativeState γ q ρ u v p Y 2 = ρ * v := by rfl
@[simp, grind =] lemma eulerConservativeState_three (γ q ρ u v p Y : ℝ) :
    eulerConservativeState γ q ρ u v p Y 3 = eulerTotalEnergy γ q ρ u v p Y := by rfl
@[simp, grind =] lemma eulerConservativeState_four (γ q ρ u v p Y : ℝ) :
    eulerConservativeState γ q ρ u v p Y 4 = ρ * Y := by rfl

/-- Density `ρ = U_0` extracted from a conservative state `U : Fin 5 → ℝ`. -/
def eulerDensity (U : Fin 5 → ℝ) : ℝ := U 0
lemma eulerDensity_def (U : Fin 5 → ℝ) : eulerDensity U = U 0 := by rfl
@[simp, grind =] lemma eulerDensity_apply (U : Fin 5 → ℝ) : eulerDensity U = U 0 := by rfl

/-- Velocity component `u = (ρ u) / ρ = U_1 / U_0` in the `x`-direction. -/
noncomputable def eulerVelX (U : Fin 5 → ℝ) : ℝ := U 1 / U 0
lemma eulerVelX_def (U : Fin 5 → ℝ) : eulerVelX U = U 1 / U 0 := by rfl
@[simp, grind =] lemma eulerVelX_apply (U : Fin 5 → ℝ) : eulerVelX U = U 1 / U 0 := by rfl

/-- Velocity component `v = (ρ v) / ρ = U_2 / U_0` in the `y`-direction. -/
noncomputable def eulerVelY (U : Fin 5 → ℝ) : ℝ := U 2 / U 0
lemma eulerVelY_def (U : Fin 5 → ℝ) : eulerVelY U = U 2 / U 0 := by rfl
@[simp, grind =] lemma eulerVelY_apply (U : Fin 5 → ℝ) : eulerVelY U = U 2 / U 0 := by rfl

/-- Reactant mass fraction `Y = (ρ Y) / ρ = U_4 / U_0`. -/
noncomputable def eulerMassFrac (U : Fin 5 → ℝ) : ℝ := U 4 / U 0
lemma eulerMassFrac_def (U : Fin 5 → ℝ) : eulerMassFrac U = U 4 / U 0 := by rfl
@[simp, grind =] lemma eulerMassFrac_apply (U : Fin 5 → ℝ) : eulerMassFrac U = U 4 / U 0 := by rfl

/-- Thermodynamic pressure `p = (γ - 1) (E - (1 / 2) ρ (u^2 + v^2) - ρ q Y)`. -/
noncomputable def eulerPressure (γ q : ℝ) (U : Fin 5 → ℝ) : ℝ :=
  (γ - 1) * (U 3 - (1 / 2) * U 0 * (eulerVelX U ^ 2 + eulerVelY U ^ 2) - U 0 * q * eulerMassFrac U)

lemma eulerPressure_def (γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerPressure γ q U = (γ - 1) *
      (U 3 - (1 / 2) * U 0 * (eulerVelX U ^ 2 + eulerVelY U ^ 2) -
        U 0 * q * eulerMassFrac U) := by rfl

@[grind =] lemma eulerPressure_apply (γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerPressure γ q U = (γ - 1) *
      (U 3 - (1 / 2) * U 0 * (eulerVelX U ^ 2 + eulerVelY U ^ 2) -
        U 0 * q * eulerMassFrac U) := by rfl

/-- Temperature `T = p / ρ` recovered from the conservative state `U : Fin 5 → ℝ`. -/
noncomputable def eulerTemperature (γ q : ℝ) (U : Fin 5 → ℝ) : ℝ :=
  eulerPressure γ q U / U 0

lemma eulerTemperature_def (γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerTemperature γ q U = eulerPressure γ q U / U 0 := by rfl

@[grind =] lemma eulerTemperature_apply (γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerTemperature γ q U = eulerPressure γ q U / U 0 := by rfl

/-- Convective flux `F(U) = (ρ u, ρ u^2 + p, ρ u v, (E + p) u, ρ u Y)^T` in the `x`-direction. -/
noncomputable def eulerFluxX (γ q : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![U 1, U 0 * eulerVelX U ^ 2 + eulerPressure γ q U, U 0 * eulerVelX U * eulerVelY U,
    (U 3 + eulerPressure γ q U) * eulerVelX U, U 0 * eulerVelX U * eulerMassFrac U]

lemma eulerFluxX_def (γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerFluxX γ q U =
      ![U 1, U 0 * eulerVelX U ^ 2 + eulerPressure γ q U, U 0 * eulerVelX U * eulerVelY U,
        (U 3 + eulerPressure γ q U) * eulerVelX U, U 0 * eulerVelX U * eulerMassFrac U] := by rfl

@[simp, grind =] lemma eulerFluxX_zero (γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerFluxX γ q U 0 = U 1 := by rfl
@[simp, grind =] lemma eulerFluxX_one (γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerFluxX γ q U 1 = U 0 * eulerVelX U ^ 2 + eulerPressure γ q U := by rfl
@[simp, grind =] lemma eulerFluxX_two (γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerFluxX γ q U 2 = U 0 * eulerVelX U * eulerVelY U := by rfl
@[simp, grind =] lemma eulerFluxX_three (γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerFluxX γ q U 3 = (U 3 + eulerPressure γ q U) * eulerVelX U := by rfl
@[simp, grind =] lemma eulerFluxX_four (γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerFluxX γ q U 4 = U 0 * eulerVelX U * eulerMassFrac U := by rfl

/-- Convective flux `G(U) = (ρ v, ρ u v, ρ v^2 + p, (E + p) v, ρ v Y)^T` in the `y`-direction. -/
noncomputable def eulerFluxY (γ q : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![U 2, U 0 * eulerVelX U * eulerVelY U, U 0 * eulerVelY U ^ 2 + eulerPressure γ q U,
    (U 3 + eulerPressure γ q U) * eulerVelY U, U 0 * eulerVelY U * eulerMassFrac U]

lemma eulerFluxY_def (γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerFluxY γ q U =
      ![U 2, U 0 * eulerVelX U * eulerVelY U, U 0 * eulerVelY U ^ 2 + eulerPressure γ q U,
        (U 3 + eulerPressure γ q U) * eulerVelY U, U 0 * eulerVelY U * eulerMassFrac U] := by rfl

@[simp, grind =] lemma eulerFluxY_zero (γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerFluxY γ q U 0 = U 2 := by rfl
@[simp, grind =] lemma eulerFluxY_one (γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerFluxY γ q U 1 = U 0 * eulerVelX U * eulerVelY U := by rfl
@[simp, grind =] lemma eulerFluxY_two (γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerFluxY γ q U 2 = U 0 * eulerVelY U ^ 2 + eulerPressure γ q U := by rfl
@[simp, grind =] lemma eulerFluxY_three (γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerFluxY γ q U 3 = (U 3 + eulerPressure γ q U) * eulerVelY U := by rfl
@[simp, grind =] lemma eulerFluxY_four (γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerFluxY γ q U 4 = U 0 * eulerVelY U * eulerMassFrac U := by rfl

/-- Single-step Arrhenius reaction rate `ω = -K̃ (ρ Y) exp(-T̃ / T)`. -/
noncomputable def arrheniusRate (Ktilde Ttilde γ q : ℝ) (U : Fin 5 → ℝ) : ℝ :=
  -Ktilde * U 4 * Real.exp (-Ttilde / eulerTemperature γ q U)

lemma arrheniusRate_def (Ktilde Ttilde γ q : ℝ) (U : Fin 5 → ℝ) :
    arrheniusRate Ktilde Ttilde γ q U =
      -Ktilde * U 4 * Real.exp (-Ttilde / eulerTemperature γ q U) := by rfl

@[grind =] lemma arrheniusRate_apply (Ktilde Ttilde γ q : ℝ) (U : Fin 5 → ℝ) :
    arrheniusRate Ktilde Ttilde γ q U =
      -Ktilde * U 4 * Real.exp (-Ttilde / eulerTemperature γ q U) := by rfl

/-- Arrhenius reactive source vector `S(U) = (0, 0, 0, 0, ω)^T : Fin 5 → ℝ`. -/
noncomputable def eulerArrheniusSource (Ktilde Ttilde γ q : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![0, 0, 0, 0, arrheniusRate Ktilde Ttilde γ q U]

lemma eulerArrheniusSource_def (Ktilde Ttilde γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerArrheniusSource Ktilde Ttilde γ q U =
      ![0, 0, 0, 0, arrheniusRate Ktilde Ttilde γ q U] := by rfl

@[simp, grind =] lemma eulerArrheniusSource_zero (Ktilde Ttilde γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerArrheniusSource Ktilde Ttilde γ q U 0 = 0 := by rfl
@[simp, grind =] lemma eulerArrheniusSource_one (Ktilde Ttilde γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerArrheniusSource Ktilde Ttilde γ q U 1 = 0 := by rfl
@[simp, grind =] lemma eulerArrheniusSource_two (Ktilde Ttilde γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerArrheniusSource Ktilde Ttilde γ q U 2 = 0 := by rfl
@[simp, grind =] lemma eulerArrheniusSource_three (Ktilde Ttilde γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerArrheniusSource Ktilde Ttilde γ q U 3 = 0 := by rfl
@[simp, grind =] lemma eulerArrheniusSource_four (Ktilde Ttilde γ q : ℝ) (U : Fin 5 → ℝ) :
    eulerArrheniusSource Ktilde Ttilde γ q U 4 = arrheniusRate Ktilde Ttilde γ q U := by rfl

/-! #### Guarded Primitive–Conservative Round-Trip Identities -/

@[grind =] lemma eulerDensity_conservativeState (γ q ρ u v p Y : ℝ) :
    eulerDensity (eulerConservativeState γ q ρ u v p Y) = ρ := by rfl

/-- Recovery of `u` from `eulerConservativeState` for nonzero density `ρ ≠ 0`. -/
theorem eulerVelX_conservativeState (γ q : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (u v p Y : ℝ) :
    eulerVelX (eulerConservativeState γ q ρ u v p Y) = u := by simp [hρ]

/-- Recovery of `v` from `eulerConservativeState` for nonzero density `ρ ≠ 0`. -/
theorem eulerVelY_conservativeState (γ q : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (u v p Y : ℝ) :
    eulerVelY (eulerConservativeState γ q ρ u v p Y) = v := by simp [hρ]

/-- Recovery of reactant mass fraction `Y` from `eulerConservativeState` for `ρ ≠ 0`. -/
theorem eulerMassFrac_conservativeState (γ q : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (u v p Y : ℝ) :
    eulerMassFrac (eulerConservativeState γ q ρ u v p Y) = Y := by simp [hρ]

/-- Recovery of pressure `p` from `eulerConservativeState` for `ρ ≠ 0` and `γ ≠ 1`. -/
@[simp] theorem eulerPressure_conservativeState {γ : ℝ} (q : ℝ) {ρ : ℝ} (u v p Y : ℝ)
    (hρ : ρ ≠ 0) (hγ : γ ≠ 1) :
    eulerPressure γ q (eulerConservativeState γ q ρ u v p Y) = p := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [eulerPressure_def]
  simp only [eulerVelX_conservativeState γ q hρ, eulerVelY_conservativeState γ q hρ,
    eulerMassFrac_conservativeState γ q hρ, eulerConservativeState_zero,
    eulerConservativeState_three, eulerTotalEnergy_def]
  field_simp; ring

/-- Recovery of temperature `T = p / ρ` from `eulerConservativeState` for `ρ ≠ 0` and `γ ≠ 1`. -/
@[simp] theorem eulerTemperature_conservativeState {γ : ℝ} (q : ℝ) {ρ : ℝ} (u v p Y : ℝ)
    (hρ : ρ ≠ 0) (hγ : γ ≠ 1) :
    eulerTemperature γ q (eulerConservativeState γ q ρ u v p Y) = p / ρ := by
  rw [eulerTemperature_def, eulerPressure_conservativeState q u v p Y hρ hγ,
    eulerConservativeState_zero]

/-- Primitive-variable form of the `x`-flux `F(U)` for `ρ ≠ 0` and `γ ≠ 1`. -/
theorem eulerFluxX_conservativeState {γ : ℝ} (q : ℝ) {ρ : ℝ} (u v p Y : ℝ)
    (hρ : ρ ≠ 0) (hγ : γ ≠ 1) :
    eulerFluxX γ q (eulerConservativeState γ q ρ u v p Y) =
      ![ρ * u, ρ * u ^ 2 + p, ρ * u * v, (eulerTotalEnergy γ q ρ u v p Y + p) * u,
        ρ * u * Y] := by
  ext k; fin_cases k <;> simp [eulerPressure_conservativeState q u v p Y hρ hγ, hρ]

/-- Primitive-variable form of the `y`-flux `G(U)` for `ρ ≠ 0` and `γ ≠ 1`. -/
theorem eulerFluxY_conservativeState {γ : ℝ} (q : ℝ) {ρ : ℝ} (u v p Y : ℝ)
    (hρ : ρ ≠ 0) (hγ : γ ≠ 1) :
    eulerFluxY γ q (eulerConservativeState γ q ρ u v p Y) =
      ![ρ * v, ρ * u * v, ρ * v ^ 2 + p, (eulerTotalEnergy γ q ρ u v p Y + p) * v,
        ρ * v * Y] := by
  ext k; fin_cases k <;> simp [eulerPressure_conservativeState q u v p Y hρ hγ, hρ]

/-- Primitive-variable form of the Arrhenius reaction rate `ω` for `ρ ≠ 0` and `γ ≠ 1`. -/
theorem arrheniusRate_conservativeState (Ktilde Ttilde : ℝ) {γ : ℝ} (q : ℝ) {ρ : ℝ}
    (u v p Y : ℝ) (hρ : ρ ≠ 0) (hγ : γ ≠ 1) :
    arrheniusRate Ktilde Ttilde γ q (eulerConservativeState γ q ρ u v p Y) =
      -Ktilde * (ρ * Y) * Real.exp (-Ttilde / (p / ρ)) := by
  rw [arrheniusRate_def, eulerTemperature_conservativeState q u v p Y hρ hγ,
    eulerConservativeState_four]

/-- Primitive-variable form of the Arrhenius source vector `S(U)` for `ρ ≠ 0` and `γ ≠ 1`. -/
theorem eulerArrheniusSource_conservativeState (Ktilde Ttilde : ℝ) {γ : ℝ} (q : ℝ) {ρ : ℝ}
    (u v p Y : ℝ) (hρ : ρ ≠ 0) (hγ : γ ≠ 1) :
    eulerArrheniusSource Ktilde Ttilde γ q (eulerConservativeState γ q ρ u v p Y) =
      ![0, 0, 0, 0, -Ktilde * (ρ * Y) * Real.exp (-Ttilde / (p / ρ))] := by
  rw [eulerArrheniusSource_def, arrheniusRate_conservativeState Ktilde Ttilde q u v p Y hρ hγ]

/-- Round-trip reconstruction of any conservative state `U : Fin 5 → ℝ` with `U 0 ≠ 0` and `γ ≠ 1`
from its extracted primitive variables. -/
theorem eulerConservativeState_reconstruct {γ : ℝ} (q : ℝ) {U : Fin 5 → ℝ}
    (hρ : U 0 ≠ 0) (hγ : γ ≠ 1) :
    eulerConservativeState γ q (eulerDensity U) (eulerVelX U) (eulerVelY U)
      (eulerPressure γ q U) (eulerMassFrac U) = U := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext k; fin_cases k
  · rfl
  · simp [mul_div_cancel₀ _ hρ]
  · simp [mul_div_cancel₀ _ hρ]
  · simp only [eulerConservativeState, eulerTotalEnergy_def, eulerDensity_apply, eulerPressure_def]
    change (1 / 2) * U 0 * (eulerVelX U ^ 2 + eulerVelY U ^ 2) +
        (γ - 1) * (U 3 - (1 / 2) * U 0 * (eulerVelX U ^ 2 + eulerVelY U ^ 2) -
          U 0 * q * eulerMassFrac U) / (γ - 1) + U 0 * q * eulerMassFrac U = U 3
    field_simp; ring
  · simp [mul_div_cancel₀ _ hρ]

/-! #### Smoothness of Reactive Euler Fluxes and Arrhenius Source -/

private lemma contDiffAt_proj5 (i : Fin 5) (U : Fin 5 → ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun W : Fin 5 → ℝ ↦ W i) U :=
  (contDiff_apply ℝ (fun _ : Fin 5 ↦ ℝ) i).contDiffAt

/-- Smoothness (`C^∞`) of `eulerPressure γ q` at any conservative state with `U 0 ≠ 0`. -/
theorem contDiffAt_eulerPressure (γ q : ℝ) {U : Fin 5 → ℝ} (hρ : U 0 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (eulerPressure γ q) U := by
  have h0 := fun i ↦ contDiffAt_proj5 i U
  have hvx : ContDiffAt ℝ (⊤ : ℕ∞) eulerVelX U := (h0 1).div (h0 0) hρ
  have hvy : ContDiffAt ℝ (⊤ : ℕ∞) eulerVelY U := (h0 2).div (h0 0) hρ
  have hmf : ContDiffAt ℝ (⊤ : ℕ∞) eulerMassFrac U := (h0 4).div (h0 0) hρ
  refine contDiffAt_const.mul (((h0 3).sub ?_).sub (((h0 0).mul contDiffAt_const).mul hmf))
  exact (contDiffAt_const.mul (h0 0)).mul ((hvx.pow 2).add (hvy.pow 2))

/-- Smoothness (`C^∞`) of `eulerFluxX γ q` at any conservative state with `U 0 ≠ 0`. -/
theorem contDiffAt_eulerFluxX (γ q : ℝ) {U : Fin 5 → ℝ} (hρ : U 0 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (eulerFluxX γ q) U := by
  rw [contDiffAt_pi]
  have h0 := fun i ↦ contDiffAt_proj5 i U
  have hvx : ContDiffAt ℝ (⊤ : ℕ∞) eulerVelX U := (h0 1).div (h0 0) hρ
  have hvy : ContDiffAt ℝ (⊤ : ℕ∞) eulerVelY U := (h0 2).div (h0 0) hρ
  have hmf : ContDiffAt ℝ (⊤ : ℕ∞) eulerMassFrac U := (h0 4).div (h0 0) hρ
  have hp : ContDiffAt ℝ (⊤ : ℕ∞) (eulerPressure γ q) U := contDiffAt_eulerPressure γ q hρ
  intro k; fin_cases k
  · exact h0 1
  · exact ((h0 0).mul (hvx.pow 2)).add hp
  · exact ((h0 0).mul hvx).mul hvy
  · exact ((h0 3).add hp).mul hvx
  · exact ((h0 0).mul hvx).mul hmf

/-- Differentiability of `eulerFluxX γ q` at any conservative state with `U 0 ≠ 0`. -/
theorem differentiableAt_eulerFluxX (γ q : ℝ) {U : Fin 5 → ℝ} (hρ : U 0 ≠ 0) :
    DifferentiableAt ℝ (eulerFluxX γ q) U :=
  (contDiffAt_eulerFluxX γ q hρ).differentiableAt (by simp)

/-- Smoothness (`C^∞`) of `eulerFluxY γ q` at any conservative state with `U 0 ≠ 0`. -/
theorem contDiffAt_eulerFluxY (γ q : ℝ) {U : Fin 5 → ℝ} (hρ : U 0 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (eulerFluxY γ q) U := by
  rw [contDiffAt_pi]
  have h0 := fun i ↦ contDiffAt_proj5 i U
  have hvx : ContDiffAt ℝ (⊤ : ℕ∞) eulerVelX U := (h0 1).div (h0 0) hρ
  have hvy : ContDiffAt ℝ (⊤ : ℕ∞) eulerVelY U := (h0 2).div (h0 0) hρ
  have hmf : ContDiffAt ℝ (⊤ : ℕ∞) eulerMassFrac U := (h0 4).div (h0 0) hρ
  have hp : ContDiffAt ℝ (⊤ : ℕ∞) (eulerPressure γ q) U := contDiffAt_eulerPressure γ q hρ
  intro k; fin_cases k
  · exact h0 2
  · exact ((h0 0).mul hvx).mul hvy
  · exact ((h0 0).mul (hvy.pow 2)).add hp
  · exact ((h0 3).add hp).mul hvy
  · exact ((h0 0).mul hvy).mul hmf

/-- Differentiability of `eulerFluxY γ q` at any conservative state with `U 0 ≠ 0`. -/
theorem differentiableAt_eulerFluxY (γ q : ℝ) {U : Fin 5 → ℝ} (hρ : U 0 ≠ 0) :
    DifferentiableAt ℝ (eulerFluxY γ q) U :=
  (contDiffAt_eulerFluxY γ q hρ).differentiableAt (by simp)

/-- Smoothness (`C^∞`) of `arrheniusRate Ktilde Ttilde γ q` at any conservative state with nonzero
temperature `eulerTemperature γ q U ≠ 0`. -/
theorem contDiffAt_arrheniusRate (Ktilde Ttilde γ q : ℝ) {U : Fin 5 → ℝ}
    (hT : eulerTemperature γ q U ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (arrheniusRate Ktilde Ttilde γ q) U := by
  have hρ : U 0 ≠ 0 := (div_ne_zero_iff.mp hT).2
  have h0 := fun i ↦ contDiffAt_proj5 i U
  have htemp : ContDiffAt ℝ (⊤ : ℕ∞) (eulerTemperature γ q) U :=
    (contDiffAt_eulerPressure γ q hρ).div (h0 0) hρ
  exact (contDiffAt_const.mul (h0 4)).mul
    (Real.contDiff_exp.contDiffAt.comp U (contDiffAt_const.div htemp hT))

/-- Differentiability of `arrheniusRate Ktilde Ttilde γ q` at any state with nonzero temperature. -/
theorem differentiableAt_arrheniusRate (Ktilde Ttilde γ q : ℝ) {U : Fin 5 → ℝ}
    (hT : eulerTemperature γ q U ≠ 0) :
    DifferentiableAt ℝ (arrheniusRate Ktilde Ttilde γ q) U :=
  (contDiffAt_arrheniusRate Ktilde Ttilde γ q hT).differentiableAt (by simp)

/-- Smoothness (`C^∞`) of `eulerArrheniusSource Ktilde Ttilde γ q` at any conservative state with
nonzero temperature `eulerTemperature γ q U ≠ 0`. -/
theorem contDiffAt_eulerArrheniusSource (Ktilde Ttilde γ q : ℝ) {U : Fin 5 → ℝ}
    (hT : eulerTemperature γ q U ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (eulerArrheniusSource Ktilde Ttilde γ q) U := by
  rw [contDiffAt_pi]
  intro k; fin_cases k
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_arrheniusRate Ktilde Ttilde γ q hT

/-- Differentiability of `eulerArrheniusSource Ktilde Ttilde γ q` at any conservative state with
nonzero temperature `eulerTemperature γ q U ≠ 0`. -/
theorem differentiableAt_eulerArrheniusSource (Ktilde Ttilde γ q : ℝ) {U : Fin 5 → ℝ}
    (hT : eulerTemperature γ q U ≠ 0) :
    DifferentiableAt ℝ (eulerArrheniusSource Ktilde Ttilde γ q) U :=
  (contDiffAt_eulerArrheniusSource Ktilde Ttilde γ q hT).differentiableAt (by simp)

/-! #### Classical 2D Reactive Euler PDE Predicate and Traveling-Wave Solution -/

/-- Classical solution predicate for the two-dimensional reactive Euler system
`∂_t U + ∂_x F(U) + ∂_y G(U) = S(U)` on a spatial domain `Ω ⊆ ℝ^2`. -/
def IsReactiveEulerSolution2D (γ q Ktilde Ttilde : ℝ)
    (U : ℝ → (Fin 2 → ℝ) → (Fin 5 → ℝ)) (Ω : Set (Fin 2 → ℝ)) : Prop :=
  γ ≠ 1 ∧ ∀ t : ℝ, ∀ xy ∈ Ω,
    U t xy 0 ≠ 0 ∧
      eulerTemperature γ q (U t xy) ≠ 0 ∧
      DifferentiableAt ℝ (fun τ ↦ U τ xy) t ∧
      DifferentiableAt ℝ (fun s ↦ eulerFluxX γ q (U t ![s, xy 1])) (xy 0) ∧
      DifferentiableAt ℝ (fun s ↦ eulerFluxY γ q (U t ![xy 0, s])) (xy 1) ∧
      deriv (fun τ ↦ U τ xy) t +
        deriv (fun s ↦ eulerFluxX γ q (U t ![s, xy 1])) (xy 0) +
        deriv (fun s ↦ eulerFluxY γ q (U t ![xy 0, s])) (xy 1) =
      eulerArrheniusSource Ktilde Ttilde γ q (U t xy)

lemma isReactiveEulerSolution2D_def (γ q Ktilde Ttilde : ℝ)
    (U : ℝ → (Fin 2 → ℝ) → (Fin 5 → ℝ)) (Ω : Set (Fin 2 → ℝ)) :
    IsReactiveEulerSolution2D γ q Ktilde Ttilde U Ω =
      (γ ≠ 1 ∧ ∀ t : ℝ, ∀ xy ∈ Ω,
        U t xy 0 ≠ 0 ∧
          eulerTemperature γ q (U t xy) ≠ 0 ∧
          DifferentiableAt ℝ (fun τ ↦ U τ xy) t ∧
          DifferentiableAt ℝ (fun s ↦ eulerFluxX γ q (U t ![s, xy 1])) (xy 0) ∧
          DifferentiableAt ℝ (fun s ↦ eulerFluxY γ q (U t ![xy 0, s])) (xy 1) ∧
          deriv (fun τ ↦ U τ xy) t +
            deriv (fun s ↦ eulerFluxX γ q (U t ![s, xy 1])) (xy 0) +
            deriv (fun s ↦ eulerFluxY γ q (U t ![xy 0, s])) (xy 1) =
          eulerArrheniusSource Ktilde Ttilde γ q (U t xy)) := by rfl

@[simp, grind =] lemma isReactiveEulerSolution2D_iff {γ q Ktilde Ttilde : ℝ}
    {U : ℝ → (Fin 2 → ℝ) → (Fin 5 → ℝ)} {Ω : Set (Fin 2 → ℝ)} :
    IsReactiveEulerSolution2D γ q Ktilde Ttilde U Ω ↔
      γ ≠ 1 ∧ ∀ t : ℝ, ∀ xy ∈ Ω,
        U t xy 0 ≠ 0 ∧
          eulerTemperature γ q (U t xy) ≠ 0 ∧
          DifferentiableAt ℝ (fun τ ↦ U τ xy) t ∧
          DifferentiableAt ℝ (fun s ↦ eulerFluxX γ q (U t ![s, xy 1])) (xy 0) ∧
          DifferentiableAt ℝ (fun s ↦ eulerFluxY γ q (U t ![xy 0, s])) (xy 1) ∧
          deriv (fun τ ↦ U τ xy) t +
            deriv (fun s ↦ eulerFluxX γ q (U t ![s, xy 1])) (xy 0) +
            deriv (fun s ↦ eulerFluxY γ q (U t ![xy 0, s])) (xy 1) =
          eulerArrheniusSource Ktilde Ttilde γ q (U t xy) := by rfl

/-- Smooth traveling-wave conservative state with `ρ(t, x, y) = 1 + (3 / 10) sin(2π (x + y - t))`,
`u = 1`, `v = 0`, `p = 1`, and `Y = 0`. -/
noncomputable def reactiveEulerWave2D (γ q : ℝ) (t : ℝ) (xy : Fin 2 → ℝ) : Fin 5 → ℝ :=
  eulerConservativeState γ q
    (1 + (3 / 10) * Real.sin (2 * Real.pi * (xy 0 + xy 1 - t))) 1 0 1 0

lemma reactiveEulerWave2D_def (γ q : ℝ) (t : ℝ) (xy : Fin 2 → ℝ) :
    reactiveEulerWave2D γ q t xy =
      eulerConservativeState γ q
        (1 + (3 / 10) * Real.sin (2 * Real.pi * (xy 0 + xy 1 - t))) 1 0 1 0 := by rfl

@[grind =] lemma reactiveEulerWave2D_apply (γ q : ℝ) (t : ℝ) (xy : Fin 2 → ℝ) :
    reactiveEulerWave2D γ q t xy =
      eulerConservativeState γ q
        (1 + (3 / 10) * Real.sin (2 * Real.pi * (xy 0 + xy 1 - t))) 1 0 1 0 := by rfl

/-- Strict positivity (`ρ ≥ 7 / 10 > 0`) of the density of `reactiveEulerWave2D` everywhere. -/
theorem eulerDensity_reactiveEulerWave2D_pos (γ q t : ℝ) (xy : Fin 2 → ℝ) :
    0 < reactiveEulerWave2D γ q t xy 0 := by
  simp only [reactiveEulerWave2D_def, eulerConservativeState_zero]
  linarith [Real.neg_one_le_sin (2 * Real.pi * (xy 0 + xy 1 - t))]

/-- For every `γ ≠ 1` and arbitrary `(q, Ktilde, Ttilde)`, the smooth non-constant traveling wave
`reactiveEulerWave2D γ q` satisfies `IsReactiveEulerSolution2D` on all of `ℝ^2`. -/
theorem isReactiveEulerSolution2D_reactiveEulerWave2D {γ : ℝ} (hγ : γ ≠ 1)
    (q Ktilde Ttilde : ℝ) :
    IsReactiveEulerSolution2D γ q Ktilde Ttilde (reactiveEulerWave2D γ q) Set.univ := by
  refine ⟨hγ, fun t xy _ ↦ ?_⟩
  let ρfun : ℝ → (Fin 2 → ℝ) → ℝ :=
    fun τ z ↦ 1 + (3 / 10) * Real.sin (2 * Real.pi * (z 0 + z 1 - τ))
  have hρ_ne : ∀ τ z, ρfun τ z ≠ 0 :=
    fun τ z ↦ (eulerDensity_reactiveEulerWave2D_pos γ q τ z).ne'
  have hT_ne : eulerTemperature γ q (reactiveEulerWave2D γ q t xy) ≠ 0 := by
    rw [reactiveEulerWave2D_def,
      eulerTemperature_conservativeState q 1 0 1 0 (hρ_ne t xy) hγ]
    exact div_ne_zero one_ne_zero (hρ_ne t xy)
  have hFX : ∀ s, eulerFluxX γ q (reactiveEulerWave2D γ q t ![s, xy 1]) =
      ![ρfun t ![s, xy 1], ρfun t ![s, xy 1] + 1, 0,
        (1 / 2) * ρfun t ![s, xy 1] + 1 / (γ - 1) + 1, 0] := by
    intro s
    rw [reactiveEulerWave2D_def, eulerFluxX_conservativeState q 1 0 1 0 (hρ_ne t ![s, xy 1]) hγ]
    ext k; fin_cases k
    · simp [ρfun]
    · simp [ρfun]
    · simp
    · simp [eulerTotalEnergy_def, ρfun]
    · simp
  have hFY : ∀ s, eulerFluxY γ q (reactiveEulerWave2D γ q t ![xy 0, s]) = ![0, 0, 1, 0, 0] := by
    intro s
    rw [reactiveEulerWave2D_def, eulerFluxY_conservativeState q 1 0 1 0 (hρ_ne t ![xy 0, s]) hγ]
    ext k; fin_cases k <;> simp
  have hU : ∀ τ, reactiveEulerWave2D γ q τ xy =
      ![ρfun τ xy, ρfun τ xy, 0, (1 / 2) * ρfun τ xy + 1 / (γ - 1), 0] := by
    intro τ; ext k; fin_cases k <;> simp [reactiveEulerWave2D_def, eulerTotalEnergy_def, ρfun]
  have hS : eulerArrheniusSource Ktilde Ttilde γ q (reactiveEulerWave2D γ q t xy) = 0 := by
    ext k; fin_cases k <;> simp [reactiveEulerWave2D_def, arrheniusRate_def]
  let ωt : ℝ := -(3 / 10) * (2 * Real.pi) * Real.cos (2 * Real.pi * (xy 0 + xy 1 - t))
  let ωx : ℝ := (3 / 10) * (2 * Real.pi) * Real.cos (2 * Real.pi * (xy 0 + xy 1 - t))
  have hdt_ρ : HasDerivAt (fun τ ↦ ρfun τ xy) ωt t := by
    have hin : HasDerivAt (fun τ ↦ 2 * Real.pi * (xy 0 + xy 1 - τ)) (-(2 * Real.pi)) t := by
      simpa using ((hasDerivAt_const t (xy 0 + xy 1)).sub (hasDerivAt_id t)).const_mul (2 * Real.pi)
    exact ((hin.sin.const_mul (3 / 10 : ℝ)).const_add 1).congr_deriv (by simp [ωt]; ring)
  have hdx_ρ : HasDerivAt (fun s ↦ ρfun t ![s, xy 1]) ωx (xy 0) := by
    have hin : HasDerivAt (fun s ↦ 2 * Real.pi * (s + xy 1 - t)) (2 * Real.pi) (xy 0) := by
      simpa using (((hasDerivAt_id (xy 0)).add_const (xy 1)).sub_const t).const_mul (2 * Real.pi)
    exact ((hin.sin.const_mul (3 / 10 : ℝ)).const_add 1).congr_deriv (by simp [ωx]; ring)
  have hdt_vec : HasDerivAt (fun τ ↦ reactiveEulerWave2D γ q τ xy)
      ![ωt, ωt, 0, (1 / 2) * ωt, 0] t := by
    simp_rw [hU]
    rw [hasDerivAt_pi]; intro k; fin_cases k
    · exact hdt_ρ
    · exact hdt_ρ
    · exact hasDerivAt_const t 0
    · simpa using (hdt_ρ.const_mul (1 / 2 : ℝ)).add_const (1 / (γ - 1))
    · exact hasDerivAt_const t 0
  have hdx_vec : HasDerivAt (fun s ↦ eulerFluxX γ q (reactiveEulerWave2D γ q t ![s, xy 1]))
      ![ωx, ωx, 0, (1 / 2) * ωx, 0] (xy 0) := by
    simp_rw [hFX]
    rw [hasDerivAt_pi]; intro k; fin_cases k
    · exact hdx_ρ
    · simpa using hdx_ρ.add_const 1
    · exact hasDerivAt_const (xy 0) 0
    · simpa using ((hdx_ρ.const_mul (1 / 2 : ℝ)).add_const (1 / (γ - 1))).add_const 1
    · exact hasDerivAt_const (xy 0) 0
  have hdy_vec : HasDerivAt (fun s ↦ eulerFluxY γ q (reactiveEulerWave2D γ q t ![xy 0, s]))
      0 (xy 1) := by
    simp_rw [hFY]; exact hasDerivAt_const (xy 1) ![0, 0, 1, 0, 0]
  refine ⟨hρ_ne t xy, hT_ne, hdt_vec.differentiableAt, hdx_vec.differentiableAt,
    hdy_vec.differentiableAt, ?_⟩
  rw [hS, hdt_vec.deriv, hdx_vec.deriv, hdy_vec.deriv]
  ext k; fin_cases k <;> simp [ωt, ωx]

end ReactiveEulerState

/-! ### 2. Local Normal–Tangent Coordinate Rotation and Rotational Covariance -/

section RotationMatrices

/-- Two-dimensional coordinate rotation matrix `T(θ) = [[cos θ, sin θ], [-sin θ, cos θ]]`. -/
noncomputable def coordRotMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => Real.cos θ | 0, 1 => Real.sin θ | 1, 0 => -Real.sin θ | _, _ => Real.cos θ

lemma coordRotMatrix_def (θ : ℝ) :
    coordRotMatrix θ = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => Real.cos θ | 0, 1 => Real.sin θ | 1, 0 => -Real.sin θ | _, _ => Real.cos θ := by rfl

@[simp, grind =] lemma coordRotMatrix_zero_zero (θ : ℝ) :
    coordRotMatrix θ 0 0 = Real.cos θ := by rfl
@[simp, grind =] lemma coordRotMatrix_zero_one (θ : ℝ) : coordRotMatrix θ 0 1 = Real.sin θ := by rfl
@[simp, grind =] lemma coordRotMatrix_one_zero (θ : ℝ) :
    coordRotMatrix θ 1 0 = -Real.sin θ := by rfl
@[simp, grind =] lemma coordRotMatrix_one_one (θ : ℝ) : coordRotMatrix θ 1 1 = Real.cos θ := by rfl

/-- Five-dimensional conservative-state block rotation matrix
`T_5(θ) = diag(1, coordRotMatrix θ, 1, 1)` acting on `(ρ, ρ u, ρ v, E, ρ Y)^T`. -/
noncomputable def stateRotMatrix (θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 | 1, 1 => Real.cos θ | 1, 2 => Real.sin θ | 2, 1 => -Real.sin θ
    | 2, 2 => Real.cos θ | 3, 3 => 1 | 4, 4 => 1 | _, _ => 0

lemma stateRotMatrix_def (θ : ℝ) :
    stateRotMatrix θ = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 1 | 1, 1 => Real.cos θ | 1, 2 => Real.sin θ | 2, 1 => -Real.sin θ
      | 2, 2 => Real.cos θ | 3, 3 => 1 | 4, 4 => 1 | _, _ => 0 := by rfl

@[simp, grind =] lemma coordRotMatrix_zero : coordRotMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] lemma coordRotMatrix_transpose (θ : ℝ) :
    (coordRotMatrix θ)ᵀ = coordRotMatrix (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Composition law `coordRotMatrix θ₁ * coordRotMatrix θ₂ = coordRotMatrix (θ₁ + θ₂)`. -/
@[simp, grind =] theorem coordRotMatrix_mul (θ₁ θ₂ : ℝ) :
    coordRotMatrix θ₁ * coordRotMatrix θ₂ = coordRotMatrix (θ₁ + θ₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Right inverse identity `coordRotMatrix θ * coordRotMatrix (-θ) = 1`. -/
@[grind =] theorem coordRotMatrix_mul_neg (θ : ℝ) :
    coordRotMatrix θ * coordRotMatrix (-θ) = 1 := by
  rw [coordRotMatrix_mul, add_neg_cancel, coordRotMatrix_zero]

/-- Left inverse identity `coordRotMatrix (-θ) * coordRotMatrix θ = 1`. -/
@[grind =] theorem coordRotMatrix_neg_mul (θ : ℝ) :
    coordRotMatrix (-θ) * coordRotMatrix θ = 1 := by
  rw [coordRotMatrix_mul, neg_add_cancel, coordRotMatrix_zero]

/-- Determinant `det (coordRotMatrix θ) = 1`. -/
@[simp, grind =] theorem det_coordRotMatrix (θ : ℝ) : (coordRotMatrix θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [coordRotMatrix_zero_zero, coordRotMatrix_one_one, coordRotMatrix_zero_one,
    coordRotMatrix_one_zero]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Matrix inverse identity `(coordRotMatrix θ)⁻¹ = coordRotMatrix (-θ)`. -/
@[simp, grind =] theorem coordRotMatrix_inv (θ : ℝ) :
    (coordRotMatrix θ)⁻¹ = coordRotMatrix (-θ) :=
  Matrix.inv_eq_right_inv (coordRotMatrix_mul_neg θ)

@[simp, grind =] lemma coordRotMatrix_mulVec_zero (θ : ℝ) (xy : Fin 2 → ℝ) :
    (coordRotMatrix θ *ᵥ xy) 0 = Real.cos θ * xy 0 + Real.sin θ * xy 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
@[simp, grind =] lemma coordRotMatrix_mulVec_one (θ : ℝ) (xy : Fin 2 → ℝ) :
    (coordRotMatrix θ *ᵥ xy) 1 = -Real.sin θ * xy 0 + Real.cos θ * xy 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =] lemma stateRotMatrix_zero : stateRotMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [stateRotMatrix_def]
@[simp, grind =] lemma stateRotMatrix_transpose (θ : ℝ) :
    (stateRotMatrix θ)ᵀ = stateRotMatrix (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [stateRotMatrix_def]

/-- Composition law `stateRotMatrix θ₁ * stateRotMatrix θ₂ = stateRotMatrix (θ₁ + θ₂)`. -/
@[simp, grind =] theorem stateRotMatrix_mul (θ₁ θ₂ : ℝ) :
    stateRotMatrix θ₁ * stateRotMatrix θ₂ = stateRotMatrix (θ₁ + θ₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five, stateRotMatrix_def, Real.cos_add, Real.sin_add] <;>
    ring

/-- Right inverse identity `stateRotMatrix θ * stateRotMatrix (-θ) = 1`. -/
@[grind =] theorem stateRotMatrix_mul_neg (θ : ℝ) :
    stateRotMatrix θ * stateRotMatrix (-θ) = 1 := by
  rw [stateRotMatrix_mul, add_neg_cancel, stateRotMatrix_zero]

/-- Left inverse identity `stateRotMatrix (-θ) * stateRotMatrix θ = 1`. -/
@[grind =] theorem stateRotMatrix_neg_mul (θ : ℝ) :
    stateRotMatrix (-θ) * stateRotMatrix θ = 1 := by
  rw [stateRotMatrix_mul, neg_add_cancel, stateRotMatrix_zero]

/-- Matrix inverse identity `(stateRotMatrix θ)⁻¹ = stateRotMatrix (-θ)`. -/
@[simp, grind =] theorem stateRotMatrix_inv (θ : ℝ) :
    (stateRotMatrix θ)⁻¹ = stateRotMatrix (-θ) :=
  Matrix.inv_eq_right_inv (stateRotMatrix_mul_neg θ)

/-- Determinant `det (stateRotMatrix θ) = 1`. -/
@[simp, grind =] theorem det_stateRotMatrix (θ : ℝ) : (stateRotMatrix θ).det = 1 := by
  let B : Matrix (Fin 5) (Fin 5) ℝ := stateRotMatrix θ
  let B1 : Matrix (Fin 4) (Fin 4) ℝ := B.submatrix Fin.succ (Fin.succAbove 0)
  have hrow0 : ∀ j : Fin 5, j ≠ 0 → B 0 j = 0 := by
    intro j hj; fin_cases j
    · exact absurd rfl hj
    · rfl
    · rfl
    · rfl
    · rfl
  have hB0 : B.det = B1.det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hrow0 j hj])
      (by simp)]
    simp [B, B1, stateRotMatrix_def]
  have hc0 : B1.submatrix Fin.succ (Fin.succAbove 0) =
      Matrix.of fun i j : Fin 3 ↦
        match i.1, j.1 with | 0, 0 => Real.cos θ | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hc1 : B1.submatrix Fin.succ (Fin.succAbove 1) =
      Matrix.of fun i j : Fin 3 ↦
        match i.1, j.1 with | 0, 0 => -Real.sin θ | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdet0 : (B1.submatrix Fin.succ (Fin.succAbove 0)).det = Real.cos θ := by
    rw [hc0, Matrix.det_fin_three]; simp [Matrix.of_apply]
  have hdet1 : (B1.submatrix Fin.succ (Fin.succAbove 1)).det = -Real.sin θ := by
    rw [hc1, Matrix.det_fin_three]; simp [Matrix.of_apply]
  have hB1 : B1.det = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have h00 : B1 0 0 = Real.cos θ := by rfl
    have h01 : B1 0 1 = Real.sin θ := by rfl
    have h02 : B1 0 2 = 0 := by rfl
    have h03 : B1 0 3 = 0 := by rfl
    rw [h00, h01, h02, h03, hdet0, hdet1]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_zero, one_mul]
    ring
  rw [hB0, hB1, add_comm, Real.sin_sq_add_cos_sq]

@[simp, grind =] lemma stateRotMatrix_mulVec_zero (θ : ℝ) (U : Fin 5 → ℝ) :
    (stateRotMatrix θ *ᵥ U) 0 = U 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, stateRotMatrix_def]
@[simp, grind =] lemma stateRotMatrix_mulVec_one (θ : ℝ) (U : Fin 5 → ℝ) :
    (stateRotMatrix θ *ᵥ U) 1 = Real.cos θ * U 1 + Real.sin θ * U 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, stateRotMatrix_def]
@[simp, grind =] lemma stateRotMatrix_mulVec_two (θ : ℝ) (U : Fin 5 → ℝ) :
    (stateRotMatrix θ *ᵥ U) 2 = -Real.sin θ * U 1 + Real.cos θ * U 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, stateRotMatrix_def]
@[simp, grind =] lemma stateRotMatrix_mulVec_three (θ : ℝ) (U : Fin 5 → ℝ) :
    (stateRotMatrix θ *ᵥ U) 3 = U 3 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, stateRotMatrix_def]
@[simp, grind =] lemma stateRotMatrix_mulVec_four (θ : ℝ) (U : Fin 5 → ℝ) :
    (stateRotMatrix θ *ᵥ U) 4 = U 4 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, stateRotMatrix_def]

/-- Conservation of density under `stateRotMatrix θ`. -/
@[grind =] theorem eulerDensity_stateRotMatrix (θ : ℝ) (U : Fin 5 → ℝ) :
    eulerDensity (stateRotMatrix θ *ᵥ U) = eulerDensity U :=
  stateRotMatrix_mulVec_zero θ U

/-- Conservation of reactant mass fraction under `stateRotMatrix θ`. -/
@[grind =] theorem eulerMassFrac_stateRotMatrix (θ : ℝ) (U : Fin 5 → ℝ) :
    eulerMassFrac (stateRotMatrix θ *ᵥ U) = eulerMassFrac U := by simp

/-- Velocity transformation `(û, v̂)^T = coordRotMatrix θ *ᵥ (u, v)^T` on conservative states. -/
theorem eulerVel_stateRotMatrix (θ : ℝ) (U : Fin 5 → ℝ) :
    ![eulerVelX (stateRotMatrix θ *ᵥ U), eulerVelY (stateRotMatrix θ *ᵥ U)] =
      coordRotMatrix θ *ᵥ ![eulerVelX U, eulerVelY U] := by
  ext i; fin_cases i <;> simp <;> ring

/-- Componentwise normal velocity `û = cos θ · u + sin θ · v` under `stateRotMatrix θ`. -/
@[grind =] theorem eulerVelX_stateRotMatrix (θ : ℝ) (U : Fin 5 → ℝ) :
    eulerVelX (stateRotMatrix θ *ᵥ U) = Real.cos θ * eulerVelX U + Real.sin θ * eulerVelY U := by
  simpa using congrFun (eulerVel_stateRotMatrix θ U) 0

/-- Componentwise tangential velocity `v̂ = -sin θ · u + cos θ · v` under `stateRotMatrix θ`. -/
@[grind =] theorem eulerVelY_stateRotMatrix (θ : ℝ) (U : Fin 5 → ℝ) :
    eulerVelY (stateRotMatrix θ *ᵥ U) = -Real.sin θ * eulerVelX U + Real.cos θ * eulerVelY U := by
  simpa using congrFun (eulerVel_stateRotMatrix θ U) 1

/-- Inverse velocity transformation `(u, v)^T = (coordRotMatrix θ)⁻¹ *ᵥ (û, v̂)^T`. -/
theorem eulerVel_inv_coordRotMatrix (θ : ℝ) (U : Fin 5 → ℝ) :
    ![eulerVelX U, eulerVelY U] =
      (coordRotMatrix θ)⁻¹ *ᵥ
        ![eulerVelX (stateRotMatrix θ *ᵥ U), eulerVelY (stateRotMatrix θ *ᵥ U)] := by
  rw [eulerVel_stateRotMatrix, coordRotMatrix_inv, Matrix.mulVec_mulVec, coordRotMatrix_neg_mul,
    Matrix.one_mulVec]

/-- Invariance of pressure `p` under `stateRotMatrix θ`. -/
@[simp] theorem eulerPressure_stateRotMatrix (γ q θ : ℝ) (U : Fin 5 → ℝ) :
    eulerPressure γ q (stateRotMatrix θ *ᵥ U) = eulerPressure γ q U := by
  rw [eulerPressure_def, eulerPressure_def, stateRotMatrix_mulVec_zero, stateRotMatrix_mulVec_three,
    eulerVelX_stateRotMatrix, eulerVelY_stateRotMatrix, eulerMassFrac_stateRotMatrix]
  have hsq : (Real.cos θ * eulerVelX U + Real.sin θ * eulerVelY U) ^ 2 +
      (-Real.sin θ * eulerVelX U + Real.cos θ * eulerVelY U) ^ 2 =
      eulerVelX U ^ 2 + eulerVelY U ^ 2 := by
    have htrig := Real.sin_sq_add_cos_sq θ
    calc
      (Real.cos θ * eulerVelX U + Real.sin θ * eulerVelY U) ^ 2 +
          (-Real.sin θ * eulerVelX U + Real.cos θ * eulerVelY U) ^ 2
          = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (eulerVelX U ^ 2 + eulerVelY U ^ 2) := by ring
      _ = eulerVelX U ^ 2 + eulerVelY U ^ 2 := by rw [htrig, one_mul]
  rw [hsq]

/-- Invariance of temperature `T = p / ρ` under `stateRotMatrix θ`. -/
@[simp] theorem eulerTemperature_stateRotMatrix (γ q θ : ℝ) (U : Fin 5 → ℝ) :
    eulerTemperature γ q (stateRotMatrix θ *ᵥ U) = eulerTemperature γ q U := by
  rw [eulerTemperature_def, eulerTemperature_def, eulerPressure_stateRotMatrix γ q θ U,
    stateRotMatrix_mulVec_zero]

/-- Invariance of the Arrhenius reaction rate `ω` under `stateRotMatrix θ`. -/
@[simp] theorem arrheniusRate_stateRotMatrix (Ktilde Ttilde γ q θ : ℝ) (U : Fin 5 → ℝ) :
    arrheniusRate Ktilde Ttilde γ q (stateRotMatrix θ *ᵥ U) =
      arrheniusRate Ktilde Ttilde γ q U := by
  rw [arrheniusRate_def, arrheniusRate_def, stateRotMatrix_mulVec_four,
    eulerTemperature_stateRotMatrix γ q θ U]

/-- Rotational invariance of the Arrhenius source vector `S(T_5(θ) U) = T_5(θ) S(U)`. -/
theorem eulerArrheniusSource_stateRotMatrix (Ktilde Ttilde γ q θ : ℝ) (U : Fin 5 → ℝ) :
    eulerArrheniusSource Ktilde Ttilde γ q (stateRotMatrix θ *ᵥ U) =
      stateRotMatrix θ *ᵥ eulerArrheniusSource Ktilde Ttilde γ q U := by
  ext k; fin_cases k <;> simp [arrheniusRate_stateRotMatrix Ktilde Ttilde γ q θ U]

/-- Rotational invariance of the Arrhenius source vector in unrotated form `S(T_5(θ) U) = S(U)`. -/
@[simp] theorem eulerArrheniusSource_stateRotMatrix_self (Ktilde Ttilde γ q θ : ℝ)
    (U : Fin 5 → ℝ) :
    eulerArrheniusSource Ktilde Ttilde γ q (stateRotMatrix θ *ᵥ U) =
      eulerArrheniusSource Ktilde Ttilde γ q U := by
  ext k; fin_cases k <;> simp

/-- **Algebraic `x`-flux rotational equivariance** for any conservative state `U`:
`F(T_5(θ) U) = T_5(θ) (cos θ • F(U) + sin θ • G(U))`. -/
theorem eulerFluxX_stateRotMatrix (γ q θ : ℝ) (U : Fin 5 → ℝ) :
    eulerFluxX γ q (stateRotMatrix θ *ᵥ U) =
      stateRotMatrix θ *ᵥ (Real.cos θ • eulerFluxX γ q U + Real.sin θ • eulerFluxY γ q U) := by
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h1 : eulerFluxX γ q (stateRotMatrix θ *ᵥ U) 1 =
      (stateRotMatrix θ *ᵥ (Real.cos θ • eulerFluxX γ q U + Real.sin θ • eulerFluxY γ q U)) 1 := by
    rw [eulerFluxX_one, stateRotMatrix_mulVec_zero, eulerVelX_stateRotMatrix,
      eulerPressure_stateRotMatrix γ q θ U, stateRotMatrix_mulVec_one, Pi.add_apply, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, eulerFluxX_one, eulerFluxY_one, eulerFluxX_two, eulerFluxY_two]
    calc
      U 0 * (Real.cos θ * eulerVelX U + Real.sin θ * eulerVelY U) ^ 2 + eulerPressure γ q U
          = Real.cos θ ^ 2 * (U 0 * eulerVelX U ^ 2) + Real.sin θ ^ 2 * (U 0 * eulerVelY U ^ 2) +
              2 * Real.cos θ * Real.sin θ * (U 0 * eulerVelX U * eulerVelY U) +
              (Real.sin θ ^ 2 + Real.cos θ ^ 2) * eulerPressure γ q U := by
            rw [htrig, one_mul]; ring
      _ = Real.cos θ * (Real.cos θ * (U 0 * eulerVelX U ^ 2 + eulerPressure γ q U) +
              Real.sin θ * (U 0 * eulerVelX U * eulerVelY U)) +
            Real.sin θ * (Real.cos θ * (U 0 * eulerVelX U * eulerVelY U) +
              Real.sin θ * (U 0 * eulerVelY U ^ 2 + eulerPressure γ q U)) := by ring
  have h2 : eulerFluxX γ q (stateRotMatrix θ *ᵥ U) 2 =
      (stateRotMatrix θ *ᵥ (Real.cos θ • eulerFluxX γ q U + Real.sin θ • eulerFluxY γ q U)) 2 := by
    rw [eulerFluxX_two, stateRotMatrix_mulVec_zero, eulerVelX_stateRotMatrix,
      eulerVelY_stateRotMatrix, stateRotMatrix_mulVec_two, Pi.add_apply, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, eulerFluxX_one, eulerFluxY_one, eulerFluxX_two, eulerFluxY_two]
    ring
  have h3 : eulerFluxX γ q (stateRotMatrix θ *ᵥ U) 3 =
      (stateRotMatrix θ *ᵥ (Real.cos θ • eulerFluxX γ q U + Real.sin θ • eulerFluxY γ q U)) 3 := by
    rw [eulerFluxX_three, stateRotMatrix_mulVec_three, stateRotMatrix_mulVec_three,
      eulerPressure_stateRotMatrix γ q θ U, eulerVelX_stateRotMatrix, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, eulerFluxX_three, eulerFluxY_three]
    ring
  have h4 : eulerFluxX γ q (stateRotMatrix θ *ᵥ U) 4 =
      (stateRotMatrix θ *ᵥ (Real.cos θ • eulerFluxX γ q U + Real.sin θ • eulerFluxY γ q U)) 4 := by
    rw [eulerFluxX_four, stateRotMatrix_mulVec_zero, eulerVelX_stateRotMatrix,
      eulerMassFrac_stateRotMatrix, stateRotMatrix_mulVec_four, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, eulerFluxX_four, eulerFluxY_four]
    ring
  ext k; fin_cases k
  · simp [eulerFluxX_def, eulerFluxY_def]
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- **Algebraic `y`-flux rotational equivariance** for any conservative state `U`:
`G(T_5(θ) U) = T_5(θ) (-sin θ • F(U) + cos θ • G(U))`. -/
theorem eulerFluxY_stateRotMatrix (γ q θ : ℝ) (U : Fin 5 → ℝ) :
    eulerFluxY γ q (stateRotMatrix θ *ᵥ U) =
      stateRotMatrix θ *ᵥ
        ((-Real.sin θ) • eulerFluxX γ q U + Real.cos θ • eulerFluxY γ q U) := by
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h1 : eulerFluxY γ q (stateRotMatrix θ *ᵥ U) 1 =
      (stateRotMatrix θ *ᵥ
        ((-Real.sin θ) • eulerFluxX γ q U + Real.cos θ • eulerFluxY γ q U)) 1 := by
    rw [eulerFluxY_one, stateRotMatrix_mulVec_zero, eulerVelX_stateRotMatrix,
      eulerVelY_stateRotMatrix, stateRotMatrix_mulVec_one, Pi.add_apply, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, eulerFluxX_one, eulerFluxY_one, eulerFluxX_two, eulerFluxY_two]
    ring
  have h2 : eulerFluxY γ q (stateRotMatrix θ *ᵥ U) 2 =
      (stateRotMatrix θ *ᵥ
        ((-Real.sin θ) • eulerFluxX γ q U + Real.cos θ • eulerFluxY γ q U)) 2 := by
    rw [eulerFluxY_two, stateRotMatrix_mulVec_zero, eulerVelY_stateRotMatrix,
      eulerPressure_stateRotMatrix γ q θ U, stateRotMatrix_mulVec_two, Pi.add_apply, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, eulerFluxX_one, eulerFluxY_one, eulerFluxX_two, eulerFluxY_two]
    calc
      U 0 * (-Real.sin θ * eulerVelX U + Real.cos θ * eulerVelY U) ^ 2 + eulerPressure γ q U
          = Real.sin θ ^ 2 * (U 0 * eulerVelX U ^ 2) + Real.cos θ ^ 2 * (U 0 * eulerVelY U ^ 2) -
              2 * Real.sin θ * Real.cos θ * (U 0 * eulerVelX U * eulerVelY U) +
              (Real.sin θ ^ 2 + Real.cos θ ^ 2) * eulerPressure γ q U := by
            rw [htrig, one_mul]; ring
      _ = (-Real.sin θ) * ((-Real.sin θ) * (U 0 * eulerVelX U ^ 2 + eulerPressure γ q U) +
              Real.cos θ * (U 0 * eulerVelX U * eulerVelY U)) +
            Real.cos θ * ((-Real.sin θ) * (U 0 * eulerVelX U * eulerVelY U) +
              Real.cos θ * (U 0 * eulerVelY U ^ 2 + eulerPressure γ q U)) := by ring
  have h3 : eulerFluxY γ q (stateRotMatrix θ *ᵥ U) 3 =
      (stateRotMatrix θ *ᵥ
        ((-Real.sin θ) • eulerFluxX γ q U + Real.cos θ • eulerFluxY γ q U)) 3 := by
    rw [eulerFluxY_three, stateRotMatrix_mulVec_three, stateRotMatrix_mulVec_three,
      eulerPressure_stateRotMatrix γ q θ U, eulerVelY_stateRotMatrix, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, eulerFluxX_three, eulerFluxY_three]
    ring
  have h4 : eulerFluxY γ q (stateRotMatrix θ *ᵥ U) 4 =
      (stateRotMatrix θ *ᵥ
        ((-Real.sin θ) • eulerFluxX γ q U + Real.cos θ • eulerFluxY γ q U)) 4 := by
    rw [eulerFluxY_four, stateRotMatrix_mulVec_zero, eulerVelY_stateRotMatrix,
      eulerMassFrac_stateRotMatrix, stateRotMatrix_mulVec_four, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, eulerFluxX_four, eulerFluxY_four]
    ring
  ext k; fin_cases k
  · simp [eulerFluxX_def, eulerFluxY_def]
  · exact h1
  · exact h2
  · exact h3
  · exact h4

end RotationMatrices

/-! #### Differential Rotational Covariance of Flux Divergences and Reactive Euler Solutions -/

section DifferentialCovariance

/-- Spatial coordinate rotation of a conservative state field:
`(rotatedSpatialField θ V) x̂ = T_5(θ) V (T(θ)⁻¹ x̂)`. -/
noncomputable def rotatedSpatialField (θ : ℝ) (V : (Fin 2 → ℝ) → (Fin 5 → ℝ))
    (xyHat : Fin 2 → ℝ) : Fin 5 → ℝ :=
  stateRotMatrix θ *ᵥ V (coordRotMatrix (-θ) *ᵥ xyHat)

lemma rotatedSpatialField_def (θ : ℝ) (V : (Fin 2 → ℝ) → (Fin 5 → ℝ)) :
    rotatedSpatialField θ V = fun xyHat ↦ stateRotMatrix θ *ᵥ V (coordRotMatrix (-θ) *ᵥ xyHat) := by
  rfl

@[simp, grind =] lemma rotatedSpatialField_apply (θ : ℝ) (V : (Fin 2 → ℝ) → (Fin 5 → ℝ))
    (xyHat : Fin 2 → ℝ) :
    rotatedSpatialField θ V xyHat = stateRotMatrix θ *ᵥ V (coordRotMatrix (-θ) *ᵥ xyHat) := by rfl

@[simp, grind =] lemma rotatedSpatialField_zero (V : (Fin 2 → ℝ) → (Fin 5 → ℝ)) :
    rotatedSpatialField 0 V = V := by ext xy k; simp [rotatedSpatialField]

@[simp, grind =] lemma rotatedSpatialField_neg (θ : ℝ) (V : (Fin 2 → ℝ) → (Fin 5 → ℝ)) :
    rotatedSpatialField (-θ) (rotatedSpatialField θ V) = V := by
  ext xy k; simp [rotatedSpatialField, Matrix.mulVec_mulVec]

/-- Time-dependent rotated conservative state field
`Û(t, x̂, ŷ) = T_5(θ) U(t, T(θ)⁻¹ (x̂, ŷ)^T)`. -/
noncomputable def rotatedEulerField (θ : ℝ) (U : ℝ → (Fin 2 → ℝ) → (Fin 5 → ℝ))
    (t : ℝ) (xyHat : Fin 2 → ℝ) : Fin 5 → ℝ :=
  rotatedSpatialField θ (U t) xyHat

lemma rotatedEulerField_def (θ : ℝ) (U : ℝ → (Fin 2 → ℝ) → (Fin 5 → ℝ)) :
    rotatedEulerField θ U = fun t ↦ rotatedSpatialField θ (U t) := by rfl

@[simp, grind =] lemma rotatedEulerField_apply (θ : ℝ) (U : ℝ → (Fin 2 → ℝ) → (Fin 5 → ℝ))
    (t : ℝ) (xyHat : Fin 2 → ℝ) :
    rotatedEulerField θ U t xyHat = stateRotMatrix θ *ᵥ U t (coordRotMatrix (-θ) *ᵥ xyHat) := by rfl

@[simp, grind =] lemma rotatedEulerField_neg (θ : ℝ) (U : ℝ → (Fin 2 → ℝ) → (Fin 5 → ℝ)) :
    rotatedEulerField (-θ) (rotatedEulerField θ U) = U := by ext t xy k; simp

private lemma hasDerivAt_mulVecLeft {n m : Type*} [Fintype n]
    (M : Matrix m n ℝ) {g : ℝ → n → ℝ} {g' : n → ℝ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun τ ↦ M *ᵥ g τ) (M *ᵥ g') t := by
  classical
  rw [hasDerivAt_pi]
  intro i
  change HasDerivAt (fun τ ↦ ∑ j : n, M i j * g τ j) (∑ j : n, M i j * g' j) t
  exact HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi.mp hg j).const_mul (M i j)

private lemma hasDerivAt_xSlice (y : ℝ) (s : ℝ) :
    HasDerivAt (fun ξ ↦ ![ξ, y]) ![1, 0] s := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact hasDerivAt_id s
  · exact hasDerivAt_const s y

private lemma hasDerivAt_ySlice (x : ℝ) (s : ℝ) :
    HasDerivAt (fun η ↦ ![x, η]) ![0, 1] s := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact hasDerivAt_const s x
  · exact hasDerivAt_id s

private lemma hasDerivAt_eulerFluxX_xSlice (γ q : ℝ) {V : (Fin 2 → ℝ) → (Fin 5 → ℝ)}
    {xy : Fin 2 → ℝ} (hV : DifferentiableAt ℝ V xy) (hρ : V xy 0 ≠ 0) :
    HasDerivAt (fun s ↦ eulerFluxX γ q (V ![s, xy 1]))
      (fderiv ℝ (eulerFluxX γ q) (V xy) (fderiv ℝ V xy ![1, 0])) (xy 0) := by
  have hxy : ![xy 0, xy 1] = xy := by ext i; fin_cases i <;> rfl
  have hF : DifferentiableAt ℝ (eulerFluxX γ q) (V xy) := differentiableAt_eulerFluxX γ q hρ
  have hcomp : HasFDerivAt (fun z : Fin 2 → ℝ ↦ eulerFluxX γ q (V z))
      ((fderiv ℝ (eulerFluxX γ q) (V xy)).comp (fderiv ℝ V xy)) ![xy 0, xy 1] := by
    rw [hxy]; exact hF.hasFDerivAt.comp xy hV.hasFDerivAt
  exact hcomp.comp_hasDerivAt (xy 0) (hasDerivAt_xSlice (xy 1) (xy 0))

private lemma hasDerivAt_eulerFluxY_ySlice (γ q : ℝ) {V : (Fin 2 → ℝ) → (Fin 5 → ℝ)}
    {xy : Fin 2 → ℝ} (hV : DifferentiableAt ℝ V xy) (hρ : V xy 0 ≠ 0) :
    HasDerivAt (fun s ↦ eulerFluxY γ q (V ![xy 0, s]))
      (fderiv ℝ (eulerFluxY γ q) (V xy) (fderiv ℝ V xy ![0, 1])) (xy 1) := by
  have hxy : ![xy 0, xy 1] = xy := by ext i; fin_cases i <;> rfl
  have hG : DifferentiableAt ℝ (eulerFluxY γ q) (V xy) := differentiableAt_eulerFluxY γ q hρ
  have hcomp : HasFDerivAt (fun z : Fin 2 → ℝ ↦ eulerFluxY γ q (V z))
      ((fderiv ℝ (eulerFluxY γ q) (V xy)).comp (fderiv ℝ V xy)) ![xy 0, xy 1] := by
    rw [hxy]; exact hG.hasFDerivAt.comp xy hV.hasFDerivAt
  exact hcomp.comp_hasDerivAt (xy 1) (hasDerivAt_ySlice (xy 0) (xy 1))

private lemma hasFDerivAt_rotatedSpatialField (θ : ℝ) {V : (Fin 2 → ℝ) → (Fin 5 → ℝ)}
    {xyHat : Fin 2 → ℝ} (hV : DifferentiableAt ℝ V (coordRotMatrix (-θ) *ᵥ xyHat)) :
    HasFDerivAt (rotatedSpatialField θ V)
      (((stateRotMatrix θ).mulVecLin.toContinuousLinearMap).comp
        ((fderiv ℝ V (coordRotMatrix (-θ) *ᵥ xyHat)).comp
          (coordRotMatrix (-θ)).mulVecLin.toContinuousLinearMap)) xyHat := by
  let M : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (coordRotMatrix (-θ)).mulVecLin.toContinuousLinearMap
  let N : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) := (stateRotMatrix θ).mulVecLin.toContinuousLinearMap
  have hNV : HasFDerivAt (fun z : Fin 2 → ℝ ↦ N (V z)) (N.comp (fderiv ℝ V (M xyHat))) (M xyHat) :=
    N.hasFDerivAt.comp (M xyHat) hV.hasFDerivAt
  exact hNV.comp xyHat M.hasFDerivAt

private lemma fderiv_rotatedSpatialField_e1 (θ : ℝ) {V : (Fin 2 → ℝ) → (Fin 5 → ℝ)}
    {xyHat : Fin 2 → ℝ} (hV : DifferentiableAt ℝ V (coordRotMatrix (-θ) *ᵥ xyHat)) :
    fderiv ℝ (rotatedSpatialField θ V) xyHat ![1, 0] =
      stateRotMatrix θ *ᵥ
        (Real.cos θ • fderiv ℝ V (coordRotMatrix (-θ) *ᵥ xyHat) ![1, 0] +
          Real.sin θ • fderiv ℝ V (coordRotMatrix (-θ) *ᵥ xyHat) ![0, 1]) := by
  rw [(hasFDerivAt_rotatedSpatialField θ hV).fderiv]
  have hMe1 : coordRotMatrix (-θ) *ᵥ ![1, 0] = Real.cos θ • ![1, 0] + Real.sin θ • ![0, 1] := by
    ext i; fin_cases i <;> simp
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, hMe1, map_add, map_smul]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

private lemma fderiv_rotatedSpatialField_e2 (θ : ℝ) {V : (Fin 2 → ℝ) → (Fin 5 → ℝ)}
    {xyHat : Fin 2 → ℝ} (hV : DifferentiableAt ℝ V (coordRotMatrix (-θ) *ᵥ xyHat)) :
    fderiv ℝ (rotatedSpatialField θ V) xyHat ![0, 1] =
      stateRotMatrix θ *ᵥ
        ((-Real.sin θ) • fderiv ℝ V (coordRotMatrix (-θ) *ᵥ xyHat) ![1, 0] +
          Real.cos θ • fderiv ℝ V (coordRotMatrix (-θ) *ᵥ xyHat) ![0, 1]) := by
  rw [(hasFDerivAt_rotatedSpatialField θ hV).fderiv]
  have hMe2 : coordRotMatrix (-θ) *ᵥ ![0, 1] = (-Real.sin θ) • ![1, 0] + Real.cos θ • ![0, 1] := by
    ext i; fin_cases i <;> simp
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, hMe2, map_add, map_smul]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

private lemma fderiv_eulerFluxX_stateRotMatrix (γ q θ : ℝ) {U : Fin 5 → ℝ} (hρ : U 0 ≠ 0) :
    (fderiv ℝ (eulerFluxX γ q) (stateRotMatrix θ *ᵥ U)).comp
        (stateRotMatrix θ).mulVecLin.toContinuousLinearMap =
      (stateRotMatrix θ).mulVecLin.toContinuousLinearMap.comp
        (Real.cos θ • fderiv ℝ (eulerFluxX γ q) U +
          Real.sin θ • fderiv ℝ (eulerFluxY γ q) U) := by
  let N_lin : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) := (stateRotMatrix θ).mulVecLin.toContinuousLinearMap
  have hEq : (fun W : Fin 5 → ℝ ↦ eulerFluxX γ q (stateRotMatrix θ *ᵥ W)) =
      fun W ↦ N_lin (Real.cos θ • eulerFluxX γ q W + Real.sin θ • eulerFluxY γ q W) :=
    funext (eulerFluxX_stateRotMatrix γ q θ)
  have hL : HasFDerivAt (fun W : Fin 5 → ℝ ↦ eulerFluxX γ q (stateRotMatrix θ *ᵥ W))
      ((fderiv ℝ (eulerFluxX γ q) (stateRotMatrix θ *ᵥ U)).comp N_lin) U :=
    (differentiableAt_eulerFluxX γ q (by simpa using hρ)).hasFDerivAt.comp U N_lin.hasFDerivAt
  have hR : HasFDerivAt
      (fun W : Fin 5 → ℝ ↦ N_lin (Real.cos θ • eulerFluxX γ q W + Real.sin θ • eulerFluxY γ q W))
      (N_lin.comp (Real.cos θ • fderiv ℝ (eulerFluxX γ q) U +
        Real.sin θ • fderiv ℝ (eulerFluxY γ q) U)) U :=
    N_lin.hasFDerivAt.comp U
      (((differentiableAt_eulerFluxX γ q hρ).hasFDerivAt.const_smul (Real.cos θ)).add
        ((differentiableAt_eulerFluxY γ q hρ).hasFDerivAt.const_smul (Real.sin θ)))
  exact (hEq ▸ hL).unique hR

private lemma fderiv_eulerFluxY_stateRotMatrix (γ q θ : ℝ) {U : Fin 5 → ℝ} (hρ : U 0 ≠ 0) :
    (fderiv ℝ (eulerFluxY γ q) (stateRotMatrix θ *ᵥ U)).comp
        (stateRotMatrix θ).mulVecLin.toContinuousLinearMap =
      (stateRotMatrix θ).mulVecLin.toContinuousLinearMap.comp
        ((-Real.sin θ) • fderiv ℝ (eulerFluxX γ q) U +
          Real.cos θ • fderiv ℝ (eulerFluxY γ q) U) := by
  let N_lin : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) := (stateRotMatrix θ).mulVecLin.toContinuousLinearMap
  have hEq : (fun W : Fin 5 → ℝ ↦ eulerFluxY γ q (stateRotMatrix θ *ᵥ W)) =
      fun W ↦ N_lin ((-Real.sin θ) • eulerFluxX γ q W + Real.cos θ • eulerFluxY γ q W) :=
    funext (eulerFluxY_stateRotMatrix γ q θ)
  have hL : HasFDerivAt (fun W : Fin 5 → ℝ ↦ eulerFluxY γ q (stateRotMatrix θ *ᵥ W))
      ((fderiv ℝ (eulerFluxY γ q) (stateRotMatrix θ *ᵥ U)).comp N_lin) U :=
    (differentiableAt_eulerFluxY γ q (by simpa using hρ)).hasFDerivAt.comp U N_lin.hasFDerivAt
  have hR : HasFDerivAt
      (fun W : Fin 5 → ℝ ↦
        N_lin ((-Real.sin θ) • eulerFluxX γ q W + Real.cos θ • eulerFluxY γ q W))
      (N_lin.comp ((-Real.sin θ) • fderiv ℝ (eulerFluxX γ q) U +
        Real.cos θ • fderiv ℝ (eulerFluxY γ q) U)) U :=
    N_lin.hasFDerivAt.comp U
      (((differentiableAt_eulerFluxX γ q hρ).hasFDerivAt.const_smul (-Real.sin θ)).add
        ((differentiableAt_eulerFluxY γ q hρ).hasFDerivAt.const_smul (Real.cos θ)))
  exact (hEq ▸ hL).unique hR

/-- **Spatial flux divergence rotational invariance**: for `V` differentiable at
`xy = coordRotMatrix (-θ) *ᵥ xyHat` with `V xy 0 ≠ 0`,
`∂_{x̂} F(V̂) + ∂_{ŷ} G(V̂) = T_5(θ) (∂_x F(V) + ∂_y G(V))`. -/
theorem eulerFluxDiv_rotatedSpatialField (γ q θ : ℝ) {V : (Fin 2 → ℝ) → (Fin 5 → ℝ)}
    {xyHat : Fin 2 → ℝ} (hV : DifferentiableAt ℝ V (coordRotMatrix (-θ) *ᵥ xyHat))
    (hρ : V (coordRotMatrix (-θ) *ᵥ xyHat) 0 ≠ 0) :
    deriv (fun s ↦ eulerFluxX γ q (rotatedSpatialField θ V ![s, xyHat 1])) (xyHat 0) +
        deriv (fun s ↦ eulerFluxY γ q (rotatedSpatialField θ V ![xyHat 0, s])) (xyHat 1) =
      stateRotMatrix θ *ᵥ
        (deriv (fun s ↦ eulerFluxX γ q (V ![s, (coordRotMatrix (-θ) *ᵥ xyHat) 1]))
            ((coordRotMatrix (-θ) *ᵥ xyHat) 0) +
          deriv (fun s ↦ eulerFluxY γ q (V ![(coordRotMatrix (-θ) *ᵥ xyHat) 0, s]))
            ((coordRotMatrix (-θ) *ᵥ xyHat) 1)) := by
  let xy : Fin 2 → ℝ := coordRotMatrix (-θ) *ᵥ xyHat
  let Vhat := rotatedSpatialField θ V
  have hVhat : DifferentiableAt ℝ Vhat xyHat :=
    (hasFDerivAt_rotatedSpatialField θ hV).differentiableAt
  have hρhat : Vhat xyHat 0 ≠ 0 := by simpa [Vhat, rotatedSpatialField_apply, xy] using hρ
  rw [(hasDerivAt_eulerFluxX_xSlice γ q hVhat hρhat).deriv,
    (hasDerivAt_eulerFluxY_ySlice γ q hVhat hρhat).deriv,
    (hasDerivAt_eulerFluxX_xSlice γ q hV hρ).deriv,
    (hasDerivAt_eulerFluxY_ySlice γ q hV hρ).deriv]
  let N_lin : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) := (stateRotMatrix θ).mulVecLin.toContinuousLinearMap
  let dxV := fderiv ℝ V xy ![1, 0]
  let dyV := fderiv ℝ V xy ![0, 1]
  have hF_apply : ∀ W : Fin 5 → ℝ,
      fderiv ℝ (eulerFluxX γ q) (Vhat xyHat) (N_lin W) =
        N_lin (Real.cos θ • fderiv ℝ (eulerFluxX γ q) (V xy) W +
          Real.sin θ • fderiv ℝ (eulerFluxY γ q) (V xy) W) := by
    intro W
    have hcomp := congrFun (congrArg DFunLike.coe (fderiv_eulerFluxX_stateRotMatrix γ q θ hρ)) W
    exact hcomp
  have hG_apply : ∀ W : Fin 5 → ℝ,
      fderiv ℝ (eulerFluxY γ q) (Vhat xyHat) (N_lin W) =
        N_lin ((-Real.sin θ) • fderiv ℝ (eulerFluxX γ q) (V xy) W +
          Real.cos θ • fderiv ℝ (eulerFluxY γ q) (V xy) W) := by
    intro W
    have hcomp := congrFun (congrArg DFunLike.coe (fderiv_eulerFluxY_stateRotMatrix γ q θ hρ)) W
    exact hcomp
  have he1 : fderiv ℝ Vhat xyHat ![1, 0] = N_lin (Real.cos θ • dxV + Real.sin θ • dyV) :=
    fderiv_rotatedSpatialField_e1 θ hV
  have he2 : fderiv ℝ Vhat xyHat ![0, 1] = N_lin ((-Real.sin θ) • dxV + Real.cos θ • dyV) :=
    fderiv_rotatedSpatialField_e2 θ hV
  rw [he1, he2, hF_apply, hG_apply, ← map_add]
  change N_lin _ = N_lin _
  congr 1
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  simp only [map_add, map_smul]
  ext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    Real.cos θ * (Real.cos θ * (fderiv ℝ (eulerFluxX γ q) (V xy)) dxV k +
          Real.sin θ * (fderiv ℝ (eulerFluxX γ q) (V xy)) dyV k) +
        Real.sin θ * (Real.cos θ * (fderiv ℝ (eulerFluxY γ q) (V xy)) dxV k +
          Real.sin θ * (fderiv ℝ (eulerFluxY γ q) (V xy)) dyV k) +
      (-Real.sin θ * (-Real.sin θ * (fderiv ℝ (eulerFluxX γ q) (V xy)) dxV k +
          Real.cos θ * (fderiv ℝ (eulerFluxX γ q) (V xy)) dyV k) +
        Real.cos θ * (-Real.sin θ * (fderiv ℝ (eulerFluxY γ q) (V xy)) dxV k +
          Real.cos θ * (fderiv ℝ (eulerFluxY γ q) (V xy)) dyV k))
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
            ((fderiv ℝ (eulerFluxX γ q) (V xy)) dxV k +
              (fderiv ℝ (eulerFluxY γ q) (V xy)) dyV k) := by ring
    _ = (fderiv ℝ (eulerFluxX γ q) (V xy)) dxV k +
          (fderiv ℝ (eulerFluxY γ q) (V xy)) dyV k := by rw [htrig, one_mul]

/-- **Equivariance of the 2D reactive Euler PDE residual**: for any field `U` differentiable in
time and space at `(t, coordRotMatrix (-θ) *ᵥ xyHat)` with nonzero density, the rotated field's
PDE residual is `stateRotMatrix θ *ᵥ (residual U t (coordRotMatrix (-θ) *ᵥ xyHat))`. -/
theorem reactiveEulerResidual2D_rotatedEulerField (γ q Ktilde Ttilde θ : ℝ)
    {U : ℝ → (Fin 2 → ℝ) → (Fin 5 → ℝ)} {t : ℝ} {xyHat : Fin 2 → ℝ}
    (ht : DifferentiableAt ℝ (fun τ ↦ U τ (coordRotMatrix (-θ) *ᵥ xyHat)) t)
    (hxy : DifferentiableAt ℝ (U t) (coordRotMatrix (-θ) *ᵥ xyHat))
    (hρ : U t (coordRotMatrix (-θ) *ᵥ xyHat) 0 ≠ 0) :
    (deriv (fun τ ↦ rotatedEulerField θ U τ xyHat) t +
      deriv (fun s ↦ eulerFluxX γ q (rotatedEulerField θ U t ![s, xyHat 1])) (xyHat 0) +
      deriv (fun s ↦ eulerFluxY γ q (rotatedEulerField θ U t ![xyHat 0, s])) (xyHat 1) -
      eulerArrheniusSource Ktilde Ttilde γ q (rotatedEulerField θ U t xyHat)) =
    stateRotMatrix θ *ᵥ
      (deriv (fun τ ↦ U τ (coordRotMatrix (-θ) *ᵥ xyHat)) t +
        deriv (fun s ↦ eulerFluxX γ q (U t ![s, (coordRotMatrix (-θ) *ᵥ xyHat) 1]))
          ((coordRotMatrix (-θ) *ᵥ xyHat) 0) +
        deriv (fun s ↦ eulerFluxY γ q (U t ![(coordRotMatrix (-θ) *ᵥ xyHat) 0, s]))
          ((coordRotMatrix (-θ) *ᵥ xyHat) 1) -
        eulerArrheniusSource Ktilde Ttilde γ q (U t (coordRotMatrix (-θ) *ᵥ xyHat))) := by
  let xy : Fin 2 → ℝ := coordRotMatrix (-θ) *ᵥ xyHat
  have hdt : HasDerivAt (fun τ ↦ rotatedEulerField θ U τ xyHat)
      (stateRotMatrix θ *ᵥ deriv (fun τ ↦ U τ xy) t) t := by
    simpa [rotatedEulerField_apply] using hasDerivAt_mulVecLeft (stateRotMatrix θ) ht.hasDerivAt
  have hdiv : deriv (fun s ↦ eulerFluxX γ q (rotatedEulerField θ U t ![s, xyHat 1])) (xyHat 0) +
      deriv (fun s ↦ eulerFluxY γ q (rotatedEulerField θ U t ![xyHat 0, s])) (xyHat 1) =
      stateRotMatrix θ *ᵥ
        (deriv (fun s ↦ eulerFluxX γ q (U t ![s, xy 1])) (xy 0) +
          deriv (fun s ↦ eulerFluxY γ q (U t ![xy 0, s])) (xy 1)) :=
    eulerFluxDiv_rotatedSpatialField γ q θ hxy hρ
  have hsrc : eulerArrheniusSource Ktilde Ttilde γ q (rotatedEulerField θ U t xyHat) =
      stateRotMatrix θ *ᵥ eulerArrheniusSource Ktilde Ttilde γ q (U t xy) :=
    eulerArrheniusSource_stateRotMatrix Ktilde Ttilde γ q θ (U t xy)
  rw [hdt.deriv, add_assoc, hdiv, hsrc, ← Matrix.mulVec_add, ← Matrix.mulVec_sub, add_assoc]

/-- **Global rotational invariance of 2D reactive Euler solutions**: for any field `U`
differentiable in time and space with nowhere-vanishing density, `U` satisfies
`IsReactiveEulerSolution2D` on `ℝ^2` if and only if `rotatedEulerField θ U` satisfies
`IsReactiveEulerSolution2D` on `ℝ^2`. -/
theorem isReactiveEulerSolution2D_univ_rotatedEulerField_iff (γ q Ktilde Ttilde θ : ℝ)
    {U : ℝ → (Fin 2 → ℝ) → (Fin 5 → ℝ)}
    (ht : ∀ xy τ, DifferentiableAt ℝ (fun s ↦ U s xy) τ)
    (hxy : ∀ τ xy, DifferentiableAt ℝ (U τ) xy)
    (hρ : ∀ τ xy, U τ xy 0 ≠ 0) :
    IsReactiveEulerSolution2D γ q Ktilde Ttilde U Set.univ ↔
      IsReactiveEulerSolution2D γ q Ktilde Ttilde (rotatedEulerField θ U) Set.univ := by
  have hres_iff : ∀ t xyHat,
      (deriv (fun τ ↦ rotatedEulerField θ U τ xyHat) t +
        deriv (fun s ↦ eulerFluxX γ q (rotatedEulerField θ U t ![s, xyHat 1])) (xyHat 0) +
        deriv (fun s ↦ eulerFluxY γ q (rotatedEulerField θ U t ![xyHat 0, s])) (xyHat 1) =
        eulerArrheniusSource Ktilde Ttilde γ q (rotatedEulerField θ U t xyHat)) ↔
      (deriv (fun τ ↦ U τ (coordRotMatrix (-θ) *ᵥ xyHat)) t +
        deriv (fun s ↦ eulerFluxX γ q (U t ![s, (coordRotMatrix (-θ) *ᵥ xyHat) 1]))
          ((coordRotMatrix (-θ) *ᵥ xyHat) 0) +
        deriv (fun s ↦ eulerFluxY γ q (U t ![(coordRotMatrix (-θ) *ᵥ xyHat) 0, s]))
          ((coordRotMatrix (-θ) *ᵥ xyHat) 1) =
        eulerArrheniusSource Ktilde Ttilde γ q (U t (coordRotMatrix (-θ) *ᵥ xyHat))) := by
    intro t xyHat
    have hres := reactiveEulerResidual2D_rotatedEulerField γ q Ktilde Ttilde θ
      (ht (coordRotMatrix (-θ) *ᵥ xyHat) t) (hxy t (coordRotMatrix (-θ) *ᵥ xyHat))
      (hρ t (coordRotMatrix (-θ) *ᵥ xyHat))
    constructor
    · intro h
      have hzero : stateRotMatrix θ *ᵥ
          (deriv (fun τ ↦ U τ (coordRotMatrix (-θ) *ᵥ xyHat)) t +
            deriv (fun s ↦ eulerFluxX γ q (U t ![s, (coordRotMatrix (-θ) *ᵥ xyHat) 1]))
              ((coordRotMatrix (-θ) *ᵥ xyHat) 0) +
            deriv (fun s ↦ eulerFluxY γ q (U t ![(coordRotMatrix (-θ) *ᵥ xyHat) 0, s]))
              ((coordRotMatrix (-θ) *ᵥ xyHat) 1) -
            eulerArrheniusSource Ktilde Ttilde γ q (U t (coordRotMatrix (-θ) *ᵥ xyHat))) = 0 := by
        rw [← hres, sub_eq_zero]; exact h
      have h' := congrArg (stateRotMatrix (-θ) *ᵥ ·) hzero
      rw [Matrix.mulVec_mulVec, stateRotMatrix_neg_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h'
      exact sub_eq_zero.mp h'
    · intro h
      rw [← sub_eq_zero, hres, sub_eq_zero.mpr h, Matrix.mulVec_zero]
  refine ⟨fun hU ↦ ⟨hU.1, fun t xyHat _ ↦ ?_⟩, fun hUhat ↦ ⟨hUhat.1, fun t xy _ ↦ ?_⟩⟩
  · have hmem := hU.2 t (coordRotMatrix (-θ) *ᵥ xyHat) (Set.mem_univ _)
    have hdiff_rot : DifferentiableAt ℝ (rotatedSpatialField θ (U t)) xyHat :=
      (hasFDerivAt_rotatedSpatialField θ (hxy t (coordRotMatrix (-θ) *ᵥ xyHat))).differentiableAt
    have hρ_rot : rotatedEulerField θ U t xyHat 0 ≠ 0 := by
      simpa [rotatedEulerField_apply] using hρ t (coordRotMatrix (-θ) *ᵥ xyHat)
    have hT_rot : eulerTemperature γ q (rotatedEulerField θ U t xyHat) ≠ 0 := by
      simpa [rotatedEulerField_apply] using hmem.2.1
    have hdt_rot : DifferentiableAt ℝ (fun τ ↦ rotatedEulerField θ U τ xyHat) t :=
      (hasDerivAt_mulVecLeft (stateRotMatrix θ)
        (ht (coordRotMatrix (-θ) *ᵥ xyHat) t).hasDerivAt).differentiableAt
    have hdx_rot : DifferentiableAt ℝ
        (fun s ↦ eulerFluxX γ q (rotatedEulerField θ U t ![s, xyHat 1])) (xyHat 0) :=
      (hasDerivAt_eulerFluxX_xSlice γ q hdiff_rot hρ_rot).differentiableAt
    have hdy_rot : DifferentiableAt ℝ
        (fun s ↦ eulerFluxY γ q (rotatedEulerField θ U t ![xyHat 0, s])) (xyHat 1) :=
      (hasDerivAt_eulerFluxY_ySlice γ q hdiff_rot hρ_rot).differentiableAt
    exact ⟨hρ_rot, hT_rot, hdt_rot, hdx_rot, hdy_rot, (hres_iff t xyHat).mpr hmem.2.2.2.2.2⟩
  · have hback : coordRotMatrix (-θ) *ᵥ (coordRotMatrix θ *ᵥ xy) = xy := by
      rw [Matrix.mulVec_mulVec, coordRotMatrix_neg_mul, Matrix.one_mulVec]
    have hmem := hUhat.2 t (coordRotMatrix θ *ᵥ xy) (Set.mem_univ _)
    have hT : eulerTemperature γ q (U t xy) ≠ 0 := by
      simpa [rotatedEulerField_apply, hback] using hmem.2.1
    have hdx : DifferentiableAt ℝ (fun s ↦ eulerFluxX γ q (U t ![s, xy 1])) (xy 0) :=
      (hasDerivAt_eulerFluxX_xSlice γ q (hxy t xy) (hρ t xy)).differentiableAt
    have hdy : DifferentiableAt ℝ (fun s ↦ eulerFluxY γ q (U t ![xy 0, s])) (xy 1) :=
      (hasDerivAt_eulerFluxY_ySlice γ q (hxy t xy) (hρ t xy)).differentiableAt
    have h1 := (hres_iff t (coordRotMatrix θ *ᵥ xy)).mp hmem.2.2.2.2.2
    rw [hback] at h1
    exact ⟨hρ t xy, hT, ht xy t, hdx, hdy, h1⟩

/-- **Domain-local rotational invariance of 2D reactive Euler solutions**: on any spatial domain
`Ω ⊆ ℝ^2`, `U` satisfies `IsReactiveEulerSolution2D` on `Ω` if and only if `rotatedEulerField θ U`
satisfies `IsReactiveEulerSolution2D` on the rotated domain `(coordRotMatrix θ *ᵥ ·) '' Ω`. -/
theorem isReactiveEulerSolution2D_rotatedEulerField_image_iff (γ q Ktilde Ttilde θ : ℝ)
    {U : ℝ → (Fin 2 → ℝ) → (Fin 5 → ℝ)} {Ω : Set (Fin 2 → ℝ)}
    (ht : ∀ xy ∈ Ω, ∀ τ, DifferentiableAt ℝ (fun s ↦ U s xy) τ)
    (hxy : ∀ τ, ∀ xy ∈ Ω, DifferentiableAt ℝ (U τ) xy)
    (hρ : ∀ τ, ∀ xy ∈ Ω, U τ xy 0 ≠ 0) :
    IsReactiveEulerSolution2D γ q Ktilde Ttilde U Ω ↔
      IsReactiveEulerSolution2D γ q Ktilde Ttilde (rotatedEulerField θ U)
        ((fun xy ↦ coordRotMatrix θ *ᵥ xy) '' Ω) := by
  have hback : ∀ xy : Fin 2 → ℝ, coordRotMatrix (-θ) *ᵥ (coordRotMatrix θ *ᵥ xy) = xy :=
    fun xy ↦ by rw [Matrix.mulVec_mulVec, coordRotMatrix_neg_mul, Matrix.one_mulVec]
  constructor
  · intro hU
    refine ⟨hU.1, fun t xyHat hmem ↦ ?_⟩
    rcases hmem with ⟨xy, hxy_mem, rfl⟩
    have hUxy := hU.2 t xy hxy_mem
    have hres := reactiveEulerResidual2D_rotatedEulerField γ q Ktilde Ttilde θ
      (by rw [hback]; exact ht xy hxy_mem t)
      (by rw [hback]; exact hxy t xy hxy_mem)
      (by rw [hback]; exact hρ t xy hxy_mem)
    rw [hback] at hres
    have hdiff_rot : DifferentiableAt ℝ (rotatedSpatialField θ (U t)) (coordRotMatrix θ *ᵥ xy) :=
      (hasFDerivAt_rotatedSpatialField θ
        (by rw [hback]; exact hxy t xy hxy_mem)).differentiableAt
    have hρ_rot : rotatedEulerField θ U t (coordRotMatrix θ *ᵥ xy) 0 ≠ 0 := by
      simpa [rotatedEulerField_apply, hback] using hρ t xy hxy_mem
    have hT_rot : eulerTemperature γ q (rotatedEulerField θ U t (coordRotMatrix θ *ᵥ xy)) ≠ 0 := by
      simpa [rotatedEulerField_apply, hback] using hUxy.2.1
    have hdt_rot : DifferentiableAt ℝ
        (fun τ ↦ rotatedEulerField θ U τ (coordRotMatrix θ *ᵥ xy)) t := by
      simpa [rotatedEulerField_apply, hback] using
        (hasDerivAt_mulVecLeft (stateRotMatrix θ) (ht xy hxy_mem t).hasDerivAt).differentiableAt
    have hdx_rot : DifferentiableAt ℝ
        (fun s ↦ eulerFluxX γ q (rotatedEulerField θ U t ![s, (coordRotMatrix θ *ᵥ xy) 1]))
        ((coordRotMatrix θ *ᵥ xy) 0) :=
      (hasDerivAt_eulerFluxX_xSlice γ q hdiff_rot hρ_rot).differentiableAt
    have hdy_rot : DifferentiableAt ℝ
        (fun s ↦ eulerFluxY γ q (rotatedEulerField θ U t ![(coordRotMatrix θ *ᵥ xy) 0, s]))
        ((coordRotMatrix θ *ᵥ xy) 1) :=
      (hasDerivAt_eulerFluxY_ySlice γ q hdiff_rot hρ_rot).differentiableAt
    refine ⟨hρ_rot, hT_rot, hdt_rot, hdx_rot, hdy_rot, ?_⟩
    rw [← sub_eq_zero, hres, sub_eq_zero.mpr hUxy.2.2.2.2.2, Matrix.mulVec_zero]
  · intro hUhat
    refine ⟨hUhat.1, fun t xy hxy_mem ↦ ?_⟩
    have hUhatxy := hUhat.2 t (coordRotMatrix θ *ᵥ xy) ⟨xy, hxy_mem, rfl⟩
    have hres := reactiveEulerResidual2D_rotatedEulerField γ q Ktilde Ttilde θ
      (by rw [hback]; exact ht xy hxy_mem t)
      (by rw [hback]; exact hxy t xy hxy_mem)
      (by rw [hback]; exact hρ t xy hxy_mem)
    rw [hback] at hres
    have hT : eulerTemperature γ q (U t xy) ≠ 0 := by
      simpa [rotatedEulerField_apply, hback] using hUhatxy.2.1
    have hdx : DifferentiableAt ℝ (fun s ↦ eulerFluxX γ q (U t ![s, xy 1])) (xy 0) :=
      (hasDerivAt_eulerFluxX_xSlice γ q (hxy t xy hxy_mem) (hρ t xy hxy_mem)).differentiableAt
    have hdy : DifferentiableAt ℝ (fun s ↦ eulerFluxY γ q (U t ![xy 0, s])) (xy 1) :=
      (hasDerivAt_eulerFluxY_ySlice γ q (hxy t xy hxy_mem) (hρ t xy hxy_mem)).differentiableAt
    have hzero : stateRotMatrix θ *ᵥ
        (deriv (fun τ ↦ U τ xy) t +
          deriv (fun s ↦ eulerFluxX γ q (U t ![s, xy 1])) (xy 0) +
          deriv (fun s ↦ eulerFluxY γ q (U t ![xy 0, s])) (xy 1) -
          eulerArrheniusSource Ktilde Ttilde γ q (U t xy)) = 0 := by
      rw [← hres, sub_eq_zero]
      exact hUhatxy.2.2.2.2.2
    have hzero' := congrArg (stateRotMatrix (-θ) *ᵥ ·) hzero
    rw [Matrix.mulVec_mulVec, stateRotMatrix_neg_mul, Matrix.one_mulVec, Matrix.mulVec_zero]
      at hzero'
    exact ⟨hρ t xy hxy_mem, hT, ht xy hxy_mem t, hdx, hdy, sub_eq_zero.mp hzero'⟩

end DifferentialCovariance

end Papers.arxiv_1908_01027
