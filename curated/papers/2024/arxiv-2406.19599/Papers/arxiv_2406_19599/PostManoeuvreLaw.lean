module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athena Helena Xiourouppa, Dmitry Mikhin,
   Melissa Humphries, John Maclean, "An insightful approach to bearings-only tracking in
   log-polar coordinates", arXiv:2406.19599 (v1), https://arxiv.org/abs/2406.19599v1, DOI:
   https://doi.org/10.1109/TAES.2025.3547317. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2406_19599.Kinematics
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Post-Manoeuvre Target State Distributions in Log-Polar and Modified Polar Coordinates

This module formalizes the exact post-manoeuvre target state transition maps, their kinematic
bridges to the general manoeuvring step maps, unchanged observation-marginal identities, Jacobian
determinant identities, Lebesgue volume preservation, closed-form post-manoeuvre probability
densities, and non-Gaussianity theorems for bearings-only tracking in Log-Polar Coordinates (LPC)
and Modified Polar Coordinates (MPC).

## Main declarations

* `lpcTurnPerturbBeta`, `lpcTurnPerturbRate`, `lpcTurnMap`, `lpcTurnMapInv`, `lpcTurnEquiv`,
  `lpcTurnHomeomorph`, `lpcTurnMeasurableEquiv`: instant ownship turn maps in LPC.
* `mpcTurnPerturbBeta`, `mpcTurnPerturbRate`, `mpcTurnMap`, `mpcTurnMapInv`, `mpcTurnEquiv`,
  `mpcTurnHomeomorph`, `mpcTurnMeasurableEquiv`: instant ownship turn maps in MPC.
* `turnCoeffA`, `turnCoeffB`, `lpcTurnMap_apply_eq`, `mpcTurnMap_apply_eq`: unified perturbation
  coefficients `a_k` and `b_k` in `x_k^+ = x_k + a_k sin(β)/r + b_k cos(β)/r`.
* `lpcTurnMap_eq_lpcManoeuvreStep`, `mpcTurnMap_eq_mpcManoeuvreStep`, `map_obs_lpcTurnMap`,
  `map_obs_mpcTurnMap`, `map_bearing_mpcTurnMap`: kinematic specialization bridges and invariance
  of the bearing and range-coordinate marginals.
* `mpcNegRangeReflect`, `mpcRelPos_mpcNegRangeReflect`, `mpcRelVel_mpcNegRangeReflect`,
  `mpcTurnMap_mpcNegRangeReflect`, `mpcManoeuvreStep_mpcNegRangeReflect`: negative inverse-range
  reflection symmetry `(β, s) ↦ (β ± π, -s)` in MPC.
* `lpcTurnInvJacobian`, `mpcTurnInvJacobian`, `det_lpcTurnInvJacobian`,
  `det_mpcTurnInvJacobian`, `measurePreserving_lpcTurnMap`, `measurePreserving_mpcTurnMap`:
  unit Jacobian determinants and Lebesgue measure preservation.
* `postManoeuvre_withDensity_lpc`, `postManoeuvre_withDensity_mpc`,
  `postManoeuvre_gaussian_lpc`, `postManoeuvre_gaussian_mpc`: post-manoeuvre densities via change
  of variables.
* `not_isGaussian_postManoeuvre_lpc`, `not_isGaussian_postManoeuvre_mpc`: non-Gaussianity of the
  post-manoeuvre law for any non-zero ownship velocity change and positive-definite Gaussian prior.

## Source correspondence

Formalizes Section 3.1 (`\label{sec:NotGaussian}`, Proposition 1 `\label{prop:prelim_dist}`,
unchanged marginal remark, and Proposition 2(1)(i),
negative-`s` symmetry `(1)(ii)`, and `(2)(i)` `\label{prop:dist}`), Eq.
`\label{eq:GeneralPosterior}`, and Appendix A.1 (`\label{app:vis_man}`-1) of Xiourouppa, Mikhin,
Humphries, and Maclean, *An insightful approach to bearings-only tracking in log-polar coordinates*
(`arXiv:2406.19599v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2406_19599

/-! ### Instant Turn Maps in LPC and MPC -/

/-- Velocity-change perturbation to the bearing rate in Log-Polar Coordinates (LPC),
`f₁(β, ρ) = exp (-ρ) * (Δvx * cos β - Δvy * sin β)`. -/
def lpcTurnPerturbBeta (Δvx Δvy β ρ : ℝ) : ℝ :=
  Real.exp (-ρ) * (Δvx * Real.cos β - Δvy * Real.sin β)

/-- Velocity-change perturbation to the scaled range rate in Log-Polar Coordinates (LPC),
`f₂(β, ρ) = exp (-ρ) * (Δvx * sin β + Δvy * cos β)`. -/
def lpcTurnPerturbRate (Δvx Δvy β ρ : ℝ) : ℝ :=
  Real.exp (-ρ) * (Δvx * Real.sin β + Δvy * Real.cos β)

/-- Velocity-change perturbation to the bearing rate in Modified Polar Coordinates (MPC),
`s * (Δvx * cos β - Δvy * sin β)`. -/
def mpcTurnPerturbBeta (Δvx Δvy β s : ℝ) : ℝ :=
  s * (Δvx * Real.cos β - Δvy * Real.sin β)

/-- Velocity-change perturbation to the scaled range rate in Modified Polar Coordinates (MPC),
`s * (Δvx * sin β + Δvy * cos β)`. -/
def mpcTurnPerturbRate (Δvx Δvy β s : ℝ) : ℝ :=
  s * (Δvx * Real.sin β + Δvy * Real.cos β)

/-- Explicit formula for `lpcTurnPerturbBeta`. -/
theorem lpcTurnPerturbBeta_apply (Δvx Δvy β ρ : ℝ) :
    lpcTurnPerturbBeta Δvx Δvy β ρ = Real.exp (-ρ) * (Δvx * Real.cos β - Δvy * Real.sin β) := by
  rfl

/-- Explicit formula for `lpcTurnPerturbRate`. -/
theorem lpcTurnPerturbRate_apply (Δvx Δvy β ρ : ℝ) :
    lpcTurnPerturbRate Δvx Δvy β ρ = Real.exp (-ρ) * (Δvx * Real.sin β + Δvy * Real.cos β) := by
  rfl

/-- Explicit formula for `mpcTurnPerturbBeta`. -/
theorem mpcTurnPerturbBeta_apply (Δvx Δvy β s : ℝ) :
    mpcTurnPerturbBeta Δvx Δvy β s = s * (Δvx * Real.cos β - Δvy * Real.sin β) := by
  rfl

/-- Explicit formula for `mpcTurnPerturbRate`. -/
theorem mpcTurnPerturbRate_apply (Δvx Δvy β s : ℝ) :
    mpcTurnPerturbRate Δvx Δvy β s = s * (Δvx * Real.sin β + Δvy * Real.cos β) := by
  rfl

private def turnMapOf (g₁ g₂ : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 0, x 1 - g₁ (x 0) (x 3), x 2 - g₂ (x 0) (x 3), x 3]

private def turnMapInvOf (g₁ g₂ : ℝ → ℝ → ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    xPlus 0,
    xPlus 1 + g₁ (xPlus 0) (xPlus 3),
    xPlus 2 + g₂ (xPlus 0) (xPlus 3),
    xPlus 3
  ]

private lemma turnMapInvOf_turnMapOf (g₁ g₂ : ℝ → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    turnMapInvOf g₁ g₂ (turnMapOf g₁ g₂ x) = x := by
  ext i
  fin_cases i <;> simp [turnMapOf, turnMapInvOf]

private lemma turnMapOf_turnMapInvOf (g₁ g₂ : ℝ → ℝ → ℝ)
    (xPlus : EuclideanSpace ℝ (Fin 4)) :
    turnMapOf g₁ g₂ (turnMapInvOf g₁ g₂ xPlus) = xPlus := by
  ext i
  fin_cases i <;> simp [turnMapOf, turnMapInvOf]

private lemma continuous_turnMapOf {g₁ g₂ : ℝ → ℝ → ℝ}
    (hg₁ : Continuous (Function.uncurry g₁)) (hg₂ : Continuous (Function.uncurry g₂)) :
    Continuous (turnMapOf g₁ g₂) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact EuclideanSpace.proj (𝕜 := ℝ) 0 |>.continuous
  · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.sub
      (hg₁.comp ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous))
  · exact (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.sub
      (hg₂.comp ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous))
  · exact EuclideanSpace.proj (𝕜 := ℝ) 3 |>.continuous

private lemma continuous_turnMapInvOf {g₁ g₂ : ℝ → ℝ → ℝ}
    (hg₁ : Continuous (Function.uncurry g₁)) (hg₂ : Continuous (Function.uncurry g₂)) :
    Continuous (turnMapInvOf g₁ g₂) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact EuclideanSpace.proj (𝕜 := ℝ) 0 |>.continuous
  · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.add
      (hg₁.comp ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous))
  · exact (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.add
      (hg₂.comp ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous))
  · exact EuclideanSpace.proj (𝕜 := ℝ) 3 |>.continuous

/-- Forward instant ownship turn state transition map `h` in Log-Polar Coordinates (LPC),
mapping `[β, β̇, ρ̇, ρ]` to `[β, β̇ - f₁(β, ρ), ρ̇ - f₂(β, ρ), ρ]`. -/
def lpcTurnMap (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    x 0,
    x 1 - lpcTurnPerturbBeta Δvx Δvy (x 0) (x 3),
    x 2 - lpcTurnPerturbRate Δvx Δvy (x 0) (x 3),
    x 3
  ]

/-- Inverse instant ownship turn state transition map `h⁻¹` in Log-Polar Coordinates (LPC),
mapping `[β⁺, β̇⁺, ρ̇⁺, ρ⁺]` to `[β⁺, β̇⁺ + f₁(β⁺, ρ⁺), ρ̇⁺ + f₂(β⁺, ρ⁺), ρ⁺]`. -/
def lpcTurnMapInv (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    xPlus 0,
    xPlus 1 + lpcTurnPerturbBeta Δvx Δvy (xPlus 0) (xPlus 3),
    xPlus 2 + lpcTurnPerturbRate Δvx Δvy (xPlus 0) (xPlus 3),
    xPlus 3
  ]

/-- Forward instant ownship turn state transition map in Modified Polar Coordinates (MPC),
mapping `[β, β̇, ρ̇, s]` to `[β, β̇ - f₁(β, s), ρ̇ - f₂(β, s), s]`. -/
def mpcTurnMap (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    x 0,
    x 1 - mpcTurnPerturbBeta Δvx Δvy (x 0) (x 3),
    x 2 - mpcTurnPerturbRate Δvx Δvy (x 0) (x 3),
    x 3
  ]

/-- Inverse instant ownship turn state transition map in Modified Polar Coordinates (MPC),
mapping `[β⁺, β̇⁺, ρ̇⁺, s⁺]` to `[β⁺, β̇⁺ + f₁(β⁺, s⁺), ρ̇⁺ + f₂(β⁺, s⁺), s⁺]`. -/
def mpcTurnMapInv (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    xPlus 0,
    xPlus 1 + mpcTurnPerturbBeta Δvx Δvy (xPlus 0) (xPlus 3),
    xPlus 2 + mpcTurnPerturbRate Δvx Δvy (xPlus 0) (xPlus 3),
    xPlus 3
  ]

/-- Componentwise formula for `lpcTurnMap`. -/
theorem lpcTurnMap_apply (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    lpcTurnMap Δvx Δvy x = WithLp.toLp 2 ![
      x 0,
      x 1 - lpcTurnPerturbBeta Δvx Δvy (x 0) (x 3),
      x 2 - lpcTurnPerturbRate Δvx Δvy (x 0) (x 3),
      x 3
    ] := by
  rfl

/-- Componentwise formula for `lpcTurnMapInv`. -/
theorem lpcTurnMapInv_apply (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    lpcTurnMapInv Δvx Δvy xPlus = WithLp.toLp 2 ![
      xPlus 0,
      xPlus 1 + lpcTurnPerturbBeta Δvx Δvy (xPlus 0) (xPlus 3),
      xPlus 2 + lpcTurnPerturbRate Δvx Δvy (xPlus 0) (xPlus 3),
      xPlus 3
    ] := by
  rfl

/-- Componentwise formula for `mpcTurnMap`. -/
theorem mpcTurnMap_apply (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcTurnMap Δvx Δvy x = WithLp.toLp 2 ![
      x 0,
      x 1 - mpcTurnPerturbBeta Δvx Δvy (x 0) (x 3),
      x 2 - mpcTurnPerturbRate Δvx Δvy (x 0) (x 3),
      x 3
    ] := by
  rfl

/-- Componentwise formula for `mpcTurnMapInv`. -/
theorem mpcTurnMapInv_apply (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    mpcTurnMapInv Δvx Δvy xPlus = WithLp.toLp 2 ![
      xPlus 0,
      xPlus 1 + mpcTurnPerturbBeta Δvx Δvy (xPlus 0) (xPlus 3),
      xPlus 2 + mpcTurnPerturbRate Δvx Δvy (xPlus 0) (xPlus 3),
      xPlus 3
    ] := by
  rfl

@[simp] theorem lpcTurnMap_apply_zero (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    lpcTurnMap Δvx Δvy x 0 = x 0 := by rfl
@[simp] theorem lpcTurnMap_apply_one (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    lpcTurnMap Δvx Δvy x 1 = x 1 - lpcTurnPerturbBeta Δvx Δvy (x 0) (x 3) := by rfl
@[simp] theorem lpcTurnMap_apply_two (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    lpcTurnMap Δvx Δvy x 2 = x 2 - lpcTurnPerturbRate Δvx Δvy (x 0) (x 3) := by rfl
@[simp] theorem lpcTurnMap_apply_three (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    lpcTurnMap Δvx Δvy x 3 = x 3 := by rfl
@[simp] theorem lpcTurnMapInv_apply_zero (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    lpcTurnMapInv Δvx Δvy xPlus 0 = xPlus 0 := by rfl
@[simp] theorem lpcTurnMapInv_apply_one (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    lpcTurnMapInv Δvx Δvy xPlus 1 =
      xPlus 1 + lpcTurnPerturbBeta Δvx Δvy (xPlus 0) (xPlus 3) := by rfl
@[simp] theorem lpcTurnMapInv_apply_two (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    lpcTurnMapInv Δvx Δvy xPlus 2 =
      xPlus 2 + lpcTurnPerturbRate Δvx Δvy (xPlus 0) (xPlus 3) := by rfl
@[simp] theorem lpcTurnMapInv_apply_three (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    lpcTurnMapInv Δvx Δvy xPlus 3 = xPlus 3 := by rfl
@[simp] theorem mpcTurnMap_apply_zero (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcTurnMap Δvx Δvy x 0 = x 0 := by rfl
@[simp] theorem mpcTurnMap_apply_one (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcTurnMap Δvx Δvy x 1 = x 1 - mpcTurnPerturbBeta Δvx Δvy (x 0) (x 3) := by rfl
@[simp] theorem mpcTurnMap_apply_two (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcTurnMap Δvx Δvy x 2 = x 2 - mpcTurnPerturbRate Δvx Δvy (x 0) (x 3) := by rfl
@[simp] theorem mpcTurnMap_apply_three (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcTurnMap Δvx Δvy x 3 = x 3 := by rfl
@[simp] theorem mpcTurnMapInv_apply_zero (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    mpcTurnMapInv Δvx Δvy xPlus 0 = xPlus 0 := by rfl
@[simp] theorem mpcTurnMapInv_apply_one (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    mpcTurnMapInv Δvx Δvy xPlus 1 =
      xPlus 1 + mpcTurnPerturbBeta Δvx Δvy (xPlus 0) (xPlus 3) := by rfl
@[simp] theorem mpcTurnMapInv_apply_two (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    mpcTurnMapInv Δvx Δvy xPlus 2 =
      xPlus 2 + mpcTurnPerturbRate Δvx Δvy (xPlus 0) (xPlus 3) := by rfl
@[simp] theorem mpcTurnMapInv_apply_three (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    mpcTurnMapInv Δvx Δvy xPlus 3 = xPlus 3 := by rfl

@[simp] theorem lpcTurnMapInv_lpcTurnMap (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    lpcTurnMapInv Δvx Δvy (lpcTurnMap Δvx Δvy x) = x :=
  turnMapInvOf_turnMapOf _ _ x

@[simp]
theorem lpcTurnMap_lpcTurnMapInv (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    lpcTurnMap Δvx Δvy (lpcTurnMapInv Δvx Δvy xPlus) = xPlus :=
  turnMapOf_turnMapInvOf _ _ xPlus

@[simp]
theorem mpcTurnMapInv_mpcTurnMap (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcTurnMapInv Δvx Δvy (mpcTurnMap Δvx Δvy x) = x :=
  turnMapInvOf_turnMapOf _ _ x

@[simp]
theorem mpcTurnMap_mpcTurnMapInv (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    mpcTurnMap Δvx Δvy (mpcTurnMapInv Δvx Δvy xPlus) = xPlus :=
  turnMapOf_turnMapInvOf _ _ xPlus

@[fun_prop]
theorem continuous_lpcTurnMap (Δvx Δvy : ℝ) : Continuous (lpcTurnMap Δvx Δvy) :=
  continuous_turnMapOf (by unfold Function.uncurry lpcTurnPerturbBeta; fun_prop)
    (by unfold Function.uncurry lpcTurnPerturbRate; fun_prop)

@[fun_prop]
theorem continuous_lpcTurnMapInv (Δvx Δvy : ℝ) : Continuous (lpcTurnMapInv Δvx Δvy) :=
  continuous_turnMapInvOf (by unfold Function.uncurry lpcTurnPerturbBeta; fun_prop)
    (by unfold Function.uncurry lpcTurnPerturbRate; fun_prop)

@[fun_prop]
theorem measurable_lpcTurnMap (Δvx Δvy : ℝ) : Measurable (lpcTurnMap Δvx Δvy) :=
  (continuous_lpcTurnMap Δvx Δvy).measurable

@[fun_prop]
theorem measurable_lpcTurnMapInv (Δvx Δvy : ℝ) : Measurable (lpcTurnMapInv Δvx Δvy) :=
  (continuous_lpcTurnMapInv Δvx Δvy).measurable

@[fun_prop]
theorem continuous_mpcTurnMap (Δvx Δvy : ℝ) : Continuous (mpcTurnMap Δvx Δvy) :=
  continuous_turnMapOf (by unfold Function.uncurry mpcTurnPerturbBeta; fun_prop)
    (by unfold Function.uncurry mpcTurnPerturbRate; fun_prop)

@[fun_prop]
theorem continuous_mpcTurnMapInv (Δvx Δvy : ℝ) : Continuous (mpcTurnMapInv Δvx Δvy) :=
  continuous_turnMapInvOf (by unfold Function.uncurry mpcTurnPerturbBeta; fun_prop)
    (by unfold Function.uncurry mpcTurnPerturbRate; fun_prop)

@[fun_prop]
theorem measurable_mpcTurnMap (Δvx Δvy : ℝ) : Measurable (mpcTurnMap Δvx Δvy) :=
  (continuous_mpcTurnMap Δvx Δvy).measurable

@[fun_prop]
theorem measurable_mpcTurnMapInv (Δvx Δvy : ℝ) : Measurable (mpcTurnMapInv Δvx Δvy) :=
  (continuous_mpcTurnMapInv Δvx Δvy).measurable

/-- The LPC instant turn transition as an explicit equivalence on `ℝ⁴`. -/
def lpcTurnEquiv (Δvx Δvy : ℝ) : EuclideanSpace ℝ (Fin 4) ≃ EuclideanSpace ℝ (Fin 4) where
  toFun := lpcTurnMap Δvx Δvy
  invFun := lpcTurnMapInv Δvx Δvy
  left_inv := lpcTurnMapInv_lpcTurnMap Δvx Δvy
  right_inv := lpcTurnMap_lpcTurnMapInv Δvx Δvy

@[simp]
theorem coe_lpcTurnEquiv (Δvx Δvy : ℝ) :
    (lpcTurnEquiv Δvx Δvy : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      lpcTurnMap Δvx Δvy := by
  rfl

@[simp]
theorem coe_lpcTurnEquiv_symm (Δvx Δvy : ℝ) :
    ((lpcTurnEquiv Δvx Δvy).symm : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      lpcTurnMapInv Δvx Δvy := by
  rfl

/-- The LPC instant turn transition as a homeomorphism on `ℝ⁴`. -/
def lpcTurnHomeomorph (Δvx Δvy : ℝ) :
    EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toEquiv := lpcTurnEquiv Δvx Δvy
  continuous_toFun := continuous_lpcTurnMap Δvx Δvy
  continuous_invFun := continuous_lpcTurnMapInv Δvx Δvy

@[simp]
theorem coe_lpcTurnHomeomorph (Δvx Δvy : ℝ) :
    (lpcTurnHomeomorph Δvx Δvy : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      lpcTurnMap Δvx Δvy := by
  rfl

@[simp]
theorem coe_lpcTurnHomeomorph_symm (Δvx Δvy : ℝ) :
    ((lpcTurnHomeomorph Δvx Δvy).symm : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      lpcTurnMapInv Δvx Δvy := by
  rfl

/-- The LPC instant turn transition as a measurable equivalence on `ℝ⁴`. -/
def lpcTurnMeasurableEquiv (Δvx Δvy : ℝ) :
    EuclideanSpace ℝ (Fin 4) ≃ᵐ EuclideanSpace ℝ (Fin 4) :=
  (lpcTurnHomeomorph Δvx Δvy).toMeasurableEquiv

@[simp]
theorem coe_lpcTurnMeasurableEquiv (Δvx Δvy : ℝ) :
    (lpcTurnMeasurableEquiv Δvx Δvy : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      lpcTurnMap Δvx Δvy := by
  rfl

@[simp]
theorem coe_lpcTurnMeasurableEquiv_symm (Δvx Δvy : ℝ) :
    ((lpcTurnMeasurableEquiv Δvx Δvy).symm :
        EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      lpcTurnMapInv Δvx Δvy := by
  rfl

/-- The MPC instant turn transition as an explicit equivalence on `ℝ⁴`. -/
def mpcTurnEquiv (Δvx Δvy : ℝ) : EuclideanSpace ℝ (Fin 4) ≃ EuclideanSpace ℝ (Fin 4) where
  toFun := mpcTurnMap Δvx Δvy
  invFun := mpcTurnMapInv Δvx Δvy
  left_inv := mpcTurnMapInv_mpcTurnMap Δvx Δvy
  right_inv := mpcTurnMap_mpcTurnMapInv Δvx Δvy

@[simp]
theorem coe_mpcTurnEquiv (Δvx Δvy : ℝ) :
    (mpcTurnEquiv Δvx Δvy : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      mpcTurnMap Δvx Δvy := by
  rfl

@[simp]
theorem coe_mpcTurnEquiv_symm (Δvx Δvy : ℝ) :
    ((mpcTurnEquiv Δvx Δvy).symm : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      mpcTurnMapInv Δvx Δvy := by
  rfl

/-- The MPC instant turn transition as a homeomorphism on `ℝ⁴`. -/
def mpcTurnHomeomorph (Δvx Δvy : ℝ) :
    EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toEquiv := mpcTurnEquiv Δvx Δvy
  continuous_toFun := continuous_mpcTurnMap Δvx Δvy
  continuous_invFun := continuous_mpcTurnMapInv Δvx Δvy

@[simp]
theorem coe_mpcTurnHomeomorph (Δvx Δvy : ℝ) :
    (mpcTurnHomeomorph Δvx Δvy : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      mpcTurnMap Δvx Δvy := by
  rfl

@[simp]
theorem coe_mpcTurnHomeomorph_symm (Δvx Δvy : ℝ) :
    ((mpcTurnHomeomorph Δvx Δvy).symm : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      mpcTurnMapInv Δvx Δvy := by
  rfl

/-- The MPC instant turn transition as a measurable equivalence on `ℝ⁴`. -/
def mpcTurnMeasurableEquiv (Δvx Δvy : ℝ) :
    EuclideanSpace ℝ (Fin 4) ≃ᵐ EuclideanSpace ℝ (Fin 4) :=
  (mpcTurnHomeomorph Δvx Δvy).toMeasurableEquiv

@[simp]
theorem coe_mpcTurnMeasurableEquiv (Δvx Δvy : ℝ) :
    (mpcTurnMeasurableEquiv Δvx Δvy : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      mpcTurnMap Δvx Δvy := by
  rfl

@[simp]
theorem coe_mpcTurnMeasurableEquiv_symm (Δvx Δvy : ℝ) :
    ((mpcTurnMeasurableEquiv Δvx Δvy).symm :
        EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      mpcTurnMapInv Δvx Δvy := by
  rfl

/-! ### Jacobian Determinants and Lebesgue Volume Preservation -/

private def shearUnitMatrix (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0],
              ![a, 1, 0, b],
              ![c, 0, 1, d],
              ![0, 0, 0, 1]]

private lemma det_shearUnitMatrix (a b c d : ℝ) :
    (shearUnitMatrix a b c d).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, shearUnitMatrix]

private lemma hasFDerivAt_turnMapInvOf {g₁ g₂ : ℝ → ℝ → ℝ}
    {xPlus : EuclideanSpace ℝ (Fin 4)} {a b c d : ℝ}
    (hg₁ : HasFDerivAt (fun p : ℝ × ℝ => g₁ p.1 p.2)
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (xPlus 0, xPlus 3))
    (hg₂ : HasFDerivAt (fun p : ℝ × ℝ => g₂ p.1 p.2)
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (xPlus 0, xPlus 3)) :
    HasFDerivAt (turnMapInvOf g₁ g₂)
      (shearUnitMatrix a b c d).toEuclideanLin.toContinuousLinearMap xPlus := by
  let proj03 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).prod (EuclideanSpace.proj (𝕜 := ℝ) 3)
  let df₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let df₁ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    EuclideanSpace.proj 1 +
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).comp proj03
  let df₂ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    EuclideanSpace.proj 2 +
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ).comp proj03
  let df₃ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 3
  let F' : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 4 → ℝ) :=
    ContinuousLinearMap.pi ![df₀, df₁, df₂, df₃]
  have hF : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 4) =>
        ![y 0, y 1 + g₁ (y 0) (y 3), y 2 + g₂ (y 0) (y 3), y 3])
      F' xPlus := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
    · have hg₁c : HasFDerivAt ((fun p : ℝ × ℝ => g₁ p.1 p.2) ∘ proj03)
          ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).comp proj03)
          xPlus :=
        hg₁.comp xPlus proj03.hasFDerivAt
      exact (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.add hg₁c
    · have hg₂c : HasFDerivAt ((fun p : ℝ × ℝ => g₂ p.1 p.2) ∘ proj03)
          ((c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ).comp proj03)
          xPlus :=
        hg₂.comp xPlus proj03.hasFDerivAt
      exact (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt.add hg₂c
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 3).hasFDerivAt
  have hcomp :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.hasFDerivAt.comp xPlus hF
  refine hcomp.congr_fderiv ?_
  ext y i
  have happly : (((shearUnitMatrix a b c d).toEuclideanLin.toContinuousLinearMap) y).ofLp i =
      ((shearUnitMatrix a b c d).mulVec y.ofLp) i := by
    simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using
      congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) (shearUnitMatrix a b c d) y) i
  change (F' y) i = (((shearUnitMatrix a b c d).toEuclideanLin.toContinuousLinearMap) y).ofLp i
  rw [happly]
  fin_cases i <;>
    simp [shearUnitMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, F', df₀, df₁, df₂, df₃,
      proj03] <;>
    ring

/-- Explicit Jacobian matrix of `lpcTurnMapInv` at `xPlus`. -/
def lpcTurnInvJacobian (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  shearUnitMatrix
    (-lpcTurnPerturbRate Δvx Δvy (xPlus 0) (xPlus 3))
    (-lpcTurnPerturbBeta Δvx Δvy (xPlus 0) (xPlus 3))
    (lpcTurnPerturbBeta Δvx Δvy (xPlus 0) (xPlus 3))
    (-lpcTurnPerturbRate Δvx Δvy (xPlus 0) (xPlus 3))

/-- Definitional unfolding of `lpcTurnInvJacobian` as an explicit `4 × 4` unit-diagonal matrix. -/
theorem lpcTurnInvJacobian_def (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    lpcTurnInvJacobian Δvx Δvy xPlus = Matrix.of
      ![![1, 0, 0, 0],
        ![-lpcTurnPerturbRate Δvx Δvy (xPlus 0) (xPlus 3), 1, 0,
          -lpcTurnPerturbBeta Δvx Δvy (xPlus 0) (xPlus 3)],
        ![lpcTurnPerturbBeta Δvx Δvy (xPlus 0) (xPlus 3), 0, 1,
          -lpcTurnPerturbRate Δvx Δvy (xPlus 0) (xPlus 3)],
        ![0, 0, 0, 1]] := by
  rfl

/-- Explicit Jacobian matrix of `mpcTurnMapInv` at `xPlus`. -/
def mpcTurnInvJacobian (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  shearUnitMatrix
    (-mpcTurnPerturbRate Δvx Δvy (xPlus 0) (xPlus 3))
    (Δvx * Real.cos (xPlus 0) - Δvy * Real.sin (xPlus 0))
    (mpcTurnPerturbBeta Δvx Δvy (xPlus 0) (xPlus 3))
    (Δvx * Real.sin (xPlus 0) + Δvy * Real.cos (xPlus 0))

/-- Definitional unfolding of `mpcTurnInvJacobian` as an explicit `4 × 4` unit-diagonal matrix. -/
theorem mpcTurnInvJacobian_def (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    mpcTurnInvJacobian Δvx Δvy xPlus = Matrix.of
      ![![1, 0, 0, 0],
        ![-mpcTurnPerturbRate Δvx Δvy (xPlus 0) (xPlus 3), 1, 0,
          Δvx * Real.cos (xPlus 0) - Δvy * Real.sin (xPlus 0)],
        ![mpcTurnPerturbBeta Δvx Δvy (xPlus 0) (xPlus 3), 0, 1,
          Δvx * Real.sin (xPlus 0) + Δvy * Real.cos (xPlus 0)],
        ![0, 0, 0, 1]] := by
  rfl

private lemma hasFDerivAt_trigComb₁ (Δvx Δvy : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => Δvx * Real.cos q.1 - Δvy * Real.sin q.1)
      ((-(Δvx * Real.sin p.1 + Δvy * Real.cos p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
  have hcos := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).cos.const_mul Δvx
  have hsin := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).sin.const_mul Δvy
  refine (hcos.sub hsin).congr_fderiv ?_
  ext
  · simp; ring
  · simp

private lemma hasFDerivAt_trigComb₂ (Δvx Δvy : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => Δvx * Real.sin q.1 + Δvy * Real.cos q.1)
      ((Δvx * Real.cos p.1 - Δvy * Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
  have hsin := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).sin.const_mul Δvx
  have hcos := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).cos.const_mul Δvy
  refine (hsin.add hcos).congr_fderiv ?_
  ext
  · simp; ring
  · simp

/-- Fréchet derivative of `lpcTurnMapInv` at `xPlus`. -/
theorem hasFDerivAt_lpcTurnMapInv (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (lpcTurnMapInv Δvx Δvy)
      (lpcTurnInvJacobian Δvx Δvy xPlus).toEuclideanLin.toContinuousLinearMap xPlus := by
  let p : ℝ × ℝ := (xPlus 0, xPlus 3)
  have hexp : HasFDerivAt (fun q : ℝ × ℝ => Real.exp (-q.2))
      ((-Real.exp (-p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine ((((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)).neg).exp).congr_fderiv ?_
    ext <;> simp
  have hg1 : HasFDerivAt (fun q : ℝ × ℝ => lpcTurnPerturbBeta Δvx Δvy q.1 q.2)
      ((-lpcTurnPerturbRate Δvx Δvy (xPlus 0) (xPlus 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-lpcTurnPerturbBeta Δvx Δvy (xPlus 0) (xPlus 3)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine (hexp.mul (hasFDerivAt_trigComb₁ Δvx Δvy p)).congr_fderiv ?_
    ext
    · simp [p, lpcTurnPerturbRate]; ring
    · simp [p, lpcTurnPerturbBeta]; ring
  have hg2 : HasFDerivAt (fun q : ℝ × ℝ => lpcTurnPerturbRate Δvx Δvy q.1 q.2)
      ((lpcTurnPerturbBeta Δvx Δvy (xPlus 0) (xPlus 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-lpcTurnPerturbRate Δvx Δvy (xPlus 0) (xPlus 3)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine (hexp.mul (hasFDerivAt_trigComb₂ Δvx Δvy p)).congr_fderiv ?_
    ext
    · simp [p, lpcTurnPerturbBeta]
    · simp [p, lpcTurnPerturbRate]; ring
  exact hasFDerivAt_turnMapInvOf hg1 hg2

/-- Fréchet derivative of `mpcTurnMapInv` at `xPlus`. -/
theorem hasFDerivAt_mpcTurnMapInv (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (mpcTurnMapInv Δvx Δvy)
      (mpcTurnInvJacobian Δvx Δvy xPlus).toEuclideanLin.toContinuousLinearMap xPlus := by
  let p : ℝ × ℝ := (xPlus 0, xPlus 3)
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hg1 : HasFDerivAt (fun q : ℝ × ℝ => mpcTurnPerturbBeta Δvx Δvy q.1 q.2)
      ((-mpcTurnPerturbRate Δvx Δvy (xPlus 0) (xPlus 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Δvx * Real.cos (xPlus 0) - Δvy * Real.sin (xPlus 0)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine (hsnd.mul (hasFDerivAt_trigComb₁ Δvx Δvy p)).congr_fderiv ?_
    ext
    · simp [p, mpcTurnPerturbRate]; ring
    · simp [p]
  have hg2 : HasFDerivAt (fun q : ℝ × ℝ => mpcTurnPerturbRate Δvx Δvy q.1 q.2)
      ((mpcTurnPerturbBeta Δvx Δvy (xPlus 0) (xPlus 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Δvx * Real.sin (xPlus 0) + Δvy * Real.cos (xPlus 0)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine (hsnd.mul (hasFDerivAt_trigComb₂ Δvx Δvy p)).congr_fderiv ?_
    ext
    · simp [p, mpcTurnPerturbBeta]
    · simp [p]
  exact hasFDerivAt_turnMapInvOf hg1 hg2

/-- The Jacobian matrix of `lpcTurnMapInv` has determinant identically equal to `1`. -/
@[simp]
theorem det_lpcTurnInvJacobian (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    (lpcTurnInvJacobian Δvx Δvy xPlus).det = 1 :=
  det_shearUnitMatrix _ _ _ _

/-- The continuous linear derivative of `lpcTurnMapInv` has determinant identically equal to `1`. -/
theorem det_clm_lpcTurnInvJacobian (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    (lpcTurnInvJacobian Δvx Δvy xPlus).toEuclideanLin.toContinuousLinearMap.det = 1 := by
  change LinearMap.det (Matrix.toLpLin 2 2 (lpcTurnInvJacobian Δvx Δvy xPlus)) = 1
  rw [LinearMap.det_toLpLin, det_lpcTurnInvJacobian]

/-- The Jacobian matrix of `mpcTurnMapInv` has determinant identically equal to `1`. -/
@[simp]
theorem det_mpcTurnInvJacobian (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    (mpcTurnInvJacobian Δvx Δvy xPlus).det = 1 :=
  det_shearUnitMatrix _ _ _ _

/-- The continuous linear derivative of `mpcTurnMapInv` has determinant identically equal to `1`. -/
theorem det_clm_mpcTurnInvJacobian (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    (mpcTurnInvJacobian Δvx Δvy xPlus).toEuclideanLin.toContinuousLinearMap.det = 1 := by
  change LinearMap.det (Matrix.toLpLin 2 2 (mpcTurnInvJacobian Δvx Δvy xPlus)) = 1
  rw [LinearMap.det_toLpLin, det_mpcTurnInvJacobian]

private lemma measurePreserving_of_inv_unit_det
    {f fInv : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {J : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hf : Measurable f) (hfInv : Measurable fInv)
    (hleft : ∀ x, fInv (f x) = x) (hright : ∀ y, f (fInv y) = y)
    (hderiv : ∀ y, HasFDerivAt fInv (J y) y) (hdet : ∀ y, (J y).det = 1) :
    MeasurePreserving fInv volume volume ∧ MeasurePreserving f volume volume := by
  have hinj : Function.Injective fInv := Function.LeftInverse.injective hright
  have himg : fInv '' Set.univ = Set.univ := by
    ext x
    exact ⟨fun _ => Set.mem_univ _, fun _ => ⟨f x, Set.mem_univ _, hleft x⟩⟩
  have hjac := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin 4))) nullMeasurableSet_univ
    (fun y _ => (hderiv y).hasFDerivWithinAt) hinj.injOn
  simp only [hdet, abs_one, ENNReal.ofReal_one, Measure.restrict_univ, himg] at hjac
  have hmapInv : (volume : Measure (EuclideanSpace ℝ (Fin 4))).map fInv = volume := by
    simpa using hjac
  have hmpInv : MeasurePreserving fInv volume volume := ⟨hfInv, hmapInv⟩
  have hmap : (volume : Measure (EuclideanSpace ℝ (Fin 4))).map f = volume := by
    calc
      (volume : Measure (EuclideanSpace ℝ (Fin 4))).map f
          = ((volume : Measure (EuclideanSpace ℝ (Fin 4))).map fInv).map f := by rw [hmapInv]
      _ = (volume : Measure (EuclideanSpace ℝ (Fin 4))).map (f ∘ fInv) :=
          Measure.map_map hf hfInv
      _ = volume := by
          have hcomp : f ∘ fInv = id := funext hright
          rw [hcomp, Measure.map_id]
  exact ⟨hmpInv, ⟨hf, hmap⟩⟩

/-- The inverse LPC instant turn map preserves Lebesgue measure on `ℝ⁴`. -/
theorem measurePreserving_lpcTurnMapInv (Δvx Δvy : ℝ) :
    MeasurePreserving (lpcTurnMapInv Δvx Δvy) volume volume :=
  (measurePreserving_of_inv_unit_det (measurable_lpcTurnMap Δvx Δvy)
    (measurable_lpcTurnMapInv Δvx Δvy) (lpcTurnMapInv_lpcTurnMap Δvx Δvy)
    (lpcTurnMap_lpcTurnMapInv Δvx Δvy) (hasFDerivAt_lpcTurnMapInv Δvx Δvy)
    (det_clm_lpcTurnInvJacobian Δvx Δvy)).1

/-- The forward LPC instant turn map preserves Lebesgue measure on `ℝ⁴`. -/
theorem measurePreserving_lpcTurnMap (Δvx Δvy : ℝ) :
    MeasurePreserving (lpcTurnMap Δvx Δvy) volume volume :=
  (measurePreserving_of_inv_unit_det (measurable_lpcTurnMap Δvx Δvy)
    (measurable_lpcTurnMapInv Δvx Δvy) (lpcTurnMapInv_lpcTurnMap Δvx Δvy)
    (lpcTurnMap_lpcTurnMapInv Δvx Δvy) (hasFDerivAt_lpcTurnMapInv Δvx Δvy)
    (det_clm_lpcTurnInvJacobian Δvx Δvy)).2

/-- The inverse MPC instant turn map preserves Lebesgue measure on `ℝ⁴`. -/
theorem measurePreserving_mpcTurnMapInv (Δvx Δvy : ℝ) :
    MeasurePreserving (mpcTurnMapInv Δvx Δvy) volume volume :=
  (measurePreserving_of_inv_unit_det (measurable_mpcTurnMap Δvx Δvy)
    (measurable_mpcTurnMapInv Δvx Δvy) (mpcTurnMapInv_mpcTurnMap Δvx Δvy)
    (mpcTurnMap_mpcTurnMapInv Δvx Δvy) (hasFDerivAt_mpcTurnMapInv Δvx Δvy)
    (det_clm_mpcTurnInvJacobian Δvx Δvy)).1

/-- The forward MPC instant turn map preserves Lebesgue measure on `ℝ⁴`. -/
theorem measurePreserving_mpcTurnMap (Δvx Δvy : ℝ) :
    MeasurePreserving (mpcTurnMap Δvx Δvy) volume volume :=
  (measurePreserving_of_inv_unit_det (measurable_mpcTurnMap Δvx Δvy)
    (measurable_mpcTurnMapInv Δvx Δvy) (mpcTurnMapInv_mpcTurnMap Δvx Δvy)
    (mpcTurnMap_mpcTurnMapInv Δvx Δvy) (hasFDerivAt_mpcTurnMapInv Δvx Δvy)
    (det_clm_mpcTurnInvJacobian Δvx Δvy)).2

/-! ### Post-Manoeuvre Probability Densities -/

/-- Post-manoeuvre density transformation in LPC: pushing `volume.withDensity f` forward along
`lpcTurnMap` yields `volume.withDensity (f ∘ lpcTurnMapInv)`. -/
theorem postManoeuvre_withDensity_lpc (Δvx Δvy : ℝ) (f : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞) :
    ((volume : Measure (EuclideanSpace ℝ (Fin 4))).withDensity f).map (lpcTurnMap Δvx Δvy) =
      volume.withDensity (fun xPlus => f (lpcTurnMapInv Δvx Δvy xPlus)) := by
  have h := (lpcTurnMeasurableEquiv Δvx Δvy).map_withDensity
    (volume : Measure (EuclideanSpace ℝ (Fin 4))) f
  simpa [(measurePreserving_lpcTurnMap Δvx Δvy).map_eq] using h

/-- Radon–Nikodym derivative of the post-manoeuvre distribution in LPC. -/
theorem rnDeriv_postManoeuvre_withDensity_lpc (Δvx Δvy : ℝ)
    {f : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞} (hf : Measurable f) :
    (((volume : Measure (EuclideanSpace ℝ (Fin 4))).withDensity f).map
        (lpcTurnMap Δvx Δvy)).rnDeriv volume =ᵐ[volume]
      fun xPlus => f (lpcTurnMapInv Δvx Δvy xPlus) := by
  rw [postManoeuvre_withDensity_lpc Δvx Δvy f]
  exact Measure.rnDeriv_withDensity volume (hf.comp (measurable_lpcTurnMapInv Δvx Δvy))

/-- Probability density function of a transformed random vector under `lpcTurnMap`. -/
theorem pdf_postManoeuvre_withDensity_lpc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 4)} (Δvx Δvy : ℝ)
    {f : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞} (hf : Measurable f)
    (hX : HasLaw X (volume.withDensity f) P) :
    pdf (fun ω => lpcTurnMap Δvx Δvy (X ω)) P volume =ᵐ[volume]
      fun xPlus => f (lpcTurnMapInv Δvx Δvy xPlus) := by
  have hY : HasLaw (fun ω => lpcTurnMap Δvx Δvy (X ω))
      (volume.withDensity (fun xPlus => f (lpcTurnMapInv Δvx Δvy xPlus))) P := by
    rw [← postManoeuvre_withDensity_lpc Δvx Δvy f]
    refine ⟨(measurable_lpcTurnMap Δvx Δvy).aemeasurable.comp_aemeasurable hX.aemeasurable, ?_⟩
    have hcomp := AEMeasurable.map_map_of_aemeasurable
      (measurable_lpcTurnMap Δvx Δvy).aemeasurable hX.aemeasurable
    simpa [Function.comp_def, hX.map_eq] using hcomp.symm
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (hf.comp (measurable_lpcTurnMapInv Δvx Δvy)).aemeasurable hY

/-- Post-manoeuvre density transformation in MPC: pushing `volume.withDensity f` forward along
`mpcTurnMap` yields `volume.withDensity (f ∘ mpcTurnMapInv)`. -/
theorem postManoeuvre_withDensity_mpc (Δvx Δvy : ℝ) (f : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞) :
    ((volume : Measure (EuclideanSpace ℝ (Fin 4))).withDensity f).map (mpcTurnMap Δvx Δvy) =
      volume.withDensity (fun xPlus => f (mpcTurnMapInv Δvx Δvy xPlus)) := by
  have h := (mpcTurnMeasurableEquiv Δvx Δvy).map_withDensity
    (volume : Measure (EuclideanSpace ℝ (Fin 4))) f
  simpa [(measurePreserving_mpcTurnMap Δvx Δvy).map_eq] using h

/-- Radon–Nikodym derivative of the post-manoeuvre distribution in MPC. -/
theorem rnDeriv_postManoeuvre_withDensity_mpc (Δvx Δvy : ℝ)
    {f : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞} (hf : Measurable f) :
    (((volume : Measure (EuclideanSpace ℝ (Fin 4))).withDensity f).map
        (mpcTurnMap Δvx Δvy)).rnDeriv volume =ᵐ[volume]
      fun xPlus => f (mpcTurnMapInv Δvx Δvy xPlus) := by
  rw [postManoeuvre_withDensity_mpc Δvx Δvy f]
  exact Measure.rnDeriv_withDensity volume (hf.comp (measurable_mpcTurnMapInv Δvx Δvy))

/-- Probability density function of a transformed random vector under `mpcTurnMap`. -/
theorem pdf_postManoeuvre_withDensity_mpc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 4)} (Δvx Δvy : ℝ)
    {f : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞} (hf : Measurable f)
    (hX : HasLaw X (volume.withDensity f) P) :
    pdf (fun ω => mpcTurnMap Δvx Δvy (X ω)) P volume =ᵐ[volume]
      fun xPlus => f (mpcTurnMapInv Δvx Δvy xPlus) := by
  have hY : HasLaw (fun ω => mpcTurnMap Δvx Δvy (X ω))
      (volume.withDensity (fun xPlus => f (mpcTurnMapInv Δvx Δvy xPlus))) P := by
    rw [← postManoeuvre_withDensity_mpc Δvx Δvy f]
    refine ⟨(measurable_mpcTurnMap Δvx Δvy).aemeasurable.comp_aemeasurable hX.aemeasurable, ?_⟩
    have hcomp := AEMeasurable.map_map_of_aemeasurable
      (measurable_mpcTurnMap Δvx Δvy).aemeasurable hX.aemeasurable
    simpa [Function.comp_def, hX.map_eq] using hcomp.symm
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (hf.comp (measurable_mpcTurnMapInv Δvx Δvy)).aemeasurable hY

/-- Closed-form post-manoeuvre distribution in LPC for a nondegenerate Gaussian prior. -/
theorem postManoeuvre_gaussian_lpc (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosDef) :
    (multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy) =
      volume.withDensity
        (fun xPlus => TauCeti.Probability.multivariateGaussianPDF μ S
          (lpcTurnMapInv Δvx Δvy xPlus)) := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ]
  exact postManoeuvre_withDensity_lpc Δvx Δvy
    (TauCeti.Probability.multivariateGaussianPDF μ S)

/-- Closed-form post-manoeuvre distribution in MPC for a nondegenerate Gaussian prior. -/
theorem postManoeuvre_gaussian_mpc (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosDef) :
    (multivariateGaussian μ S).map (mpcTurnMap Δvx Δvy) =
      volume.withDensity
        (fun xPlus => TauCeti.Probability.multivariateGaussianPDF μ S
          (mpcTurnMapInv Δvx Δvy xPlus)) := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ]
  exact postManoeuvre_withDensity_mpc Δvx Δvy
    (TauCeti.Probability.multivariateGaussianPDF μ S)

/-! ### Non-Gaussianity of the Post-Manoeuvre Distribution -/

private lemma continuous_multivariateGaussianPDFReal (m : EuclideanSpace ℝ (Fin 4))
    (A : Matrix (Fin 4) (Fin 4) ℝ) :
    Continuous (TauCeti.Probability.multivariateGaussianPDFReal m A) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hlin : Continuous (fun x : EuclideanSpace ℝ (Fin 4) => A⁻¹.toEuclideanLin (x - m)) :=
    (A⁻¹.toEuclideanLin.toContinuousLinearMap).continuous.comp (continuous_id.sub continuous_const)
  have hinner : Continuous (fun x : EuclideanSpace ℝ (Fin 4) =>
      ⟪x - m, A⁻¹.toEuclideanLin (x - m)⟫) :=
    (continuous_id.sub continuous_const).inner hlin
  exact continuous_const.mul (Real.continuous_exp.comp (hinner.neg.div_const 2))

private lemma log_multivariateGaussianPDFReal {m : EuclideanSpace ℝ (Fin 4)}
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : 0 < A.det) (z : EuclideanSpace ℝ (Fin 4)) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal m A z) =
      Real.log ((2 * π) ^ (-(Fintype.card (Fin 4) : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2)) -
        ⟪z - m, A⁻¹.toEuclideanLin (z - m)⟫ / 2 := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Real.log_mul (by positivity)
    (Real.exp_pos _).ne', Real.log_exp]
  ring

private lemma quadForm_add_sub_self {P : Matrix (Fin 4) (Fin 4) ℝ} (hP : P.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin 4)) :
    ⟪u + v, P.toEuclideanLin (u + v)⟫ - ⟪u, P.toEuclideanLin u⟫ =
      2 * ⟪v, P.toEuclideanLin u⟫ + ⟪v, P.toEuclideanLin v⟫ := by
  have hadj : ⟪u, P.toEuclideanLin v⟫ = ⟪v, P.toEuclideanLin u⟫ := by
    have hPT : Pᵀ = P := hP.isSymm
    conv_lhs =>
      rw [← hPT, ← Matrix.conjTranspose_eq_transpose_of_trivial P,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        real_inner_comm]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hadj]
  ring

private lemma not_isGaussian_of_turnMapInv_density
    {T TInv : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hTInv_cont : Continuous TInv)
    {h : ℝ → ℝ} (hh01 : h 1 ≠ h 0)
    (Δvx Δvy : ℝ) (hΔ : (Δvx, Δvy) ≠ (0, 0))
    (hTInv_coords : ∀ x : EuclideanSpace ℝ (Fin 4), TInv x = WithLp.toLp 2 ![
      x 0,
      x 1 + h (x 3) * (Δvx * Real.cos (x 0) - Δvy * Real.sin (x 0)),
      x 2 + h (x 3) * (Δvx * Real.sin (x 0) + Δvy * Real.cos (x 0)),
      x 3
    ])
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosDef)
    (hmap : (multivariateGaussian μ S).map T =
      volume.withDensity (fun xPlus => TauCeti.Probability.multivariateGaussianPDF μ S
        (TInv xPlus))) :
    ¬ IsGaussian ((multivariateGaussian μ S).map T) := by
  intro hG
  let ν : Measure (EuclideanSpace ℝ (Fin 4)) := (multivariateGaussian μ S).map T
  have : IsGaussian ν := hG
  let m' : EuclideanSpace ℝ (Fin 4) := ∫ x, x ∂ν
  let S' : Matrix (Fin 4) (Fin 4) ℝ := TauCeti.covMatrix ν
  have hS' : S'.PosSemidef := TauCeti.posSemidef_covMatrix ν IsGaussian.memLp_two_id
  have hν_eq : ν = multivariateGaussian m' S' := by
    apply IsGaussian.ext
    · exact (integral_id_multivariateGaussian).symm
    · ext x y
      rw [TauCeti.covarianceBilin_eq_covMatrix ν IsGaussian.memLp_two_id x y,
        ProbabilityTheory.covarianceBilin_multivariateGaussian hS' x y]
      simp only [S', EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      exact congrArg (x.ofLp ⬝ᵥ ·) (Matrix.ofLp_toLpLin (p := 2) (q := 2) (TauCeti.covMatrix ν) y)
  have hS'pos : S'.PosDef := by
    by_contra hnot
    have hrn1 : ν.rnDeriv volume =ᵐ[volume] 0 := by
      rw [hν_eq]
      exact TauCeti.Probability.rnDeriv_multivariateGaussian_of_not_posDef hnot m'
    have hrn2 : ν.rnDeriv volume =ᵐ[volume]
        fun xPlus => TauCeti.Probability.multivariateGaussianPDF μ S (TInv xPlus) := by
      change ((multivariateGaussian μ S).map T).rnDeriv volume =ᵐ[volume] _
      rw [hmap]
      exact Measure.rnDeriv_withDensity volume
        ((TauCeti.Probability.measurable_multivariateGaussianPDF μ S).comp hTInv_cont.measurable)
    obtain ⟨x₀, hx₀⟩ := (hrn1.symm.trans hrn2).exists
    exact (TauCeti.Probability.multivariateGaussianPDF_pos hS.det_pos μ (TInv x₀)).ne' hx₀.symm
  have hdens_eq : ∀ x : EuclideanSpace ℝ (Fin 4),
      TauCeti.Probability.multivariateGaussianPDFReal μ S (TInv x) =
        TauCeti.Probability.multivariateGaussianPDFReal m' S' x := by
    have hwd : (volume : Measure (EuclideanSpace ℝ (Fin 4))).withDensity
          (fun x => ENNReal.ofReal
            (TauCeti.Probability.multivariateGaussianPDFReal μ S (TInv x))) =
        volume.withDensity
          (fun x => ENNReal.ofReal
            (TauCeti.Probability.multivariateGaussianPDFReal m' S' x)) := by
      calc
        _ = ν := by simpa [TauCeti.Probability.multivariateGaussianPDF_def] using hmap.symm
        _ = multivariateGaussian m' S' := hν_eq
        _ = _ := by
          simpa [TauCeti.Probability.multivariateGaussianPDF_def] using
            TauCeti.Probability.multivariateGaussian_eq_withDensity hS'pos m'
    exact funext_iff.mp <| MeasureTheory.continuous_eq_of_withDensity_ofReal_eq
      ((continuous_multivariateGaussianPDFReal μ S).comp hTInv_cont)
      (continuous_multivariateGaussianPDFReal m' S')
      (fun x => TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S (TInv x))
      (fun x => TauCeti.Probability.multivariateGaussianPDFReal_nonneg m' S' x) hwd
  let P : Matrix (Fin 4) (Fin 4) ℝ := S⁻¹
  let P' : Matrix (Fin 4) (Fin 4) ℝ := S'⁻¹
  have hP : P.IsHermitian := hS.inv.isHermitian
  have hP' : P'.IsHermitian := hS'pos.inv.isHermitian
  let K₀ : ℝ := 2 * (
    Real.log ((2 * π) ^ (-(Fintype.card (Fin 4) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) -
    Real.log ((2 * π) ^ (-(Fintype.card (Fin 4) : ℝ) / 2) * S'.det ^ (-(1 : ℝ) / 2)))
  have hquad : ∀ x : EuclideanSpace ℝ (Fin 4),
      ⟪TInv x - μ, P.toEuclideanLin (TInv x - μ)⟫ -
        ⟪x - m', P'.toEuclideanLin (x - m')⟫ = K₀ := by
    intro x
    have hlog := congrArg Real.log (hdens_eq x)
    rw [log_multivariateGaussianPDFReal hS.det_pos (TInv x),
      log_multivariateGaussianPDFReal hS'pos.det_pos x] at hlog
    dsimp [P, P', K₀]
    linarith
  let e₁ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, 0, 0]
  let e₂ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 1, 0]
  let e₃ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 0, 1]
  let pt : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 4) := fun x₀ x₁ x₃ =>
    WithLp.toLp 2 ![x₀, x₁, 0, x₃]
  have hpt1 : ∀ x₀ x₃, pt x₀ 1 x₃ = pt x₀ 0 x₃ + e₁ := fun x₀ x₃ => by
    ext i
    fin_cases i <;> simp [pt, e₁]
  have hTpt1 : ∀ x₀ x₃, TInv (pt x₀ 1 x₃) = TInv (pt x₀ 0 x₃) + e₁ := fun x₀ x₃ => by
    ext i
    fin_cases i
    · simp [hTInv_coords, pt, e₁]
    · simp [hTInv_coords, pt, e₁]; ring
    · simp [hTInv_coords, pt, e₁]
    · simp [hTInv_coords, pt, e₁]
  have hpt3 : ∀ x₀, pt x₀ 0 1 - pt x₀ 0 0 = e₃ := fun x₀ => by
    ext i
    fin_cases i <;> simp [pt, e₃]
  have hTpt3 : ∀ x₀, TInv (pt x₀ 0 1) - TInv (pt x₀ 0 0) =
      ((h 1 - h 0) * (Δvx * Real.cos x₀ - Δvy * Real.sin x₀)) • e₁ +
      ((h 1 - h 0) * (Δvx * Real.sin x₀ + Δvy * Real.cos x₀)) • e₂ + e₃ := fun x₀ => by
    ext i
    fin_cases i
    · simp [hTInv_coords, pt, e₁, e₂, e₃]
    · simp [hTInv_coords, pt, e₁, e₂, e₃]; ring
    · simp [hTInv_coords, pt, e₁, e₂, e₃]; ring
    · simp [hTInv_coords, pt, e₁, e₂, e₃]
  have hdiff : ∀ x₀ : ℝ,
      (h 1 - h 0) * (Δvx * Real.cos x₀ - Δvy * Real.sin x₀) * ⟪e₁, P.toEuclideanLin e₁⟫ +
      (h 1 - h 0) * (Δvx * Real.sin x₀ + Δvy * Real.cos x₀) * ⟪e₁, P.toEuclideanLin e₂⟫ +
      ⟪e₁, P.toEuclideanLin e₃⟫ - ⟪e₁, P'.toEuclideanLin e₃⟫ = 0 := by
    intro x₀
    have hq11 := hquad (pt x₀ 1 1)
    have hq01 := hquad (pt x₀ 0 1)
    have hq10 := hquad (pt x₀ 1 0)
    have hq00 := hquad (pt x₀ 0 0)
    have hsub1 : ∀ x₃ : ℝ,
        ⟪TInv (pt x₀ 1 x₃) - μ, P.toEuclideanLin (TInv (pt x₀ 1 x₃) - μ)⟫ -
          ⟪TInv (pt x₀ 0 x₃) - μ, P.toEuclideanLin (TInv (pt x₀ 0 x₃) - μ)⟫ =
        2 * ⟪e₁, P.toEuclideanLin (TInv (pt x₀ 0 x₃) - μ)⟫ + ⟪e₁, P.toEuclideanLin e₁⟫ := by
      intro x₃
      rw [hTpt1 x₀ x₃, show TInv (pt x₀ 0 x₃) + e₁ - μ = (TInv (pt x₀ 0 x₃) - μ) + e₁ by abel]
      exact quadForm_add_sub_self hP _ e₁
    have hsub2 : ∀ x₃ : ℝ,
        ⟪pt x₀ 1 x₃ - m', P'.toEuclideanLin (pt x₀ 1 x₃ - m')⟫ -
          ⟪pt x₀ 0 x₃ - m', P'.toEuclideanLin (pt x₀ 0 x₃ - m')⟫ =
        2 * ⟪e₁, P'.toEuclideanLin (pt x₀ 0 x₃ - m')⟫ + ⟪e₁, P'.toEuclideanLin e₁⟫ := by
      intro x₃
      rw [hpt1 x₀ x₃, show pt x₀ 0 x₃ + e₁ - m' = (pt x₀ 0 x₃ - m') + e₁ by abel]
      exact quadForm_add_sub_self hP' _ e₁
    have hlinP :
        ⟪e₁, P.toEuclideanLin (TInv (pt x₀ 0 1) - μ)⟫ -
          ⟪e₁, P.toEuclideanLin (TInv (pt x₀ 0 0) - μ)⟫ =
        (h 1 - h 0) * (Δvx * Real.cos x₀ - Δvy * Real.sin x₀) * ⟪e₁, P.toEuclideanLin e₁⟫ +
        (h 1 - h 0) * (Δvx * Real.sin x₀ + Δvy * Real.cos x₀) * ⟪e₁, P.toEuclideanLin e₂⟫ +
        ⟪e₁, P.toEuclideanLin e₃⟫ := by
      rw [← inner_sub_right, ← map_sub,
        show (TInv (pt x₀ 0 1) - μ) - (TInv (pt x₀ 0 0) - μ) =
          TInv (pt x₀ 0 1) - TInv (pt x₀ 0 0) by abel,
        hTpt3 x₀, map_add, map_add, map_smul, map_smul, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right]
    have hlinP' :
        ⟪e₁, P'.toEuclideanLin (pt x₀ 0 1 - m')⟫ -
          ⟪e₁, P'.toEuclideanLin (pt x₀ 0 0 - m')⟫ =
        ⟪e₁, P'.toEuclideanLin e₃⟫ := by
      rw [← inner_sub_right, ← map_sub,
        show (pt x₀ 0 1 - m') - (pt x₀ 0 0 - m') = pt x₀ 0 1 - pt x₀ 0 0 by abel, hpt3 x₀]
    have h11 := hsub1 1
    have h10 := hsub1 0
    have h21 := hsub2 1
    have h20 := hsub2 0
    linarith
  have hd0 := hdiff 0
  have hdpi := hdiff π
  have hdpi2 := hdiff (π / 2)
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, add_zero,
    Real.cos_pi, Real.sin_pi, mul_neg, zero_add,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at hd0 hdpi hdpi2
  have hg : h 1 - h 0 ≠ 0 := sub_ne_zero.mpr hh01
  have heq1 : Δvx * ⟪e₁, P.toEuclideanLin e₁⟫ + Δvy * ⟪e₁, P.toEuclideanLin e₂⟫ = 0 := by
    have hmul : (h 1 - h 0) * (Δvx * ⟪e₁, P.toEuclideanLin e₁⟫ +
        Δvy * ⟪e₁, P.toEuclideanLin e₂⟫) = 0 := by
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hg
  have heq2 : -Δvy * ⟪e₁, P.toEuclideanLin e₁⟫ + Δvx * ⟪e₁, P.toEuclideanLin e₂⟫ = 0 := by
    have hmul : (h 1 - h 0) * (-Δvy * ⟪e₁, P.toEuclideanLin e₁⟫ +
        Δvx * ⟪e₁, P.toEuclideanLin e₂⟫) = 0 := by
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hg
  have hp11_sq : ⟪e₁, P.toEuclideanLin e₁⟫ * (Δvx ^ 2 + Δvy ^ 2) = 0 := by
    linear_combination Δvx * heq1 - Δvy * heq2
  have hsq_pos : 0 < Δvx ^ 2 + Δvy ^ 2 := by
    have h12 : Δvx ≠ 0 ∨ Δvy ≠ 0 := by
      contrapose! hΔ
      exact Prod.ext hΔ.1 hΔ.2
    rcases h12 with h1 | h2 <;> positivity
  have hp11 : ⟪e₁, P.toEuclideanLin e₁⟫ = 0 :=
    (mul_eq_zero.mp hp11_sq).resolve_right hsq_pos.ne'
  have he1_ne : e₁.ofLp ≠ 0 := by
    intro hzero
    have h1 : e₁ 1 = 0 := congrFun hzero 1
    simp [e₁] at h1
  have hpos : 0 < ⟪e₁, P.toEuclideanLin e₁⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simpa [P, Matrix.toLin'_apply] using hS.inv.re_dotProduct_pos he1_ne
  exact hpos.ne' hp11

/-- The post-manoeuvre distribution in LPC is non-Gaussian whenever the Gaussian prior covariance
is positive definite and the ownship velocity change `(Δvx, Δvy)` is nonzero. -/
theorem not_isGaussian_postManoeuvre_lpc (Δvx Δvy : ℝ) (hΔ : (Δvx, Δvy) ≠ (0, 0))
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosDef) :
    ¬ IsGaussian ((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)) := by
  refine not_isGaussian_of_turnMapInv_density (continuous_lpcTurnMapInv Δvx Δvy)
    (h := fun t => Real.exp (-t)) ?_ Δvx Δvy hΔ ?_ μ hS
    (postManoeuvre_gaussian_lpc Δvx Δvy μ hS)
  · have hlt : Real.exp (-(1 : ℝ)) < Real.exp (-(0 : ℝ)) := Real.exp_lt_exp.mpr (by norm_num)
    exact hlt.ne
  · intro x
    ext i
    fin_cases i <;> simp [lpcTurnPerturbBeta, lpcTurnPerturbRate]

/-- The post-manoeuvre distribution in MPC is non-Gaussian whenever the Gaussian prior covariance
is positive definite and the ownship velocity change `(Δvx, Δvy)` is nonzero. -/
theorem not_isGaussian_postManoeuvre_mpc (Δvx Δvy : ℝ) (hΔ : (Δvx, Δvy) ≠ (0, 0))
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosDef) :
    ¬ IsGaussian ((multivariateGaussian μ S).map (mpcTurnMap Δvx Δvy)) := by
  refine not_isGaussian_of_turnMapInv_density (continuous_mpcTurnMapInv Δvx Δvy)
    (h := fun t => t) (by norm_num) Δvx Δvy hΔ ?_ μ hS
    (postManoeuvre_gaussian_mpc Δvx Δvy μ hS)
  · intro x
    ext i
    fin_cases i <;> simp [mpcTurnPerturbBeta, mpcTurnPerturbRate]

/-! ### Kinematic Bridges and Unchanged Marginals -/

/-- Instant ownship turn transition `lpcTurnMap` agrees with `lpcManoeuvreStep` specialized to
zero duration `Δt = 0`, zero accelerated displacement, and relative velocity change
`-[Δvx, Δvy]`. -/
theorem lpcTurnMap_eq_lpcManoeuvreStep (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    lpcTurnMap Δvx Δvy x = lpcManoeuvreStep 0 (-WithLp.toLp 2 ![Δvx, Δvy]) 0 x := by
  rw [lpcManoeuvreStep_instant]
  ext i
  fin_cases i
  · simp
  · simp [lpcTurnPerturbBeta, bearingOrtho_def, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two, Real.exp_neg, div_eq_inv_mul]
    ring
  · simp [lpcTurnPerturbRate, bearingUnit_def, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two, Real.exp_neg, div_eq_inv_mul]
    ring
  · simp

/-- Instant ownship turn transition `mpcTurnMap` agrees with `mpcManoeuvreStep` specialized to
zero duration `Δt = 0`, zero accelerated displacement, and relative velocity change
`-[Δvx, Δvy]`. -/
theorem mpcTurnMap_eq_mpcManoeuvreStep (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcTurnMap Δvx Δvy x = mpcManoeuvreStep 0 (-WithLp.toLp 2 ![Δvx, Δvy]) 0 x := by
  rw [mpcManoeuvreStep_instant]
  ext i
  fin_cases i
  · simp
  · simp [mpcTurnPerturbBeta, bearingOrtho_def, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two, sub_eq_add_neg, mul_comm]
  · simp [mpcTurnPerturbRate, bearingUnit_def, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two, mul_comm]
  · simp

/-- Pushing any state distribution forward along `lpcTurnMap` preserves the joint marginal
distribution of bearing and log-range `(β, ρ)`. -/
theorem map_obs_lpcTurnMap (Δvx Δvy : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 4))) :
    (ν.map (lpcTurnMap Δvx Δvy)).map
        (fun x : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![x 0, x 3]) =
      ν.map (fun x : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![x 0, x 3]) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![x 0, x 3]) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i <;> fun_prop
  rw [Measure.map_map hmeas (measurable_lpcTurnMap Δvx Δvy)]
  rfl

/-- Pushing any state distribution forward along `mpcTurnMap` preserves the joint marginal
distribution of bearing and inverse range `(β, s)`. -/
theorem map_obs_mpcTurnMap (Δvx Δvy : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 4))) :
    (ν.map (mpcTurnMap Δvx Δvy)).map
        (fun x : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![x 0, x 3]) =
      ν.map (fun x : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![x 0, x 3]) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![x 0, x 3]) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i <;> fun_prop
  rw [Measure.map_map hmeas (measurable_mpcTurnMap Δvx Δvy)]
  rfl

/-- Pushing any state distribution forward along `mpcTurnMap` preserves the bearing marginal
distribution `β`. -/
theorem map_bearing_mpcTurnMap (Δvx Δvy : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 4))) :
    (ν.map (mpcTurnMap Δvx Δvy)).map
        (fun x : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![x 0]) =
      ν.map (fun x : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![x 0]) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 ![x 0]) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i => ?_)
    fin_cases i
    fun_prop
  rw [Measure.map_map hmeas (measurable_mpcTurnMap Δvx Δvy)]
  rfl

/-! ### Unified Perturbation Coefficients (Eq. `eq:GeneralPosterior`) -/

/-- Turn perturbation coefficient vector `a` in `x_k^+ = x_k + a_k sin(β)/r + b_k cos(β)/r`,
namely `a = ![0, Δvy, -Δvx, 0]`. -/
def turnCoeffA (Δvx Δvy : ℝ) : Fin 4 → ℝ := ![0, Δvy, -Δvx, 0]

/-- Turn perturbation coefficient vector `b` in `x_k^+ = x_k + a_k sin(β)/r + b_k cos(β)/r`,
namely `b = ![0, -Δvx, -Δvy, 0]`. -/
def turnCoeffB (Δvx Δvy : ℝ) : Fin 4 → ℝ := ![0, -Δvx, -Δvy, 0]

/-- Unapplied definitional equality for `turnCoeffA`. -/
theorem turnCoeffA_def (Δvx Δvy : ℝ) : turnCoeffA Δvx Δvy = ![0, Δvy, -Δvx, 0] := by
  rfl

/-- Unapplied definitional equality for `turnCoeffB`. -/
theorem turnCoeffB_def (Δvx Δvy : ℝ) : turnCoeffB Δvx Δvy = ![0, -Δvx, -Δvy, 0] := by
  rfl

/-- Coordinatewise definitional equality for `turnCoeffA`. -/
theorem turnCoeffA_apply (Δvx Δvy : ℝ) (k : Fin 4) :
    turnCoeffA Δvx Δvy k = ![0, Δvy, -Δvx, 0] k := by
  rfl

/-- Coordinatewise definitional equality for `turnCoeffB`. -/
theorem turnCoeffB_apply (Δvx Δvy : ℝ) (k : Fin 4) :
    turnCoeffB Δvx Δvy k = ![0, -Δvx, -Δvy, 0] k := by
  rfl

/-- Zeroth coordinate of `turnCoeffA`. -/
@[simp] theorem turnCoeffA_zero (Δvx Δvy : ℝ) : turnCoeffA Δvx Δvy 0 = 0 := by rfl

/-- First coordinate of `turnCoeffA`. -/
@[simp] theorem turnCoeffA_one (Δvx Δvy : ℝ) : turnCoeffA Δvx Δvy 1 = Δvy := by rfl

/-- Second coordinate of `turnCoeffA`. -/
@[simp] theorem turnCoeffA_two (Δvx Δvy : ℝ) : turnCoeffA Δvx Δvy 2 = -Δvx := by rfl

/-- Third coordinate of `turnCoeffA`. -/
@[simp] theorem turnCoeffA_three (Δvx Δvy : ℝ) : turnCoeffA Δvx Δvy 3 = 0 := by rfl

/-- Zeroth coordinate of `turnCoeffB`. -/
@[simp] theorem turnCoeffB_zero (Δvx Δvy : ℝ) : turnCoeffB Δvx Δvy 0 = 0 := by rfl

/-- First coordinate of `turnCoeffB`. -/
@[simp] theorem turnCoeffB_one (Δvx Δvy : ℝ) : turnCoeffB Δvx Δvy 1 = -Δvx := by rfl

/-- Second coordinate of `turnCoeffB`. -/
@[simp] theorem turnCoeffB_two (Δvx Δvy : ℝ) : turnCoeffB Δvx Δvy 2 = -Δvy := by rfl

/-- Third coordinate of `turnCoeffB`. -/
@[simp] theorem turnCoeffB_three (Δvx Δvy : ℝ) : turnCoeffB Δvx Δvy 3 = 0 := by rfl

/-- Unified coordinate formula for the LPC instant turn map:
`x_k^+ = x_k + a_k e^{-ρ} sin β + b_k e^{-ρ} cos β`. -/
theorem lpcTurnMap_apply_eq (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    lpcTurnMap Δvx Δvy x k =
      x k + turnCoeffA Δvx Δvy k * (Real.exp (-x 3) * Real.sin (x 0)) +
        turnCoeffB Δvx Δvy k * (Real.exp (-x 3) * Real.cos (x 0)) := by
  fin_cases k <;>
    simp [lpcTurnPerturbBeta_apply, lpcTurnPerturbRate_apply] <;>
    ring

/-- Unified coordinate formula for the MPC instant turn map:
`x_k^+ = x_k + a_k s sin β + b_k s cos β`. -/
theorem mpcTurnMap_apply_eq (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (k : Fin 4) :
    mpcTurnMap Δvx Δvy x k =
      x k + turnCoeffA Δvx Δvy k * (x 3 * Real.sin (x 0)) +
        turnCoeffB Δvx Δvy k * (x 3 * Real.cos (x 0)) := by
  fin_cases k <;>
    simp [mpcTurnPerturbBeta_apply, mpcTurnPerturbRate_apply] <;>
    ring

/-! ### Negative Inverse-Range Reflection Symmetry in MPC (Proposition 2(1)(ii)) -/

/-- Canonical sign-reflection involution in MPC mapping `(β, β̇, ρ̇, s)` to
`(β + sgn * π, β̇, ρ̇, -s)` (for `sgn ∈ {1, -1}`), identifying formal `s < 0` mass with
positive inverse range `-s` at the opposite bearing `β ± π`. -/
def mpcNegRangeReflect (sgn : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 0 + sgn * π, x 1, x 2, -x 3]

/-- Definitional unfolding of `mpcNegRangeReflect`. -/
theorem mpcNegRangeReflect_def (sgn : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcNegRangeReflect sgn x = WithLp.toLp 2 ![x 0 + sgn * π, x 1, x 2, -x 3] := by
  rfl

@[simp]
theorem mpcNegRangeReflect_apply_zero (sgn : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcNegRangeReflect sgn x 0 = x 0 + sgn * π := by
  simp [mpcNegRangeReflect_def]

@[simp]
theorem mpcNegRangeReflect_apply_one (sgn : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcNegRangeReflect sgn x 1 = x 1 := by
  simp [mpcNegRangeReflect_def]

@[simp]
theorem mpcNegRangeReflect_apply_two (sgn : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcNegRangeReflect sgn x 2 = x 2 := by
  simp [mpcNegRangeReflect_def]

@[simp]
theorem mpcNegRangeReflect_apply_three (sgn : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcNegRangeReflect sgn x 3 = -x 3 := by
  simp [mpcNegRangeReflect_def]

/-- Undoing `mpcNegRangeReflect sgn` with `-sgn` returns the original MPC state. -/
theorem mpcNegRangeReflect_neg_self (sgn : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcNegRangeReflect (-sgn) (mpcNegRangeReflect sgn x) = x := by
  ext i
  fin_cases i <;> simp [mpcNegRangeReflect_def]

/-- Half-turn symmetry of the bearing unit vector: `bearingUnit (β + sgn * π) = -bearingUnit β`
for `sgn ∈ {1, -1}`. -/
theorem bearingUnit_add_sgn_pi {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (β : ℝ) :
    bearingUnit (β + sgn * π) = -bearingUnit β := by
  ext i
  rcases hsgn with rfl | rfl <;>
    fin_cases i <;>
    simp [Real.sin_add, Real.cos_add]

/-- Half-turn symmetry of the orthogonal bearing vector:
`bearingOrtho (β + sgn * π) = -bearingOrtho β` for `sgn ∈ {1, -1}`. -/
theorem bearingOrtho_add_sgn_pi {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (β : ℝ) :
    bearingOrtho (β + sgn * π) = -bearingOrtho β := by
  ext i
  rcases hsgn with rfl | rfl <;>
    fin_cases i <;>
    simp [Real.sin_add, Real.cos_add]

/-- Physical Cartesian relative position `mpcRelPos` is invariant under
`(β, s) ↦ (β ± π, -s)`. -/
theorem mpcRelPos_mpcNegRangeReflect {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (x : EuclideanSpace ℝ (Fin 4)) :
    mpcRelPos (mpcNegRangeReflect sgn x) = mpcRelPos x := by
  simp [mpcRelPos_def, bearingUnit_add_sgn_pi hsgn]

/-- Physical Cartesian relative velocity `mpcRelVel` is invariant under
`(β, s) ↦ (β ± π, -s)`. -/
theorem mpcRelVel_mpcNegRangeReflect {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (x : EuclideanSpace ℝ (Fin 4)) :
    mpcRelVel (mpcNegRangeReflect sgn x) = mpcRelVel x := by
  rw [mpcRelVel_def, mpcRelVel_def, mpcNegRangeReflect_apply_three,
    mpcNegRangeReflect_apply_two, mpcNegRangeReflect_apply_one, mpcNegRangeReflect_apply_zero,
    bearingUnit_add_sgn_pi hsgn, bearingOrtho_add_sgn_pi hsgn]
  simp only [inv_neg, smul_neg]
  module

/-- The MPC turn perturbation `mpcTurnPerturbBeta` is invariant under `(β, s) ↦ (β ± π, -s)`. -/
theorem mpcTurnPerturbBeta_mpcNegRangeReflect {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (Δvx Δvy β s : ℝ) :
    mpcTurnPerturbBeta Δvx Δvy (β + sgn * π) (-s) = mpcTurnPerturbBeta Δvx Δvy β s := by
  simp only [mpcTurnPerturbBeta_apply, Real.cos_add, Real.sin_add]
  rcases hsgn with rfl | rfl <;> simp <;> ring

/-- The MPC turn perturbation `mpcTurnPerturbRate` is invariant under `(β, s) ↦ (β ± π, -s)`. -/
theorem mpcTurnPerturbRate_mpcNegRangeReflect {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (Δvx Δvy β s : ℝ) :
    mpcTurnPerturbRate Δvx Δvy (β + sgn * π) (-s) = mpcTurnPerturbRate Δvx Δvy β s := by
  simp only [mpcTurnPerturbRate_apply, Real.sin_add, Real.cos_add]
  rcases hsgn with rfl | rfl <;> simp <;> ring

/-- The forward MPC instant turn transition commutes with `(β, s) ↦ (β ± π, -s)`. -/
theorem mpcTurnMap_mpcNegRangeReflect {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcTurnMap Δvx Δvy (mpcNegRangeReflect sgn x) =
      mpcNegRangeReflect sgn (mpcTurnMap Δvx Δvy x) := by
  ext i
  fin_cases i
  · simp
  · simp [mpcTurnPerturbBeta_mpcNegRangeReflect hsgn]
  · simp [mpcTurnPerturbRate_mpcNegRangeReflect hsgn]
  · simp

/-- The inverse MPC instant turn transition commutes with `(β, s) ↦ (β ± π, -s)`. -/
theorem mpcTurnMapInv_mpcNegRangeReflect {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (Δvx Δvy : ℝ) (xPlus : EuclideanSpace ℝ (Fin 4)) :
    mpcTurnMapInv Δvx Δvy (mpcNegRangeReflect sgn xPlus) =
      mpcNegRangeReflect sgn (mpcTurnMapInv Δvx Δvy xPlus) := by
  ext i
  fin_cases i
  · simp
  · simp [mpcTurnPerturbBeta_mpcNegRangeReflect hsgn]
  · simp [mpcTurnPerturbRate_mpcNegRangeReflect hsgn]
  · simp

/-- The discrete-time MPC manoeuvring step commutes with `(β, s) ↦ (β ± π, -s)`. -/
theorem mpcManoeuvreStep_mpcNegRangeReflect {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (a aDot : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcManoeuvreStep a aDot Δt (mpcNegRangeReflect sgn x) =
      mpcNegRangeReflect sgn (mpcManoeuvreStep a aDot Δt x) := by
  have hDB : manoeuvreDBeta a Δt (mpcNegRangeReflect sgn x) = manoeuvreDBeta a Δt x := by
    simp [manoeuvreDBeta_def, bearingOrtho_add_sgn_pi hsgn]
  have hDR : manoeuvreDRho a Δt (mpcNegRangeReflect sgn x) = manoeuvreDRho a Δt x := by
    simp [manoeuvreDRho_def, bearingUnit_add_sgn_pi hsgn]
  have hDBd : manoeuvreDBetaDot aDot (mpcNegRangeReflect sgn x) = manoeuvreDBetaDot aDot x := by
    simp [manoeuvreDBetaDot_def, bearingOrtho_add_sgn_pi hsgn]
  have hDRd : manoeuvreDRhoDot aDot (mpcNegRangeReflect sgn x) = manoeuvreDRhoDot aDot x := by
    simp [manoeuvreDRhoDot_def, bearingUnit_add_sgn_pi hsgn]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, mpcManoeuvreStep_apply_zero,
      mpcNegRangeReflect_apply_zero, hDB, hDR]
    ring
  · simp [hDB, hDR, hDBd, hDRd]
  · simp [hDB, hDR, hDBd, hDRd]
  · simp [hDB, hDR, neg_div]

end Papers.arxiv_2406_19599
