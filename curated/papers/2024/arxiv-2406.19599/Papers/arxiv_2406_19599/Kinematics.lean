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

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Passive Bearings-Only Tracking Kinematics in MPC and LPC

Formalization of the planar bearings-only tracking kinematics and coordinate transformations in
Modified Polar Coordinates (MPC) and Log-Polar Coordinates (LPC) from Section 2 of Xiourouppa,
Mikhin, Humphries, and Maclean (`arXiv:2406.19599v1`).

## Main declarations

- **Bearing orthonormal frame**: `bearingUnit`, `bearingOrtho`, `inner_bearingUnit_self`,
  `inner_bearingOrtho_self`, `norm_bearingUnit`, `norm_bearingOrtho`,
  `inner_bearingUnit_bearingOrtho`, `eq_inner_bearingUnit_smul_add`, `bearingUnit_add`,
  `bearingOrtho_add`, `hasDerivAt_bearingUnit`, `hasDerivAt_bearingOrtho`.
- **Cartesian displacements and relative accelerations**: `displacementVec`, `velocityChangeVec`,
  `relAccelDisp`, `relAccelVel`, `relAccelDisp_eq_displacementVec`,
  `relAccelVel_eq_velocityChangeVec`.
- **MPC and LPC coordinate conversions**: `mpcToLpc`, `lpcToMpc`, `mpcToLpc_lpcToMpc`,
  `lpcToMpc_mpcToLpc`, `lpcToMpc_invRange_pos`.
- **Manoeuvring and straight-line MPC transitions**: `manoeuvreDBeta`, `manoeuvreDRho`,
  `manoeuvreDBetaDot`, `manoeuvreDRhoDot`, `mpcManoeuvreStep`, `mpcStraightStep`,
  `mpcManoeuvreStep_zero_zero`, `mpcStraightStep_apply_zero_indep_invRange`,
  `mpcStraightStep_apply_one_indep_invRange`, `mpcStraightStep_apply_two_indep_invRange`,
  `mpcRelPos`, `mpcRelVel`, `hasDerivAt_polarPosition`, `mpcRelPos_mpcManoeuvreStep`,
  `mpcRelVel_mpcManoeuvreStep`, `cartesian_kinematic_mpcManoeuvreStep`.
- **LPC straight-line trajectory and differential system**: `lpcStraightODE`, `lpcStraightStep`,
  `lpcStraightStep_eq_mpcToLpc`, `mpcStraightStep_lpcToMpc`, `mpcToLpc_mpcStraightStep`,
  `hasDerivAt_lpcStraightStep`, `hasDerivAt_invRange_lpcStraightStep`.
- **Manoeuvring LPC transition and instant manoeuvre specialization**: `lpcManoeuvreStep`,
  `lpcManoeuvreStep_zero_zero`, `lpcManoeuvreStep_eq_mpcToLpc`, `mpcManoeuvreStep_lpcToMpc`,
  `mpcToLpc_mpcManoeuvreStep`, `mpcManoeuvreStep_instant`,
  `mpcManoeuvreStep_instant_of_invRange`, `lpcManoeuvreStep_instant`,
  `mpcToLpc_mpcManoeuvreStep_instant`, `lpcManoeuvreStep_instant_of_log`.

## Source correspondence

From `templateArxiv.tex`:
- `\label{sec:Straight}` and `\label{eq:MPCTransition}`: `mpcStraightStep`,
  `mpcStraightStep_zero`, `mpcManoeuvreStep_zero_zero`,
  `mpcStraightStep_apply_zero_indep_invRange`, `mpcStraightStep_apply_one_indep_invRange`,
  `mpcStraightStep_apply_two_indep_invRange`.
- `\label{sec:EqMotion}`:
  `bearingUnit`, `bearingOrtho`, `displacementVec`, `velocityChangeVec`, `relAccelDisp`,
  `relAccelVel`, `manoeuvreDBeta`, `manoeuvreDRho`, `manoeuvreDBetaDot`, `manoeuvreDRhoDot`,
  `mpcManoeuvreStep`, `cartesian_kinematic_mpcManoeuvreStep`.
- `\label{sec:MPCvsLPC}` and `\label{eq:MotionLPC}`: `mpcToLpc`, `lpcToMpc`,
  `mpcToLpc_lpcToMpc`, `lpcToMpc_mpcToLpc`, `lpcStraightODE`, `lpcStraightStep`,
  `lpcStraightStep_eq_mpcToLpc`, `mpcStraightStep_lpcToMpc`, `mpcToLpc_mpcStraightStep`,
  `hasDerivAt_lpcStraightStep`, `hasDerivAt_invRange_lpcStraightStep`,
  `mpcManoeuvreStep_lpcToMpc`, `mpcToLpc_mpcManoeuvreStep`.
- `\label{sec:ExplicitManoeuvre}` and `\label{eq:MPCTransitionM00}`: `lpcManoeuvreStep`,
  `mpcManoeuvreStep_instant`, `mpcManoeuvreStep_instant_of_invRange`,
  `lpcManoeuvreStep_instant`, `mpcToLpc_mpcManoeuvreStep_instant`,
  `lpcManoeuvreStep_instant_of_log`.

## Formalization Notes

None.
-/

public section

open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2406_19599

/-! ### Private Coordinate and Derivative Helpers -/

private lemma fin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma fin2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_eq]; ring

private lemma hasDerivAt_withLp2_fin2 {f₀ f₁ : ℝ → ℝ} {f₀' f₁' t : ℝ}
    (h₀ : HasDerivAt f₀ f₀' t) (h₁ : HasDerivAt f₁ f₁' t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f₀ s, f₁ s]) (WithLp.toLp 2 ![f₀', f₁']) t := by
  have hpi : HasDerivAt (fun s (i : Fin 2) ↦ ![f₀ s, f₁ s] i) ![f₀', f₁'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    t hpi

private lemma hasDerivAt_withLp2_fin4 {f : ℝ → Fin 4 → ℝ} {f' : Fin 4 → ℝ} {t : ℝ}
    (hf : ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 (f s)) (WithLp.toLp 2 f') t := by
  have hpi : HasDerivAt f f' t := by
    rw [hasDerivAt_pi]
    exact hf
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    t hpi

/-! ### 1. Unit Bearing and Orthogonal Basis Vectors -/

section BearingBasis

/-- Unit bearing vector `q(β) = [sin β, cos β]` pointing from the ownship toward the target at
clockwise bearing `β` measured from True North. -/
noncomputable def bearingUnit (β : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sin β, Real.cos β]

/-- Definitional unfolding of `bearingUnit`. -/
theorem bearingUnit_def (β : ℝ) :
    bearingUnit β = WithLp.toLp 2 ![Real.sin β, Real.cos β] := by
  rfl

@[simp, grind =]
theorem bearingUnit_apply_zero (β : ℝ) : bearingUnit β 0 = Real.sin β := by
  simp [bearingUnit_def]

@[simp, grind =]
theorem bearingUnit_apply_one (β : ℝ) : bearingUnit β 1 = Real.cos β := by
  simp [bearingUnit_def]

/-- Orthogonal unit vector `n(β) = [cos β, -sin β]` perpendicular to `bearingUnit β` in the
direction of increasing clockwise bearing `β`. -/
noncomputable def bearingOrtho (β : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos β, -Real.sin β]

/-- Definitional unfolding of `bearingOrtho`. -/
theorem bearingOrtho_def (β : ℝ) :
    bearingOrtho β = WithLp.toLp 2 ![Real.cos β, -Real.sin β] := by
  rfl

@[simp, grind =]
theorem bearingOrtho_apply_zero (β : ℝ) : bearingOrtho β 0 = Real.cos β := by
  simp [bearingOrtho_def]

@[simp, grind =]
theorem bearingOrtho_apply_one (β : ℝ) : bearingOrtho β 1 = -Real.sin β := by
  simp [bearingOrtho_def]

/-- Self inner product of the unit bearing vector equals `1`. -/
theorem inner_bearingUnit_self (β : ℝ) : ⟪bearingUnit β, bearingUnit β⟫ = 1 := by
  rw [fin2_inner_eq]
  simp only [bearingUnit_apply_zero, bearingUnit_apply_one]
  simpa [sq] using Real.sin_sq_add_cos_sq β

/-- Self inner product of the orthogonal bearing vector equals `1`. -/
theorem inner_bearingOrtho_self (β : ℝ) : ⟪bearingOrtho β, bearingOrtho β⟫ = 1 := by
  rw [fin2_inner_eq]
  simp only [bearingOrtho_apply_zero, bearingOrtho_apply_one]
  calc
    Real.cos β * Real.cos β + -Real.sin β * -Real.sin β
        = Real.sin β ^ 2 + Real.cos β ^ 2 := by ring
    _ = 1 := Real.sin_sq_add_cos_sq β

/-- The bearing vector `bearingUnit β` has Euclidean norm `1`. -/
@[simp]
theorem norm_bearingUnit (β : ℝ) : ‖bearingUnit β‖ = 1 := by
  have hsq : ‖bearingUnit β‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_bearingUnit_self, one_pow]
  nlinarith [norm_nonneg (bearingUnit β)]

/-- The orthogonal bearing vector `bearingOrtho β` has Euclidean norm `1`. -/
@[simp]
theorem norm_bearingOrtho (β : ℝ) : ‖bearingOrtho β‖ = 1 := by
  have hsq : ‖bearingOrtho β‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_bearingOrtho_self, one_pow]
  nlinarith [norm_nonneg (bearingOrtho β)]

/-- The vectors `bearingUnit β` and `bearingOrtho β` are orthogonal. -/
@[simp]
theorem inner_bearingUnit_bearingOrtho (β : ℝ) : ⟪bearingUnit β, bearingOrtho β⟫ = 0 := by
  rw [fin2_inner_eq]
  simp only [bearingUnit_apply_zero, bearingUnit_apply_one,
    bearingOrtho_apply_zero, bearingOrtho_apply_one]
  ring

/-- The vectors `bearingOrtho β` and `bearingUnit β` are orthogonal. -/
@[simp]
theorem inner_bearingOrtho_bearingUnit (β : ℝ) : ⟪bearingOrtho β, bearingUnit β⟫ = 0 := by
  rw [real_inner_comm, inner_bearingUnit_bearingOrtho]

/-- Orthonormal basis expansion of any planar vector in `{bearingUnit β, bearingOrtho β}`. -/
theorem eq_inner_bearingUnit_smul_add (v : EuclideanSpace ℝ (Fin 2)) (β : ℝ) :
    v = ⟪v, bearingUnit β⟫ • bearingUnit β + ⟪v, bearingOrtho β⟫ • bearingOrtho β := by
  have hsc := Real.sin_sq_add_cos_sq β
  ext i
  fin_cases i <;>
    simp only [fin2_inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      bearingUnit_apply_zero, bearingUnit_apply_one,
      bearingOrtho_apply_zero, bearingOrtho_apply_one]
  · calc
      v 0 = v 0 * (Real.sin β ^ 2 + Real.cos β ^ 2) := by rw [hsc, mul_one]
      _ = (v 0 * Real.sin β + v 1 * Real.cos β) * Real.sin β +
            (v 0 * Real.cos β + v 1 * -Real.sin β) * Real.cos β := by ring
  · calc
      v 1 = v 1 * (Real.sin β ^ 2 + Real.cos β ^ 2) := by rw [hsc, mul_one]
      _ = (v 0 * Real.sin β + v 1 * Real.cos β) * Real.cos β +
            (v 0 * Real.cos β + v 1 * -Real.sin β) * -Real.sin β := by ring

/-- Angle-addition identity for `bearingUnit`: rotating clockwise by `δ` rotates
`bearingUnit β` into `cos δ • bearingUnit β + sin δ • bearingOrtho β`. -/
theorem bearingUnit_add (β δ : ℝ) :
    bearingUnit (β + δ) = Real.cos δ • bearingUnit β + Real.sin δ • bearingOrtho β := by
  ext i
  fin_cases i
  · simp [Real.sin_add]; ring
  · simp [Real.cos_add]; ring

/-- Angle-addition identity for `bearingOrtho`: rotating clockwise by `δ` rotates
`bearingOrtho β` into `-sin δ • bearingUnit β + cos δ • bearingOrtho β`. -/
theorem bearingOrtho_add (β δ : ℝ) :
    bearingOrtho (β + δ) = -Real.sin δ • bearingUnit β + Real.cos δ • bearingOrtho β := by
  ext i
  fin_cases i
  · simp [Real.cos_add]; ring
  · simp [Real.sin_add]; ring

/-- The derivative of `bearingUnit` with respect to bearing `β` is `bearingOrtho β`. -/
theorem hasDerivAt_bearingUnit (β : ℝ) : HasDerivAt bearingUnit (bearingOrtho β) β := by
  rw [bearingOrtho_def]
  exact hasDerivAt_withLp2_fin2 (Real.hasDerivAt_sin β) (Real.hasDerivAt_cos β)

/-- The derivative of `bearingOrtho` with respect to bearing `β` is `-bearingUnit β`. -/
theorem hasDerivAt_bearingOrtho (β : ℝ) : HasDerivAt bearingOrtho (-bearingUnit β) β := by
  have hneg : -bearingUnit β = WithLp.toLp 2 ![-Real.sin β, -Real.cos β] := by
    ext i; fin_cases i <;> simp
  rw [hneg]
  exact hasDerivAt_withLp2_fin2 (Real.hasDerivAt_cos β) (Real.hasDerivAt_sin β).neg

end BearingBasis

/-! ### 2. Cartesian Manoeuvre Displacements and Relative Acceleration Terms -/

section CartesianManoeuvre

/-- Accelerated Cartesian displacement vector `w = r⁺ - r - Δt • v` of a platform over time
interval `Δt`. -/
def displacementVec (r rPlus v : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  rPlus - r - Δt • v

/-- Definitional unfolding of `displacementVec`. -/
theorem displacementVec_def (r rPlus v : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ) :
    displacementVec r rPlus v Δt = rPlus - r - Δt • v := by
  rfl

@[simp, grind =]
theorem displacementVec_apply (r rPlus v : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ) (i : Fin 2) :
    displacementVec r rPlus v Δt i = rPlus i - r i - Δt * v i := by
  simp [displacementVec_def]

/-- Cartesian velocity change vector `wDot = v⁺ - v` of a platform over a manoeuvre step. -/
def velocityChangeVec (v vPlus : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vPlus - v

/-- Definitional unfolding of `velocityChangeVec`. -/
theorem velocityChangeVec_def (v vPlus : EuclideanSpace ℝ (Fin 2)) :
    velocityChangeVec v vPlus = vPlus - v := by
  rfl

@[simp, grind =]
theorem velocityChangeVec_apply (v vPlus : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    velocityChangeVec v vPlus i = vPlus i - v i := by
  simp [velocityChangeVec_def]

/-- Overall relative acceleration displacement `a = wT - wO` between target and ownship. -/
def relAccelDisp (wO wT : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  wT - wO

/-- Definitional unfolding of `relAccelDisp`. -/
theorem relAccelDisp_def (wO wT : EuclideanSpace ℝ (Fin 2)) :
    relAccelDisp wO wT = wT - wO := by
  rfl

@[simp, grind =]
theorem relAccelDisp_apply (wO wT : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    relAccelDisp wO wT i = wT i - wO i := by
  simp [relAccelDisp_def]

/-- Overall relative velocity change `aDot = wDotT - wDotO` between target and ownship. -/
def relAccelVel (wDotO wDotT : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  wDotT - wDotO

/-- Definitional unfolding of `relAccelVel`. -/
theorem relAccelVel_def (wDotO wDotT : EuclideanSpace ℝ (Fin 2)) :
    relAccelVel wDotO wDotT = wDotT - wDotO := by
  rfl

@[simp, grind =]
theorem relAccelVel_apply (wDotO wDotT : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    relAccelVel wDotO wDotT i = wDotT i - wDotO i := by
  simp [relAccelVel_def]

/-- Relative acceleration displacement `wT - wO` equals the displacement of the relative state
`rT - rO` with relative velocity `vT - vO`. -/
theorem relAccelDisp_eq_displacementVec
    (rO rPlusO vO rT rPlusT vT : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ) :
    relAccelDisp (displacementVec rO rPlusO vO Δt) (displacementVec rT rPlusT vT Δt) =
      displacementVec (rT - rO) (rPlusT - rPlusO) (vT - vO) Δt := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Relative velocity change `wDotT - wDotO` equals the velocity change of `vT - vO`. -/
theorem relAccelVel_eq_velocityChangeVec (vO vPlusO vT vPlusT : EuclideanSpace ℝ (Fin 2)) :
    relAccelVel (velocityChangeVec vO vPlusO) (velocityChangeVec vT vPlusT) =
      velocityChangeVec (vT - vO) (vPlusT - vPlusO) := by
  ext i
  fin_cases i <;> simp <;> ring

end CartesianManoeuvre

/-! ### 3. MPC and LPC State Vectors and Coordinate Conversions -/

section StateConversions

/-- Coordinate conversion from Modified Polar Coordinates `[β, βDot, ρDot, s]` to
Log-Polar Coordinates `[β, βDot, ρDot, ρ]` via `ρ = -log s` (`s = 1 / r`, `ρ = log r`). -/
noncomputable def mpcToLpc (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 0, x 1, x 2, -Real.log (x 3)]

/-- Definitional unfolding of `mpcToLpc`. -/
theorem mpcToLpc_def (x : EuclideanSpace ℝ (Fin 4)) :
    mpcToLpc x = WithLp.toLp 2 ![x 0, x 1, x 2, -Real.log (x 3)] := by
  rfl

@[simp, grind =]
theorem mpcToLpc_apply_zero (x : EuclideanSpace ℝ (Fin 4)) : mpcToLpc x 0 = x 0 := by
  simp [mpcToLpc_def]

@[simp, grind =]
theorem mpcToLpc_apply_one (x : EuclideanSpace ℝ (Fin 4)) : mpcToLpc x 1 = x 1 := by
  simp [mpcToLpc_def]

@[simp, grind =]
theorem mpcToLpc_apply_two (x : EuclideanSpace ℝ (Fin 4)) : mpcToLpc x 2 = x 2 := by
  simp [mpcToLpc_def]

@[simp, grind =]
theorem mpcToLpc_apply_three (x : EuclideanSpace ℝ (Fin 4)) :
    mpcToLpc x 3 = -Real.log (x 3) := by
  simp [mpcToLpc_def]

/-- Coordinate conversion from Log-Polar Coordinates `[β, βDot, ρDot, ρ]` to
Modified Polar Coordinates `[β, βDot, ρDot, s]` via `s = exp (-ρ)`. -/
noncomputable def lpcToMpc (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 0, x 1, x 2, Real.exp (-x 3)]

/-- Definitional unfolding of `lpcToMpc`. -/
theorem lpcToMpc_def (x : EuclideanSpace ℝ (Fin 4)) :
    lpcToMpc x = WithLp.toLp 2 ![x 0, x 1, x 2, Real.exp (-x 3)] := by
  rfl

@[simp, grind =]
theorem lpcToMpc_apply_zero (x : EuclideanSpace ℝ (Fin 4)) : lpcToMpc x 0 = x 0 := by
  simp [lpcToMpc_def]

@[simp, grind =]
theorem lpcToMpc_apply_one (x : EuclideanSpace ℝ (Fin 4)) : lpcToMpc x 1 = x 1 := by
  simp [lpcToMpc_def]

@[simp, grind =]
theorem lpcToMpc_apply_two (x : EuclideanSpace ℝ (Fin 4)) : lpcToMpc x 2 = x 2 := by
  simp [lpcToMpc_def]

@[simp, grind =]
theorem lpcToMpc_apply_three (x : EuclideanSpace ℝ (Fin 4)) :
    lpcToMpc x 3 = Real.exp (-x 3) := by
  simp [lpcToMpc_def]

/-- `mpcToLpc` is a left inverse to `lpcToMpc` on all LPC state vectors. -/
@[simp]
theorem mpcToLpc_lpcToMpc (x : EuclideanSpace ℝ (Fin 4)) : mpcToLpc (lpcToMpc x) = x := by
  ext i
  fin_cases i <;> simp

/-- `lpcToMpc` is a left inverse to `mpcToLpc` whenever the inverse range `x 3` is positive. -/
theorem lpcToMpc_mpcToLpc {x : EuclideanSpace ℝ (Fin 4)} (hs : 0 < x 3) :
    lpcToMpc (mpcToLpc x) = x := by
  ext i
  fin_cases i <;> simp [Real.exp_log hs]

/-- Every LPC state maps under `lpcToMpc` to a strictly positive inverse range. -/
theorem lpcToMpc_invRange_pos (x : EuclideanSpace ℝ (Fin 4)) : 0 < (lpcToMpc x) 3 := by
  simp [Real.exp_pos]

end StateConversions

/-! ### 4. Manoeuvring and Straight-Line MPC Transitions -/

section MPCTransitions

/-- Auxiliary transverse displacement factor `D_β = βDot * Δt + s * ⟪a, bearingOrtho β⟫` in the
manoeuvring MPC transition. -/
noncomputable def manoeuvreDBeta (a : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  x 1 * Δt + x 3 * ⟪a, bearingOrtho (x 0)⟫

/-- Definitional unfolding of `manoeuvreDBeta`. -/
theorem manoeuvreDBeta_def (a : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    manoeuvreDBeta a Δt x = x 1 * Δt + x 3 * ⟪a, bearingOrtho (x 0)⟫ := by
  rfl

@[simp]
theorem manoeuvreDBeta_zero_accel (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    manoeuvreDBeta 0 Δt x = x 1 * Δt := by
  simp [manoeuvreDBeta_def]

@[simp]
theorem manoeuvreDBeta_zero_dt (a : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 4)) :
    manoeuvreDBeta a 0 x = x 3 * ⟪a, bearingOrtho (x 0)⟫ := by
  simp [manoeuvreDBeta_def]

/-- Auxiliary radial displacement factor `D_ρ = 1 + ρDot * Δt + s * ⟪a, bearingUnit β⟫` in the
manoeuvring MPC transition. -/
noncomputable def manoeuvreDRho (a : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  1 + x 2 * Δt + x 3 * ⟪a, bearingUnit (x 0)⟫

/-- Definitional unfolding of `manoeuvreDRho`. -/
theorem manoeuvreDRho_def (a : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    manoeuvreDRho a Δt x = 1 + x 2 * Δt + x 3 * ⟪a, bearingUnit (x 0)⟫ := by
  rfl

@[simp]
theorem manoeuvreDRho_zero_accel (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    manoeuvreDRho 0 Δt x = 1 + x 2 * Δt := by
  simp [manoeuvreDRho_def]

@[simp]
theorem manoeuvreDRho_zero_dt (a : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 4)) :
    manoeuvreDRho a 0 x = 1 + x 3 * ⟪a, bearingUnit (x 0)⟫ := by
  simp [manoeuvreDRho_def]

/-- Auxiliary transverse velocity factor `Ḋ_β = βDot + s * ⟪aDot, bearingOrtho β⟫` in the
manoeuvring MPC transition. -/
noncomputable def manoeuvreDBetaDot (aDot : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  x 1 + x 3 * ⟪aDot, bearingOrtho (x 0)⟫

/-- Definitional unfolding of `manoeuvreDBetaDot`. -/
theorem manoeuvreDBetaDot_def (aDot : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 4)) :
    manoeuvreDBetaDot aDot x = x 1 + x 3 * ⟪aDot, bearingOrtho (x 0)⟫ := by
  rfl

@[simp]
theorem manoeuvreDBetaDot_zero (x : EuclideanSpace ℝ (Fin 4)) :
    manoeuvreDBetaDot 0 x = x 1 := by
  simp [manoeuvreDBetaDot_def]

/-- Auxiliary radial velocity factor `Ḋ_ρ = ρDot + s * ⟪aDot, bearingUnit β⟫` in the
manoeuvring MPC transition. -/
noncomputable def manoeuvreDRhoDot (aDot : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  x 2 + x 3 * ⟪aDot, bearingUnit (x 0)⟫

/-- Definitional unfolding of `manoeuvreDRhoDot`. -/
theorem manoeuvreDRhoDot_def (aDot : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 4)) :
    manoeuvreDRhoDot aDot x = x 2 + x 3 * ⟪aDot, bearingUnit (x 0)⟫ := by
  rfl

@[simp]
theorem manoeuvreDRhoDot_zero (x : EuclideanSpace ℝ (Fin 4)) :
    manoeuvreDRhoDot 0 x = x 2 := by
  simp [manoeuvreDRhoDot_def]

/-- Discrete-time state transition in Modified Polar Coordinates `[β, βDot, ρDot, s]` over time
step `Δt` in the presence of relative acceleration displacement `a` and velocity change `aDot`. -/
noncomputable def mpcManoeuvreStep (a aDot : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let dBeta := manoeuvreDBeta a Δt x
  let dRho := manoeuvreDRho a Δt x
  let dBetaDot := manoeuvreDBetaDot aDot x
  let dRhoDot := manoeuvreDRhoDot aDot x
  let denom := dBeta ^ 2 + dRho ^ 2
  WithLp.toLp 2 ![
    x 0 + Real.arctan (dBeta / dRho),
    (dBetaDot * dRho - dRhoDot * dBeta) / denom,
    (dRhoDot * dRho + dBetaDot * dBeta) / denom,
    x 3 / Real.sqrt denom
  ]

/-- Definitional unfolding of `mpcManoeuvreStep`. -/
theorem mpcManoeuvreStep_def (a aDot : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    mpcManoeuvreStep a aDot Δt x =
      WithLp.toLp 2 ![
        x 0 + Real.arctan (manoeuvreDBeta a Δt x / manoeuvreDRho a Δt x),
        (manoeuvreDBetaDot aDot x * manoeuvreDRho a Δt x -
          manoeuvreDRhoDot aDot x * manoeuvreDBeta a Δt x) /
          (manoeuvreDBeta a Δt x ^ 2 + manoeuvreDRho a Δt x ^ 2),
        (manoeuvreDRhoDot aDot x * manoeuvreDRho a Δt x +
          manoeuvreDBetaDot aDot x * manoeuvreDBeta a Δt x) /
          (manoeuvreDBeta a Δt x ^ 2 + manoeuvreDRho a Δt x ^ 2),
        x 3 / Real.sqrt (manoeuvreDBeta a Δt x ^ 2 + manoeuvreDRho a Δt x ^ 2)
      ] := by
  rfl

@[simp, grind =]
theorem mpcManoeuvreStep_apply_zero (a aDot : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    mpcManoeuvreStep a aDot Δt x 0 =
      x 0 + Real.arctan (manoeuvreDBeta a Δt x / manoeuvreDRho a Δt x) := by
  simp [mpcManoeuvreStep_def]

@[simp, grind =]
theorem mpcManoeuvreStep_apply_one (a aDot : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    mpcManoeuvreStep a aDot Δt x 1 =
      (manoeuvreDBetaDot aDot x * manoeuvreDRho a Δt x -
        manoeuvreDRhoDot aDot x * manoeuvreDBeta a Δt x) /
        (manoeuvreDBeta a Δt x ^ 2 + manoeuvreDRho a Δt x ^ 2) := by
  simp [mpcManoeuvreStep_def]

@[simp, grind =]
theorem mpcManoeuvreStep_apply_two (a aDot : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    mpcManoeuvreStep a aDot Δt x 2 =
      (manoeuvreDRhoDot aDot x * manoeuvreDRho a Δt x +
        manoeuvreDBetaDot aDot x * manoeuvreDBeta a Δt x) /
        (manoeuvreDBeta a Δt x ^ 2 + manoeuvreDRho a Δt x ^ 2) := by
  simp [mpcManoeuvreStep_def]

@[simp, grind =]
theorem mpcManoeuvreStep_apply_three (a aDot : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    mpcManoeuvreStep a aDot Δt x 3 =
      x 3 / Real.sqrt (manoeuvreDBeta a Δt x ^ 2 + manoeuvreDRho a Δt x ^ 2) := by
  simp [mpcManoeuvreStep_def]

/-- Straight-line (non-manoeuvring) discrete-time state transition in Modified Polar Coordinates
`[β, βDot, ρDot, s]` over time step `Δt`. -/
noncomputable def mpcStraightStep (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  let tBeta := x 1 * Δt
  let tRho := x 2 * Δt
  let denom := (1 + tRho) ^ 2 + tBeta ^ 2
  WithLp.toLp 2 ![
    x 0 + Real.arctan (tBeta / (1 + tRho)),
    x 1 / denom,
    (x 2 + Δt * (x 2 ^ 2 + x 1 ^ 2)) / denom,
    x 3 / Real.sqrt denom
  ]

/-- Definitional unfolding of `mpcStraightStep`. -/
theorem mpcStraightStep_def (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcStraightStep Δt x =
      WithLp.toLp 2 ![
        x 0 + Real.arctan ((x 1 * Δt) / (1 + x 2 * Δt)),
        x 1 / ((1 + x 2 * Δt) ^ 2 + (x 1 * Δt) ^ 2),
        (x 2 + Δt * (x 2 ^ 2 + x 1 ^ 2)) / ((1 + x 2 * Δt) ^ 2 + (x 1 * Δt) ^ 2),
        x 3 / Real.sqrt ((1 + x 2 * Δt) ^ 2 + (x 1 * Δt) ^ 2)
      ] := by
  rfl

@[simp, grind =]
theorem mpcStraightStep_apply_zero (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcStraightStep Δt x 0 = x 0 + Real.arctan ((x 1 * Δt) / (1 + x 2 * Δt)) := by
  simp [mpcStraightStep_def]

@[simp, grind =]
theorem mpcStraightStep_apply_one (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcStraightStep Δt x 1 = x 1 / ((1 + x 2 * Δt) ^ 2 + (x 1 * Δt) ^ 2) := by
  simp [mpcStraightStep_def]

@[simp, grind =]
theorem mpcStraightStep_apply_two (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcStraightStep Δt x 2 =
      (x 2 + Δt * (x 2 ^ 2 + x 1 ^ 2)) / ((1 + x 2 * Δt) ^ 2 + (x 1 * Δt) ^ 2) := by
  simp [mpcStraightStep_def]

@[simp, grind =]
theorem mpcStraightStep_apply_three (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcStraightStep Δt x 3 = x 3 / Real.sqrt ((1 + x 2 * Δt) ^ 2 + (x 1 * Δt) ^ 2) := by
  simp [mpcStraightStep_def]

/-- At `Δt = 0`, `mpcStraightStep` is the identity map. -/
@[simp]
theorem mpcStraightStep_zero (x : EuclideanSpace ℝ (Fin 4)) : mpcStraightStep 0 x = x := by
  ext i
  fin_cases i <;> simp

/-- When relative acceleration terms vanish (`a = 0` and `aDot = 0`), `mpcManoeuvreStep` reduces
identically to the straight-line transition `mpcStraightStep`. -/
theorem mpcManoeuvreStep_zero_zero (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    mpcManoeuvreStep 0 0 Δt x = mpcStraightStep Δt x := by
  ext i
  fin_cases i
  · simp
  · simp; ring
  · simp; ring
  · simp only [Fin.reduceFinMk, mpcManoeuvreStep_apply_three, Fin.isValue,
      manoeuvreDBeta_zero_accel, manoeuvreDRho_zero_accel, mpcStraightStep_apply_three]
    rw [add_comm ((x 1 * Δt) ^ 2)]

/-- Range non-observability along a straight leg (Eq. `(1)`): the updated bearing
`mpcStraightStep Δt x 0` does not depend on the initial inverse range `x 3`. -/
theorem mpcStraightStep_apply_zero_indep_invRange (Δt : ℝ)
    {x y : EuclideanSpace ℝ (Fin 4)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    mpcStraightStep Δt x 0 = mpcStraightStep Δt y 0 := by
  simp [h0, h1, h2]

/-- Along a straight leg, the updated bearing rate `mpcStraightStep Δt x 1` does not depend on
the initial inverse range `x 3`. -/
theorem mpcStraightStep_apply_one_indep_invRange (Δt : ℝ)
    {x y : EuclideanSpace ℝ (Fin 4)} (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    mpcStraightStep Δt x 1 = mpcStraightStep Δt y 1 := by
  simp [h1, h2]

/-- Along a straight leg, the updated scaled range rate `mpcStraightStep Δt x 2` does not depend
on the initial inverse range `x 3`. -/
theorem mpcStraightStep_apply_two_indep_invRange (Δt : ℝ)
    {x y : EuclideanSpace ℝ (Fin 4)} (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    mpcStraightStep Δt x 2 = mpcStraightStep Δt y 2 := by
  simp [h1, h2]

/-- Relative Cartesian position `R = s⁻¹ • bearingUnit β` reconstructed from an MPC state
`x = [β, βDot, ρDot, s]`. -/
noncomputable def mpcRelPos (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  (x 3)⁻¹ • bearingUnit (x 0)

/-- Definitional unfolding of `mpcRelPos`. -/
theorem mpcRelPos_def (x : EuclideanSpace ℝ (Fin 4)) :
    mpcRelPos x = (x 3)⁻¹ • bearingUnit (x 0) := by
  rfl

/-- Relative Cartesian velocity `V = s⁻¹ • (ρDot • bearingUnit β + βDot • bearingOrtho β)`
reconstructed from an MPC state `x = [β, βDot, ρDot, s]`. -/
noncomputable def mpcRelVel (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  (x 3)⁻¹ • (x 2 • bearingUnit (x 0) + x 1 • bearingOrtho (x 0))

/-- Definitional unfolding of `mpcRelVel`. -/
theorem mpcRelVel_def (x : EuclideanSpace ℝ (Fin 4)) :
    mpcRelVel x = (x 3)⁻¹ • (x 2 • bearingUnit (x 0) + x 1 • bearingOrtho (x 0)) := by
  rfl

/-- Instantaneous polar kinematics: along smooth range `r(t)` and bearing `β(t)`, the time
derivative of `r(t) • bearingUnit (β t)` is `rDot • bearingUnit (β t) + (r t * βDot) •
bearingOrtho (β t)`. -/
theorem hasDerivAt_polarPosition {r β : ℝ → ℝ} {rDot βDot t : ℝ}
    (hr : HasDerivAt r rDot t) (hβ : HasDerivAt β βDot t) :
    HasDerivAt (fun s ↦ r s • bearingUnit (β s))
      (rDot • bearingUnit (β t) + (r t * βDot) • bearingOrtho (β t)) t := by
  have hb : HasDerivAt (fun s ↦ bearingUnit (β s)) (βDot • bearingOrtho (β t)) t := by
    have hcomp : HasDerivAt (bearingUnit ∘ β) (βDot • bearingOrtho (β t)) t := by
      simpa [smul_eq_mul] using (hasDerivAt_bearingUnit (β t)).scomp t hβ
    exact hcomp
  have hsmul := hr.smul hb
  rwa [add_comm, smul_smul] at hsmul

private lemma cos_arctan_div {y z : ℝ} (hz : 0 < z) :
    Real.cos (Real.arctan (y / z)) = z / Real.sqrt (y ^ 2 + z ^ 2) := by
  rw [Real.cos_arctan]
  have hsqrt : Real.sqrt (1 + (y / z) ^ 2) = Real.sqrt (y ^ 2 + z ^ 2) / z := by
    have h1 : 1 + (y / z) ^ 2 = (y ^ 2 + z ^ 2) / z ^ 2 := by
      field_simp [hz.ne']
      ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hz.le]
  rw [hsqrt, one_div_div]

private lemma sin_arctan_div {y z : ℝ} (hz : 0 < z) :
    Real.sin (Real.arctan (y / z)) = y / Real.sqrt (y ^ 2 + z ^ 2) := by
  rw [Real.sin_arctan]
  have hsqrt : Real.sqrt (1 + (y / z) ^ 2) = Real.sqrt (y ^ 2 + z ^ 2) / z := by
    have h1 : 1 + (y / z) ^ 2 = (y ^ 2 + z ^ 2) / z ^ 2 := by
      field_simp [hz.ne']
      ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hz.le]
  rw [hsqrt, div_div_div_cancel_right₀ hz.ne']

/-- Positivity of inverse range is preserved by `mpcManoeuvreStep` whenever `0 < D_ρ`. -/
theorem mpcManoeuvreStep_invRange_pos {a aDot : EuclideanSpace ℝ (Fin 2)} {Δt : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hs : 0 < x 3) (hDRho : 0 < manoeuvreDRho a Δt x) :
    0 < (mpcManoeuvreStep a aDot Δt x) 3 := by
  rw [mpcManoeuvreStep_apply_three]
  exact div_pos hs (Real.sqrt_pos.mpr (by positivity))

/-- Relative position reconstruction after `mpcManoeuvreStep`: if `0 < x 3` and `0 < D_ρ`, then
`mpcRelPos (mpcManoeuvreStep a aDot Δt x) = mpcRelPos x + Δt • mpcRelVel x + a`. -/
theorem mpcRelPos_mpcManoeuvreStep {a aDot : EuclideanSpace ℝ (Fin 2)} {Δt : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hs : 0 < x 3) (hDRho : 0 < manoeuvreDRho a Δt x) :
    mpcRelPos (mpcManoeuvreStep a aDot Δt x) = mpcRelPos x + Δt • mpcRelVel x + a := by
  set dB := manoeuvreDBeta a Δt x
  set dR := manoeuvreDRho a Δt x
  set L := Real.sqrt (dB ^ 2 + dR ^ 2)
  have hD_pos : 0 < dB ^ 2 + dR ^ 2 := by positivity
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hD_pos
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hL_sq : L ^ 2 = dB ^ 2 + dR ^ 2 := Real.sq_sqrt hD_pos.le
  have hs_ne : x 3 ≠ 0 := hs.ne'
  have hcomb : mpcRelPos x + Δt • mpcRelVel x + a =
      ((x 3)⁻¹ * dR) • bearingUnit (x 0) + ((x 3)⁻¹ * dB) • bearingOrtho (x 0) := by
    have ha := eq_inner_bearingUnit_smul_add a (x 0)
    rw [mpcRelPos_def, mpcRelVel_def]
    conv_lhs => rhs; rw [ha]
    ext i
    fin_cases i <;>
      simp only [dB, dR, manoeuvreDBeta_def, manoeuvreDRho_def, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] <;>
      field_simp [hs_ne] <;>
      ring
  rw [hcomb, mpcRelPos_def, mpcManoeuvreStep_apply_three, mpcManoeuvreStep_apply_zero,
    bearingUnit_add, cos_arctan_div hDRho, sin_arctan_div hDRho]
  ext i
  fin_cases i
  · change (x 3 / L)⁻¹ * ((dR / L) * Real.sin (x 0) + (dB / L) * Real.cos (x 0)) =
      ((x 3)⁻¹ * dR) * bearingUnit (x 0) 0 + ((x 3)⁻¹ * dB) * bearingOrtho (x 0) 0
    rw [bearingUnit_apply_zero, bearingOrtho_apply_zero]
    field_simp [hs_ne, hL_ne]
  · change (x 3 / L)⁻¹ * ((dR / L) * Real.cos (x 0) + (dB / L) * -Real.sin (x 0)) =
      ((x 3)⁻¹ * dR) * bearingUnit (x 0) 1 + ((x 3)⁻¹ * dB) * bearingOrtho (x 0) 1
    rw [bearingUnit_apply_one, bearingOrtho_apply_one]
    field_simp [hs_ne, hL_ne]

/-- Relative velocity reconstruction after `mpcManoeuvreStep`: if `0 < x 3` and `0 < D_ρ`, then
`mpcRelVel (mpcManoeuvreStep a aDot Δt x) = mpcRelVel x + aDot`. -/
theorem mpcRelVel_mpcManoeuvreStep {a aDot : EuclideanSpace ℝ (Fin 2)} {Δt : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hs : 0 < x 3) (hDRho : 0 < manoeuvreDRho a Δt x) :
    mpcRelVel (mpcManoeuvreStep a aDot Δt x) = mpcRelVel x + aDot := by
  set dB := manoeuvreDBeta a Δt x
  set dR := manoeuvreDRho a Δt x
  set dBDot := manoeuvreDBetaDot aDot x
  set dRDot := manoeuvreDRhoDot aDot x
  set L := Real.sqrt (dB ^ 2 + dR ^ 2)
  have hD_pos : 0 < dB ^ 2 + dR ^ 2 := by positivity
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hD_pos
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hs_ne : x 3 ≠ 0 := hs.ne'
  have hcomb : mpcRelVel x + aDot =
      ((x 3)⁻¹ * dRDot) • bearingUnit (x 0) + ((x 3)⁻¹ * dBDot) • bearingOrtho (x 0) := by
    have haDot := eq_inner_bearingUnit_smul_add aDot (x 0)
    rw [mpcRelVel_def]
    conv_lhs => rhs; rw [haDot]
    ext i
    fin_cases i <;>
      simp only [dBDot, dRDot, manoeuvreDBetaDot_def, manoeuvreDRhoDot_def, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [hs_ne] <;>
      ring
  rw [hcomb, mpcRelVel_def, mpcManoeuvreStep_apply_three, mpcManoeuvreStep_apply_two,
    mpcManoeuvreStep_apply_one, mpcManoeuvreStep_apply_zero,
    bearingUnit_add, bearingOrtho_add, cos_arctan_div hDRho, sin_arctan_div hDRho]
  ext i
  fin_cases i
  · change (x 3 / L)⁻¹ *
      (((dRDot * dR + dBDot * dB) / (dB ^ 2 + dR ^ 2)) *
          ((dR / L) * Real.sin (x 0) + (dB / L) * Real.cos (x 0)) +
        ((dBDot * dR - dRDot * dB) / (dB ^ 2 + dR ^ 2)) *
          (-(dB / L) * Real.sin (x 0) + (dR / L) * Real.cos (x 0))) =
      ((x 3)⁻¹ * dRDot) * bearingUnit (x 0) 0 + ((x 3)⁻¹ * dBDot) * bearingOrtho (x 0) 0
    rw [bearingUnit_apply_zero, bearingOrtho_apply_zero]
    field_simp [hs_ne, hL_ne]
    ring
  · change (x 3 / L)⁻¹ *
      (((dRDot * dR + dBDot * dB) / (dB ^ 2 + dR ^ 2)) *
          ((dR / L) * Real.cos (x 0) + (dB / L) * -Real.sin (x 0)) +
        ((dBDot * dR - dRDot * dB) / (dB ^ 2 + dR ^ 2)) *
          (-(dB / L) * Real.cos (x 0) + (dR / L) * -Real.sin (x 0))) =
      ((x 3)⁻¹ * dRDot) * bearingUnit (x 0) 1 + ((x 3)⁻¹ * dBDot) * bearingOrtho (x 0) 1
    rw [bearingUnit_apply_one, bearingOrtho_apply_one]
    field_simp [hs_ne, hL_ne]
    ring

/-- Cartesian kinematic derivation of `mpcManoeuvreStep`: if initial relative position
`R = r • bearingUnit β` (`0 < r`, `s = r⁻¹`) and velocity `V = r • (ρDot • bearingUnit β +
βDot • bearingOrtho β)` evolve over `Δt` via `R⁺ = R + Δt • V + a` and `V⁺ = V + aDot` with
`0 < D_ρ`, then `R⁺` and `V⁺` are represented by `x⁺ = mpcManoeuvreStep a aDot Δt x`, and
all four components of `x⁺` are recovered from `R⁺` and `V⁺`. -/
theorem cartesian_kinematic_mpcManoeuvreStep {r β βDot ρDot Δt : ℝ}
    {a aDot R RPlus V VPlus : EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 4)}
    (hr : 0 < r) (hx : x = WithLp.toLp 2 ![β, βDot, ρDot, r⁻¹])
    (hR : R = r • bearingUnit β)
    (hV : V = r • (ρDot • bearingUnit β + βDot • bearingOrtho β))
    (hRPlus : RPlus = R + Δt • V + a)
    (hVPlus : VPlus = V + aDot)
    (hDRho : 0 < manoeuvreDRho a Δt x) :
    let xPlus := mpcManoeuvreStep a aDot Δt x
    0 < xPlus 3 ∧
      RPlus = (xPlus 3)⁻¹ • bearingUnit (xPlus 0) ∧
      VPlus = (xPlus 3)⁻¹ •
        (xPlus 2 • bearingUnit (xPlus 0) + xPlus 1 • bearingOrtho (xPlus 0)) ∧
      xPlus 0 = β + Real.arctan (⟪RPlus, bearingOrtho β⟫ / ⟪RPlus, bearingUnit β⟫) ∧
      xPlus 1 = ⟪VPlus, bearingOrtho (xPlus 0)⟫ / ‖RPlus‖ ∧
      xPlus 2 = ⟪VPlus, bearingUnit (xPlus 0)⟫ / ‖RPlus‖ ∧
      xPlus 3 = ‖RPlus‖⁻¹ := by
  subst hx
  set x0 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![β, βDot, ρDot, r⁻¹]
  have hs_pos : 0 < x0 3 := by simp [x0, hr]
  have hpos_eq : mpcRelPos x0 = R := by
    rw [hR]; simp [x0, mpcRelPos_def]
  have hvel_eq : mpcRelVel x0 = V := by
    rw [hV]; simp [x0, mpcRelVel_def]
  set xPlus := mpcManoeuvreStep a aDot Δt x0
  have hxPlus_pos : 0 < xPlus 3 := mpcManoeuvreStep_invRange_pos hs_pos hDRho
  have hRPlus_rec : RPlus = (xPlus 3)⁻¹ • bearingUnit (xPlus 0) := by
    rw [hRPlus, ← hpos_eq, ← hvel_eq]
    exact (mpcRelPos_mpcManoeuvreStep (aDot := aDot) hs_pos hDRho).symm
  have hVPlus_rec : VPlus = (xPlus 3)⁻¹ •
      (xPlus 2 • bearingUnit (xPlus 0) + xPlus 1 • bearingOrtho (xPlus 0)) := by
    rw [hVPlus, ← hvel_eq]
    exact (mpcRelVel_mpcManoeuvreStep (a := a) (aDot := aDot) (Δt := Δt) hs_pos hDRho).symm
  have hrPlus_pos : 0 < (xPlus 3)⁻¹ := inv_pos.mpr hxPlus_pos
  have hnorm_RPlus : ‖RPlus‖ = (xPlus 3)⁻¹ := by
    rw [hRPlus_rec, norm_smul, Real.norm_of_nonneg hrPlus_pos.le, norm_bearingUnit, mul_one]
  refine ⟨hxPlus_pos, hRPlus_rec, hVPlus_rec, ?_, ?_, ?_, ?_⟩
  · have hx0_0 : x0 0 = β := rfl
    have hx0_1 : x0 1 = βDot := rfl
    have hx0_2 : x0 2 = ρDot := rfl
    have hx0_3 : x0 3 = r⁻¹ := rfl
    have hq : ⟪RPlus, bearingUnit β⟫ = r * manoeuvreDRho a Δt x0 := by
      rw [hRPlus, hR, hV, manoeuvreDRho_def, hx0_0, hx0_2, hx0_3]
      simp only [inner_add_left, inner_smul_left, inner_bearingUnit_self,
        inner_bearingOrtho_bearingUnit, conj_trivial, mul_one, mul_zero, add_zero]
      rw [real_inner_comm (bearingUnit β) a]
      field_simp [hr.ne']
    have hn : ⟪RPlus, bearingOrtho β⟫ = r * manoeuvreDBeta a Δt x0 := by
      rw [hRPlus, hR, hV, manoeuvreDBeta_def, hx0_0, hx0_1, hx0_3]
      simp only [inner_add_left, inner_smul_left, inner_bearingUnit_bearingOrtho,
        inner_bearingOrtho_self, conj_trivial, mul_zero, zero_add, mul_one]
      rw [real_inner_comm (bearingOrtho β) a]
      field_simp [hr.ne']
    rw [hq, hn, mul_div_mul_left _ _ hr.ne']
    simp [xPlus, x0]
  · rw [hVPlus_rec, hnorm_RPlus, inner_smul_left, inner_add_left, inner_smul_left,
      inner_smul_left, inner_bearingUnit_bearingOrtho, inner_bearingOrtho_self]
    simp only [mul_zero, zero_add, mul_one, conj_trivial]
    rw [mul_div_cancel_left₀ _ hrPlus_pos.ne']
  · rw [hVPlus_rec, hnorm_RPlus, inner_smul_left, inner_add_left, inner_smul_left,
      inner_smul_left, inner_bearingUnit_self, inner_bearingOrtho_bearingUnit]
    simp only [mul_one, mul_zero, add_zero, conj_trivial]
    rw [mul_div_cancel_left₀ _ hrPlus_pos.ne']
  · rw [hnorm_RPlus, inv_inv]

end MPCTransitions

/-! ### 5. LPC Straight-Line Trajectory and Differential System -/

section LPCStraightODE

/-- Right-hand side of the straight-line Log-Polar Coordinates ODE system
`d/dt [β, βDot, ρDot, ρ] = [βDot, -2 * βDot * ρDot, βDot ^ 2 - ρDot ^ 2, ρDot]`. -/
noncomputable def lpcStraightODE (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 1, -2 * x 1 * x 2, x 1 ^ 2 - x 2 ^ 2, x 2]

/-- Definitional unfolding of `lpcStraightODE`. -/
theorem lpcStraightODE_def (x : EuclideanSpace ℝ (Fin 4)) :
    lpcStraightODE x = WithLp.toLp 2 ![x 1, -2 * x 1 * x 2, x 1 ^ 2 - x 2 ^ 2, x 2] := by
  rfl

@[simp, grind =]
theorem lpcStraightODE_apply_zero (x : EuclideanSpace ℝ (Fin 4)) :
    lpcStraightODE x 0 = x 1 := by
  simp [lpcStraightODE_def]

@[simp, grind =]
theorem lpcStraightODE_apply_one (x : EuclideanSpace ℝ (Fin 4)) :
    lpcStraightODE x 1 = -2 * x 1 * x 2 := by
  simp [lpcStraightODE_def]

@[simp, grind =]
theorem lpcStraightODE_apply_two (x : EuclideanSpace ℝ (Fin 4)) :
    lpcStraightODE x 2 = x 1 ^ 2 - x 2 ^ 2 := by
  simp [lpcStraightODE_def]

@[simp, grind =]
theorem lpcStraightODE_apply_three (x : EuclideanSpace ℝ (Fin 4)) :
    lpcStraightODE x 3 = x 2 := by
  simp [lpcStraightODE_def]

/-- Closed-form straight-line trajectory in Log-Polar Coordinates `[β, βDot, ρDot, ρ]` over
time step `Δt`. Uses the four-quadrant argument `Complex.arg ((1 + ρDot * Δt) + (βDot * Δt) * I)`
to extend `arctan ((βDot * Δt) / (1 + ρDot * Δt))` smoothly across `1 + ρDot * Δt = 0`. -/
noncomputable def lpcStraightStep (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  let denom := (1 + x 2 * Δt) ^ 2 + (x 1 * Δt) ^ 2
  WithLp.toLp 2 ![
    x 0 + Complex.arg ((1 + x 2 * Δt : ℂ) + (x 1 * Δt : ℂ) * Complex.I),
    x 1 / denom,
    (x 2 + Δt * (x 2 ^ 2 + x 1 ^ 2)) / denom,
    x 3 + (1 / 2) * Real.log denom
  ]

/-- Definitional unfolding of `lpcStraightStep`. -/
theorem lpcStraightStep_def (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    lpcStraightStep Δt x =
      WithLp.toLp 2 ![
        x 0 + Complex.arg ((1 + x 2 * Δt : ℂ) + (x 1 * Δt : ℂ) * Complex.I),
        x 1 / ((1 + x 2 * Δt) ^ 2 + (x 1 * Δt) ^ 2),
        (x 2 + Δt * (x 2 ^ 2 + x 1 ^ 2)) / ((1 + x 2 * Δt) ^ 2 + (x 1 * Δt) ^ 2),
        x 3 + (1 / 2) * Real.log ((1 + x 2 * Δt) ^ 2 + (x 1 * Δt) ^ 2)
      ] := by
  rfl

@[simp, grind =]
theorem lpcStraightStep_apply_zero (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    lpcStraightStep Δt x 0 =
      x 0 + Complex.arg ((1 + x 2 * Δt : ℂ) + (x 1 * Δt : ℂ) * Complex.I) := by
  simp [lpcStraightStep_def]

@[simp, grind =]
theorem lpcStraightStep_apply_one (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    lpcStraightStep Δt x 1 = x 1 / ((1 + x 2 * Δt) ^ 2 + (x 1 * Δt) ^ 2) := by
  simp [lpcStraightStep_def]

@[simp, grind =]
theorem lpcStraightStep_apply_two (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    lpcStraightStep Δt x 2 =
      (x 2 + Δt * (x 2 ^ 2 + x 1 ^ 2)) / ((1 + x 2 * Δt) ^ 2 + (x 1 * Δt) ^ 2) := by
  simp [lpcStraightStep_def]

@[simp, grind =]
theorem lpcStraightStep_apply_three (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    lpcStraightStep Δt x 3 =
      x 3 + (1 / 2) * Real.log ((1 + x 2 * Δt) ^ 2 + (x 1 * Δt) ^ 2) := by
  simp [lpcStraightStep_def]

/-- At `Δt = 0`, `lpcStraightStep` is the identity map. -/
@[simp]
theorem lpcStraightStep_zero (x : EuclideanSpace ℝ (Fin 4)) : lpcStraightStep 0 x = x := by
  ext i
  fin_cases i <;> simp

private lemma complex_arg_add_mul_I_of_pos {a b : ℝ} (ha : 0 < a) :
    Complex.arg ((a : ℂ) + (b : ℂ) * Complex.I) = Real.arctan (b / a) := by
  let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hre : 0 < z.re := by simpa [z] using ha
  have hlt : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hb := abs_lt.mp hlt
  have htan : Real.tan (Complex.arg z) = b / a := by
    rw [Complex.tan_arg]
    simp [z]
  rw [← htan, Real.arctan_tan hb.1 hb.2]

/-- Whenever `0 < 1 + x 2 * Δt`, `lpcStraightStep Δt x` agrees with `mpcToLpc` applied to
`mpcStraightStep Δt (lpcToMpc x)`. -/
theorem lpcStraightStep_eq_mpcToLpc {Δt : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (h : 0 < 1 + x 2 * Δt) :
    lpcStraightStep Δt x = mpcToLpc (mpcStraightStep Δt (lpcToMpc x)) := by
  have hD : 0 < (1 + x 2 * Δt) ^ 2 + (x 1 * Δt) ^ 2 := by positivity
  ext i
  fin_cases i
  · simp only [Fin.reduceFinMk, Fin.isValue, lpcStraightStep_apply_zero, mpcToLpc_apply_zero,
      mpcStraightStep_apply_zero, lpcToMpc_apply_zero, lpcToMpc_apply_one, lpcToMpc_apply_two]
    congr 1
    exact_mod_cast complex_arg_add_mul_I_of_pos h
  · simp
  · simp
  · change lpcStraightStep Δt x 3 = mpcToLpc (mpcStraightStep Δt (lpcToMpc x)) 3
    rw [lpcStraightStep_apply_three, mpcToLpc_apply_three, mpcStraightStep_apply_three,
      lpcToMpc_apply_three, lpcToMpc_apply_one, lpcToMpc_apply_two]
    rw [Real.log_div (Real.exp_ne_zero _) (Real.sqrt_pos.mpr hD).ne',
      Real.log_exp, Real.log_sqrt hD.le]
    ring

/-- Under `s = exp (-ρ)` (`lpcToMpc`), `mpcStraightStep` agrees with `lpcToMpc` applied to
`lpcStraightStep` whenever `0 < 1 + x 2 * Δt`. -/
theorem mpcStraightStep_lpcToMpc {Δt : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (h : 0 < 1 + x 2 * Δt) :
    mpcStraightStep Δt (lpcToMpc x) = lpcToMpc (lpcStraightStep Δt x) := by
  have hs : 0 < (mpcStraightStep Δt (lpcToMpc x)) 3 := by
    rw [mpcStraightStep_apply_three, lpcToMpc_apply_three, lpcToMpc_apply_one, lpcToMpc_apply_two]
    exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
  rw [lpcStraightStep_eq_mpcToLpc h, lpcToMpc_mpcToLpc hs]

/-- When `0 < xm 3` and `0 < 1 + xm 2 * Δt`, converting `mpcStraightStep Δt xm` via `mpcToLpc`
yields `lpcStraightStep Δt (mpcToLpc xm)`. -/
theorem mpcToLpc_mpcStraightStep {Δt : ℝ} {xm : EuclideanSpace ℝ (Fin 4)}
    (hs : 0 < xm 3) (h : 0 < 1 + xm 2 * Δt) :
    mpcToLpc (mpcStraightStep Δt xm) = lpcStraightStep Δt (mpcToLpc xm) := by
  have hx : lpcToMpc (mpcToLpc xm) = xm := lpcToMpc_mpcToLpc hs
  have h' : 0 < 1 + (mpcToLpc xm) 2 * Δt := by simpa using h
  rw [lpcStraightStep_eq_mpcToLpc h', hx]

private lemma hasDerivAt_straightDenom (βDot ρDot τ : ℝ) :
    HasDerivAt (fun t ↦ (1 + ρDot * t) ^ 2 + (βDot * t) ^ 2)
      (2 * (ρDot + τ * (ρDot ^ 2 + βDot ^ 2))) τ := by
  have h1 : HasDerivAt (fun t ↦ 1 + ρDot * t) ρDot τ := by
    simpa using (hasDerivAt_id τ).const_mul ρDot |>.const_add 1
  have h2 : HasDerivAt (fun t ↦ βDot * t) βDot τ := by
    simpa using (hasDerivAt_id τ).const_mul βDot
  convert (h1.pow 2).add (h2.pow 2) using 1
  ring

private lemma hasDerivAt_straightBearingArg {βDot ρDot τ : ℝ}
    (h : 0 < (1 + ρDot * τ) ^ 2 + (βDot * τ) ^ 2) :
    HasDerivAt
      (fun t : ℝ ↦ Complex.arg (((1 + ρDot * t : ℝ) : ℂ) + ((βDot * t : ℝ) : ℂ) * Complex.I))
      (βDot / ((1 + ρDot * τ) ^ 2 + (βDot * τ) ^ 2)) τ := by
  let z : ℝ → ℂ := fun t ↦ ((1 + ρDot * t : ℝ) : ℂ) + ((βDot * t : ℝ) : ℂ) * Complex.I
  have h1 : HasDerivAt (fun t : ℝ ↦ ((1 + ρDot * t : ℝ) : ℂ)) (ρDot : ℂ) τ := by
    have hr : HasDerivAt (fun t ↦ 1 + ρDot * t) ρDot τ := by
      simpa using (hasDerivAt_id τ).const_mul ρDot |>.const_add 1
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ hr).congr_deriv (by
      simp [Complex.ofRealCLM_apply])
  have h2 : HasDerivAt (fun t : ℝ ↦ ((βDot * t : ℝ) : ℂ) * Complex.I)
      ((βDot : ℂ) * Complex.I) τ := by
    have hr : HasDerivAt (fun t ↦ βDot * t) βDot τ := by
      simpa using (hasDerivAt_id τ).const_mul βDot
    have hc : HasDerivAt (fun t : ℝ ↦ ((βDot * t : ℝ) : ℂ)) (βDot : ℂ) τ :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ hr).congr_deriv (by
        simp [Complex.ofRealCLM_apply])
    exact (hc.mul_const Complex.I).congr_deriv (by simp)
  have hz : HasDerivAt z ((ρDot : ℂ) + (βDot : ℂ) * Complex.I) τ := h1.add h2
  by_cases hsp : z τ ∈ Complex.slitPlane
  · have hlog := hz.clog_real hsp
    have him : HasDerivAt (fun t ↦ (Complex.log (z t)).im)
        ((((ρDot : ℂ) + (βDot : ℂ) * Complex.I) / z τ).im) τ := by
      simpa only [Function.comp_def, Complex.imCLM_apply] using
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hlog
    have harg : (fun t ↦ (Complex.log (z t)).im) = fun t ↦ Complex.arg (z t) := by
      ext t
      exact Complex.log_im (z t)
    rw [harg] at him
    have hval : (((ρDot : ℂ) + (βDot : ℂ) * Complex.I) / z τ).im =
        βDot / ((1 + ρDot * τ) ^ 2 + (βDot * τ) ^ 2) := by
      have hns : Complex.normSq (z τ) = (1 + ρDot * τ) ^ 2 + (βDot * τ) ^ 2 := by
        simp [z, Complex.normSq_apply]; ring
      have hre : (z τ).re = 1 + ρDot * τ := by simp [z]
      have himz : (z τ).im = βDot * τ := by simp [z]
      have hnum_re : ((ρDot : ℂ) + (βDot : ℂ) * Complex.I).re = ρDot := by simp
      have hnum_im : ((ρDot : ℂ) + (βDot : ℂ) * Complex.I).im = βDot := by simp
      rw [Complex.div_im, hns, hre, himz, hnum_re, hnum_im]
      ring
    rwa [hval] at him
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hsp
    have hre_le : 1 + ρDot * τ ≤ 0 := by simpa [z] using hsp.1
    have him_eq : βDot * τ = 0 := by simpa [z] using hsp.2
    have hτ : τ ≠ 0 := by
      intro h0
      rw [h0, mul_zero, add_zero] at hre_le
      linarith
    have hβ : βDot = 0 := (mul_eq_zero.mp him_eq).resolve_right hτ
    have hre_lt : 1 + ρDot * τ < 0 := by
      have hsq : 0 < (1 + ρDot * τ) ^ 2 := by
        simpa [hβ] using h
      exact lt_of_le_of_ne hre_le fun heq ↦ by simp [heq] at hsq
    have hev : ∀ᶠ t in nhds τ, 1 + ρDot * t < 0 := by
      have hcont : ContinuousAt (fun t ↦ 1 + ρDot * t) τ :=
        (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
      exact hcont.eventually (isOpen_Iio.mem_nhds hre_lt)
    have hconst : (fun t ↦ Complex.arg (z t)) =ᶠ[nhds τ] fun _ ↦ Real.pi := by
      filter_upwards [hev] with t ht
      have hzt : z t = ((1 + ρDot * t : ℝ) : ℂ) := by simp [z, hβ]
      rw [hzt, Complex.arg_ofReal_of_neg ht]
    have hd0 := (hasDerivAt_const τ Real.pi).congr_of_eventuallyEq hconst
    exact hd0.congr_deriv (by simp [hβ])

/-- Along the straight-line LPC trajectory `t ↦ lpcStraightStep t x`, whenever
`0 < (1 + x 2 * τ) ^ 2 + (x 1 * τ) ^ 2`, the time derivative at `τ` satisfies the LPC
differential equation `lpcStraightODE (lpcStraightStep τ x)`. -/
theorem hasDerivAt_lpcStraightStep {x : EuclideanSpace ℝ (Fin 4)} {τ : ℝ}
    (h : 0 < (1 + x 2 * τ) ^ 2 + (x 1 * τ) ^ 2) :
    HasDerivAt (fun t ↦ lpcStraightStep t x) (lpcStraightODE (lpcStraightStep τ x)) τ := by
  let D : ℝ → ℝ := fun t ↦ (1 + x 2 * t) ^ 2 + (x 1 * t) ^ 2
  have hD_ne : D τ ≠ 0 := h.ne'
  have hD : HasDerivAt D (2 * (x 2 + τ * (x 2 ^ 2 + x 1 ^ 2))) τ :=
    hasDerivAt_straightDenom (x 1) (x 2) τ
  have h0 : HasDerivAt
      (fun t : ℝ ↦ x 0 + Complex.arg ((1 + x 2 * t : ℂ) + (x 1 * t : ℂ) * Complex.I))
      (lpcStraightODE (lpcStraightStep τ x) 0) τ := by
    rw [lpcStraightODE_apply_zero, lpcStraightStep_apply_one]
    have hsum : HasDerivAt
        (fun t : ℝ ↦
          x 0 + Complex.arg (((1 + x 2 * t : ℝ) : ℂ) + ((x 1 * t : ℝ) : ℂ) * Complex.I))
        (0 + x 1 / ((1 + x 2 * τ) ^ 2 + (x 1 * τ) ^ 2)) τ :=
      (hasDerivAt_const τ (x 0)).add (hasDerivAt_straightBearingArg h)
    have hfun :
        (fun t : ℝ ↦
          x 0 + Complex.arg (((1 + x 2 * t : ℝ) : ℂ) + ((x 1 * t : ℝ) : ℂ) * Complex.I)) =
        fun t : ℝ ↦ x 0 + Complex.arg ((1 + x 2 * t : ℂ) + (x 1 * t : ℂ) * Complex.I) := by
      ext t
      push_cast
      rfl
    rw [hfun] at hsum
    exact hsum.congr_deriv (by simp)
  have h1 : HasDerivAt (fun t ↦ x 1 / D t) (lpcStraightODE (lpcStraightStep τ x) 1) τ := by
    have hd := (hasDerivAt_const τ (x 1)).div hD hD_ne
    convert hd using 1
    simp only [lpcStraightODE_apply_one, lpcStraightStep_apply_one, lpcStraightStep_apply_two, D]
    field_simp [hD_ne]
    ring
  have h2 : HasDerivAt (fun t ↦ (x 2 + t * (x 2 ^ 2 + x 1 ^ 2)) / D t)
      (lpcStraightODE (lpcStraightStep τ x) 2) τ := by
    have hnum : HasDerivAt (fun t ↦ x 2 + t * (x 2 ^ 2 + x 1 ^ 2)) (x 2 ^ 2 + x 1 ^ 2) τ := by
      simpa using ((hasDerivAt_id τ).mul_const (x 2 ^ 2 + x 1 ^ 2)).const_add (x 2)
    have hd := hnum.div hD hD_ne
    convert hd using 1
    simp only [lpcStraightODE_apply_two, lpcStraightStep_apply_one, lpcStraightStep_apply_two, D]
    field_simp [hD_ne]
    ring
  have h3 : HasDerivAt (fun t ↦ x 3 + (1 / 2) * Real.log (D t))
      (lpcStraightODE (lpcStraightStep τ x) 3) τ := by
    have hd := (hasDerivAt_const τ (x 3)).add ((hD.log hD_ne).const_mul (1 / 2))
    convert hd using 1
    simp only [lpcStraightODE_apply_three, lpcStraightStep_apply_two, D]
    field_simp [hD_ne]
    ring
  have hfn : (fun t ↦ lpcStraightStep t x) =
      fun t : ℝ ↦ WithLp.toLp 2 (fun i : Fin 4 ↦ ![
        x 0 + Complex.arg ((1 + x 2 * t : ℂ) + (x 1 * t : ℂ) * Complex.I),
        x 1 / D t,
        (x 2 + t * (x 2 ^ 2 + x 1 ^ 2)) / D t,
        x 3 + (1 / 2) * Real.log (D t)
      ] i) := by
    ext t i
    fin_cases i <;> simp [lpcStraightStep_def, D]
  rw [hfn]
  have hvec : lpcStraightODE (lpcStraightStep τ x) =
      WithLp.toLp 2 ![
        lpcStraightODE (lpcStraightStep τ x) 0,
        lpcStraightODE (lpcStraightStep τ x) 1,
        lpcStraightODE (lpcStraightStep τ x) 2,
        lpcStraightODE (lpcStraightStep τ x) 3
      ] := by
    ext i
    fin_cases i <;> rfl
  rw [hvec]
  refine hasDerivAt_withLp2_fin4 fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Under the log-range substitution `s(t) = exp (-ρ(t))`, the inverse range along the
straight-line LPC trajectory satisfies `s'(τ) = -ρ̇(τ) * s(τ)` whenever
`0 < (1 + x 2 * τ) ^ 2 + (x 1 * τ) ^ 2`. -/
theorem hasDerivAt_invRange_lpcStraightStep {x : EuclideanSpace ℝ (Fin 4)} {τ : ℝ}
    (h : 0 < (1 + x 2 * τ) ^ 2 + (x 1 * τ) ^ 2) :
    HasDerivAt (fun t ↦ Real.exp (-(lpcStraightStep t x 3)))
      (-(lpcStraightStep τ x 2) * Real.exp (-(lpcStraightStep τ x 3))) τ := by
  have hρ : HasDerivAt (fun t ↦ lpcStraightStep t x 3) (lpcStraightStep τ x 2) τ := by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_lpcStraightStep h)
    simpa [Function.comp_def, lpcStraightODE_apply_three] using hd
  simpa [mul_comm] using hρ.neg.exp

end LPCStraightODE

/-! ### 6. Manoeuvring LPC Transition and Instant Manoeuvre Specialization -/

section InstantManoeuvre

/-- Discrete-time state transition in Log-Polar Coordinates `[β, βDot, ρDot, ρ]` over time step
`Δt` in the presence of relative acceleration displacement `a` and velocity change `aDot`. -/
noncomputable def lpcManoeuvreStep (a aDot : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let xm := lpcToMpc x
  let dBeta := manoeuvreDBeta a Δt xm
  let dRho := manoeuvreDRho a Δt xm
  let dBetaDot := manoeuvreDBetaDot aDot xm
  let dRhoDot := manoeuvreDRhoDot aDot xm
  let denom := dBeta ^ 2 + dRho ^ 2
  WithLp.toLp 2 ![
    x 0 + Complex.arg ((dRho : ℂ) + (dBeta : ℂ) * Complex.I),
    (dBetaDot * dRho - dRhoDot * dBeta) / denom,
    (dRhoDot * dRho + dBetaDot * dBeta) / denom,
    x 3 + (1 / 2) * Real.log denom
  ]

/-- Definitional unfolding of `lpcManoeuvreStep`. -/
theorem lpcManoeuvreStep_def (a aDot : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    lpcManoeuvreStep a aDot Δt x =
      let xm := lpcToMpc x
      let dBeta := manoeuvreDBeta a Δt xm
      let dRho := manoeuvreDRho a Δt xm
      let dBetaDot := manoeuvreDBetaDot aDot xm
      let dRhoDot := manoeuvreDRhoDot aDot xm
      let denom := dBeta ^ 2 + dRho ^ 2
      WithLp.toLp 2 ![
        x 0 + Complex.arg ((dRho : ℂ) + (dBeta : ℂ) * Complex.I),
        (dBetaDot * dRho - dRhoDot * dBeta) / denom,
        (dRhoDot * dRho + dBetaDot * dBeta) / denom,
        x 3 + (1 / 2) * Real.log denom
      ] := by
  rfl

@[simp, grind =]
theorem lpcManoeuvreStep_apply_zero (a aDot : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    lpcManoeuvreStep a aDot Δt x 0 =
      x 0 + Complex.arg ((manoeuvreDRho a Δt (lpcToMpc x) : ℂ) +
        (manoeuvreDBeta a Δt (lpcToMpc x) : ℂ) * Complex.I) := by
  simp [lpcManoeuvreStep_def]

@[simp, grind =]
theorem lpcManoeuvreStep_apply_one (a aDot : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    lpcManoeuvreStep a aDot Δt x 1 =
      (manoeuvreDBetaDot aDot (lpcToMpc x) * manoeuvreDRho a Δt (lpcToMpc x) -
        manoeuvreDRhoDot aDot (lpcToMpc x) * manoeuvreDBeta a Δt (lpcToMpc x)) /
        (manoeuvreDBeta a Δt (lpcToMpc x) ^ 2 + manoeuvreDRho a Δt (lpcToMpc x) ^ 2) := by
  simp [lpcManoeuvreStep_def]

@[simp, grind =]
theorem lpcManoeuvreStep_apply_two (a aDot : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    lpcManoeuvreStep a aDot Δt x 2 =
      (manoeuvreDRhoDot aDot (lpcToMpc x) * manoeuvreDRho a Δt (lpcToMpc x) +
        manoeuvreDBetaDot aDot (lpcToMpc x) * manoeuvreDBeta a Δt (lpcToMpc x)) /
        (manoeuvreDBeta a Δt (lpcToMpc x) ^ 2 + manoeuvreDRho a Δt (lpcToMpc x) ^ 2) := by
  simp [lpcManoeuvreStep_def]

@[simp, grind =]
theorem lpcManoeuvreStep_apply_three (a aDot : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    lpcManoeuvreStep a aDot Δt x 3 =
      x 3 + (1 / 2) * Real.log
        (manoeuvreDBeta a Δt (lpcToMpc x) ^ 2 + manoeuvreDRho a Δt (lpcToMpc x) ^ 2) := by
  simp [lpcManoeuvreStep_def]

/-- When `a = 0` and `aDot = 0`, `lpcManoeuvreStep` reduces to `lpcStraightStep`. -/
theorem lpcManoeuvreStep_zero_zero (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    lpcManoeuvreStep 0 0 Δt x = lpcStraightStep Δt x := by
  ext i
  fin_cases i
  · simp
  · simp; ring
  · simp; ring
  · simp only [Fin.reduceFinMk, lpcManoeuvreStep_apply_three, Fin.isValue, one_div,
      manoeuvreDBeta_zero_accel, lpcToMpc_apply_one, manoeuvreDRho_zero_accel,
      lpcToMpc_apply_two, lpcStraightStep_apply_three]
    rw [add_comm ((x 1 * Δt) ^ 2)]

/-- Whenever `0 < D_ρ` at `lpcToMpc x`, `lpcManoeuvreStep` agrees with `mpcToLpc` applied to
`mpcManoeuvreStep a aDot Δt (lpcToMpc x)`. -/
theorem lpcManoeuvreStep_eq_mpcToLpc {a aDot : EuclideanSpace ℝ (Fin 2)} {Δt : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (h : 0 < manoeuvreDRho a Δt (lpcToMpc x)) :
    lpcManoeuvreStep a aDot Δt x = mpcToLpc (mpcManoeuvreStep a aDot Δt (lpcToMpc x)) := by
  have hD : 0 < manoeuvreDBeta a Δt (lpcToMpc x) ^ 2 + manoeuvreDRho a Δt (lpcToMpc x) ^ 2 := by
    positivity
  ext i
  fin_cases i
  · simp only [Fin.reduceFinMk, Fin.isValue, lpcManoeuvreStep_apply_zero, mpcToLpc_apply_zero,
      mpcManoeuvreStep_apply_zero, lpcToMpc_apply_zero]
    congr 1
    exact_mod_cast complex_arg_add_mul_I_of_pos h
  · simp
  · simp
  · change lpcManoeuvreStep a aDot Δt x 3 = mpcToLpc (mpcManoeuvreStep a aDot Δt (lpcToMpc x)) 3
    rw [lpcManoeuvreStep_apply_three, mpcToLpc_apply_three, mpcManoeuvreStep_apply_three,
      lpcToMpc_apply_three]
    rw [Real.log_div (Real.exp_ne_zero _) (Real.sqrt_pos.mpr hD).ne',
      Real.log_exp, Real.log_sqrt hD.le]
    ring

/-- Under `s = exp (-ρ)` (`lpcToMpc`), `mpcManoeuvreStep` equals `lpcToMpc` applied to
`lpcManoeuvreStep` whenever `0 < manoeuvreDRho a Δt (lpcToMpc x)`. -/
theorem mpcManoeuvreStep_lpcToMpc {a aDot : EuclideanSpace ℝ (Fin 2)} {Δt : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (h : 0 < manoeuvreDRho a Δt (lpcToMpc x)) :
    mpcManoeuvreStep a aDot Δt (lpcToMpc x) = lpcToMpc (lpcManoeuvreStep a aDot Δt x) := by
  have hs : 0 < (mpcManoeuvreStep a aDot Δt (lpcToMpc x)) 3 :=
    mpcManoeuvreStep_invRange_pos (lpcToMpc_invRange_pos x) h
  rw [lpcManoeuvreStep_eq_mpcToLpc h, lpcToMpc_mpcToLpc hs]

/-- When `0 < xm 3` and `0 < manoeuvreDRho a Δt xm`, converting `mpcManoeuvreStep` via `mpcToLpc`
yields `lpcManoeuvreStep` at `mpcToLpc xm`. -/
theorem mpcToLpc_mpcManoeuvreStep {a aDot : EuclideanSpace ℝ (Fin 2)} {Δt : ℝ}
    {xm : EuclideanSpace ℝ (Fin 4)} (hs : 0 < xm 3) (h : 0 < manoeuvreDRho a Δt xm) :
    mpcToLpc (mpcManoeuvreStep a aDot Δt xm) = lpcManoeuvreStep a aDot Δt (mpcToLpc xm) := by
  have hx : lpcToMpc (mpcToLpc xm) = xm := lpcToMpc_mpcToLpc hs
  have h' : 0 < manoeuvreDRho a Δt (lpcToMpc (mpcToLpc xm)) := by rwa [hx]
  rw [lpcManoeuvreStep_eq_mpcToLpc h', hx]

/-- Instant ownship manoeuvre in MPC (`Δt = 0`, `a = 0`, `aDot = -wDot`): bearing `β` and inverse
range `s` are unchanged, while `βDot⁺ = βDot - s * ⟪wDot, bearingOrtho β⟫` and
`ρDot⁺ = ρDot - s * ⟪wDot, bearingUnit β⟫`. -/
theorem mpcManoeuvreStep_instant (wDot : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 4)) :
    mpcManoeuvreStep 0 (-wDot) 0 x =
      WithLp.toLp 2 ![
        x 0,
        x 1 - x 3 * ⟪wDot, bearingOrtho (x 0)⟫,
        x 2 - x 3 * ⟪wDot, bearingUnit (x 0)⟫,
        x 3
      ] := by
  ext i
  fin_cases i <;>
    simp [manoeuvreDBetaDot_def, manoeuvreDRhoDot_def, sub_eq_add_neg]

/-- Instant ownship manoeuvre in MPC parameterized by range `r` (`s = r⁻¹`). -/
theorem mpcManoeuvreStep_instant_of_invRange (wDot : EuclideanSpace ℝ (Fin 2))
    (β βDot ρDot r : ℝ) :
    mpcManoeuvreStep 0 (-wDot) 0 (WithLp.toLp 2 ![β, βDot, ρDot, r⁻¹]) =
      WithLp.toLp 2 ![
        β,
        βDot - ⟪wDot, bearingOrtho β⟫ / r,
        ρDot - ⟪wDot, bearingUnit β⟫ / r,
        r⁻¹
      ] := by
  rw [mpcManoeuvreStep_instant]
  ext i
  fin_cases i <;> simp [div_eq_inv_mul]

/-- Instant ownship manoeuvre in LPC (`Δt = 0`, `a = 0`, `aDot = -wDot`): bearing `β` and log-range
`ρ` are unchanged, while `βDot⁺ = βDot - ⟪wDot, bearingOrtho β⟫ / exp ρ` and
`ρDot⁺ = ρDot - ⟪wDot, bearingUnit β⟫ / exp ρ`. -/
theorem lpcManoeuvreStep_instant (wDot : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 4)) :
    lpcManoeuvreStep 0 (-wDot) 0 x =
      WithLp.toLp 2 ![
        x 0,
        x 1 - ⟪wDot, bearingOrtho (x 0)⟫ / Real.exp (x 3),
        x 2 - ⟪wDot, bearingUnit (x 0)⟫ / Real.exp (x 3),
        x 3
      ] := by
  ext i
  fin_cases i <;>
    simp [manoeuvreDBetaDot_def, manoeuvreDRhoDot_def, Real.exp_neg, div_eq_inv_mul,
      sub_eq_add_neg]

/-- Conjugating the instant MPC manoeuvre `mpcManoeuvreStep 0 (-wDot) 0` by `lpcToMpc` and
`mpcToLpc` produces the exact instant LPC manoeuvre update. -/
theorem mpcToLpc_mpcManoeuvreStep_instant (wDot : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 4)) :
    mpcToLpc (mpcManoeuvreStep 0 (-wDot) 0 (lpcToMpc x)) =
      WithLp.toLp 2 ![
        x 0,
        x 1 - ⟪wDot, bearingOrtho (x 0)⟫ / Real.exp (x 3),
        x 2 - ⟪wDot, bearingUnit (x 0)⟫ / Real.exp (x 3),
        x 3
      ] := by
  have hDRho : 0 < manoeuvreDRho 0 0 (lpcToMpc x) := by simp
  rw [← lpcManoeuvreStep_eq_mpcToLpc hDRho, lpcManoeuvreStep_instant]

/-- Instant ownship manoeuvre in LPC parameterized by positive range `r` (`ρ = log r`). -/
theorem lpcManoeuvreStep_instant_of_log {wDot : EuclideanSpace ℝ (Fin 2)}
    {β βDot ρDot r : ℝ} (hr : 0 < r) :
    lpcManoeuvreStep 0 (-wDot) 0 (WithLp.toLp 2 ![β, βDot, ρDot, Real.log r]) =
      WithLp.toLp 2 ![
        β,
        βDot - ⟪wDot, bearingOrtho β⟫ / r,
        ρDot - ⟪wDot, bearingUnit β⟫ / r,
        Real.log r
      ] := by
  rw [lpcManoeuvreStep_instant]
  ext i
  fin_cases i <;> simp [Real.exp_log hr]

end InstantManoeuvre

end Papers.arxiv_2406_19599
