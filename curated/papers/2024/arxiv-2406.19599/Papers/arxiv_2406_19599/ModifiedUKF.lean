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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2406_19599.Kinematics
public import Papers.arxiv_2406_19599.PostManoeuvreMoments
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Manoeuvre Splitting and Parametric `CFE-UKF` Filter Loop

This module formalizes the manoeuvre-splitting theory and parametric modified unscented Kalman
filter (`CFE-UKF`) of Section 4.1 in Xiourouppa, Mikhin, Humphries,
and Maclean (`arXiv:2406.19599v1`), covering the three-step decomposition of ownship manoeuvres
containing an instant turn (and its two-step boundary specializations when the turn lies at the
start or end of the step), its least-squares projection characterization, the exact closed-form
Gaussian moment-matching turn update wired directly to `postManoeuvreMean` and `postManoeuvreCov`,
and the parametric `CFE-UKF` algorithmic filter loop. (The concrete `9`-point unscented transform
and Kalman bearing measurement instantiation appears in
`Papers.arxiv_2406_19599.ConcreteCfeUkf`.)

## Main declarations

* **Manoeuvre splitting and least-squares optimality**: `splitManoeuvreDeltaT3`,
  `splitManoeuvreDeltaT1`, `splitManoeuvreSteps`, `inner_sub_splitManoeuvreDeltaT3_smul_eq_zero`,
  `norm_sub_splitManoeuvreDeltaT3_le`, `norm_sub_splitManoeuvreDeltaT3_lt`,
  `splitManoeuvre_accelDisp_eq`, `splitManoeuvre_accelDisp_sub_eq`, `splitManoeuvre_deltaT3_eq`,
  `splitManoeuvre_deltaT3_inner_eq`, `splitManoeuvre_cartesian_equiv`,
  `mpcManoeuvreStep_split_equiv`, `lpcManoeuvreStep_split_equiv`,
  `mpcManoeuvreStep_foldl_splitManoeuvreSteps`, `lpcManoeuvreStep_foldl_splitManoeuvreSteps`,
  `mpcManoeuvreStep_split_turn_at_start`, `mpcManoeuvreStep_split_turn_at_end`,
  `lpcManoeuvreStep_split_turn_at_start`, `lpcManoeuvreStep_split_turn_at_end`.
* **Closed-form turn update wired to `PostManoeuvreMoments`**: `cfeTurnUpdate`,
  `cfeTurnUpdate_zero`, `cfeTurnUpdate_eq_exact_moments`, `posDef_postManoeuvreCov`,
  `cfeTurnUpdate_posSemidef`, `cfeTurnUpdate_posDef`.
* **Parametric `CFE-UKF` filter loop**: `cfeUkfSubStep`, `cfeUkfStep`, `cfeUkfRun`,
  `cfeUkfStep_no_turn`, `cfeUkfStep_turn`, `cfeUkfStep_turn_at_start`, `cfeUkfStep_turn_at_end`,
  `cfeUkfSubStep_posSemidef`, `cfeUkfSubStep_posDef`, `cfeUkfStep_posSemidef`,
  `cfeUkfStep_posDef`, `cfeUkfRun_posSemidef`, `cfeUkfRun_posDef`.

## Source correspondence

From `templateArxiv.tex`:
* `\label{fig:ThreeStepManoeuvre}`, and two-step start/end turn reductions:
  `splitManoeuvreDeltaT3`, `splitManoeuvreDeltaT1`, `splitManoeuvreSteps`,
  `inner_sub_splitManoeuvreDeltaT3_smul_eq_zero`, `norm_sub_splitManoeuvreDeltaT3_le`,
  `norm_sub_splitManoeuvreDeltaT3_lt`, `splitManoeuvre_accelDisp_eq`,
  `splitManoeuvre_accelDisp_sub_eq`, `splitManoeuvre_deltaT3_eq`,
  `splitManoeuvre_deltaT3_inner_eq`, `splitManoeuvre_cartesian_equiv`,
  `mpcManoeuvreStep_split_equiv`, `lpcManoeuvreStep_split_equiv`,
  `mpcManoeuvreStep_foldl_splitManoeuvreSteps`, `lpcManoeuvreStep_foldl_splitManoeuvreSteps`,
  `mpcManoeuvreStep_split_turn_at_start`, `mpcManoeuvreStep_split_turn_at_end`,
  `lpcManoeuvreStep_split_turn_at_start`, `lpcManoeuvreStep_split_turn_at_end`.
* `\label{alg:ModifiedUKF}` (`CFE-UKF`, parametric core): `cfeTurnUpdate`,
  `cfeTurnUpdate_eq_exact_moments`, `posDef_postManoeuvreCov`, `cfeTurnUpdate_posSemidef`,
  `cfeTurnUpdate_posDef`, `cfeUkfSubStep`, `cfeUkfStep`, `cfeUkfStep_turn_at_start`,
  `cfeUkfStep_turn_at_end`, `cfeUkfRun`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix MatrixOrder Real RealInnerProductSpace

namespace Papers.arxiv_2406_19599

/-! ### 1. Manoeuvre Splitting and Least-Squares Duration Recovery -/

section SplitManoeuvre

/-- Post-turn straight-leg duration `Δt₃ = ⟪Δr, Δv⟫ / ‖Δv‖ ^ 2` obtained by projecting the
accelerated displacement `Δr` onto the velocity change `Δv` in the three-step manoeuvre
decomposition. -/
def splitManoeuvreDeltaT3 (Δr Δv : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪Δr, Δv⟫ / ‖Δv‖ ^ 2

/-- Definitional unfolding of `splitManoeuvreDeltaT3`. -/
theorem splitManoeuvreDeltaT3_def (Δr Δv : EuclideanSpace ℝ (Fin 2)) :
    splitManoeuvreDeltaT3 Δr Δv = ⟪Δr, Δv⟫ / ‖Δv‖ ^ 2 := by
  rfl

/-- At zero velocity change, `splitManoeuvreDeltaT3` evaluates to `0`. -/
@[simp]
theorem splitManoeuvreDeltaT3_zero_right (Δr : EuclideanSpace ℝ (Fin 2)) :
    splitManoeuvreDeltaT3 Δr 0 = 0 := by
  simp [splitManoeuvreDeltaT3_def]

/-- Evaluating `splitManoeuvreDeltaT3` when `Δr = t • Δv` and `Δv ≠ 0` recovers `t`. -/
@[simp]
theorem splitManoeuvreDeltaT3_smul_right {t : ℝ} {Δv : EuclideanSpace ℝ (Fin 2)}
    (hv : Δv ≠ 0) :
    splitManoeuvreDeltaT3 (t • Δv) Δv = t := by
  have hnorm : ‖Δv‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [splitManoeuvreDeltaT3_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp [hnorm]

/-- Orthogonality of the least-squares residual `Δr - splitManoeuvreDeltaT3 Δr Δv • Δv` to the
velocity-change vector `Δv`, valid for arbitrary `Δr` and `Δv` (including `Δv = 0`). -/
theorem inner_sub_splitManoeuvreDeltaT3_smul_eq_zero
    (Δr Δv : EuclideanSpace ℝ (Fin 2)) :
    ⟪Δr - splitManoeuvreDeltaT3 Δr Δv • Δv, Δv⟫ = 0 := by
  by_cases hv : Δv = 0
  · simp [hv]
  · have hnorm : ‖Δv‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    rw [splitManoeuvreDeltaT3_def, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm, sub_self]

/-- Least-squares optimality of `splitManoeuvreDeltaT3`: among all scalar multiples `t • Δv`, the
duration `splitManoeuvreDeltaT3 Δr Δv` minimizes the Euclidean residual `‖Δr - t • Δv‖`. -/
theorem norm_sub_splitManoeuvreDeltaT3_le (Δr Δv : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖Δr - splitManoeuvreDeltaT3 Δr Δv • Δv‖ ≤ ‖Δr - t • Δv‖ := by
  let t₃ := splitManoeuvreDeltaT3 Δr Δv
  let u := Δr - t₃ • Δv
  let w := (t₃ - t) • Δv
  have hdecomp : Δr - t • Δv = u + w := by
    dsimp [u, w]
    rw [sub_smul]
    abel
  have horth : ⟪u, w⟫ = 0 := by
    dsimp [u, w, t₃]
    rw [real_inner_smul_right, inner_sub_splitManoeuvreDeltaT3_smul_eq_zero, mul_zero]
  have hsq : ‖u‖ ^ 2 ≤ ‖Δr - t • Δv‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, horth, mul_zero, add_zero]
    exact le_add_of_nonneg_right (sq_nonneg ‖w‖)
  nlinarith [norm_nonneg u, norm_nonneg (Δr - t • Δv)]

/-- Strict least-squares uniqueness for `splitManoeuvreDeltaT3`: when `Δv ≠ 0`, any scalar
`t ≠ splitManoeuvreDeltaT3 Δr Δv` yields a strictly larger residual norm `‖Δr - t • Δv‖`. -/
theorem norm_sub_splitManoeuvreDeltaT3_lt {Δr Δv : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hv : Δv ≠ 0) (ht : t ≠ splitManoeuvreDeltaT3 Δr Δv) :
    ‖Δr - splitManoeuvreDeltaT3 Δr Δv • Δv‖ < ‖Δr - t • Δv‖ := by
  let t₃ := splitManoeuvreDeltaT3 Δr Δv
  let u := Δr - t₃ • Δv
  let w := (t₃ - t) • Δv
  have hdecomp : Δr - t • Δv = u + w := by
    dsimp [u, w]
    rw [sub_smul]
    abel
  have horth : ⟪u, w⟫ = 0 := by
    dsimp [u, w, t₃]
    rw [real_inner_smul_right, inner_sub_splitManoeuvreDeltaT3_smul_eq_zero, mul_zero]
  have hw_pos : 0 < ‖w‖ ^ 2 := by
    have hw_ne : w ≠ 0 := smul_ne_zero (sub_ne_zero.mpr ht.symm) hv
    exact pow_pos (norm_pos_iff.mpr hw_ne) 2
  have hsq : ‖u‖ ^ 2 < ‖Δr - t • Δv‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, horth, mul_zero, add_zero]
    linarith
  nlinarith [norm_nonneg u, norm_nonneg (Δr - t • Δv)]

/-- Pre-turn straight-leg duration `Δt₁ = Δt - Δt₃` in the three-step manoeuvre decomposition. -/
def splitManoeuvreDeltaT1 (Δr Δv : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ) : ℝ :=
  Δt - splitManoeuvreDeltaT3 Δr Δv

/-- Definitional unfolding of `splitManoeuvreDeltaT1`. -/
theorem splitManoeuvreDeltaT1_def (Δr Δv : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ) :
    splitManoeuvreDeltaT1 Δr Δv Δt = Δt - splitManoeuvreDeltaT3 Δr Δv := by
  rfl

/-- The two split straight-leg durations sum to the full step duration `Δt`. -/
@[simp]
theorem splitManoeuvreDeltaT1_add_deltaT3 (Δr Δv : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ) :
    splitManoeuvreDeltaT1 Δr Δv Δt + splitManoeuvreDeltaT3 Δr Δv = Δt := by
  rw [splitManoeuvreDeltaT1_def]
  ring

/-- Three-element sub-manoeuvre list `[(0, 0, Δt₁), (0, Δv, 0), (0, 0, Δt₃)]` decomposing a
manoeuvre `(Δr, Δv, Δt)` into two straight legs separated by an instant turn. -/
def splitManoeuvreSteps (Δr Δv : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ) :
    List (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) :=
  [(0, 0, splitManoeuvreDeltaT1 Δr Δv Δt), (0, Δv, 0), (0, 0, splitManoeuvreDeltaT3 Δr Δv)]

/-- Definitional unfolding of `splitManoeuvreSteps`. -/
theorem splitManoeuvreSteps_def (Δr Δv : EuclideanSpace ℝ (Fin 2)) (Δt : ℝ) :
    splitManoeuvreSteps Δr Δv Δt =
      [(0, 0, splitManoeuvreDeltaT1 Δr Δv Δt), (0, Δv, 0),
        (0, 0, splitManoeuvreDeltaT3 Δr Δv)] := by
  rfl

/-- Kinematic displacement identity for a piecewise-linear turn: if an ownship starting at
`(r₁, v₁)` moves with velocity `v₁` for `Δt₁`, turns instantly to `v₃`, and moves with `v₃` for
`Δt₃` to `r₃` over total duration `Δt = Δt₁ + Δt₃`, then the accelerated displacement equals
`Δt₃ • (v₃ - v₁)`. -/
theorem splitManoeuvre_accelDisp_eq (r₁ r₃ v₁ v₃ : EuclideanSpace ℝ (Fin 2))
    {Δt₁ Δt₃ Δt : ℝ} (hr₃ : r₃ = r₁ + Δt₁ • v₁ + Δt₃ • v₃) (hΔt : Δt = Δt₁ + Δt₃) :
    displacementVec r₁ r₃ v₁ Δt = Δt₃ • velocityChangeVec v₁ v₃ := by
  rw [displacementVec_def, velocityChangeVec_def, hr₃, hΔt, add_smul, smul_sub]
  abel

/-- Explicit Cartesian form of `splitManoeuvre_accelDisp_eq`:
`r₃ - (r₁ + Δt • v₁) = Δt₃ • (v₃ - v₁)`. -/
theorem splitManoeuvre_accelDisp_sub_eq (r₁ r₃ v₁ v₃ : EuclideanSpace ℝ (Fin 2))
    {Δt₁ Δt₃ Δt : ℝ} (hr₃ : r₃ = r₁ + Δt₁ • v₁ + Δt₃ • v₃) (hΔt : Δt = Δt₁ + Δt₃) :
    r₃ - (r₁ + Δt • v₁) = Δt₃ • (v₃ - v₁) := by
  have h := splitManoeuvre_accelDisp_eq r₁ r₃ v₁ v₃ hr₃ hΔt
  rwa [displacementVec_def, velocityChangeVec_def, ← sub_add_eq_sub_sub] at h

/-- Manoeuvre-splitting duration recovery: for any non-zero turn `v₃ - v₁ ≠ 0` along the
three-step trajectory `r₃ = r₁ + Δt₁ • v₁ + Δt₃ • v₃`, the leg durations `Δt₃` and `Δt₁` are
recovered uniquely by `splitManoeuvreDeltaT3` and `splitManoeuvreDeltaT1`. -/
theorem splitManoeuvre_deltaT3_eq (r₁ r₃ v₁ v₃ : EuclideanSpace ℝ (Fin 2))
    {Δt₁ Δt₃ Δt : ℝ} (hr₃ : r₃ = r₁ + Δt₁ • v₁ + Δt₃ • v₃) (hΔt : Δt = Δt₁ + Δt₃)
    (hv : velocityChangeVec v₁ v₃ ≠ 0) :
    Δt₃ = splitManoeuvreDeltaT3 (displacementVec r₁ r₃ v₁ Δt) (velocityChangeVec v₁ v₃) ∧
      Δt₁ = splitManoeuvreDeltaT1 (displacementVec r₁ r₃ v₁ Δt) (velocityChangeVec v₁ v₃) Δt := by
  have hdisp := splitManoeuvre_accelDisp_eq r₁ r₃ v₁ v₃ hr₃ hΔt
  have ht3 : splitManoeuvreDeltaT3 (displacementVec r₁ r₃ v₁ Δt) (velocityChangeVec v₁ v₃) =
      Δt₃ := by rw [hdisp, splitManoeuvreDeltaT3_smul_right hv]
  refine ⟨ht3.symm, ?_⟩
  rw [splitManoeuvreDeltaT1_def, ht3, hΔt]
  ring

/-- Explicit inner-product formula for the post-turn leg duration:
`Δt₃ = ⟪r₃ - (r₁ + Δt • v₁), v₃ - v₁⟫ / ‖v₃ - v₁‖ ^ 2`. -/
theorem splitManoeuvre_deltaT3_inner_eq (r₁ r₃ v₁ v₃ : EuclideanSpace ℝ (Fin 2))
    {Δt₁ Δt₃ Δt : ℝ} (hr₃ : r₃ = r₁ + Δt₁ • v₁ + Δt₃ • v₃) (hΔt : Δt = Δt₁ + Δt₃)
    (hv : v₃ - v₁ ≠ 0) :
    Δt₃ = ⟪r₃ - (r₁ + Δt • v₁), v₃ - v₁⟫ / ‖v₃ - v₁‖ ^ 2 := by
  have hv' : velocityChangeVec v₁ v₃ ≠ 0 := by simpa [velocityChangeVec_def] using hv
  rw [(splitManoeuvre_deltaT3_eq r₁ r₃ v₁ v₃ hr₃ hΔt hv').1, splitManoeuvreDeltaT3_def,
    displacementVec_def, velocityChangeVec_def, sub_add_eq_sub_sub]

/-- Cartesian trajectory equivalence for both the ownship state `(r₁, v₁)` and the target-relative
state `(R, V)`: executing the three sub-manoeuvres `(0, 0, Δt₁)`, `(0, Δv, 0)`, `(0, 0, Δt₃)`
yields the same endpoint and velocity as the single manoeuvre `(Δr, Δv, Δt)` whenever
`Δr = Δt₃ • Δv` and `Δt = Δt₁ + Δt₃`. -/
theorem splitManoeuvre_cartesian_equiv (r₁ v₁ R V Δr Δv : EuclideanSpace ℝ (Fin 2))
    {Δt₁ Δt₃ Δt : ℝ} (hΔr : Δr = Δt₃ • Δv) (hΔt : Δt = Δt₁ + Δt₃) :
    let r₂ := r₁ + Δt₁ • v₁
    let v₃ := v₁ + Δv
    let r₃ := r₂ + Δt₃ • v₃
    let R₁ := R + Δt₁ • V
    let V₂ := V - Δv
    let R₃ := R₁ + Δt₃ • V₂
    (r₃ = r₁ + Δt • v₁ + Δr ∧ v₃ = v₁ + Δv) ∧
      (R₃ = R + Δt • V - Δr ∧ V₂ = V - Δv) := by
  dsimp only
  refine ⟨⟨?_, rfl⟩, ⟨?_, rfl⟩⟩
  · rw [hΔr, hΔt, add_smul, smul_add]; abel
  · rw [hΔr, hΔt, add_smul, smul_sub]; abel

/-- Manoeuvre-splitting equivalence in Modified Polar Coordinates (`mpcManoeuvreStep`): whenever
the forward-visibility conditions `0 < manoeuvreDRho` hold on the sub-steps and full step, the
composition of `mpcManoeuvreStep 0 0 Δt₁`, `mpcManoeuvreStep 0 (-Δv) 0`, and
`mpcManoeuvreStep 0 0 Δt₃` coincides identically with `mpcManoeuvreStep (-Δr) (-Δv) Δt`. -/
theorem mpcManoeuvreStep_split_equiv {Δr Δv : EuclideanSpace ℝ (Fin 2)} {Δt₁ Δt₃ Δt : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hs : 0 < x 3) (hΔr : Δr = Δt₃ • Δv)
    (hΔt : Δt = Δt₁ + Δt₃) (hD₁ : 0 < manoeuvreDRho 0 Δt₁ x)
    (hD₃ : 0 < manoeuvreDRho 0 Δt₃ (mpcManoeuvreStep 0 (-Δv) 0 (mpcManoeuvreStep 0 0 Δt₁ x)))
    (hDtot : 0 < manoeuvreDRho (-Δr) Δt x) :
    mpcManoeuvreStep 0 0 Δt₃ (mpcManoeuvreStep 0 (-Δv) 0 (mpcManoeuvreStep 0 0 Δt₁ x)) =
      mpcManoeuvreStep (-Δr) (-Δv) Δt x := by
  let x₁ := mpcManoeuvreStep 0 0 Δt₁ x
  let x₂ := mpcManoeuvreStep 0 (-Δv) 0 x₁
  let x₃ := mpcManoeuvreStep 0 0 Δt₃ x₂
  let xt := mpcManoeuvreStep (-Δr) (-Δv) Δt x
  have hD₂ : 0 < manoeuvreDRho 0 0 x₁ := by simp
  have hs₁ : 0 < x₁ 3 := mpcManoeuvreStep_invRange_pos hs hD₁
  have hs₂ : 0 < x₂ 3 := mpcManoeuvreStep_invRange_pos hs₁ hD₂
  have hs₃ : 0 < x₃ 3 := mpcManoeuvreStep_invRange_pos hs₂ hD₃
  have hst : 0 < xt 3 := mpcManoeuvreStep_invRange_pos hs hDtot
  have hpos₃ : mpcRelPos x₃ = mpcRelPos xt := by
    calc mpcRelPos x₃
        = mpcRelPos x₂ + Δt₃ • mpcRelVel x₂ + 0 := mpcRelPos_mpcManoeuvreStep hs₂ hD₃
      _ = mpcRelPos x₁ + Δt₃ • (mpcRelVel x₁ + (-Δv)) := by
          rw [mpcRelPos_mpcManoeuvreStep hs₁ hD₂, mpcRelVel_mpcManoeuvreStep hs₁ hD₂]
          simp only [zero_smul, add_zero]
      _ = (mpcRelPos x + Δt₁ • mpcRelVel x) + Δt₃ • (mpcRelVel x + (-Δv)) := by
          rw [mpcRelPos_mpcManoeuvreStep hs hD₁, mpcRelVel_mpcManoeuvreStep hs hD₁]
          simp only [add_zero]
      _ = mpcRelPos x + Δt • mpcRelVel x + (-Δr) := by
          rw [hΔr, hΔt, add_smul, smul_add, smul_neg]; abel
      _ = mpcRelPos xt := (mpcRelPos_mpcManoeuvreStep hs hDtot).symm
  have hvel₃ : mpcRelVel x₃ = mpcRelVel xt := by
    calc mpcRelVel x₃
        = mpcRelVel x₂ + 0 := mpcRelVel_mpcManoeuvreStep hs₂ hD₃
      _ = (mpcRelVel x₁ + (-Δv)) + 0 := by rw [mpcRelVel_mpcManoeuvreStep hs₁ hD₂]
      _ = ((mpcRelVel x + 0) + (-Δv)) + 0 := by rw [mpcRelVel_mpcManoeuvreStep hs hD₁]
      _ = mpcRelVel x + (-Δv) := by abel
      _ = mpcRelVel xt := (mpcRelVel_mpcManoeuvreStep hs hDtot).symm
  have hnorm_eq : (x₃ 3)⁻¹ = (xt 3)⁻¹ := by
    have h1 : ‖mpcRelPos x₃‖ = (x₃ 3)⁻¹ := by
      rw [mpcRelPos_def, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs₃).le, norm_bearingUnit,
        mul_one]
    have h2 : ‖mpcRelPos xt‖ = (xt 3)⁻¹ := by
      rw [mpcRelPos_def, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hst).le, norm_bearingUnit,
        mul_one]
    rw [← h1, ← h2, hpos₃]
  have hx3_eq : x₃ 3 = xt 3 := inv_injective hnorm_eq
  have hunit_eq : bearingUnit (x₃ 0) = bearingUnit (xt 0) := by
    have hsm : (x₃ 3)⁻¹ • bearingUnit (x₃ 0) = (xt 3)⁻¹ • bearingUnit (xt 0) := by
      simpa [mpcRelPos_def] using hpos₃
    rw [← hnorm_eq] at hsm
    exact smul_right_injective _ (inv_ne_zero hs₃.ne') hsm
  have hortho_eq : bearingOrtho (x₃ 0) = bearingOrtho (xt 0) := by
    ext i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hunit_eq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hunit_eq
    simp only [bearingUnit_apply_zero, bearingUnit_apply_one] at h0 h1
    fin_cases i <;> simp [h0, h1]
  have hvel₃' :
      (x₃ 3)⁻¹ • (x₃ 2 • bearingUnit (x₃ 0) + x₃ 1 • bearingOrtho (x₃ 0)) =
        (xt 3)⁻¹ • (xt 2 • bearingUnit (x₃ 0) + xt 1 • bearingOrtho (x₃ 0)) := by
    simpa [mpcRelVel_def, hunit_eq, hortho_eq] using hvel₃
  have hx1_eq : x₃ 1 = xt 1 := by
    have hv := congrArg (fun v ↦ ⟪v, bearingOrtho (x₃ 0)⟫) hvel₃'
    simp only [inner_smul_left, inner_add_left, inner_bearingUnit_bearingOrtho,
      inner_bearingOrtho_self, mul_zero, zero_add, mul_one, conj_trivial] at hv
    rw [hx3_eq] at hv
    exact mul_left_cancel₀ (inv_ne_zero hst.ne') hv
  have hx2_eq : x₃ 2 = xt 2 := by
    have hv := congrArg (fun v ↦ ⟪v, bearingUnit (x₃ 0)⟫) hvel₃'
    simp only [inner_smul_left, inner_add_left, inner_bearingUnit_self,
      inner_bearingOrtho_bearingUnit, mul_one, mul_zero, add_zero, conj_trivial] at hv
    rw [hx3_eq] at hv
    exact mul_left_cancel₀ (inv_ne_zero hst.ne') hv
  have hx0_eq : x₃ 0 = xt 0 := by
    let θ₁ := Real.arctan (manoeuvreDBeta 0 Δt₁ x / manoeuvreDRho 0 Δt₁ x)
    let θ₃ := Real.arctan (manoeuvreDBeta 0 Δt₃ x₂ / manoeuvreDRho 0 Δt₃ x₂)
    let θt := Real.arctan (manoeuvreDBeta (-Δr) Δt x / manoeuvreDRho (-Δr) Δt x)
    have hx₂0 : x₂ 0 = x 0 + θ₁ := by
      have hx₁0 : x₁ 0 = x 0 + θ₁ := by simp [x₁, θ₁]
      simp [x₂, hx₁0]
    have hx₃0 : x₃ 0 = x 0 + (θ₁ + θ₃) := by
      simp [x₃, θ₃, hx₂0, add_assoc]
    have hxt0 : xt 0 = x 0 + θt := by simp [xt, θt]
    rw [hx₃0, hxt0, bearingUnit_add, bearingUnit_add] at hunit_eq
    have hcos : Real.cos (θ₁ + θ₃) = Real.cos θt := by
      simpa [inner_add_left, inner_smul_left, inner_bearingUnit_self,
        inner_bearingOrtho_bearingUnit] using congrArg (fun v ↦ ⟪v, bearingUnit (x 0)⟫) hunit_eq
    have hsin : Real.sin (θ₁ + θ₃) = Real.sin θt := by
      simpa [inner_add_left, inner_smul_left, inner_bearingUnit_bearingOrtho,
        inner_bearingOrtho_self] using congrArg (fun v ↦ ⟪v, bearingOrtho (x 0)⟫) hunit_eq
    have hθ₁ : θ₁ ∈ Set.Ioo (-(π / 2)) (π / 2) :=
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have hθ₃ : θ₃ ∈ Set.Ioo (-(π / 2)) (π / 2) :=
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have hθt : θt ∈ Set.Ioo (-(π / 2)) (π / 2) :=
      ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have hcos_pos : 0 < Real.cos (θ₁ + θ₃) := hcos ▸ Real.cos_pos_of_mem_Ioo hθt
    have hsum_mem : θ₁ + θ₃ ∈ Set.Ioo (-(π / 2)) (π / 2) := by
      constructor <;> by_contra hle <;> push Not at hle
      · have hnc := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith : π / 2 ≤ -(θ₁ + θ₃))
          (by linarith [hθ₁.1, hθ₃.1] : -(θ₁ + θ₃) ≤ π + π / 2)
        rw [Real.cos_neg] at hnc
        linarith
      · linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hle
          (by linarith [hθ₁.2, hθ₃.2] : θ₁ + θ₃ ≤ π + π / 2)]
    rw [hx₃0, hxt0, Real.injOn_sin (Set.Ioo_subset_Icc_self hsum_mem)
      (Set.Ioo_subset_Icc_self hθt) hsin]
  ext i
  fin_cases i
  · exact hx0_eq
  · exact hx1_eq
  · exact hx2_eq
  · exact hx3_eq

/-- Manoeuvre-splitting equivalence in Log-Polar Coordinates (`lpcManoeuvreStep`): under
forward-visibility conditions at the intermediate and total steps, the three-step composition
`lpcManoeuvreStep 0 0 Δt₃ ∘ lpcManoeuvreStep 0 (-Δv) 0 ∘ lpcManoeuvreStep 0 0 Δt₁` equals the
single step `lpcManoeuvreStep (-Δr) (-Δv) Δt`. -/
theorem lpcManoeuvreStep_split_equiv {Δr Δv : EuclideanSpace ℝ (Fin 2)} {Δt₁ Δt₃ Δt : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hΔr : Δr = Δt₃ • Δv) (hΔt : Δt = Δt₁ + Δt₃)
    (hD₁ : 0 < manoeuvreDRho 0 Δt₁ (lpcToMpc x))
    (hD₃ : 0 < manoeuvreDRho 0 Δt₃
      (mpcManoeuvreStep 0 (-Δv) 0 (mpcManoeuvreStep 0 0 Δt₁ (lpcToMpc x))))
    (hDtot : 0 < manoeuvreDRho (-Δr) Δt (lpcToMpc x)) :
    lpcManoeuvreStep 0 0 Δt₃
        (lpcManoeuvreStep 0 (-Δv) 0 (lpcManoeuvreStep 0 0 Δt₁ x)) =
      lpcManoeuvreStep (-Δr) (-Δv) Δt x := by
  let xm := lpcToMpc x
  have hsm : 0 < xm 3 := lpcToMpc_invRange_pos x
  have hs₁ : 0 < (mpcManoeuvreStep 0 0 Δt₁ xm) 3 := mpcManoeuvreStep_invRange_pos hsm hD₁
  have hs₂ : 0 < (mpcManoeuvreStep 0 (-Δv) 0 (mpcManoeuvreStep 0 0 Δt₁ xm)) 3 :=
    mpcManoeuvreStep_invRange_pos hs₁ (by simp)
  have h1 : lpcManoeuvreStep 0 0 Δt₁ x = mpcToLpc (mpcManoeuvreStep 0 0 Δt₁ xm) :=
    lpcManoeuvreStep_eq_mpcToLpc hD₁
  have h2 : lpcManoeuvreStep 0 (-Δv) 0 (mpcToLpc (mpcManoeuvreStep 0 0 Δt₁ xm)) =
      mpcToLpc (mpcManoeuvreStep 0 (-Δv) 0 (mpcManoeuvreStep 0 0 Δt₁ xm)) := by
    rw [lpcManoeuvreStep_eq_mpcToLpc (by simp), lpcToMpc_mpcToLpc hs₁]
  have h3 : lpcManoeuvreStep 0 0 Δt₃
        (mpcToLpc (mpcManoeuvreStep 0 (-Δv) 0 (mpcManoeuvreStep 0 0 Δt₁ xm))) =
      mpcToLpc (mpcManoeuvreStep 0 0 Δt₃
        (mpcManoeuvreStep 0 (-Δv) 0 (mpcManoeuvreStep 0 0 Δt₁ xm))) := by
    rw [lpcManoeuvreStep_eq_mpcToLpc (by simpa [lpcToMpc_mpcToLpc hs₂] using hD₃),
      lpcToMpc_mpcToLpc hs₂]
  rw [h1, h2, h3, lpcManoeuvreStep_eq_mpcToLpc hDtot]
  exact congrArg mpcToLpc (mpcManoeuvreStep_split_equiv hsm hΔr hΔt hD₁ hD₃ hDtot)

/-- Direct list-fold equivalence for `splitManoeuvreSteps` in Modified Polar Coordinates: when
`Δv ≠ 0` and `Δr` is collinear with `Δv`, folding `mpcManoeuvreStep (-m.1) (-m.2.1) m.2.2` across
`splitManoeuvreSteps Δr Δv Δt` coincides with `mpcManoeuvreStep (-Δr) (-Δv) Δt`. -/
theorem mpcManoeuvreStep_foldl_splitManoeuvreSteps {Δr Δv : EuclideanSpace ℝ (Fin 2)} {Δt : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hs : 0 < x₀ 3) (hv : Δv ≠ 0)
    (hcol : ∃ τ : ℝ, Δr = τ • Δv)
    (hD₁ : 0 < manoeuvreDRho 0 (splitManoeuvreDeltaT1 Δr Δv Δt) x₀)
    (hD₃ : 0 < manoeuvreDRho 0 (splitManoeuvreDeltaT3 Δr Δv)
      (mpcManoeuvreStep 0 (-Δv) 0 (mpcManoeuvreStep 0 0 (splitManoeuvreDeltaT1 Δr Δv Δt) x₀)))
    (hDtot : 0 < manoeuvreDRho (-Δr) Δt x₀) :
    (splitManoeuvreSteps Δr Δv Δt).foldl
        (fun x m ↦ mpcManoeuvreStep (-m.1) (-m.2.1) m.2.2 x) x₀ =
      mpcManoeuvreStep (-Δr) (-Δv) Δt x₀ := by
  obtain ⟨τ, hτ⟩ := hcol
  have ht₃ : splitManoeuvreDeltaT3 Δr Δv = τ := by
    rw [hτ, splitManoeuvreDeltaT3_smul_right hv]
  have hΔr : Δr = splitManoeuvreDeltaT3 Δr Δv • Δv := by
    rw [ht₃, hτ]
  have hΔt : Δt = splitManoeuvreDeltaT1 Δr Δv Δt + splitManoeuvreDeltaT3 Δr Δv :=
    (splitManoeuvreDeltaT1_add_deltaT3 Δr Δv Δt).symm
  simp only [splitManoeuvreSteps_def, List.foldl_cons, List.foldl_nil, neg_zero]
  exact mpcManoeuvreStep_split_equiv hs hΔr hΔt hD₁ hD₃ hDtot

/-- Direct list-fold equivalence for `splitManoeuvreSteps` in Log-Polar Coordinates: when `Δv ≠ 0`
and `Δr` is collinear with `Δv`, folding `lpcManoeuvreStep (-m.1) (-m.2.1) m.2.2` across
`splitManoeuvreSteps Δr Δv Δt` coincides with `lpcManoeuvreStep (-Δr) (-Δv) Δt`. -/
theorem lpcManoeuvreStep_foldl_splitManoeuvreSteps {Δr Δv : EuclideanSpace ℝ (Fin 2)} {Δt : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hv : Δv ≠ 0) (hcol : ∃ τ : ℝ, Δr = τ • Δv)
    (hD₁ : 0 < manoeuvreDRho 0 (splitManoeuvreDeltaT1 Δr Δv Δt) (lpcToMpc x₀))
    (hD₃ : 0 < manoeuvreDRho 0 (splitManoeuvreDeltaT3 Δr Δv)
      (mpcManoeuvreStep 0 (-Δv) 0
        (mpcManoeuvreStep 0 0 (splitManoeuvreDeltaT1 Δr Δv Δt) (lpcToMpc x₀))))
    (hDtot : 0 < manoeuvreDRho (-Δr) Δt (lpcToMpc x₀)) :
    (splitManoeuvreSteps Δr Δv Δt).foldl
        (fun x m ↦ lpcManoeuvreStep (-m.1) (-m.2.1) m.2.2 x) x₀ =
      lpcManoeuvreStep (-Δr) (-Δv) Δt x₀ := by
  obtain ⟨τ, hτ⟩ := hcol
  have ht₃ : splitManoeuvreDeltaT3 Δr Δv = τ := by
    rw [hτ, splitManoeuvreDeltaT3_smul_right hv]
  have hΔr : Δr = splitManoeuvreDeltaT3 Δr Δv • Δv := by
    rw [ht₃, hτ]
  have hΔt : Δt = splitManoeuvreDeltaT1 Δr Δv Δt + splitManoeuvreDeltaT3 Δr Δv :=
    (splitManoeuvreDeltaT1_add_deltaT3 Δr Δv Δt).symm
  simp only [splitManoeuvreSteps_def, List.foldl_cons, List.foldl_nil, neg_zero]
  exact lpcManoeuvreStep_split_equiv hΔr hΔt hD₁ hD₃ hDtot

/-- Two-step MPC boundary specialization when the instant turn occurs at the start of the step
(`Δt₁ = 0`, `Δt₃ = Δt`, `Δr = Δt • Δv`). -/
theorem mpcManoeuvreStep_split_turn_at_start {Δr Δv : EuclideanSpace ℝ (Fin 2)} {Δt : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hs : 0 < x 3) (hΔr : Δr = Δt • Δv)
    (hD₃ : 0 < manoeuvreDRho 0 Δt (mpcManoeuvreStep 0 (-Δv) 0 x))
    (hDtot : 0 < manoeuvreDRho (-Δr) Δt x) :
    mpcManoeuvreStep 0 0 Δt (mpcManoeuvreStep 0 (-Δv) 0 x) =
      mpcManoeuvreStep (-Δr) (-Δv) Δt x := by
  have hx0 : mpcManoeuvreStep 0 0 0 x = x := by
    rw [mpcManoeuvreStep_zero_zero, mpcStraightStep_zero]
  simpa only [hx0] using mpcManoeuvreStep_split_equiv hs hΔr (zero_add Δt).symm (by simp)
    (by simpa only [hx0] using hD₃) hDtot

/-- Two-step MPC boundary specialization when the instant turn occurs at the end of the step
(`Δt₁ = Δt`, `Δt₃ = 0`, `Δr = 0`). -/
theorem mpcManoeuvreStep_split_turn_at_end {Δr Δv : EuclideanSpace ℝ (Fin 2)} {Δt : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hs : 0 < x 3) (hΔr : Δr = 0)
    (hD₁ : 0 < manoeuvreDRho 0 Δt x) :
    mpcManoeuvreStep 0 (-Δv) 0 (mpcManoeuvreStep 0 0 Δt x) =
      mpcManoeuvreStep (-Δr) (-Δv) Δt x := by
  have hDtot : 0 < manoeuvreDRho (-Δr) Δt x := by rw [hΔr, neg_zero]; exact hD₁
  have h1 := mpcManoeuvreStep_split_equiv (Δr := Δr) (Δv := Δv) (Δt₁ := Δt) (Δt₃ := 0)
    (Δt := Δt) hs (by rw [hΔr, zero_smul]) (add_zero Δt).symm hD₁ (by simp) hDtot
  rwa [mpcManoeuvreStep_zero_zero, mpcStraightStep_zero] at h1

/-- Two-step LPC boundary specialization when the instant turn occurs at the start of the step
(`Δt₁ = 0`, `Δt₃ = Δt`, `Δr = Δt • Δv`). -/
theorem lpcManoeuvreStep_split_turn_at_start {Δr Δv : EuclideanSpace ℝ (Fin 2)} {Δt : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hΔr : Δr = Δt • Δv)
    (hD₃ : 0 < manoeuvreDRho 0 Δt (lpcToMpc (lpcManoeuvreStep 0 (-Δv) 0 x)))
    (hDtot : 0 < manoeuvreDRho (-Δr) Δt (lpcToMpc x)) :
    lpcManoeuvreStep 0 0 Δt (lpcManoeuvreStep 0 (-Δv) 0 x) =
      lpcManoeuvreStep (-Δr) (-Δv) Δt x := by
  have hx0 : lpcManoeuvreStep 0 0 0 x = x := by
    rw [lpcManoeuvreStep_zero_zero, lpcStraightStep_zero]
  have hm0 : mpcManoeuvreStep 0 0 0 (lpcToMpc x) = lpcToMpc x := by
    rw [mpcManoeuvreStep_zero_zero, mpcStraightStep_zero]
  have hD₃' : 0 < manoeuvreDRho 0 Δt (mpcManoeuvreStep 0 (-Δv) 0 (lpcToMpc x)) := by
    simpa only [← mpcManoeuvreStep_lpcToMpc (a := 0) (aDot := -Δv) (Δt := 0) (x := x) (by simp)]
      using hD₃
  simpa only [hx0] using lpcManoeuvreStep_split_equiv (Δt₁ := 0) (Δt₃ := Δt) hΔr
    (zero_add Δt).symm (by simp) (by simpa only [hm0] using hD₃') hDtot

/-- Two-step LPC boundary specialization when the instant turn occurs at the end of the step
(`Δt₁ = Δt`, `Δt₃ = 0`, `Δr = 0`). -/
theorem lpcManoeuvreStep_split_turn_at_end {Δr Δv : EuclideanSpace ℝ (Fin 2)} {Δt : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hΔr : Δr = 0)
    (hD₁ : 0 < manoeuvreDRho 0 Δt (lpcToMpc x)) :
    lpcManoeuvreStep 0 (-Δv) 0 (lpcManoeuvreStep 0 0 Δt x) =
      lpcManoeuvreStep (-Δr) (-Δv) Δt x := by
  have hDtot : 0 < manoeuvreDRho (-Δr) Δt (lpcToMpc x) := by rw [hΔr, neg_zero]; exact hD₁
  have h1 := lpcManoeuvreStep_split_equiv (Δr := Δr) (Δv := Δv) (Δt₁ := Δt) (Δt₃ := 0)
    (Δt := Δt) (x := x) (by rw [hΔr, zero_smul]) (add_zero Δt).symm hD₁ (by simp) hDtot
  rwa [lpcManoeuvreStep_zero_zero, lpcStraightStep_zero] at h1

end SplitManoeuvre

/-! ### 2. Closed-Form Turn Update Wired to Exact Post-Manoeuvre Moments -/

section CfeTurnUpdate

/-- Closed-form turn Gaussian moment-matching update
`(μ, Σ) ↦ (postManoeuvreMean, postManoeuvreCov)` for an instant ownship velocity change
`Δv = [Δvx, Δvy]` in Log-Polar Coordinates. -/
def cfeTurnUpdate (Δv : EuclideanSpace ℝ (Fin 2))
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ :=
  (postManoeuvreMean (Δv 0) (Δv 1) est.1 est.2,
    postManoeuvreCov (Δv 0) (Δv 1) est.1 est.2)

/-- Definitional unfolding of `cfeTurnUpdate`. -/
theorem cfeTurnUpdate_def (Δv : EuclideanSpace ℝ (Fin 2))
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    cfeTurnUpdate Δv est =
      (postManoeuvreMean (Δv 0) (Δv 1) est.1 est.2,
        postManoeuvreCov (Δv 0) (Δv 1) est.1 est.2) := by
  rfl

/-- Mean component of `cfeTurnUpdate`. -/
@[simp]
theorem cfeTurnUpdate_fst (Δv : EuclideanSpace ℝ (Fin 2))
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    (cfeTurnUpdate Δv est).1 = postManoeuvreMean (Δv 0) (Δv 1) est.1 est.2 := by
  rfl

/-- Covariance component of `cfeTurnUpdate`. -/
@[simp]
theorem cfeTurnUpdate_snd (Δv : EuclideanSpace ℝ (Fin 2))
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    (cfeTurnUpdate Δv est).2 = postManoeuvreCov (Δv 0) (Δv 1) est.1 est.2 := by
  rfl

/-- At zero ownship velocity change `Δv = 0`, `cfeTurnUpdate` acts as the identity on `(μ, Σ)`. -/
@[simp]
theorem cfeTurnUpdate_zero (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    cfeTurnUpdate 0 est = est := by
  ext k j
  · simp only [cfeTurnUpdate_fst, PiLp.zero_apply, postManoeuvreMean_apply]
    fin_cases k <;> simp
  · simp only [cfeTurnUpdate_snd, PiLp.zero_apply, postManoeuvreCov_apply,
      postManoeuvreSecondMoment_apply, postManoeuvreMean_apply]
    fin_cases k <;> fin_cases j <;> simp

/-- Exact pushforward-moment characterization of `cfeTurnUpdate`: for any positive semidefinite
prior covariance `est.2.PosSemidef`, `cfeTurnUpdate Δv est` equals the exact mean and covariance
matrix of the post-manoeuvre LPC pushforward measure
`(multivariateGaussian est.1 est.2).map (lpcTurnMap (Δv 0) (Δv 1))`. -/
theorem cfeTurnUpdate_eq_exact_moments (Δv : EuclideanSpace ℝ (Fin 2))
    {est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ} (hS : est.2.PosSemidef) :
    cfeTurnUpdate Δv est =
      (∫ x, x ∂((multivariateGaussian est.1 est.2).map (lpcTurnMap (Δv 0) (Δv 1))),
        TauCeti.covMatrix
          ((multivariateGaussian est.1 est.2).map (lpcTurnMap (Δv 0) (Δv 1)))) := by
  rw [cfeTurnUpdate_def, integral_id_postManoeuvre_lpc (Δv 0) (Δv 1) est.1 hS,
    covMatrix_postManoeuvre_lpc (Δv 0) (Δv 1) est.1 hS]

/-- Strict positive definiteness of the closed-form post-manoeuvre covariance matrix
`postManoeuvreCov Δvx Δvy μ S` whenever the Gaussian prior covariance `S` is strictly positive
definite. -/
theorem posDef_postManoeuvreCov (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosDef) :
    (postManoeuvreCov Δvx Δvy μ S).PosDef := by
  let ν : Measure (EuclideanSpace ℝ (Fin 4)) :=
    (multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)
  have hprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_lpcTurnMap Δvx Δvy).aemeasurable).mpr
      inferInstance
  have hcov_eq : TauCeti.covMatrix ν = postManoeuvreCov Δvx Δvy μ S :=
    covMatrix_postManoeuvre_lpc Δvx Δvy μ hS.posSemidef
  have hpsd : (postManoeuvreCov Δvx Δvy μ S).PosSemidef :=
    posSemidef_postManoeuvreCov Δvx Δvy μ hS.posSemidef
  have hmem : MemLp id 2 ν := memLp_two_id_postManoeuvre_lpc Δvx Δvy μ S
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦ ?_
  let vLp : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 v
  have hvLp_ne : vLp ≠ 0 := fun h ↦ hv (funext fun i ↦ congrArg (fun z ↦ z i) h)
  have hL_mem : MemLp (fun x : EuclideanSpace ℝ (Fin 4) ↦ ⟪vLp, x⟫) 2 ν := by
    simpa only [id_eq, innerSL_apply_apply] using hmem.continuousLinearMap_comp (innerSL ℝ vLp)
  have hvar_eq : Var[fun x ↦ ⟪vLp, x⟫; ν] = v ⬝ᵥ (postManoeuvreCov Δvx Δvy μ S *ᵥ v) := by
    have hcov := TauCeti.covarianceBilin_eq_covMatrix ν hmem vLp vLp
    have hbilin : covarianceBilin ν vLp vLp = Var[fun x ↦ ⟪vLp, x⟫; ν] := by
      rw [covarianceBilin_apply_eq_cov hmem, covariance_self hL_mem.aemeasurable]
    have hlhs : ⟪vLp, (TauCeti.covMatrix ν).toEuclideanLin vLp⟫ =
        v ⬝ᵥ (TauCeti.covMatrix ν *ᵥ v) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      exact congrArg (v ⬝ᵥ ·) (Matrix.ofLp_toLpLin (p := 2) (q := 2) (TauCeti.covMatrix ν) vLp)
    rw [← hcov_eq]
    exact hbilin.symm.trans (hcov.trans hlhs)
  refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg v) fun hzero ↦ ?_
  have hvar0 : Var[fun x ↦ ⟪vLp, x⟫; ν] = 0 := by rw [hvar_eq]; simpa using hzero.symm
  have hae := ae_eq_integral_of_variance_eq_zero hL_mem hvar0
  let c := ν[fun z ↦ ⟪vLp, z⟫]
  let A : Set (EuclideanSpace ℝ (Fin 4)) := {x | ⟪vLp, x⟫ ≠ c}
  have hA_open : IsOpen A := isOpen_ne.preimage (continuous_const.inner continuous_id)
  have hA_ne : A.Nonempty := by
    by_cases hc : c = 0
    · exact ⟨vLp, by change ⟪vLp, vLp⟫ ≠ c; rw [hc, inner_self_ne_zero]; exact hvLp_ne⟩
    · exact ⟨0, by change ⟪vLp, 0⟫ ≠ c; rw [inner_zero_right]; exact Ne.symm hc⟩
  have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 4))) A :=
    hA_open.measure_pos volume hA_ne
  have hν_zero : ν A = 0 := by rwa [ae_iff] at hae
  let g : EuclideanSpace ℝ (Fin 4) → ℝ≥0∞ :=
    fun xPlus ↦ TauCeti.Probability.multivariateGaussianPDF μ S (lpcTurnMapInv Δvx Δvy xPlus)
  have hg_meas : Measurable g :=
    (TauCeti.Probability.measurable_multivariateGaussianPDF μ S).comp
      (measurable_lpcTurnMapInv Δvx Δvy)
  have hνA : ν A = ∫⁻ x in A, g x ∂volume := by
    change ((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)) A = _
    rw [postManoeuvre_gaussian_lpc Δvx Δvy μ hS, withDensity_apply _ hA_open.measurableSet]
  rw [hν_zero] at hνA
  have hzero_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))), x ∈ A → g x = 0 :=
    (setLIntegral_eq_zero_iff hA_open.measurableSet hg_meas).mp hνA.symm
  have hnonempty_ae : ∃ x ∈ A, g x = 0 := by
    by_contra hnone
    push Not at hnone
    have hsub : {x | ¬ (x ∈ A → g x = 0)} = A := by
      ext x
      exact ⟨fun hx ↦ (not_imp.mp hx).1, fun hx ↦ not_imp.mpr ⟨hx, hnone x hx⟩⟩
    rw [ae_iff, hsub] at hzero_ae
    exact hvol_pos.ne' hzero_ae
  obtain ⟨x₀, _, hx₀⟩ := hnonempty_ae
  exact (TauCeti.Probability.multivariateGaussianPDF_pos hS.det_pos μ
    (lpcTurnMapInv Δvx Δvy x₀)).ne' hx₀

/-- `cfeTurnUpdate` preserves positive semidefiniteness of the state covariance matrix. -/
theorem cfeTurnUpdate_posSemidef (Δv : EuclideanSpace ℝ (Fin 2))
    {est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ} (hS : est.2.PosSemidef) :
    (cfeTurnUpdate Δv est).2.PosSemidef :=
  posSemidef_postManoeuvreCov (Δv 0) (Δv 1) est.1 hS

/-- `cfeTurnUpdate` preserves strict positive definiteness of the state covariance matrix. -/
theorem cfeTurnUpdate_posDef (Δv : EuclideanSpace ℝ (Fin 2))
    {est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ} (hS : est.2.PosDef) :
    (cfeTurnUpdate Δv est).2.PosDef :=
  posDef_postManoeuvreCov (Δv 0) (Δv 1) est.1 hS

end CfeTurnUpdate

/-! ### 3. Parametric `CFE-UKF` Filter Loop -/

section ParametricFilterLoop

variable
  (utTimeUpdate : ℝ → EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ →
    EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ)

/-- Single sub-manoeuvre dispatch in the `CFE-UKF` filter: apply the closed-form turn moment
update `cfeTurnUpdate` when `Δv ≠ 0`, and the unscented-transform straight-leg update
`utTimeUpdate` over `Δt` otherwise. -/
def cfeUkfSubStep (sub : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ :=
  if sub.2.1 ≠ 0 then cfeTurnUpdate sub.2.1 est else utTimeUpdate sub.2.2 est

/-- Definitional unfolding of `cfeUkfSubStep`. -/
theorem cfeUkfSubStep_def (sub : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    cfeUkfSubStep utTimeUpdate sub est =
      if sub.2.1 ≠ 0 then cfeTurnUpdate sub.2.1 est else utTimeUpdate sub.2.2 est := by
  rfl

/-- Turn branch of `cfeUkfSubStep` when `sub.2.1 ≠ 0`. -/
@[simp]
theorem cfeUkfSubStep_turn
    {sub : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ} (hv : sub.2.1 ≠ 0)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    cfeUkfSubStep utTimeUpdate sub est = cfeTurnUpdate sub.2.1 est := by
  simp [cfeUkfSubStep_def, hv]

/-- Straight-leg branch of `cfeUkfSubStep` when `sub.2.1 = 0`. -/
@[simp]
theorem cfeUkfSubStep_straight
    {sub : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ} (hv : sub.2.1 = 0)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    cfeUkfSubStep utTimeUpdate sub est = utTimeUpdate sub.2.2 est := by
  simp [cfeUkfSubStep_def, hv]

/-- Positive-semidefiniteness invariant for `cfeUkfSubStep`. -/
theorem cfeUkfSubStep_posSemidef
    (hut : ∀ dt e, e.2.PosSemidef → (utTimeUpdate dt e).2.PosSemidef)
    (sub : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ)
    {est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ} (hest : est.2.PosSemidef) :
    (cfeUkfSubStep utTimeUpdate sub est).2.PosSemidef := by
  by_cases hv : sub.2.1 = 0
  · rw [cfeUkfSubStep_straight utTimeUpdate hv]
    exact hut sub.2.2 est hest
  · rw [cfeUkfSubStep_turn utTimeUpdate hv]
    exact cfeTurnUpdate_posSemidef sub.2.1 hest

/-- Strict positive-definiteness invariant for `cfeUkfSubStep`. -/
theorem cfeUkfSubStep_posDef
    (hut : ∀ dt e, e.2.PosDef → (utTimeUpdate dt e).2.PosDef)
    (sub : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ)
    {est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ} (hest : est.2.PosDef) :
    (cfeUkfSubStep utTimeUpdate sub est).2.PosDef := by
  by_cases hv : sub.2.1 = 0
  · rw [cfeUkfSubStep_straight utTimeUpdate hv]
    exact hut sub.2.2 est hest
  · rw [cfeUkfSubStep_turn utTimeUpdate hv]
    exact cfeTurnUpdate_posDef sub.2.1 hest

section Step

variable
  (measUpdate : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ →
    EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ)

/-- One full iteration step of the `CFE-UKF` filter: if `‖Δv‖ < ε`, predict with
`utTimeUpdate Δt`; otherwise split `(Δr, Δv, Δt)` via `splitManoeuvreSteps` and fold
`cfeUkfSubStep`, followed by `measUpdate`. -/
def cfeUkfStep (ε : ℝ) (m : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ :=
  measUpdate (if ‖m.2.1‖ < ε then utTimeUpdate m.2.2 est
    else (splitManoeuvreSteps m.1 m.2.1 m.2.2).foldl
      (fun e sub ↦ cfeUkfSubStep utTimeUpdate sub e) est)

/-- Definitional unfolding of `cfeUkfStep`. -/
theorem cfeUkfStep_def (ε : ℝ) (m : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    cfeUkfStep utTimeUpdate measUpdate ε m est =
      measUpdate (if ‖m.2.1‖ < ε then utTimeUpdate m.2.2 est
        else (splitManoeuvreSteps m.1 m.2.1 m.2.2).foldl
          (fun e sub ↦ cfeUkfSubStep utTimeUpdate sub e) est) := by
  rfl

/-- Non-turn branch of `cfeUkfStep`: when `‖Δv‖ < ε`, `cfeUkfStep` applies `utTimeUpdate Δt` and
then `measUpdate`. -/
theorem cfeUkfStep_no_turn {ε : ℝ}
    {m : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ} (h : ‖m.2.1‖ < ε)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    cfeUkfStep utTimeUpdate measUpdate ε m est = measUpdate (utTimeUpdate m.2.2 est) := by
  simp [cfeUkfStep_def, h]

/-- Turn branch of `cfeUkfStep`: when `0 < ε` and `ε ≤ ‖Δv‖`, `cfeUkfStep` executes the straight
update over `Δt₁`, the closed-form turn update `cfeTurnUpdate Δv`, the straight update over
`Δt₃`, and finally `measUpdate`. -/
theorem cfeUkfStep_turn {ε : ℝ} (hε : 0 < ε)
    {m : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ} (h : ε ≤ ‖m.2.1‖)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    cfeUkfStep utTimeUpdate measUpdate ε m est =
      measUpdate (utTimeUpdate (splitManoeuvreDeltaT3 m.1 m.2.1)
        (cfeTurnUpdate m.2.1 (utTimeUpdate (splitManoeuvreDeltaT1 m.1 m.2.1 m.2.2) est))) := by
  have hv_ne : m.2.1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h
    linarith
  simp [cfeUkfStep_def, not_lt.mpr h, splitManoeuvreSteps_def, hv_ne]

/-- Two-step boundary specialization of `cfeUkfStep` when the turn occurs at the start of the
step (`Δt₁ = 0`, `Δt₃ = Δt`) and `utTimeUpdate 0 est = est`. -/
theorem cfeUkfStep_turn_at_start {ε : ℝ} (hε : 0 < ε)
    {m : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ} (h : ε ≤ ‖m.2.1‖)
    (ht1 : splitManoeuvreDeltaT1 m.1 m.2.1 m.2.2 = 0)
    {est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ}
    (h0 : utTimeUpdate 0 est = est) :
    cfeUkfStep utTimeUpdate measUpdate ε m est =
      measUpdate (utTimeUpdate m.2.2 (cfeTurnUpdate m.2.1 est)) := by
  have ht3 : splitManoeuvreDeltaT3 m.1 m.2.1 = m.2.2 := by
    have hsum := splitManoeuvreDeltaT1_add_deltaT3 m.1 m.2.1 m.2.2
    linarith
  rw [cfeUkfStep_turn utTimeUpdate measUpdate hε h, ht1, ht3, h0]

/-- Two-step boundary specialization of `cfeUkfStep` when the turn occurs at the end of the
step (`Δt₁ = Δt`, `Δt₃ = 0`) and `utTimeUpdate 0` acts as identity on the post-turn state. -/
theorem cfeUkfStep_turn_at_end {ε : ℝ} (hε : 0 < ε)
    {m : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ} (h : ε ≤ ‖m.2.1‖)
    (ht3 : splitManoeuvreDeltaT3 m.1 m.2.1 = 0)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ)
    (h0 : utTimeUpdate 0 (cfeTurnUpdate m.2.1 (utTimeUpdate m.2.2 est)) =
      cfeTurnUpdate m.2.1 (utTimeUpdate m.2.2 est)) :
    cfeUkfStep utTimeUpdate measUpdate ε m est =
      measUpdate (cfeTurnUpdate m.2.1 (utTimeUpdate m.2.2 est)) := by
  have ht1 : splitManoeuvreDeltaT1 m.1 m.2.1 m.2.2 = m.2.2 := by
    have hsum := splitManoeuvreDeltaT1_add_deltaT3 m.1 m.2.1 m.2.2
    linarith
  rw [cfeUkfStep_turn utTimeUpdate measUpdate hε h, ht1, ht3, h0]

/-- Positive-semidefiniteness invariant for `cfeUkfStep`. -/
theorem cfeUkfStep_posSemidef
    (hut : ∀ dt e, e.2.PosSemidef → (utTimeUpdate dt e).2.PosSemidef)
    (hmeas : ∀ e, e.2.PosSemidef → (measUpdate e).2.PosSemidef)
    (ε : ℝ) (m : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ)
    {est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ} (hest : est.2.PosSemidef) :
    (cfeUkfStep utTimeUpdate measUpdate ε m est).2.PosSemidef := by
  rw [cfeUkfStep_def]
  refine hmeas _ ?_
  split_ifs
  · exact hut m.2.2 est hest
  · have hfold : ∀ (subs : List (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ))
        (e : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ), e.2.PosSemidef →
          (subs.foldl (fun a sub ↦ cfeUkfSubStep utTimeUpdate sub a) e).2.PosSemidef := by
      intro subs
      induction subs with
      | nil => intro e he; exact he
      | cons s ss ih => intro e he; exact ih _ (cfeUkfSubStep_posSemidef utTimeUpdate hut s he)
    exact hfold _ est hest

/-- Strict positive-definiteness invariant for `cfeUkfStep`. -/
theorem cfeUkfStep_posDef
    (hut : ∀ dt e, e.2.PosDef → (utTimeUpdate dt e).2.PosDef)
    (hmeas : ∀ e, e.2.PosDef → (measUpdate e).2.PosDef)
    (ε : ℝ) (m : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ)
    {est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ} (hest : est.2.PosDef) :
    (cfeUkfStep utTimeUpdate measUpdate ε m est).2.PosDef := by
  rw [cfeUkfStep_def]
  refine hmeas _ ?_
  split_ifs
  · exact hut m.2.2 est hest
  · have hfold : ∀ (subs : List (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ))
        (e : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ), e.2.PosDef →
          (subs.foldl (fun a sub ↦ cfeUkfSubStep utTimeUpdate sub a) e).2.PosDef := by
      intro subs
      induction subs with
      | nil => intro e he; exact he
      | cons s ss ih => intro e he; exact ih _ (cfeUkfSubStep_posDef utTimeUpdate hut s he)
    exact hfold _ est hest

end Step

section Run

variable {Z : Type*}
  (measUpdate : Z → EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ →
    EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ)

/-- Finite-horizon iteration of the `CFE-UKF` filter over a list of manoeuvres paired with sensor
observations `z : Z`. -/
def cfeUkfRun (ε : ℝ)
    (steps : List ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) × Z))
    (est₀ : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ :=
  steps.foldl (fun e step ↦ cfeUkfStep utTimeUpdate (measUpdate step.2) ε step.1 e) est₀

/-- Definitional unfolding of `cfeUkfRun`. -/
theorem cfeUkfRun_def (ε : ℝ)
    (steps : List ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) × Z))
    (est₀ : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    cfeUkfRun utTimeUpdate measUpdate ε steps est₀ =
      steps.foldl (fun e step ↦ cfeUkfStep utTimeUpdate (measUpdate step.2) ε step.1 e) est₀ := by
  rfl

/-- Empty-trajectory base case of `cfeUkfRun`. -/
@[simp]
theorem cfeUkfRun_nil (ε : ℝ)
    (est₀ : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    cfeUkfRun utTimeUpdate measUpdate ε ([] : List (_ × Z)) est₀ = est₀ := by
  rfl

/-- One-step recursion rule for `cfeUkfRun`. -/
@[simp]
theorem cfeUkfRun_cons (ε : ℝ)
    (step : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) × Z)
    (steps : List ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) × Z))
    (est₀ : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    cfeUkfRun utTimeUpdate measUpdate ε (step :: steps) est₀ =
      cfeUkfRun utTimeUpdate measUpdate ε steps
        (cfeUkfStep utTimeUpdate (measUpdate step.2) ε step.1 est₀) := by
  rfl

/-- Positive-semidefiniteness invariant along a finite-step `cfeUkfRun`. -/
theorem cfeUkfRun_posSemidef
    (hut : ∀ dt e, e.2.PosSemidef → (utTimeUpdate dt e).2.PosSemidef)
    (hmeas : ∀ z e, e.2.PosSemidef → (measUpdate z e).2.PosSemidef)
    (ε : ℝ) (steps : List ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) × Z))
    {est₀ : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ} (hest₀ : est₀.2.PosSemidef) :
    (cfeUkfRun utTimeUpdate measUpdate ε steps est₀).2.PosSemidef := by
  induction steps generalizing est₀ with
  | nil => exact hest₀
  | cons step steps ih =>
    rw [cfeUkfRun_cons]
    exact ih (cfeUkfStep_posSemidef utTimeUpdate (measUpdate step.2) hut (hmeas step.2) ε
      step.1 hest₀)

/-- Strict positive-definiteness invariant along a finite-step `cfeUkfRun`. -/
theorem cfeUkfRun_posDef
    (hut : ∀ dt e, e.2.PosDef → (utTimeUpdate dt e).2.PosDef)
    (hmeas : ∀ z e, e.2.PosDef → (measUpdate z e).2.PosDef)
    (ε : ℝ) (steps : List ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) × Z))
    {est₀ : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ} (hest₀ : est₀.2.PosDef) :
    (cfeUkfRun utTimeUpdate measUpdate ε steps est₀).2.PosDef := by
  induction steps generalizing est₀ with
  | nil => exact hest₀
  | cons step steps ih =>
    rw [cfeUkfRun_cons]
    exact ih (cfeUkfStep_posDef utTimeUpdate (measUpdate step.2) hut (hmeas step.2) ε
      step.1 hest₀)

end Run

end ParametricFilterLoop

end Papers.arxiv_2406_19599
