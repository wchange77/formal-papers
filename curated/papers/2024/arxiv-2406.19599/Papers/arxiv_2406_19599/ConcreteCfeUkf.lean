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

public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Probability.MarkovProcess.UnscentedFilter
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Papers.arxiv_2406_19599.Kinematics
public import Papers.arxiv_2406_19599.ModifiedUKF

/-!
# Concrete Unscented Transform, Bearing Kalman Update, and `CFE-UKF` Instantiation

This module instantiates the parametric `CFE-UKF` filter loop of
`Papers.arxiv_2406_19599.ModifiedUKF` (Section 4.1) with the concrete
`9`-point symmetric Julier–Uhlmann unscented transform in Log-Polar Coordinates (`lpcUtTimeUpdate`)
and linear bearing Kalman measurement update (`lpcBearingMeasUpdate`), bridged directly to the
canonical unscented-filter operators in `PaperLib.Probability.MarkovProcess.UnscentedFilter`
and linear Kalman operators in `PaperLib.Probability.Filtering.KalmanRecursion`.

## Main declarations

* **Sigma points, weights, and `PaperLib` UKF bridges**: `lpcSigmaPoints`, `utWeight`,
  `isLeftSqrt_lpcSpread`, `utWeight_eq_ukfWeight`, `ukfWeight_eq_utWeight`,
  `lpcSigmaPoints_eq_ukfSigmaPoint`, `ofLp_lpcSigmaPoints`, `sum_utWeight`, `utWeight_nonneg`,
  `ofLp_sum_utWeight_smul_lpcSigmaPoints`, `sum_utWeight_smul_lpcSigmaPoints`,
  `sum_utWeight_outer_lpcSigmaPoints_eq_weightedSampleCov`, `sum_utWeight_outer_lpcSigmaPoints`.
* **Concrete unscented time update and Kalman bearing measurement update**: `lpcUtTimeUpdate`,
  `lpcUtTimeUpdate_eq_ukfPred`, `lpcUtTimeUpdate_zero`, `lpcUtTimeUpdate_posSemidef`,
  `lpcUtTimeUpdate_posDef`, `bearingObsMatrix`, `kalmanInnovCov_bearingObsMatrix_apply`,
  `kalmanFilterGain_bearingObsMatrix_apply`, `lpcBearingMeasUpdate`,
  `lpcBearingMeasUpdate_eq_ukfAnalysis`, `lpcBearingMeasUpdate_redrawn_affine`,
  `lpcBearingMeasUpdate_lpcUtTimeUpdate_zero_eq_ukfAnalysis_redrawn`,
  `lpcBearingMeasUpdate_zero_innov`, `lpcBearingMeasUpdate_posSemidef`,
  `lpcBearingMeasUpdate_posDef`.
* **Concrete `CFE-UKF` filter step, boundary specializations, and runs**: `cfeUkfConcreteStep`,
  `cfeUkfConcreteStep_no_turn`, `cfeUkfConcreteStep_turn`, `cfeUkfConcreteStep_turn_at_start`,
  `cfeUkfConcreteStep_turn_at_end`, `cfeUkfConcreteStep_posSemidef`,
  `cfeUkfConcreteStep_posDef`, `cfeUkfConcreteRun`, `cfeUkfConcreteRun_nil`,
  `cfeUkfConcreteRun_cons`, `cfeUkfConcreteRun_posSemidef`, `cfeUkfConcreteRun_posDef`.

## Source correspondence

From `templateArxiv.tex`:
* Algorithm 1 (`\label{alg:ModifiedUKF}`, `CFE-UKF`) concrete UT and bearing Kalman instantiation:
  `lpcSigmaPoints`, `utWeight`, `lpcUtTimeUpdate`, `lpcUtTimeUpdate_eq_ukfPred`,
  `bearingObsMatrix`, `lpcBearingMeasUpdate`, `lpcBearingMeasUpdate_eq_ukfAnalysis`,
  `lpcBearingMeasUpdate_redrawn_affine`,
  `lpcBearingMeasUpdate_lpcUtTimeUpdate_zero_eq_ukfAnalysis_redrawn`,
  `cfeUkfConcreteStep`, `cfeUkfConcreteStep_turn_at_start`, `cfeUkfConcreteStep_turn_at_end`,
  `cfeUkfConcreteStep_posSemidef`, `cfeUkfConcreteStep_posDef`,
  `cfeUkfConcreteRun`, `cfeUkfConcreteRun_posSemidef`, `cfeUkfConcreteRun_posDef`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2406_19599

section ConcreteCfeUkf

/-- Symmetric `9`-point unscented-transform sigma-point ensemble on `EuclideanSpace ℝ (Fin 4)`
with scaling parameter `κ`, mean `μ`, and covariance `S`: index `0` equals `μ`, indices `1..4` add
`√(4 + κ)` times the columns of `CFC.sqrt S`, and indices `5..8` subtract `√(4 + κ)` times the
columns of `CFC.sqrt S`. -/
def lpcSigmaPoints (κ : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) : Fin 9 → EuclideanSpace ℝ (Fin 4) :=
  fun i ↦
    if h0 : i.val = 0 then μ
    else if h4 : i.val ≤ 4 then
      μ + Real.sqrt (4 + κ) •
        WithLp.toLp 2 (fun r ↦ CFC.sqrt S r ⟨i.val - 1, by omega⟩)
    else
      μ - Real.sqrt (4 + κ) •
        WithLp.toLp 2 (fun r ↦ CFC.sqrt S r ⟨i.val - 5, by omega⟩)

/-- Definitional unfolding of `lpcSigmaPoints`. -/
theorem lpcSigmaPoints_def (κ : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    lpcSigmaPoints κ μ S = fun i ↦
      if h0 : i.val = 0 then μ
      else if h4 : i.val ≤ 4 then
        μ + Real.sqrt (4 + κ) •
          WithLp.toLp 2 (fun r ↦ CFC.sqrt S r ⟨i.val - 1, by omega⟩)
      else
        μ - Real.sqrt (4 + κ) •
          WithLp.toLp 2 (fun r ↦ CFC.sqrt S r ⟨i.val - 5, by omega⟩) := by
  rfl

/-- Central sigma point (`i = 0`) equals the prior mean `μ`. -/
@[simp]
theorem lpcSigmaPoints_zero (κ : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    lpcSigmaPoints κ μ S 0 = μ := by
  rfl

/-- Positive-offset sigma points (`i = j + 1`, `j : Fin 4`). -/
theorem lpcSigmaPoints_pos (κ : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
    lpcSigmaPoints κ μ S ⟨j.val + 1, by omega⟩ =
      μ + Real.sqrt (4 + κ) • WithLp.toLp 2 (fun r ↦ CFC.sqrt S r j) := by
  have h4 : j.val + 1 ≤ 4 := by omega
  simp [lpcSigmaPoints_def, h4]

/-- Negative-offset sigma points (`i = j + 5`, `j : Fin 4`). -/
theorem lpcSigmaPoints_neg (κ : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
    lpcSigmaPoints κ μ S ⟨j.val + 5, by omega⟩ =
      μ - Real.sqrt (4 + κ) • WithLp.toLp 2 (fun r ↦ CFC.sqrt S r j) := by
  have h4 : ¬ (j.val + 5 ≤ 4) := by omega
  simp [lpcSigmaPoints_def, h4]

/-- Symmetric unscented-transform scalar weights `W_i` on `Fin 9` for state dimension `4` and
scaling parameter `κ`: `κ / (4 + κ)` at `i = 0` and `1 / (2 * (4 + κ))` for `i ≠ 0`. -/
def utWeight (κ : ℝ) (i : Fin 9) : ℝ :=
  if i = 0 then κ / (4 + κ) else 1 / (2 * (4 + κ))

/-- Definitional unfolding of `utWeight`. -/
theorem utWeight_def (κ : ℝ) (i : Fin 9) :
    utWeight κ i = if i = 0 then κ / (4 + κ) else 1 / (2 * (4 + κ)) := by
  rfl

/-- Central unscented-transform weight at `i = 0`. -/
@[simp]
theorem utWeight_zero (κ : ℝ) : utWeight κ 0 = κ / (4 + κ) := by
  rfl

/-- Off-center unscented-transform weight at any `i ≠ 0`. -/
theorem utWeight_of_ne_zero (κ : ℝ) {i : Fin 9} (hi : i ≠ 0) :
    utWeight κ i = 1 / (2 * (4 + κ)) := by
  simp [utWeight_def, hi]

/-- For `0 ≤ 4 + κ` and `S.PosSemidef`, the scaled spectral square root `√(4 + κ) • CFC.sqrt S` is
a left matrix square root of `((Fintype.card (Fin 4) : ℝ) + κ) • S`. -/
theorem isLeftSqrt_lpcSpread {κ : ℝ} (hκ : 0 ≤ 4 + κ) {S : Matrix (Fin 4) (Fin 4) ℝ}
    (hS : S.PosSemidef) :
    (Real.sqrt (4 + κ) • CFC.sqrt S).IsLeftSqrt
      (((Fintype.card (Fin 4) : ℝ) + κ) • S) := by
  have hcfc : (CFC.sqrt S).IsLeftSqrt S := by
    convert Matrix.isLeftSqrt_cfcSqrt hS
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using Matrix.isLeftSqrt_smul hκ hcfc

/-- Inverse weight bridge identifying `ukfWeight (Fin 4) κ s` with `utWeight κ` via
`(finSigmaPointIdxEquiv 4).symm`. -/
theorem ukfWeight_eq_utWeight (κ : ℝ) (s : SigmaPointIdx (Fin 4)) :
    ukfWeight (Fin 4) κ s = utWeight κ ((finSigmaPointIdxEquiv 4).symm s) := by
  cases s with
  | center =>
    rw [ukfWeight_center, finSigmaPointIdxEquiv_symm_center, utWeight_zero]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
  | pos j =>
    rw [ukfWeight_pos, finSigmaPointIdxEquiv_symm_pos,
      utWeight_of_ne_zero κ (by rw [ne_eq, Fin.ext_iff, Fin.val_zero]; dsimp; omega)]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
  | neg j =>
    rw [ukfWeight_neg, finSigmaPointIdxEquiv_symm_neg,
      utWeight_of_ne_zero κ (by rw [ne_eq, Fin.ext_iff, Fin.val_zero]; dsimp; omega)]
    simp only [Fintype.card_fin, Nat.cast_ofNat]

/-- Bridge identifying `utWeight κ i` on `Fin 9` with the canonical Julier–Uhlmann weight
`ukfWeight (Fin 4) κ` via `finSigmaPointIdxEquiv 4`. -/
theorem utWeight_eq_ukfWeight (κ : ℝ) (i : Fin 9) :
    utWeight κ i = ukfWeight (Fin 4) κ (finSigmaPointIdxEquiv 4 i) := by
  rw [ukfWeight_eq_utWeight, (finSigmaPointIdxEquiv 4).symm_apply_apply]

/-- Coordinate-function bridge equating
`(lpcSigmaPoints κ μ S ((finSigmaPointIdxEquiv 4).symm s)).ofLp` with
`ukfSigmaPoint μ.ofLp (√(4 + κ) • CFC.sqrt S) s`. -/
theorem ofLp_lpcSigmaPoints (κ : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (s : SigmaPointIdx (Fin 4)) :
    (lpcSigmaPoints κ μ S ((finSigmaPointIdxEquiv 4).symm s)).ofLp =
      ukfSigmaPoint μ.ofLp (Real.sqrt (4 + κ) • CFC.sqrt S) s := by
  cases s with
  | center =>
    rw [finSigmaPointIdxEquiv_symm_center, lpcSigmaPoints_zero, ukfSigmaPoint_center]
  | pos j =>
    rw [finSigmaPointIdxEquiv_symm_pos, lpcSigmaPoints_pos, ukfSigmaPoint_pos]
    ext r
    simp only [Pi.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]
  | neg j =>
    rw [finSigmaPointIdxEquiv_symm_neg]
    have hidx : (⟨j.1 + 1 + 4, by omega⟩ : Fin 9) = ⟨j.1 + 5, by omega⟩ :=
      Fin.ext (by dsimp)
    rw [hidx, lpcSigmaPoints_neg, ukfSigmaPoint_neg]
    ext r
    simp only [Pi.sub_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]

/-- Bridge identifying `lpcSigmaPoints κ μ S i` with `ukfSigmaPoint` around `μ.ofLp` with spread
matrix `√(4 + κ) • CFC.sqrt S`. -/
theorem lpcSigmaPoints_eq_ukfSigmaPoint (κ : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 9) :
    lpcSigmaPoints κ μ S i =
      WithLp.toLp 2 (ukfSigmaPoint μ.ofLp (Real.sqrt (4 + κ) • CFC.sqrt S)
        (finSigmaPointIdxEquiv 4 i)) := by
  ext r
  have h := congrFun (ofLp_lpcSigmaPoints κ μ S (finSigmaPointIdxEquiv 4 i)) r
  rw [(finSigmaPointIdxEquiv 4).symm_apply_apply] at h
  exact h

/-- Whenever `4 + κ ≠ 0`, the nine unscented-transform weights sum to `1`. -/
theorem sum_utWeight {κ : ℝ} (hκ : 4 + κ ≠ 0) : ∑ i : Fin 9, utWeight κ i = 1 := by
  have hκ4 : (Fintype.card (Fin 4) : ℝ) + κ ≠ 0 := by simpa using hκ
  calc ∑ i : Fin 9, utWeight κ i
      = ∑ s : SigmaPointIdx (Fin 4), ukfWeight (Fin 4) κ s := by
        simp_rw [utWeight_eq_ukfWeight]
        exact (finSigmaPointIdxEquiv 4).sum_comp _
    _ = 1 := sum_ukfWeight_eq_one hκ4

/-- Nonnegativity of all nine unscented-transform weights when `0 ≤ κ`. -/
theorem utWeight_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (i : Fin 9) : 0 ≤ utWeight κ i := by
  rw [utWeight_eq_ukfWeight]
  exact ukfWeight_nonneg hκ (by simp; linarith) _

private lemma ofLp_sum_utWeight_smul (κ : ℝ) (u : Fin 9 → EuclideanSpace ℝ (Fin 4)) :
    (∑ i : Fin 9, utWeight κ i • u i).ofLp =
      weightedVecMean (ukfWeight (Fin 4) κ)
        (fun s ↦ (u ((finSigmaPointIdxEquiv 4).symm s)).ofLp) := by
  ext r
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    weightedVecMean_apply]
  rw [← (finSigmaPointIdxEquiv 4).symm.sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ukfWeight_eq_utWeight]

/-- Bridge equating the `utWeight`-weighted mean of `lpcSigmaPoints κ μ S` to `weightedVecMean`
of `ukfSigmaPoint`. -/
theorem ofLp_sum_utWeight_smul_lpcSigmaPoints (κ : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    (∑ i : Fin 9, utWeight κ i • lpcSigmaPoints κ μ S i).ofLp =
      weightedVecMean (ukfWeight (Fin 4) κ)
        (ukfSigmaPoint μ.ofLp (Real.sqrt (4 + κ) • CFC.sqrt S)) := by
  simpa only [ofLp_lpcSigmaPoints] using ofLp_sum_utWeight_smul κ (lpcSigmaPoints κ μ S)

/-- Exact mean recovery of the unscented-transform sigma-point ensemble: whenever `4 + κ ≠ 0`,
the `utWeight`-weighted mean of `lpcSigmaPoints κ μ S` equals `μ`. -/
theorem sum_utWeight_smul_lpcSigmaPoints {κ : ℝ} (hκ : 4 + κ ≠ 0)
    (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) :
    ∑ i : Fin 9, utWeight κ i • lpcSigmaPoints κ μ S i = μ := by
  have hκ4 : (Fintype.card (Fin 4) : ℝ) + κ ≠ 0 := by simpa using hκ
  ext r
  exact congrFun ((ofLp_sum_utWeight_smul_lpcSigmaPoints κ μ S).trans
    (weightedVecMean_ukfSigmaPoint hκ4 μ.ofLp _)) r

private lemma sum_utWeight_outer_eq_weightedSampleCov (κ : ℝ)
    (u : Fin 9 → EuclideanSpace ℝ (Fin 4)) :
    (∑ i : Fin 9, utWeight κ i •
        Matrix.of fun r c ↦
          (u i r - (∑ j : Fin 9, utWeight κ j • u j) r) *
            (u i c - (∑ j : Fin 9, utWeight κ j • u j) c)) =
      weightedSampleCov (ukfWeight (Fin 4) κ)
        (fun s ↦ (u ((finSigmaPointIdxEquiv 4).symm s)).ofLp)
        (fun s ↦ (u ((finSigmaPointIdxEquiv 4).symm s)).ofLp) := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    weightedSampleCov_apply]
  rw [← (finSigmaPointIdxEquiv 4).symm.sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hm := congrFun (ofLp_sum_utWeight_smul κ u)
  rw [ukfWeight_eq_utWeight, ← hm r, ← hm c]

/-- Bridge equating the `utWeight`-weighted sample covariance of `lpcSigmaPoints κ μ S` around `μ`
to `weightedSampleCov (ukfWeight (Fin 4) κ)` of `ukfSigmaPoint` when `4 + κ ≠ 0`. -/
theorem sum_utWeight_outer_lpcSigmaPoints_eq_weightedSampleCov {κ : ℝ} (hκ : 4 + κ ≠ 0)
    (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) :
    (∑ i : Fin 9, utWeight κ i •
        Matrix.of fun r c ↦
          (lpcSigmaPoints κ μ S i r - μ r) * (lpcSigmaPoints κ μ S i c - μ c)) =
      weightedSampleCov (ukfWeight (Fin 4) κ)
        (ukfSigmaPoint μ.ofLp (Real.sqrt (4 + κ) • CFC.sqrt S))
        (ukfSigmaPoint μ.ofLp (Real.sqrt (4 + κ) • CFC.sqrt S)) := by
  have hm := sum_utWeight_smul_lpcSigmaPoints hκ μ S
  simpa only [hm, ofLp_lpcSigmaPoints] using
    sum_utWeight_outer_eq_weightedSampleCov κ (lpcSigmaPoints κ μ S)

/-- Exact covariance recovery of the unscented-transform sigma-point ensemble: when `0 < 4 + κ`
and `S` is positive semidefinite, the `utWeight`-weighted sample covariance of
`lpcSigmaPoints κ μ S` around `μ` equals `S`. -/
theorem sum_utWeight_outer_lpcSigmaPoints {κ : ℝ} (hκ : 0 < 4 + κ)
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    (∑ i : Fin 9, utWeight κ i •
      Matrix.of fun r c ↦
        (lpcSigmaPoints κ μ S i r - μ r) * (lpcSigmaPoints κ μ S i c - μ c)) = S := by
  have hκ4 : (Fintype.card (Fin 4) : ℝ) + κ ≠ 0 := by simpa using hκ.ne'
  rw [sum_utWeight_outer_lpcSigmaPoints_eq_weightedSampleCov hκ.ne' μ S]
  exact weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt hκ4 μ.ofLp (isLeftSqrt_lpcSpread hκ.le hS)

/-- Concrete unscented-transform straight-leg time update in Log-Polar Coordinates over step `Δt`
with scaling parameter `κ` and additive process-noise covariance `Q`. -/
def lpcUtTimeUpdate (κ : ℝ) (Q : Matrix (Fin 4) (Fin 4) ℝ) (Δt : ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ :=
  let χ := lpcSigmaPoints κ est.1 est.2
  let γ : Fin 9 → EuclideanSpace ℝ (Fin 4) := fun i ↦ lpcStraightStep Δt (χ i)
  let μPred := ∑ i : Fin 9, utWeight κ i • γ i
  let SPred :=
    (∑ i : Fin 9, utWeight κ i •
      Matrix.of fun r c ↦ (γ i r - μPred r) * (γ i c - μPred c)) + Q
  (μPred, SPred)

/-- Definitional unfolding of `lpcUtTimeUpdate`. -/
theorem lpcUtTimeUpdate_def (κ : ℝ) (Q : Matrix (Fin 4) (Fin 4) ℝ) (Δt : ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    lpcUtTimeUpdate κ Q Δt est =
      let χ := lpcSigmaPoints κ est.1 est.2
      let γ : Fin 9 → EuclideanSpace ℝ (Fin 4) := fun i ↦ lpcStraightStep Δt (χ i)
      let μPred := ∑ i : Fin 9, utWeight κ i • γ i
      let SPred :=
        (∑ i : Fin 9, utWeight κ i •
          Matrix.of fun r c ↦ (γ i r - μPred r) * (γ i c - μPred c)) + Q
      (μPred, SPred) := by
  rfl

/-- Predicted mean component of `lpcUtTimeUpdate`. -/
@[simp]
theorem lpcUtTimeUpdate_fst (κ : ℝ) (Q : Matrix (Fin 4) (Fin 4) ℝ) (Δt : ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    (lpcUtTimeUpdate κ Q Δt est).1 =
      ∑ i : Fin 9, utWeight κ i • lpcStraightStep Δt (lpcSigmaPoints κ est.1 est.2 i) := by
  rfl

/-- Predicted covariance component of `lpcUtTimeUpdate`. -/
@[simp]
theorem lpcUtTimeUpdate_snd (κ : ℝ) (Q : Matrix (Fin 4) (Fin 4) ℝ) (Δt : ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    (lpcUtTimeUpdate κ Q Δt est).2 =
      (∑ i : Fin 9, utWeight κ i •
        Matrix.of fun r c ↦
          (lpcStraightStep Δt (lpcSigmaPoints κ est.1 est.2 i) r -
              (lpcUtTimeUpdate κ Q Δt est).1 r) *
            (lpcStraightStep Δt (lpcSigmaPoints κ est.1 est.2 i) c -
              (lpcUtTimeUpdate κ Q Δt est).1 c)) + Q := by
  rfl

/-- Bridge identifying `lpcUtTimeUpdate κ Q Δt est` with the canonical `PaperLib` UKF
predicted mean `weightedVecMean` and predicted covariance `ukfPredCov` of `ukfForecastPts`. -/
theorem lpcUtTimeUpdate_eq_ukfPred (κ : ℝ) (Q : Matrix (Fin 4) (Fin 4) ℝ) (Δt : ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    let xb := ukfForecastPts (fun x ↦ (lpcStraightStep Δt (WithLp.toLp 2 x)).ofLp)
      est.1.ofLp (Real.sqrt (4 + κ) • CFC.sqrt est.2)
    (lpcUtTimeUpdate κ Q Δt est).1.ofLp = weightedVecMean (ukfWeight (Fin 4) κ) xb ∧
      (lpcUtTimeUpdate κ Q Δt est).2 = ukfPredCov (ukfWeight (Fin 4) κ) xb Q := by
  have hxb :
      (fun s ↦ (lpcStraightStep Δt
        (lpcSigmaPoints κ est.1 est.2 ((finSigmaPointIdxEquiv 4).symm s))).ofLp) =
      ukfForecastPts (fun x ↦ (lpcStraightStep Δt (WithLp.toLp 2 x)).ofLp)
        est.1.ofLp (Real.sqrt (4 + κ) • CFC.sqrt est.2) := by
    funext s
    rw [ukfForecastPts_apply, ← ofLp_lpcSigmaPoints]
  constructor
  · simpa only [lpcUtTimeUpdate_fst, hxb] using
      ofLp_sum_utWeight_smul κ (fun i ↦ lpcStraightStep Δt (lpcSigmaPoints κ est.1 est.2 i))
  · rw [lpcUtTimeUpdate_snd, lpcUtTimeUpdate_fst, ukfPredCov_def,
      sum_utWeight_outer_eq_weightedSampleCov, hxb]

/-- At `Δt = 0`, `lpcUtTimeUpdate` recovers `(est.1, est.2 + Q)` whenever `0 ≤ κ` and `est.2` is
positive semidefinite. -/
theorem lpcUtTimeUpdate_zero {κ : ℝ} (hκ : 0 ≤ κ) (Q : Matrix (Fin 4) (Fin 4) ℝ)
    {est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ} (hS : est.2.PosSemidef) :
    lpcUtTimeUpdate κ Q 0 est = (est.1, est.2 + Q) := by
  have hκ4 : 0 < 4 + κ := by linarith
  have hfst : (lpcUtTimeUpdate κ Q 0 est).1 = est.1 := by
    simp only [lpcUtTimeUpdate_fst, lpcStraightStep_zero]
    exact sum_utWeight_smul_lpcSigmaPoints hκ4.ne' est.1 est.2
  ext r c
  · rw [hfst]
  · simp only [lpcUtTimeUpdate_snd, hfst, lpcStraightStep_zero]
    rw [sum_utWeight_outer_lpcSigmaPoints hκ4 est.1 hS]

private lemma posSemidef_utSampleCov {κ : ℝ} (hκ : 0 ≤ κ) (Δt : ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    (∑ i : Fin 9, utWeight κ i •
      Matrix.of fun r c ↦
        (lpcStraightStep Δt (lpcSigmaPoints κ est.1 est.2 i) r -
            (∑ j : Fin 9, utWeight κ j •
              lpcStraightStep Δt (lpcSigmaPoints κ est.1 est.2 j)) r) *
          (lpcStraightStep Δt (lpcSigmaPoints κ est.1 est.2 i) c -
            (∑ j : Fin 9, utWeight κ j •
              lpcStraightStep Δt (lpcSigmaPoints κ est.1 est.2 j)) c)).PosSemidef := by
  rw [sum_utWeight_outer_eq_weightedSampleCov]
  exact posSemidef_weightedSampleCov_self (ukfWeight_nonneg hκ (by simp; linarith)) _

/-- Positive semidefiniteness of the predicted covariance `(lpcUtTimeUpdate κ Q Δt est).2`
whenever `0 ≤ κ` and `Q.PosSemidef`. -/
theorem lpcUtTimeUpdate_posSemidef {κ : ℝ} (hκ : 0 ≤ κ) {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosSemidef) (Δt : ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    (lpcUtTimeUpdate κ Q Δt est).2.PosSemidef := by
  rw [lpcUtTimeUpdate_snd, lpcUtTimeUpdate_fst]
  exact (posSemidef_utSampleCov hκ Δt est).add hQ

/-- Strict positive definiteness of the predicted covariance `(lpcUtTimeUpdate κ Q Δt est).2`
whenever `0 ≤ κ` and `Q.PosDef`. -/
theorem lpcUtTimeUpdate_posDef {κ : ℝ} (hκ : 0 ≤ κ) {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosDef) (Δt : ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    (lpcUtTimeUpdate κ Q Δt est).2.PosDef := by
  rw [lpcUtTimeUpdate_snd, lpcUtTimeUpdate_fst]
  exact hQ.posSemidef_add (posSemidef_utSampleCov hκ Δt est)

/-- Linear bearing observation matrix `H = [1, 0, 0, 0] ∈ ℝ^{1 × 4}` extracting the bearing
coordinate `x 0 = β` in Log-Polar Coordinates. -/
def bearingObsMatrix : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Definitional unfolding of `bearingObsMatrix`. -/
theorem bearingObsMatrix_def :
    bearingObsMatrix = Matrix.of fun _ j ↦ if j = 0 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `bearingObsMatrix`. -/
@[simp]
theorem bearingObsMatrix_apply (i : Fin 1) (j : Fin 4) :
    bearingObsMatrix i j = if j = 0 then 1 else 0 := by
  rfl

/-- Applying `bearingObsMatrix` to a state vector extracts its bearing coordinate `x 0`. -/
@[simp]
theorem bearingObsMatrix_mulVec_zero (v : Fin 4 → ℝ) :
    (bearingObsMatrix *ᵥ v) 0 = v 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Scalar bearing innovation variance `(H P Hᵀ + R) 0 0 = P 0 0 + σz`. -/
theorem kalmanInnovCov_bearingObsMatrix_apply (σz : ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ) :
    ProbabilityTheory.kalmanInnovCov bearingObsMatrix (Matrix.of fun _ _ ↦ σz) P 0 0 =
      P 0 0 + σz := by
  simp [ProbabilityTheory.kalmanInnovCov_apply, Matrix.mul_apply]

/-- Explicit scalar formula for the bearing Kalman filter gain:
`K i 0 = P i 0 / (P 0 0 + σz)`. -/
theorem kalmanFilterGain_bearingObsMatrix_apply (σz : ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ)
    (i : Fin 4) :
    ProbabilityTheory.kalmanFilterGain bearingObsMatrix (Matrix.of fun _ _ ↦ σz) P i 0 =
      P i 0 / (P 0 0 + σz) := by
  have h1 : (bearingObsMatrix * P * bearingObsMatrixᵀ + Matrix.of fun _ _ ↦ σz) =
      Matrix.of fun (_ _ : Fin 1) ↦ P 0 0 + σz := by
    ext a b
    fin_cases a
    fin_cases b
    simp [Matrix.mul_apply]
  rw [ProbabilityTheory.kalmanFilterGain_apply, h1]
  simp [Matrix.mul_apply, div_eq_mul_inv]

/-- Concrete linear-Gaussian Kalman measurement update for scalar bearing observation `z` with
measurement noise variance `σz` in Log-Polar Coordinates, wired to `kalmanFilterGain` and
`kalmanMeasUpdateCov`. -/
def lpcBearingMeasUpdate (σz z : ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ :=
  let K := ProbabilityTheory.kalmanFilterGain bearingObsMatrix (Matrix.of fun _ _ ↦ σz) est.2
  (est.1 + WithLp.toLp 2 (fun i ↦ K i 0 * (z - est.1 0)),
    ProbabilityTheory.kalmanMeasUpdateCov bearingObsMatrix (Matrix.of fun _ _ ↦ σz) est.2)

/-- Definitional unfolding of `lpcBearingMeasUpdate`. -/
theorem lpcBearingMeasUpdate_def (σz z : ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    lpcBearingMeasUpdate σz z est =
      let K := ProbabilityTheory.kalmanFilterGain bearingObsMatrix (Matrix.of fun _ _ ↦ σz) est.2
      (est.1 + WithLp.toLp 2 (fun i ↦ K i 0 * (z - est.1 0)),
        ProbabilityTheory.kalmanMeasUpdateCov
          bearingObsMatrix (Matrix.of fun _ _ ↦ σz) est.2) := by
  rfl

/-- Posterior mean component of `lpcBearingMeasUpdate`. -/
@[simp]
theorem lpcBearingMeasUpdate_fst (σz z : ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    (lpcBearingMeasUpdate σz z est).1 =
      est.1 + WithLp.toLp 2 (fun i ↦
        ProbabilityTheory.kalmanFilterGain bearingObsMatrix
          (Matrix.of fun _ _ ↦ σz) est.2 i 0 * (z - est.1 0)) := by
  rfl

/-- Posterior covariance component of `lpcBearingMeasUpdate`. -/
@[simp]
theorem lpcBearingMeasUpdate_snd (σz z : ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    (lpcBearingMeasUpdate σz z est).2 =
      ProbabilityTheory.kalmanMeasUpdateCov bearingObsMatrix (Matrix.of fun _ _ ↦ σz) est.2 := by
  rfl

/-- Single-pass UKF measurement bridge: when `0 < 4 + κ` and `est.2.PosSemidef`,
`lpcBearingMeasUpdate σz z est` coincides with `ukfAnalysisState` and `ukfAnalysisCov` over
`ukfSigmaPoint est.1.ofLp (√(4 + κ) • CFC.sqrt est.2)` and `ukfObsPts` for `bearingObsMatrix`. -/
theorem lpcBearingMeasUpdate_eq_ukfAnalysis {κ : ℝ} (hκ : 0 < 4 + κ) (σz z : ℝ)
    {est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ} (hS : est.2.PosSemidef) :
    let Xa := Real.sqrt (4 + κ) • CFC.sqrt est.2
    let xb := ukfSigmaPoint est.1.ofLp Xa
    let yb := ukfObsPts (fun x ↦ bearingObsMatrix *ᵥ x) xb
    let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ σz
    (lpcBearingMeasUpdate σz z est).1.ofLp =
        ukfAnalysisState (ukfWeight (Fin 4) κ) xb yb R (fun _ ↦ z) ∧
      (lpcBearingMeasUpdate σz z est).2 =
        ukfAnalysisCov (ukfWeight (Fin 4) κ) xb yb 0 R := by
  have hκ4 : (Fintype.card (Fin 4) : ℝ) + κ ≠ 0 := by simpa using hκ.ne'
  have hXa := isLeftSqrt_lpcSpread hκ.le hS
  have hxb : ukfSigmaPoint est.1.ofLp (Real.sqrt (4 + κ) • CFC.sqrt est.2) =
      ukfForecastPts (fun x ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ x + 0)
        est.1.ofLp (Real.sqrt (4 + κ) • CFC.sqrt est.2) := by
    funext s
    simp
  have hyb : (fun x ↦ bearingObsMatrix *ᵥ x) = fun x ↦ bearingObsMatrix *ᵥ x + 0 := by
    funext x
    simp
  have hstate := ukfAnalysisState_affine hκ4 (1 : Matrix (Fin 4) (Fin 4) ℝ) 0
    bearingObsMatrix 0 est.1.ofLp hXa (Matrix.of fun _ _ ↦ σz) (fun _ ↦ z)
  have hcov := ukfAnalysisCov_affine hκ4 (1 : Matrix (Fin 4) (Fin 4) ℝ) 0
    bearingObsMatrix 0 est.1.ofLp hXa 0 (Matrix.of fun _ _ ↦ σz)
  dsimp only
  rw [hxb, hyb, hstate, hcov]
  constructor
  · ext i
    simp only [lpcBearingMeasUpdate_fst, PiLp.add_apply, Matrix.one_mulVec, add_zero,
      Pi.add_apply, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
      Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton]
    simp only [Pi.sub_apply, bearingObsMatrix_mulVec_zero]
  · simp

/-- Two-stage redrawn affine UKF bridge: for any affine transition `(F, d)`, positive
semidefinite prior covariance `est.2` and process noise `Q`, and `0 < 4 + κ`, applying
`lpcBearingMeasUpdate σz z` to the affine forecast `(F *ᵥ est.1 + d, F * est.2 * Fᵀ + Q)`
coincides with the redrawn-sigma-point `ukfAnalysisState` and `ukfAnalysisCov`. -/
theorem lpcBearingMeasUpdate_redrawn_affine {κ : ℝ} (hκ : 0 < 4 + κ)
    (F : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℝ) {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosSemidef) (σz z : ℝ)
    {est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ} (hS : est.2.PosSemidef) :
    let w := ukfWeight (Fin 4) κ
    let Xa := Real.sqrt (4 + κ) • CFC.sqrt est.2
    let xb := ukfForecastPts (fun x ↦ F *ᵥ x + d) est.1.ofLp Xa
    let Xpred := Real.sqrt (4 + κ) • CFC.sqrt (ukfPredCov w xb Q)
    let xbPred := ukfSigmaPoint (weightedVecMean w xb) Xpred
    let yb := ukfObsPts (fun x ↦ bearingObsMatrix *ᵥ x) xbPred
    let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ σz
    let estPred := (WithLp.toLp 2 (F *ᵥ est.1.ofLp + d), F * est.2 * Fᵀ + Q)
    (lpcBearingMeasUpdate σz z estPred).1.ofLp =
        ukfAnalysisState w xbPred yb R (fun _ ↦ z) ∧
      (lpcBearingMeasUpdate σz z estPred).2 = ukfAnalysisCov w xbPred yb 0 R := by
  have hκ4 : (Fintype.card (Fin 4) : ℝ) + κ ≠ 0 := by simpa using hκ.ne'
  have hXa := isLeftSqrt_lpcSpread hκ.le hS
  have hPpred_eq : ukfPredCov (ukfWeight (Fin 4) κ)
        (ukfForecastPts (fun x ↦ F *ᵥ x + d) est.1.ofLp
          (Real.sqrt (4 + κ) • CFC.sqrt est.2)) Q =
      F * est.2 * Fᵀ + Q :=
    ukfPredCov_affine hκ4 F d est.1.ofLp hXa Q
  have hPpred_psd : (ukfPredCov (ukfWeight (Fin 4) κ)
      (ukfForecastPts (fun x ↦ F *ᵥ x + d) est.1.ofLp
        (Real.sqrt (4 + κ) • CFC.sqrt est.2)) Q).PosSemidef := by
    rw [hPpred_eq]
    exact Matrix.PosSemidef.add
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS.mul_mul_conjTranspose_same F) hQ
  have hXpred := isLeftSqrt_lpcSpread hκ.le hPpred_psd
  have hyb : (fun x ↦ bearingObsMatrix *ᵥ x) = fun x ↦ bearingObsMatrix *ᵥ x + 0 := by
    funext x
    simp
  have hstate := ukfAnalysisState_redrawn_affine hκ4 F d bearingObsMatrix 0 est.1.ofLp
    hXa hXpred (Matrix.of fun _ _ ↦ σz) (fun _ ↦ z)
  have hcov := ukfAnalysisCov_redrawn_affine hκ4 F d bearingObsMatrix 0 est.1.ofLp
    hXa hXpred (Matrix.of fun _ _ ↦ σz)
  dsimp only
  rw [hyb, hstate, hcov]
  constructor
  · ext i
    simp only [lpcBearingMeasUpdate_fst, PiLp.add_apply, Pi.add_apply, Matrix.mulVec,
      dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      add_zero]
    simp only [Pi.sub_apply, bearingObsMatrix_mulVec_zero]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  · rfl

/-- At zero step duration `Δt = 0`, the composed concrete prediction-and-measurement update
`lpcBearingMeasUpdate σz z (lpcUtTimeUpdate κ Q 0 est)` coincides with the two-stage redrawn
UKF analysis `(ukfAnalysisState, ukfAnalysisCov)`. -/
theorem lpcBearingMeasUpdate_lpcUtTimeUpdate_zero_eq_ukfAnalysis_redrawn {κ : ℝ}
    (hκ : 0 ≤ κ) {Q : Matrix (Fin 4) (Fin 4) ℝ} (hQ : Q.PosSemidef) (σz z : ℝ)
    {est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ} (hS : est.2.PosSemidef) :
    let w := ukfWeight (Fin 4) κ
    let Xa := Real.sqrt (4 + κ) • CFC.sqrt est.2
    let xb := ukfForecastPts (fun x ↦ (lpcStraightStep 0 (WithLp.toLp 2 x)).ofLp)
      est.1.ofLp Xa
    let Xpred := Real.sqrt (4 + κ) • CFC.sqrt (ukfPredCov w xb Q)
    let xbPred := ukfSigmaPoint (weightedVecMean w xb) Xpred
    let yb := ukfObsPts (fun x ↦ bearingObsMatrix *ᵥ x) xbPred
    let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ σz
    (lpcBearingMeasUpdate σz z (lpcUtTimeUpdate κ Q 0 est)).1.ofLp =
        ukfAnalysisState w xbPred yb R (fun _ ↦ z) ∧
      (lpcBearingMeasUpdate σz z (lpcUtTimeUpdate κ Q 0 est)).2 =
        ukfAnalysisCov w xbPred yb 0 R := by
  have hκ4 : 0 < 4 + κ := by linarith
  have hstep : (fun x : Fin 4 → ℝ ↦ (lpcStraightStep 0 (WithLp.toLp 2 x)).ofLp) =
      fun x ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ x + 0 := by
    funext x
    rw [lpcStraightStep_zero]
    simp
  have hpred : (WithLp.toLp 2 ((1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ est.1.ofLp + 0),
      1 * est.2 * (1 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ + Q) = (est.1, est.2 + Q) := by
    ext r c <;> simp
  dsimp only
  rw [hstep, lpcUtTimeUpdate_zero hκ Q hS, ← hpred]
  exact lpcBearingMeasUpdate_redrawn_affine hκ4 1 0 hQ σz z hS

/-- At zero bearing innovation `z = est.1 0`, `lpcBearingMeasUpdate` leaves the state mean
unchanged. -/
theorem lpcBearingMeasUpdate_zero_innov (σz : ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    (lpcBearingMeasUpdate σz (est.1 0) est).1 = est.1 := by
  ext i
  simp

private lemma posDef_fin1_const {σz : ℝ} (hσz : 0 < σz) :
    (Matrix.of fun (_ _ : Fin 1) ↦ σz).PosDef := by
  have hsymm : (Matrix.of fun (_ _ : Fin 1) ↦ σz).IsHermitian := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
  have heq : v ⬝ᵥ ((Matrix.of fun (_ _ : Fin 1) ↦ σz) *ᵥ v) = σz * v 0 ^ 2 := by
    simp [dotProduct, Matrix.mulVec]
    ring
  rw [star_trivial, heq]
  positivity

/-- Positive-semidefiniteness preservation of `lpcBearingMeasUpdate` for `est.2.PosSemidef` and
`0 < σz`. -/
theorem lpcBearingMeasUpdate_posSemidef {σz : ℝ} (z : ℝ)
    {est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ}
    (hS : est.2.PosSemidef) (hσz : 0 < σz) :
    (lpcBearingMeasUpdate σz z est).2.PosSemidef :=
  ProbabilityTheory.posSemidef_kalmanMeasUpdateCov bearingObsMatrix hS (posDef_fin1_const hσz)

/-- Strict positive-definiteness preservation of `lpcBearingMeasUpdate` for `est.2.PosDef` and
`0 < σz`. -/
theorem lpcBearingMeasUpdate_posDef {σz : ℝ} (z : ℝ)
    {est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ}
    (hS : est.2.PosDef) (hσz : 0 < σz) :
    (lpcBearingMeasUpdate σz z est).2.PosDef :=
  ProbabilityTheory.posDef_kalmanMeasUpdateCov_of_posDef bearingObsMatrix hS
    (posDef_fin1_const hσz)

/-- Concrete single-step `CFE-UKF` operator in Log-Polar Coordinates combining the `9`-point
unscented-transform straight-leg predictor `lpcUtTimeUpdate κ Q`, the closed-form moment-matching
turn update `cfeTurnUpdate`, and the bearing Kalman update `lpcBearingMeasUpdate σz z`. -/
def cfeUkfConcreteStep (κ : ℝ) (Q : Matrix (Fin 4) (Fin 4) ℝ) (σz ε : ℝ)
    (m : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) (z : ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ :=
  cfeUkfStep (lpcUtTimeUpdate κ Q) (lpcBearingMeasUpdate σz z) ε m est

/-- Definitional unfolding of `cfeUkfConcreteStep`. -/
theorem cfeUkfConcreteStep_def (κ : ℝ) (Q : Matrix (Fin 4) (Fin 4) ℝ) (σz ε : ℝ)
    (m : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) (z : ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    cfeUkfConcreteStep κ Q σz ε m z est =
      cfeUkfStep (lpcUtTimeUpdate κ Q) (lpcBearingMeasUpdate σz z) ε m est := by
  rfl

/-- Non-turn branch of `cfeUkfConcreteStep` when `‖Δv‖ < ε`. -/
theorem cfeUkfConcreteStep_no_turn (κ : ℝ) (Q : Matrix (Fin 4) (Fin 4) ℝ) (σz : ℝ) {ε : ℝ}
    {m : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ} (h : ‖m.2.1‖ < ε) (z : ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    cfeUkfConcreteStep κ Q σz ε m z est =
      lpcBearingMeasUpdate σz z (lpcUtTimeUpdate κ Q m.2.2 est) :=
  cfeUkfStep_no_turn (lpcUtTimeUpdate κ Q) (lpcBearingMeasUpdate σz z) h est

/-- Turn branch of `cfeUkfConcreteStep` when `0 < ε` and `ε ≤ ‖Δv‖`. -/
theorem cfeUkfConcreteStep_turn (κ : ℝ) (Q : Matrix (Fin 4) (Fin 4) ℝ) (σz : ℝ) {ε : ℝ}
    (hε : 0 < ε) {m : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ} (h : ε ≤ ‖m.2.1‖)
    (z : ℝ) (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    cfeUkfConcreteStep κ Q σz ε m z est =
      lpcBearingMeasUpdate σz z (lpcUtTimeUpdate κ Q (splitManoeuvreDeltaT3 m.1 m.2.1)
        (cfeTurnUpdate m.2.1
          (lpcUtTimeUpdate κ Q (splitManoeuvreDeltaT1 m.1 m.2.1 m.2.2) est))) :=
  cfeUkfStep_turn (lpcUtTimeUpdate κ Q) (lpcBearingMeasUpdate σz z) hε h est

/-- Two-step boundary specialization of `cfeUkfConcreteStep` with `Q = 0` when the instant turn
occurs at the start of the step (`Δt₁ = 0`, `Δt₃ = Δt`). -/
theorem cfeUkfConcreteStep_turn_at_start {κ : ℝ} (hκ : 0 ≤ κ) (σz : ℝ) {ε : ℝ}
    (hε : 0 < ε) {m : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : ε ≤ ‖m.2.1‖) (ht1 : splitManoeuvreDeltaT1 m.1 m.2.1 m.2.2 = 0) (z : ℝ)
    {est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ} (hS : est.2.PosSemidef) :
    cfeUkfConcreteStep κ 0 σz ε m z est =
      lpcBearingMeasUpdate σz z (lpcUtTimeUpdate κ 0 m.2.2 (cfeTurnUpdate m.2.1 est)) := by
  have h0 : lpcUtTimeUpdate κ 0 0 est = est := by
    rw [lpcUtTimeUpdate_zero hκ 0 hS, add_zero]
  exact cfeUkfStep_turn_at_start (lpcUtTimeUpdate κ 0) (lpcBearingMeasUpdate σz z)
    hε h ht1 h0

/-- Two-step boundary specialization of `cfeUkfConcreteStep` with `Q = 0` when the instant turn
occurs at the end of the step (`Δt₁ = Δt`, `Δt₃ = 0`). -/
theorem cfeUkfConcreteStep_turn_at_end {κ : ℝ} (hκ : 0 ≤ κ) (σz : ℝ) {ε : ℝ}
    (hε : 0 < ε) {m : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : ε ≤ ‖m.2.1‖) (ht3 : splitManoeuvreDeltaT3 m.1 m.2.1 = 0) (z : ℝ)
    (est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    cfeUkfConcreteStep κ 0 σz ε m z est =
      lpcBearingMeasUpdate σz z (cfeTurnUpdate m.2.1 (lpcUtTimeUpdate κ 0 m.2.2 est)) := by
  have hS_post : (cfeTurnUpdate m.2.1 (lpcUtTimeUpdate κ 0 m.2.2 est)).2.PosSemidef :=
    cfeTurnUpdate_posSemidef m.2.1
      (lpcUtTimeUpdate_posSemidef hκ Matrix.PosSemidef.zero m.2.2 est)
  have h0 : lpcUtTimeUpdate κ 0 0 (cfeTurnUpdate m.2.1 (lpcUtTimeUpdate κ 0 m.2.2 est)) =
      cfeTurnUpdate m.2.1 (lpcUtTimeUpdate κ 0 m.2.2 est) := by
    rw [lpcUtTimeUpdate_zero hκ 0 hS_post, add_zero]
  exact cfeUkfStep_turn_at_end (lpcUtTimeUpdate κ 0) (lpcBearingMeasUpdate σz z)
    hε h ht3 est h0

/-- Callback-free positive-semidefiniteness invariant for `cfeUkfConcreteStep`. -/
theorem cfeUkfConcreteStep_posSemidef {κ : ℝ} (hκ : 0 ≤ κ) {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosSemidef) {σz : ℝ} (hσz : 0 < σz) (ε : ℝ)
    (m : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) (z : ℝ)
    {est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ} (hest : est.2.PosSemidef) :
    (cfeUkfConcreteStep κ Q σz ε m z est).2.PosSemidef :=
  cfeUkfStep_posSemidef (lpcUtTimeUpdate κ Q) (lpcBearingMeasUpdate σz z)
    (fun dt e _ ↦ lpcUtTimeUpdate_posSemidef hκ hQ dt e)
    (fun _ he ↦ lpcBearingMeasUpdate_posSemidef z he hσz)
    ε m hest

/-- Callback-free strict positive-definiteness invariant for `cfeUkfConcreteStep`. -/
theorem cfeUkfConcreteStep_posDef {κ : ℝ} (hκ : 0 ≤ κ) {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosDef) {σz : ℝ} (hσz : 0 < σz) (ε : ℝ)
    (m : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) (z : ℝ)
    {est : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ} (hest : est.2.PosDef) :
    (cfeUkfConcreteStep κ Q σz ε m z est).2.PosDef :=
  cfeUkfStep_posDef (lpcUtTimeUpdate κ Q) (lpcBearingMeasUpdate σz z)
    (fun dt e _ ↦ lpcUtTimeUpdate_posDef hκ hQ dt e)
    (fun _ he ↦ lpcBearingMeasUpdate_posDef z he hσz)
    ε m hest

/-- Concrete finite-horizon `CFE-UKF` trajectory in Log-Polar Coordinates over a sequence of
manoeuvres paired with scalar bearing observations `z : ℝ`. -/
def cfeUkfConcreteRun (κ : ℝ) (Q : Matrix (Fin 4) (Fin 4) ℝ) (σz ε : ℝ)
    (steps : List ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ))
    (est₀ : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ :=
  cfeUkfRun (lpcUtTimeUpdate κ Q) (lpcBearingMeasUpdate σz) ε steps est₀

/-- Definitional unfolding of `cfeUkfConcreteRun`. -/
theorem cfeUkfConcreteRun_def (κ : ℝ) (Q : Matrix (Fin 4) (Fin 4) ℝ) (σz ε : ℝ)
    (steps : List ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ))
    (est₀ : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    cfeUkfConcreteRun κ Q σz ε steps est₀ =
      cfeUkfRun (lpcUtTimeUpdate κ Q) (lpcBearingMeasUpdate σz) ε steps est₀ := by
  rfl

/-- Empty-trajectory base case of `cfeUkfConcreteRun`. -/
@[simp]
theorem cfeUkfConcreteRun_nil (κ : ℝ) (Q : Matrix (Fin 4) (Fin 4) ℝ) (σz ε : ℝ)
    (est₀ : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    cfeUkfConcreteRun κ Q σz ε [] est₀ = est₀ := by
  rw [cfeUkfConcreteRun_def, cfeUkfRun_nil]

/-- One-step recursion rule for `cfeUkfConcreteRun`. -/
@[simp]
theorem cfeUkfConcreteRun_cons (κ : ℝ) (Q : Matrix (Fin 4) (Fin 4) ℝ) (σz ε : ℝ)
    (step : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ)
    (steps : List ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ))
    (est₀ : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ) :
    cfeUkfConcreteRun κ Q σz ε (step :: steps) est₀ =
      cfeUkfConcreteRun κ Q σz ε steps
        (cfeUkfConcreteStep κ Q σz ε step.1 step.2 est₀) := by
  simp only [cfeUkfConcreteRun_def, cfeUkfConcreteStep_def, cfeUkfRun_cons]

/-- Callback-free positive-semidefiniteness invariant along a finite-step `cfeUkfConcreteRun`. -/
theorem cfeUkfConcreteRun_posSemidef {κ : ℝ} (hκ : 0 ≤ κ) {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosSemidef) {σz : ℝ} (hσz : 0 < σz) (ε : ℝ)
    (steps : List ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ))
    {est₀ : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ} (hest₀ : est₀.2.PosSemidef) :
    (cfeUkfConcreteRun κ Q σz ε steps est₀).2.PosSemidef :=
  cfeUkfRun_posSemidef (lpcUtTimeUpdate κ Q) (lpcBearingMeasUpdate σz)
    (fun dt e _ ↦ lpcUtTimeUpdate_posSemidef hκ hQ dt e)
    (fun z _ he ↦ lpcBearingMeasUpdate_posSemidef z he hσz)
    ε steps hest₀

/-- Callback-free strict positive-definiteness invariant along a finite-step
`cfeUkfConcreteRun`. -/
theorem cfeUkfConcreteRun_posDef {κ : ℝ} (hκ : 0 ≤ κ) {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosDef) {σz : ℝ} (hσz : 0 < σz) (ε : ℝ)
    (steps : List ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ))
    {est₀ : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ} (hest₀ : est₀.2.PosDef) :
    (cfeUkfConcreteRun κ Q σz ε steps est₀).2.PosDef :=
  cfeUkfRun_posDef (lpcUtTimeUpdate κ Q) (lpcBearingMeasUpdate σz)
    (fun dt e _ ↦ lpcUtTimeUpdate_posDef hκ hQ dt e)
    (fun z _ he ↦ lpcBearingMeasUpdate_posDef z he hσz)
    ε steps hest₀

end ConcreteCfeUkf

end Papers.arxiv_2406_19599
