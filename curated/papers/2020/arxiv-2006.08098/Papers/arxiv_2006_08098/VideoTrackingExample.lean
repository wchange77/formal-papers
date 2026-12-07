module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niladri Das, Raktim Bhattacharya, "Utility
   and Privacy in Object Tracking from Video Stream using Kalman Filter", arXiv:2006.08098 (v1),
   https://arxiv.org/abs/2006.08098. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_08098.PrivacyTheorem
public import Papers.arxiv_2006_08098.ProblemSetup
public import Papers.arxiv_2006_08098.UtilityTheorem

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Synthetic Video-Tracking Example, Homography Conversion, and Non-Vacuity Witnesses

Formalizes the Kalman estimation error dynamics from Section II and the synthetic 4-state,
2-output video-tracking numerical example from Section V of Das & Bhattacharya
(`arXiv:2006.08098v1`) under standard Lean axioms:

1. **Kalman estimation error recursions**: `kalmanPostError_eq` and `kalmanPriorError_succ_eq`
   express the posterior and one-step-ahead prior state estimation errors for `ltiState` and
   `ltiOutput` in terms of the closed-loop Kalman gain and process/measurement noise vectors.
2. **Pixel-to-spatial homography and privacy region**: `pixelToSpatialHomography`,
   `pixelToSpatialAffine`, `pixelToSpatialCov`, `isUnit_pixelToSpatialHomography`,
   `pixelToSpatialCov_le_iff`, and `pixelPrivacyRegion` model the affine coordinate map between
   pixel and spatial frames, induced covariance transformation, Loewner order preservation, and
   rectangular privacy zone.
3. **Synthetic 4-state tracking system and closed-form noiseless DARE**:
   `pixelTrackF`, `pixelTrackH`, `pixelTrackQ`, `decoupledTrackMatrix`, `posDef_pixelTrackQ`,
   `isObservable_pixelTrack`, `isDetectable_pixelTrack`, `isControllable_pixelTrack`,
   `isStabilizable_pixelTrack`, `existsUnique_steadyCov_pixelTrack`, `pixelTrackNoiselessCov`,
   `isStabilizingNoiselessKalmanDARE_pixelTrackNoiselessCov`, and `posDef_pixelTrackNoiselessCov`.
4. **Joint non-vacuity witnesses for utility and privacy**:
   `section5_1_utility_tracking_witness` and `section5_2_privacy_tracking_witness` instantiate the
   utility and privacy LMI and covariance feasibility predicates on the 4-state video-tracking
   system and verify all covariance bounds in exact arithmetic.

## Main declarations

- `Papers.arxiv_2006_08098.kalmanPostError_eq`
- `Papers.arxiv_2006_08098.kalmanPriorError_succ_eq`
- `Papers.arxiv_2006_08098.pixelToSpatialHomography`
- `Papers.arxiv_2006_08098.pixelToSpatialAffine`
- `Papers.arxiv_2006_08098.pixelToSpatialCov`
- `Papers.arxiv_2006_08098.isUnit_pixelToSpatialHomography`
- `Papers.arxiv_2006_08098.pixelToSpatialCov_le_iff`
- `Papers.arxiv_2006_08098.pixelPrivacyRegion`
- `Papers.arxiv_2006_08098.pixelTrackF`
- `Papers.arxiv_2006_08098.pixelTrackH`
- `Papers.arxiv_2006_08098.pixelTrackQ`
- `Papers.arxiv_2006_08098.decoupledTrackMatrix`
- `Papers.arxiv_2006_08098.posDef_pixelTrackQ`
- `Papers.arxiv_2006_08098.isObservable_pixelTrack`
- `Papers.arxiv_2006_08098.isDetectable_pixelTrack`
- `Papers.arxiv_2006_08098.isControllable_pixelTrack`
- `Papers.arxiv_2006_08098.isStabilizable_pixelTrack`
- `Papers.arxiv_2006_08098.existsUnique_steadyCov_pixelTrack`
- `Papers.arxiv_2006_08098.pixelTrackNoiselessCov`
- `Papers.arxiv_2006_08098.isStabilizingNoiselessKalmanDARE_pixelTrackNoiselessCov`
- `Papers.arxiv_2006_08098.posDef_pixelTrackNoiselessCov`
- `Papers.arxiv_2006_08098.section5_1_utility_tracking_witness`
- `Papers.arxiv_2006_08098.section5_2_privacy_tracking_witness`

## Source correspondence

- Source preprint `arXiv:2006.08098v1` (`conference_101719.tex`):
  - Section II, Eqs. (1a)–(1b): `kalmanPostError_eq`, `kalmanPriorError_succ_eq`.
  - Section V, Eqs. (11)–(12):
    `pixelToSpatialHomography`, `pixelToSpatialAffine`, `pixelToSpatialCov`,
    `isUnit_pixelToSpatialHomography`, `pixelToSpatialCov_le_iff`, `pixelPrivacyRegion`,
    `pixelTrackF`, `pixelTrackH`, `pixelTrackQ`, `posDef_pixelTrackQ`, `isObservable_pixelTrack`,
    `isDetectable_pixelTrack`, `isControllable_pixelTrack`, `isStabilizable_pixelTrack`,
    `existsUnique_steadyCov_pixelTrack`, `pixelTrackNoiselessCov`,
    `isStabilizingNoiselessKalmanDARE_pixelTrackNoiselessCov`, `posDef_pixelTrackNoiselessCov`.
  - Subsections V-A and V-B (Figs. 4 and 5):
    `section5_1_utility_tracking_witness`, `section5_2_privacy_tracking_witness`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix MatrixOrder

namespace Papers.arxiv_2006_08098

section PrivateHelpers

private lemma posSemidef_mul_mul_transpose {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℝ) {S : Matrix n n ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.mul_mul_conjTranspose_same M

private lemma posDef_mul_mul_transpose_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A M : Matrix n n ℝ} (hA : IsUnit A) (hM : M.PosDef) : (A * M * Aᵀ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hM.1.eq, Matrix.mul_assoc]
  · have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
    have hAT_det : IsUnit Aᵀ.det := by
      rw [Matrix.det_transpose]
      exact hA_det
    have hAx_ne : Aᵀ *ᵥ x ≠ 0 := by
      intro h0
      have hx0 : x = 0 := by
        calc x = (Aᵀ)⁻¹ *ᵥ (Aᵀ *ᵥ x) := by
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Aᵀ hAT_det, Matrix.one_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      exact hx hx0
    have hquad : star x ⬝ᵥ ((A * M * Aᵀ) *ᵥ x) =
        star (Aᵀ *ᵥ x) ⬝ᵥ (M *ᵥ (Aᵀ *ᵥ x)) := by
      simp only [star_trivial]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec x A (M *ᵥ (Aᵀ *ᵥ x)), ← Matrix.mulVec_transpose]
    rw [hquad]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hAx_ne

private lemma inv_diagonal_fin_two {d : ℝ} (hd : d ≠ 0) :
    (Matrix.diagonal ![d, d])⁻¹ = Matrix.diagonal ![d⁻¹, d⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_inv_cancel₀ hd]

end PrivateHelpers

section KalmanErrorRecursions

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- **Posterior Kalman estimation error recursion**: for the linear state trajectory
`x = ltiState F x₀ w` and noisy observations `y = ltiOutput H x v`, the posterior estimation error
`x_{k+1} - \mu_{k+1}^+` equals `(I - K_{k+1} H)(x_{k+1} - \mu_k^-) - K_{k+1} v_{k+1}`. -/
theorem kalmanPostError_eq (F : Matrix n n ℝ) (H : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (R : Matrix p p ℝ) (x₀ mu₀ : n → ℝ) (Sigma₀ : Matrix n n ℝ)
    (w : ℕ → n → ℝ) (v : ℕ → p → ℝ) (k : ℕ) :
    ltiState F x₀ w (k + 1) -
        kalmanPostMeanSeq F H Q R mu₀ Sigma₀ (ltiOutput H (ltiState F x₀ w) v) (k + 1) =
      (1 - Matrix.kalmanGain H (kalmanPriorCovSeq F H Q R Sigma₀ (k + 1)) R * H) *ᵥ
          (ltiState F x₀ w (k + 1) -
            kalmanPriorMeanSeq F H Q R mu₀ Sigma₀ (ltiOutput H (ltiState F x₀ w) v) k) -
        Matrix.kalmanGain H (kalmanPriorCovSeq F H Q R Sigma₀ (k + 1)) R *ᵥ v (k + 1) := by
  have hpost :
      kalmanPostMeanSeq F H Q R mu₀ Sigma₀ (ltiOutput H (ltiState F x₀ w) v) (k + 1) =
        kalmanPriorMeanSeq F H Q R mu₀ Sigma₀ (ltiOutput H (ltiState F x₀ w) v) k +
          (Matrix.kalmanGain H (kalmanPriorCovSeq F H Q R Sigma₀ (k + 1)) R * H) *ᵥ
            (ltiState F x₀ w (k + 1) -
              kalmanPriorMeanSeq F H Q R mu₀ Sigma₀ (ltiOutput H (ltiState F x₀ w) v) k) +
          Matrix.kalmanGain H (kalmanPriorCovSeq F H Q R Sigma₀ (k + 1)) R *ᵥ v (k + 1) := by
    rw [kalmanPostMeanSeq_succ, kalmanPostMean_def, ← kalmanPriorMeanSeq_def, ltiOutput_def]
    have hy :
        H *ᵥ ltiState F x₀ w (k + 1) + v (k + 1) -
          H *ᵥ kalmanPriorMeanSeq F H Q R mu₀ Sigma₀
            (ltiOutput H (ltiState F x₀ w) v) k =
        H *ᵥ (ltiState F x₀ w (k + 1) -
          kalmanPriorMeanSeq F H Q R mu₀ Sigma₀ (ltiOutput H (ltiState F x₀ w) v) k) +
          v (k + 1) := by
      rw [Matrix.mulVec_sub]
      abel
    rw [hy, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← add_assoc]
    rfl
  rw [hpost, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

/-- **One-step-ahead prior Kalman estimation error recursion**: for `x = ltiState F x₀ w` and
`y = ltiOutput H x v`, the prior estimation error `x_{k+2} - \mu_{k+1}^-` evolves as
`(F - F K_{k+1} H)(x_{k+1} - \mu_k^-) - F K_{k+1} v_{k+1} + w_{k+1}`. -/
theorem kalmanPriorError_succ_eq (F : Matrix n n ℝ) (H : Matrix p n ℝ) (Q : Matrix n n ℝ)
    (R : Matrix p p ℝ) (x₀ mu₀ : n → ℝ) (Sigma₀ : Matrix n n ℝ)
    (w : ℕ → n → ℝ) (v : ℕ → p → ℝ) (k : ℕ) :
    ltiState F x₀ w (k + 2) -
        kalmanPriorMeanSeq F H Q R mu₀ Sigma₀ (ltiOutput H (ltiState F x₀ w) v) (k + 1) =
      (F - F * Matrix.kalmanGain H (kalmanPriorCovSeq F H Q R Sigma₀ (k + 1)) R * H) *ᵥ
          (ltiState F x₀ w (k + 1) -
            kalmanPriorMeanSeq F H Q R mu₀ Sigma₀ (ltiOutput H (ltiState F x₀ w) v) k) -
        (F * Matrix.kalmanGain H (kalmanPriorCovSeq F H Q R Sigma₀ (k + 1)) R) *ᵥ v (k + 1) +
        w (k + 1) := by
  have hprior :
      kalmanPriorMeanSeq F H Q R mu₀ Sigma₀ (ltiOutput H (ltiState F x₀ w) v) (k + 1) =
        F *ᵥ kalmanPostMeanSeq F H Q R mu₀ Sigma₀ (ltiOutput H (ltiState F x₀ w) v) (k + 1) :=
    rfl
  have hdiff :
      ltiState F x₀ w (k + 2) -
          kalmanPriorMeanSeq F H Q R mu₀ Sigma₀ (ltiOutput H (ltiState F x₀ w) v) (k + 1) =
        F *ᵥ (ltiState F x₀ w (k + 1) -
          kalmanPostMeanSeq F H Q R mu₀ Sigma₀ (ltiOutput H (ltiState F x₀ w) v) (k + 1)) +
          w (k + 1) := by
    rw [ltiState_succ, hprior, Matrix.mulVec_sub]
    abel
  rw [hdiff, kalmanPostError_eq F H Q R x₀ mu₀ Sigma₀ w v k, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hF :
      F * (1 - Matrix.kalmanGain H (kalmanPriorCovSeq F H Q R Sigma₀ (k + 1)) R * H) =
        F - F * Matrix.kalmanGain H (kalmanPriorCovSeq F H Q R Sigma₀ (k + 1)) R * H := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  rw [hF]

end KalmanErrorRecursions

section PixelToSpatialHomography

/-- Linear homography matrix `U` mapping spatial coordinates `\mathbf{x}` to pixel coordinates
`\mathbf{x}^p = U \mathbf{x} + [n_r / 2, n_c / 2]^\top` for an `n_r \times n_c` image frame. -/
noncomputable def pixelToSpatialHomography (nr nc : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else nr / 4) else (if j = 0 then -nc / 4 else 0)

/-- Definitional formula for `pixelToSpatialHomography`. -/
theorem pixelToSpatialHomography_def (nr nc : ℝ) :
    pixelToSpatialHomography nr nc =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 0 else nr / 4) else (if j = 0 then -nc / 4 else 0) :=
  rfl

/-- Entrywise evaluation of `pixelToSpatialHomography`. -/
@[simp, grind =]
lemma pixelToSpatialHomography_apply (nr nc : ℝ) (i j : Fin 2) :
    pixelToSpatialHomography nr nc i j =
      if i = 0 then (if j = 0 then 0 else nr / 4) else (if j = 0 then -nc / 4 else 0) :=
  rfl

/-- Affine homography mapping spatial coordinates `x` to pixel coordinates
`pixelToSpatialHomography nr nc *ᵥ x + ![nr / 2, nc / 2]`. -/
noncomputable def pixelToSpatialAffine (nr nc : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  pixelToSpatialHomography nr nc *ᵥ x + ![nr / 2, nc / 2]

/-- Definitional formula for `pixelToSpatialAffine`. -/
theorem pixelToSpatialAffine_def (nr nc : ℝ) (x : Fin 2 → ℝ) :
    pixelToSpatialAffine nr nc x = pixelToSpatialHomography nr nc *ᵥ x + ![nr / 2, nc / 2] :=
  rfl

/-- Coordinatewise evaluation of `pixelToSpatialAffine`. -/
@[simp, grind =]
lemma pixelToSpatialAffine_apply (nr nc : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    pixelToSpatialAffine nr nc x i =
      (pixelToSpatialHomography nr nc *ᵥ x + ![nr / 2, nc / 2]) i :=
  rfl

/-- Induced covariance transformation
`\Sigma_{\mathbf{x}^p\mathbf{x}^p} = U \Sigma_{\mathbf{x}\mathbf{x}} U^\top` under a
`2 \times 2` homography matrix `U`. -/
def pixelToSpatialCov (U SigmaXX : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  U * SigmaXX * Uᵀ

/-- Definitional formula for `pixelToSpatialCov`. -/
theorem pixelToSpatialCov_def (U SigmaXX : Matrix (Fin 2) (Fin 2) ℝ) :
    pixelToSpatialCov U SigmaXX = U * SigmaXX * Uᵀ := rfl

/-- Entrywise evaluation of `pixelToSpatialCov`. -/
@[simp, grind =]
lemma pixelToSpatialCov_apply (U SigmaXX : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    pixelToSpatialCov U SigmaXX i j = (U * SigmaXX * Uᵀ) i j := rfl

/-- Invertibility of `pixelToSpatialHomography nr nc` whenever `nr ≠ 0` and `nc ≠ 0`. -/
theorem isUnit_pixelToSpatialHomography {nr nc : ℝ} (hnr : nr ≠ 0) (hnc : nc ≠ 0) :
    IsUnit (pixelToSpatialHomography nr nc) := by
  let V : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else -4 / nc) else (if j = 0 then 4 / nr else 0)
  have hUV : pixelToSpatialHomography nr nc * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply]
    all_goals
      ring_nf
      simp [hnr, hnc]
  have hVU : V * pixelToSpatialHomography nr nc = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply]
    all_goals
      ring_nf
      simp [hnr, hnc]
  exact ⟨⟨pixelToSpatialHomography nr nc, V, hUV, hVU⟩, rfl⟩

/-- **Loewner order preservation under invertible homography**: for any invertible
`U : Matrix (Fin 2) (Fin 2) ℝ`, `SigmaXX ≤ SigmaXXMax` in the positive semidefinite order if and
only if `pixelToSpatialCov U SigmaXX ≤ pixelToSpatialCov U SigmaXXMax`. -/
theorem pixelToSpatialCov_le_iff {U : Matrix (Fin 2) (Fin 2) ℝ} (hU : IsUnit U)
    (SigmaXX SigmaXXMax : Matrix (Fin 2) (Fin 2) ℝ) :
    (SigmaXXMax - SigmaXX).PosSemidef ↔
      (pixelToSpatialCov U SigmaXXMax - pixelToSpatialCov U SigmaXX).PosSemidef := by
  have hdiff : pixelToSpatialCov U SigmaXXMax - pixelToSpatialCov U SigmaXX =
      U * (SigmaXXMax - SigmaXX) * Uᵀ := by
    simp only [pixelToSpatialCov_def, Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  refine ⟨fun h ↦ posSemidef_mul_mul_transpose U h, fun h ↦ ?_⟩
  have hU_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hUT_det : IsUnit Uᵀ.det := by
    rw [Matrix.det_transpose]
    exact hU_det
  have hrec : SigmaXXMax - SigmaXX =
      U⁻¹ * (U * (SigmaXXMax - SigmaXX) * Uᵀ) * (U⁻¹)ᵀ := by
    rw [Matrix.transpose_nonsing_inv]
    calc SigmaXXMax - SigmaXX
        = (U⁻¹ * U) * (SigmaXXMax - SigmaXX) * (Uᵀ * (Uᵀ)⁻¹) := by
          rw [Matrix.nonsing_inv_mul U hU_det, Matrix.mul_nonsing_inv Uᵀ hUT_det,
            Matrix.one_mul, Matrix.mul_one]
      _ = U⁻¹ * (U * (SigmaXXMax - SigmaXX) * Uᵀ) * (Uᵀ)⁻¹ := by
          simp only [Matrix.mul_assoc]
  rw [hrec]
  exact posSemidef_mul_mul_transpose U⁻¹ h

/-- Rectangular privacy region `[xMin, xMax] × [yMin, yMax]` in the 2D image plane. -/
def pixelPrivacyRegion (xMin xMax yMin yMax : ℝ) : Set (Fin 2 → ℝ) :=
  {p | p 0 ∈ Set.Icc xMin xMax ∧ p 1 ∈ Set.Icc yMin yMax}

/-- Definitional unfolding of `pixelPrivacyRegion`. -/
theorem pixelPrivacyRegion_def (xMin xMax yMin yMax : ℝ) :
    pixelPrivacyRegion xMin xMax yMin yMax =
      {p | p 0 ∈ Set.Icc xMin xMax ∧ p 1 ∈ Set.Icc yMin yMax} := rfl

/-- Membership characterization for `pixelPrivacyRegion`. -/
@[simp, grind =]
lemma mem_pixelPrivacyRegion_iff (xMin xMax yMin yMax : ℝ) (p : Fin 2 → ℝ) :
    p ∈ pixelPrivacyRegion xMin xMax yMin yMax ↔
      p 0 ∈ Set.Icc xMin xMax ∧ p 1 ∈ Set.Icc yMin yMax := Iff.rfl

end PixelToSpatialHomography

section SyntheticVideoTrackingSystem

/-- Constant-velocity 4-state transition matrix `F` in pixel coordinates
`[x_k, y_k, \delta x_k, \delta y_k]^\top`. -/
def pixelTrackF : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.val + 2 = j.val then 1 else 0

/-- Definitional formula for `pixelTrackF`. -/
theorem pixelTrackF_def :
    pixelTrackF =
      Matrix.of fun i j ↦ if i = j then 1 else if i.val + 2 = j.val then 1 else 0 := rfl

/-- Entrywise evaluation of `pixelTrackF`. -/
@[simp, grind =]
lemma pixelTrackF_apply (i j : Fin 4) :
    pixelTrackF i j = if i = j then 1 else if i.val + 2 = j.val then 1 else 0 := rfl

/-- Position observation matrix `H` extracting pixel coordinates `(x_k, y_k)` from the 4-state
tracking vector. -/
def pixelTrackH : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

/-- Definitional formula for `pixelTrackH`. -/
theorem pixelTrackH_def :
    pixelTrackH = Matrix.of fun i j ↦ if i.val = j.val then 1 else 0 := rfl

/-- Entrywise evaluation of `pixelTrackH`. -/
@[simp, grind =]
lemma pixelTrackH_apply (i : Fin 2) (j : Fin 4) :
    pixelTrackH i j = if i.val = j.val then 1 else 0 := rfl

/-- Diagonal process-noise covariance `Q = \mathrm{diag}(1/10, 1/10, 50, 50)` for the synthetic
4-state video-tracking model. -/
noncomputable def pixelTrackQ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1 / 10, 1 / 10, 50, 50]

/-- Definitional formula for `pixelTrackQ`. -/
theorem pixelTrackQ_def :
    pixelTrackQ = Matrix.diagonal ![1 / 10, 1 / 10, 50, 50] := rfl

/-- Entrywise evaluation of `pixelTrackQ`. -/
@[simp, grind =]
lemma pixelTrackQ_apply (i j : Fin 4) :
    pixelTrackQ i j = if i = j then (![10⁻¹, 10⁻¹, 50, 50] : Fin 4 → ℝ) i else 0 := by
  rw [pixelTrackQ_def, Matrix.diagonal_apply]
  simp only [one_div]

/-- Block-decoupled `4 \times 4` symmetric matrix with identical `2 \times 2` blocks
`[[a, b], [b, c]]` on the `(0, 2)` and `(1, 3)` coordinate pairs. -/
def decoupledTrackMatrix (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else if j = 2 then b else 0)
    else if i = 1 then (if j = 1 then a else if j = 3 then b else 0)
    else if i = 2 then (if j = 0 then b else if j = 2 then c else 0)
    else (if j = 1 then b else if j = 3 then c else 0)

/-- Definitional formula for `decoupledTrackMatrix`. -/
theorem decoupledTrackMatrix_def (a b c : ℝ) :
    decoupledTrackMatrix a b c =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then a else if j = 2 then b else 0)
        else if i = 1 then (if j = 1 then a else if j = 3 then b else 0)
        else if i = 2 then (if j = 0 then b else if j = 2 then c else 0)
        else (if j = 1 then b else if j = 3 then c else 0) := rfl

/-- Entrywise evaluation of `decoupledTrackMatrix`. -/
@[simp, grind =]
lemma decoupledTrackMatrix_apply (a b c : ℝ) (i j : Fin 4) :
    decoupledTrackMatrix a b c i j =
      if i = 0 then (if j = 0 then a else if j = 2 then b else 0)
      else if i = 1 then (if j = 1 then a else if j = 3 then b else 0)
      else if i = 2 then (if j = 0 then b else if j = 2 then c else 0)
      else (if j = 1 then b else if j = 3 then c else 0) := rfl

private lemma isSymm_decoupledTrackMatrix (a b c : ℝ) :
    (decoupledTrackMatrix a b c).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma decoupledTrackMatrix_sub (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    decoupledTrackMatrix a₁ b₁ c₁ - decoupledTrackMatrix a₂ b₂ c₂ =
      decoupledTrackMatrix (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma pixelTrackH_mul_decoupledTrackMatrix_mul_transpose (a b c : ℝ) :
    pixelTrackH * decoupledTrackMatrix a b c * pixelTrackHᵀ = Matrix.diagonal ![a, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Sylvester positive-definiteness criterion for `decoupledTrackMatrix a b c`: if `0 < a` and
`0 < a * c - b ^ 2`, then `decoupledTrackMatrix a b c` is strictly positive definite. -/
theorem posDef_decoupledTrackMatrix {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    (decoupledTrackMatrix a b c).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hquad : a * (star x ⬝ᵥ (decoupledTrackMatrix a b c *ᵥ x)) =
        (a * x 0 + b * x 2) ^ 2 + (a * c - b ^ 2) * (x 2) ^ 2 +
          (a * x 1 + b * x 3) ^ 2 + (a * c - b ^ 2) * (x 3) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      ring
    have hpos : 0 < a * (star x ⬝ᵥ (decoupledTrackMatrix a b c *ᵥ x)) := by
      rw [hquad]
      have h0 : 0 ≤ (a * x 0 + b * x 2) ^ 2 := sq_nonneg _
      have h1 : 0 ≤ (a * x 1 + b * x 3) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (a * c - b ^ 2) * (x 2) ^ 2 := mul_nonneg hdet.le (sq_nonneg _)
      have h3 : 0 ≤ (a * c - b ^ 2) * (x 3) ^ 2 := mul_nonneg hdet.le (sq_nonneg _)
      by_cases hx2 : x 2 ≠ 0
      · have h2p : 0 < (a * c - b ^ 2) * (x 2) ^ 2 := by positivity
        linarith
      · rw [not_ne_iff] at hx2
        by_cases hx3 : x 3 ≠ 0
        · have h3p : 0 < (a * c - b ^ 2) * (x 3) ^ 2 := by positivity
          linarith
        · rw [not_ne_iff] at hx3
          by_cases hx0 : x 0 ≠ 0
          · have h0p : 0 < (a * x 0 + b * x 2) ^ 2 := by
              rw [hx2, mul_zero, add_zero]
              positivity
            linarith
          · rw [not_ne_iff] at hx0
            have hx1 : x 1 ≠ 0 := by
              intro h1z
              exact hx (by ext i; fin_cases i <;> assumption)
            have h1p : 0 < (a * x 1 + b * x 3) ^ 2 := by
              rw [hx3, mul_zero, add_zero]
              positivity
            linarith
    exact (mul_pos_iff_of_pos_left ha).mp hpos

private lemma kalmanCovUpdate_decoupledTrackMatrix {a b c r : ℝ} (har : a + r ≠ 0) :
    Matrix.kalmanCovUpdate pixelTrackH (decoupledTrackMatrix a b c) (Matrix.diagonal ![r, r]) =
      decoupledTrackMatrix
        (a - a ^ 2 / (a + r)) (b - a * b / (a + r)) (c - b ^ 2 / (a + r)) := by
  let B : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.val = j.val then a else if i.val = j.val + 2 then b else 0
  have hS : pixelTrackH * decoupledTrackMatrix a b c * pixelTrackHᵀ + Matrix.diagonal ![r, r] =
      Matrix.diagonal ![a + r, a + r] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  have h1 : decoupledTrackMatrix a b c * pixelTrackHᵀ = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_four]
  have h2 : pixelTrackH * decoupledTrackMatrix a b c = Bᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_four]
  have h3 : B * Matrix.diagonal ![(a + r)⁻¹, (a + r)⁻¹] * Bᵀ =
      decoupledTrackMatrix (a ^ 2 / (a + r)) (a * b / (a + r)) (b ^ 2 / (a + r)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]
    all_goals ring
  rw [Matrix.kalmanCovUpdate_eq_sub, Matrix.kalmanInnovationCov_def, hS,
    inv_diagonal_fin_two har, h1,
    Matrix.mul_assoc (B * _) pixelTrackH (decoupledTrackMatrix a b c), h2, h3,
    decoupledTrackMatrix_sub]

private lemma kalmanPriorCov_decoupledTrackMatrix (p11 p12 p22 : ℝ) :
    kalmanPriorCov pixelTrackF pixelTrackQ (decoupledTrackMatrix p11 p12 p22) =
      decoupledTrackMatrix (p11 + 2 * p12 + p22 + 1 / 10) (p12 + p22) (p22 + 50) := by
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then p11 + p12 else if j = 2 then p12 + p22 else 0)
      else if i = 1 then (if j = 1 then p11 + p12 else if j = 3 then p12 + p22 else 0)
      else if i = 2 then (if j = 0 then p12 else if j = 2 then p22 else 0)
      else (if j = 1 then p12 else if j = 3 then p22 else 0)
  have hM : pixelTrackF * decoupledTrackMatrix p11 p12 p22 = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four]
  rw [kalmanPriorCov_def, hM]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals ring

/-- Closed-form action of `Matrix.kalmanCovStep` on `decoupledTrackMatrix a b c` under isotropic
measurement noise `Matrix.diagonal ![r, r]` whenever `a + r ≠ 0`. -/
theorem kalmanCovStep_decoupledTrackMatrix {a b c r : ℝ} (har : a + r ≠ 0) :
    Matrix.kalmanCovStep pixelTrackF pixelTrackH pixelTrackQ
        (Matrix.diagonal ![r, r]) (decoupledTrackMatrix a b c) =
      decoupledTrackMatrix
        ((a * r + 2 * b * r + (a + r) * c - b ^ 2) / (a + r) + 1 / 10)
        ((b * r + (a + r) * c - b ^ 2) / (a + r))
        (c - b ^ 2 / (a + r) + 50) := by
  rw [Matrix.kalmanCovStep_def, ← kalmanPriorCov_def,
    kalmanCovUpdate_decoupledTrackMatrix har, kalmanPriorCov_decoupledTrackMatrix]
  have ha_eq : (a - a ^ 2 / (a + r)) + 2 * (b - a * b / (a + r)) +
      (c - b ^ 2 / (a + r)) + 1 / 10 =
      (a * r + 2 * b * r + (a + r) * c - b ^ 2) / (a + r) + 1 / 10 := by
    field_simp [har]
    ring
  have hb_eq : (b - a * b / (a + r)) + (c - b ^ 2 / (a + r)) =
      (b * r + (a + r) * c - b ^ 2) / (a + r) := by
    field_simp [har]
    ring
  rw [ha_eq, hb_eq]

/-- Strict positive definiteness of `pixelTrackQ`. -/
theorem posDef_pixelTrackQ : pixelTrackQ.PosDef := by
  rw [pixelTrackQ_def, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

/-- Complete observability of `(pixelTrackF, pixelTrackH)`. -/
theorem isObservable_pixelTrack : Matrix.IsObservable pixelTrackF pixelTrackH := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 := hx 0
  have h1 := hx 1
  have h00 := congrFun h0 0
  have h01 := congrFun h0 1
  have h10 := congrFun h1 0
  have h11 := congrFun h1 1
  simp [dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Fin.sum_univ_four] at h00 h01 h10 h11
  ext i
  fin_cases i <;> simp <;> linarith

/-- Complete detectability of `(pixelTrackF, pixelTrackH)`. -/
theorem isDetectable_pixelTrack : Matrix.IsDetectable pixelTrackF pixelTrackH :=
  Matrix.IsObservable.isDetectable isObservable_pixelTrack

/-- Complete controllability of `(pixelTrackF, pixelTrackQ)`. -/
theorem isControllable_pixelTrack : Matrix.IsControllable pixelTrackF pixelTrackQ := by
  have hunit : IsUnit pixelTrackQ.det :=
    (Matrix.isUnit_iff_isUnit_det pixelTrackQ).mp posDef_pixelTrackQ.isUnit
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro x
  have hx : (pixelTrackF ^ 0 * pixelTrackQ) *ᵥ (pixelTrackQ⁻¹ *ᵥ x) = x := by
    rw [pow_zero, Matrix.one_mul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv pixelTrackQ hunit, Matrix.one_mulVec]
  exact hx ▸ Matrix.pow_mul_mulVec_mem_reachableSubmodule pixelTrackF pixelTrackQ 0
    (pixelTrackQ⁻¹ *ᵥ x)

/-- Complete stabilizability of `(pixelTrackF, CFC.sqrt pixelTrackQ)`. -/
theorem isStabilizable_pixelTrack :
    Matrix.IsStabilizable pixelTrackF (CFC.sqrt pixelTrackQ) := by
  have hfac : CFC.sqrt pixelTrackQ * (CFC.sqrt pixelTrackQ)ᵀ = pixelTrackQ :=
    Matrix.PosSemidef.sqrt_mul_transpose_sqrt posDef_pixelTrackQ.posSemidef
  have hunit : IsUnit pixelTrackQ.det :=
    (Matrix.isUnit_iff_isUnit_det pixelTrackQ).mp posDef_pixelTrackQ.isUnit
  rw [Matrix.isStabilizable_iff]
  refine ⟨(CFC.sqrt pixelTrackQ)ᵀ * pixelTrackQ⁻¹ * pixelTrackF, ?_⟩
  have hzero : pixelTrackF -
      CFC.sqrt pixelTrackQ * ((CFC.sqrt pixelTrackQ)ᵀ * pixelTrackQ⁻¹ * pixelTrackF) = 0 := by
    calc pixelTrackF -
          CFC.sqrt pixelTrackQ * ((CFC.sqrt pixelTrackQ)ᵀ * pixelTrackQ⁻¹ * pixelTrackF)
        = pixelTrackF -
            (CFC.sqrt pixelTrackQ * (CFC.sqrt pixelTrackQ)ᵀ) * pixelTrackQ⁻¹ * pixelTrackF := by
          simp only [Matrix.mul_assoc]
      _ = pixelTrackF - pixelTrackQ * pixelTrackQ⁻¹ * pixelTrackF := by rw [hfac]
      _ = pixelTrackF - 1 * pixelTrackF := by rw [Matrix.mul_nonsing_inv pixelTrackQ hunit]
      _ = 0 := by rw [Matrix.one_mul, sub_self]
  rw [hzero]
  exact Matrix.isSchurStable_zero

/-- Existence and uniqueness of the stabilizing steady-state Kalman DARE solution for the
4-state video-tracking system under any positive-definite measurement noise covariance `R`. -/
theorem existsUnique_steadyCov_pixelTrack {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R.PosDef) :
    ∃! Sigma : Matrix (Fin 4) (Fin 4) ℝ,
      Matrix.IsStabilizingKalmanDARE pixelTrackF pixelTrackH pixelTrackQ R Sigma :=
  Matrix.existsUnique_isStabilizingKalmanDARE posDef_pixelTrackQ.posSemidef hR
    isDetectable_pixelTrack isStabilizable_pixelTrack

/-- Closed-form steady-state prior error covariance `pixelTrackNoiselessCov` solving the noiseless
(`R = 0`) Kalman DARE for `(pixelTrackF, pixelTrackH, pixelTrackQ)`. -/
noncomputable def pixelTrackNoiselessCov : Matrix (Fin 4) (Fin 4) ℝ :=
  decoupledTrackMatrix (251 / 10 + Real.sqrt 630) (25 + Real.sqrt 630) (75 + Real.sqrt 630)

/-- Definitional formula for `pixelTrackNoiselessCov`. -/
theorem pixelTrackNoiselessCov_def :
    pixelTrackNoiselessCov =
      decoupledTrackMatrix (251 / 10 + Real.sqrt 630) (25 + Real.sqrt 630) (75 + Real.sqrt 630) :=
  rfl

/-- Strict positive definiteness of `pixelTrackNoiselessCov`. -/
theorem posDef_pixelTrackNoiselessCov : pixelTrackNoiselessCov.PosDef := by
  rw [pixelTrackNoiselessCov_def]
  set s : ℝ := Real.sqrt 630
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg 630
  have hs_sq : s ^ 2 = 630 := Real.sq_sqrt (by norm_num)
  have ha : 0 < 251 / 10 + s := by linarith
  have hdet : 0 < (251 / 10 + s) * (75 + s) - (25 + s) ^ 2 := by
    nlinarith [hs_sq, hs_nonneg]
  exact posDef_decoupledTrackMatrix ha hdet

/-- Verification that `pixelTrackNoiselessCov` is a stabilizing noiseless Kalman DARE solution
(`R = 0`) for `(pixelTrackF, pixelTrackH, pixelTrackQ)`. -/
theorem isStabilizingNoiselessKalmanDARE_pixelTrackNoiselessCov :
    Matrix.IsStabilizingNoiselessKalmanDARE
      pixelTrackF pixelTrackH pixelTrackQ pixelTrackNoiselessCov := by
  rw [Matrix.isStabilizingNoiselessKalmanDARE_iff]
  set s : ℝ := Real.sqrt 630
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg 630
  have hs_sq : s ^ 2 = 630 := Real.sq_sqrt (by norm_num)
  set a : ℝ := 251 / 10 + s
  set b : ℝ := 25 + s
  set c : ℝ := 75 + s
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hHS : (pixelTrackH * pixelTrackNoiselessCov * pixelTrackHᵀ).PosDef := by
    rw [pixelTrackNoiselessCov_def, pixelTrackH_mul_decoupledTrackMatrix_mul_transpose,
      Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> exact ha_pos
  have h0_diag : (0 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hdare :
      Matrix.kalmanCovStep pixelTrackF pixelTrackH pixelTrackQ 0 pixelTrackNoiselessCov =
        pixelTrackNoiselessCov := by
    rw [pixelTrackNoiselessCov_def, h0_diag,
      kalmanCovStep_decoupledTrackMatrix (by simpa [a] using ha_ne)]
    change decoupledTrackMatrix
        ((a * 0 + 2 * b * 0 + (a + 0) * c - b ^ 2) / (a + 0) + 1 / 10)
        ((b * 0 + (a + 0) * c - b ^ 2) / (a + 0))
        (c - b ^ 2 / (a + 0) + 50) =
      decoupledTrackMatrix a b c
    have ha_eq : (a * 0 + 2 * b * 0 + (a + 0) * c - b ^ 2) / (a + 0) + 1 / 10 = a := by
      field_simp [ha_ne]
      dsimp [a, b, c]
      nlinarith [hs_sq]
    have hb_eq : (b * 0 + (a + 0) * c - b ^ 2) / (a + 0) = b := by
      field_simp [ha_ne]
      dsimp [a, b, c]
      nlinarith [hs_sq]
    have hc_eq : c - b ^ 2 / (a + 0) + 50 = c := by
      field_simp [ha_ne]
      dsimp [a, b, c]
      nlinarith [hs_sq]
    rw [ha_eq, hb_eq, hc_eq]
  have hstab :
      (pixelTrackF -
        pixelTrackF * Matrix.kalmanGain pixelTrackH pixelTrackNoiselessCov 0 *
          pixelTrackH).IsSchurStable := by
    set A : Matrix (Fin 4) (Fin 4) ℝ :=
      pixelTrackF -
        pixelTrackF * Matrix.kalmanGain pixelTrackH pixelTrackNoiselessCov 0 * pixelTrackH
    set r : ℝ := b / a
    have hS0 : Matrix.kalmanInnovationCov pixelTrackH pixelTrackNoiselessCov 0 =
        Matrix.diagonal ![a, a] := by
      rw [Matrix.kalmanInnovationCov_def, add_zero, pixelTrackNoiselessCov_def,
        pixelTrackH_mul_decoupledTrackMatrix_mul_transpose]
    have hK0 : Matrix.kalmanGain pixelTrackH pixelTrackNoiselessCov 0 =
        Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
          if i.val = j.val then 1 else if i.val = j.val + 2 then r else 0 := by
      have ha_inv : (251 / 10 + Real.sqrt 630) * a⁻¹ = 1 := mul_inv_cancel₀ ha_ne
      have hb_inv : (25 + Real.sqrt 630) * a⁻¹ = r := rfl
      rw [Matrix.kalmanGain_def, hS0, inv_diagonal_fin_two ha_ne, pixelTrackNoiselessCov_def]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, ha_inv, hb_inv]
    have hA_entry : A = Matrix.of fun i j : Fin 4 ↦
        if j = 0 then (if i = 0 ∨ i = 2 then -r else 0)
        else if j = 1 then (if i = 1 ∨ i = 3 then -r else 0)
        else if i = j ∨ i.val + 2 = j.val then 1 else 0 := by
      dsimp [A]
      rw [hK0]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
    have hA2 : A ^ 2 = (1 - r) • A := by
      rw [hA_entry]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sq, Matrix.mul_apply, Fin.sum_univ_four]
      all_goals ring
    have hApow : ∀ k : ℕ, A ^ (k + 1) = (1 - r) ^ k • A := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, ih, Matrix.smul_mul, ← sq, hA2, smul_smul, ← pow_succ (1 - r) k]
    have hr_nonneg : 0 ≤ 1 - r := by
      dsimp [r]
      rw [sub_nonneg, div_le_one ha_pos]
      dsimp [a, b]
      linarith
    have hr_lt : 1 - r < 1 := by
      dsimp [r]
      have hb_pos : 0 < b := by dsimp [b]; linarith
      have hr_pos : 0 < b / a := div_pos hb_pos ha_pos
      linarith
    have hpow_tend : Tendsto (fun k : ℕ ↦ (1 - r) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
    have hA_succ : Tendsto (fun k : ℕ ↦ A ^ (k + 1)) atTop (𝓝 0) := by
      have hsmul : Tendsto (fun k : ℕ ↦ (1 - r) ^ k • A) atTop (𝓝 ((0 : ℝ) • A)) :=
        hpow_tend.smul_const A
      rw [zero_smul] at hsmul
      exact hsmul.congr fun k ↦ (hApow k).symm
    exact Matrix.isSchurStable_iff.mpr ((tendsto_add_atTop_iff_nat 1).mp hA_succ)
  exact ⟨posDef_pixelTrackNoiselessCov.posSemidef, hHS, hdare, hstab⟩

/-- **Joint non-vacuity witness for steady-state utility tracking**: instantiates the utility
LMI and steady-state covariance feasibility predicates on the 4-state synthetic video-tracking
system for `UpsStar = diag(33/50, 33/50)`, `SigmaD = decoupledTrackMatrix 58 55 104`, frame size
`425 × 570`, and pixel covariance bound `diag(823365/10000, 823365/10000)`. -/
theorem section5_1_utility_tracking_witness :
    let UpsStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![33 / 50, 33 / 50]
    let SigmaD : Matrix (Fin 4) (Fin 4) ℝ := decoupledTrackMatrix 58 55 104
    let nr : ℝ := 425
    let nc : ℝ := 570
    let U : Matrix (Fin 2) (Fin 2) ℝ := pixelToSpatialHomography nr nc
    let SigmaBoundPixel : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal ![823365 / 10000, 823365 / 10000]
    UpsStar.PosDef ∧
      SigmaD.PosDef ∧
      (pixelTrackH * SigmaD * pixelTrackHᵀ).PosDef ∧
      UtilityLMIFeasible pixelTrackF pixelTrackH pixelTrackQ SigmaD UpsStar ∧
      UtilityCovFeasible pixelTrackF pixelTrackH pixelTrackQ SigmaD UpsStar ∧
      (SigmaD - pixelTrackNoiselessCov).PosDef ∧
      (SigmaBoundPixel -
        pixelTrackH *
          Matrix.kalmanSteadyCov pixelTrackF pixelTrackH pixelTrackQ UpsStar⁻¹ *
          pixelTrackHᵀ).PosDef ∧
      (pixelToSpatialCov U⁻¹ SigmaBoundPixel -
        pixelToSpatialCov U⁻¹
          (pixelTrackH *
            Matrix.kalmanSteadyCov pixelTrackF pixelTrackH pixelTrackQ UpsStar⁻¹ *
            pixelTrackHᵀ)).PosDef := by
  intro UpsStar SigmaD nr nc U SigmaBoundPixel
  have hUps : UpsStar.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hSigmaD : SigmaD.PosDef :=
    posDef_decoupledTrackMatrix (by norm_num) (by norm_num)
  have hL : (pixelTrackH * SigmaD * pixelTrackHᵀ).PosDef := by
    rw [pixelTrackH_mul_decoupledTrackMatrix_mul_transpose, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hUpsInv : UpsStar⁻¹ = Matrix.diagonal ![50 / 33, 50 / 33] := by
    rw [inv_diagonal_fin_two (by norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hLMI : UtilityLMIFeasible pixelTrackF pixelTrackH pixelTrackQ SigmaD UpsStar := by
    rw [utilityLMIFeasible_iff_kalmanCovStep_le hSigmaD.isHermitian.isSymm hUps hL, hUpsInv]
    dsimp [SigmaD]
    rw [kalmanCovStep_decoupledTrackMatrix (by norm_num), decoupledTrackMatrix_sub]
    exact (posDef_decoupledTrackMatrix (by norm_num) (by norm_num)).posSemidef
  have hCov : UtilityCovFeasible pixelTrackF pixelTrackH pixelTrackQ SigmaD UpsStar :=
    kalmanSteadyCov_sub_of_utilityLMIFeasible posDef_pixelTrackQ.posSemidef
      isDetectable_pixelTrack isStabilizable_pixelTrack hSigmaD.posSemidef hL hUps hLMI
  have hNoiseless : (SigmaD - pixelTrackNoiselessCov).PosDef := by
    rw [pixelTrackNoiselessCov_def]
    dsimp [SigmaD]
    rw [decoupledTrackMatrix_sub]
    set s : ℝ := Real.sqrt 630
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg 630
    have hs_sq : s ^ 2 = 630 := Real.sq_sqrt (by norm_num)
    have ha : 0 < (58 : ℝ) - (251 / 10 + s) := by
      have hs_lt : s < 26 := by nlinarith [hs_sq, hs_nonneg]
      linarith
    have hdet : 0 <
        ((58 : ℝ) - (251 / 10 + s)) * (104 - (75 + s)) - (55 - (25 + s)) ^ 2 := by
      have hs_lt : s < 26 := by nlinarith [hs_sq, hs_nonneg]
      have hexp : ((58 : ℝ) - (251 / 10 + s)) * (104 - (75 + s)) - (55 - (25 + s)) ^ 2 =
          541 / 10 - 19 / 10 * s := by ring
      rw [hexp]
      linarith
    exact posDef_decoupledTrackMatrix ha hdet
  set SigmaInf := Matrix.kalmanSteadyCov pixelTrackF pixelTrackH pixelTrackQ UpsStar⁻¹
  have hPixelBound :
      (SigmaBoundPixel - pixelTrackH * SigmaInf * pixelTrackHᵀ).PosDef := by
    have hInf_sub : (SigmaD - SigmaInf).PosSemidef := (utilityCovFeasible_iff.mp hCov).2
    have hH_sub :
        (pixelTrackH * SigmaD * pixelTrackHᵀ -
          pixelTrackH * SigmaInf * pixelTrackHᵀ).PosSemidef := by
      have heq : pixelTrackH * SigmaD * pixelTrackHᵀ - pixelTrackH * SigmaInf * pixelTrackHᵀ =
          pixelTrackH * (SigmaD - SigmaInf) * pixelTrackHᵀ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul]
      rw [heq]
      exact posSemidef_mul_mul_transpose pixelTrackH hInf_sub
    have hB_sub : (SigmaBoundPixel - pixelTrackH * SigmaD * pixelTrackHᵀ).PosDef := by
      have heq : SigmaBoundPixel - pixelTrackH * SigmaD * pixelTrackHᵀ =
          Matrix.diagonal ![243365 / 10000, 243365 / 10000] := by
        rw [pixelTrackH_mul_decoupledTrackMatrix_mul_transpose]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [SigmaBoundPixel] <;> norm_num
      rw [heq, Matrix.posDef_diagonal_iff]
      intro i
      fin_cases i <;> norm_num
    have hsum : SigmaBoundPixel - pixelTrackH * SigmaInf * pixelTrackHᵀ =
        (SigmaBoundPixel - pixelTrackH * SigmaD * pixelTrackHᵀ) +
          (pixelTrackH * SigmaD * pixelTrackHᵀ - pixelTrackH * SigmaInf * pixelTrackHᵀ) := by
      abel
    rw [hsum]
    exact hB_sub.add_posSemidef hH_sub
  have hSpatialBound :
      (pixelToSpatialCov U⁻¹ SigmaBoundPixel -
        pixelToSpatialCov U⁻¹ (pixelTrackH * SigmaInf * pixelTrackHᵀ)).PosDef := by
    have hUnitU : IsUnit U := isUnit_pixelToSpatialHomography (by norm_num) (by norm_num)
    have hU_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hUnitU
    have hUnitUInv : IsUnit U⁻¹ :=
      ⟨⟨U⁻¹, U, Matrix.nonsing_inv_mul U hU_det, Matrix.mul_nonsing_inv U hU_det⟩, rfl⟩
    have heq : pixelToSpatialCov U⁻¹ SigmaBoundPixel -
        pixelToSpatialCov U⁻¹ (pixelTrackH * SigmaInf * pixelTrackHᵀ) =
        U⁻¹ * (SigmaBoundPixel - pixelTrackH * SigmaInf * pixelTrackHᵀ) * (U⁻¹)ᵀ := by
      simp only [pixelToSpatialCov_def, Matrix.mul_sub, Matrix.sub_mul]
    rw [heq]
    exact posDef_mul_mul_transpose_of_isUnit hUnitUInv hPixelBound
  exact ⟨hUps, hSigmaD, hL, hLMI, hCov, hNoiseless, hPixelBound, hSpatialBound⟩

/-- **Joint non-vacuity witness for finite-horizon privacy tracking**: instantiates the privacy
LMI and covariance feasibility predicates on the 4-state synthetic video-tracking system with
`Rs = 0`, `Rp = 1`, `SigmaK = decoupledTrackMatrix 55 53 (205/2)`, and
`SigmaD = decoupledTrackMatrix (54891/1000) 53 100`, proving infeasibility without added privacy
noise (`Rp = 0`), feasibility with `Rp = 1`, and single-step covariance dominance along
`kalmanPriorCovSeq`. -/
theorem section5_2_privacy_tracking_witness :
    let Rs : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Rp : Matrix (Fin 2) (Fin 2) ℝ := 1
    let SigmaK : Matrix (Fin 4) (Fin 4) ℝ := decoupledTrackMatrix 55 53 (205 / 2)
    let SigmaD : Matrix (Fin 4) (Fin 4) ℝ := decoupledTrackMatrix (54891 / 1000) 53 100
    SigmaK.PosDef ∧
      SigmaD.PosDef ∧
      ¬ PrivacyCovFeasible pixelTrackF pixelTrackH pixelTrackQ Rs SigmaK SigmaD 0 ∧
      ¬ PrivacyLMIFeasible pixelTrackF pixelTrackH pixelTrackQ Rs SigmaK SigmaD 0 ∧
      PrivacyLMIFeasible pixelTrackF pixelTrackH pixelTrackQ Rs SigmaK SigmaD Rp ∧
      PrivacyCovFeasible pixelTrackF pixelTrackH pixelTrackQ Rs SigmaK SigmaD Rp ∧
      ∀ (Sigma₀ : Matrix (Fin 4) (Fin 4) ℝ) (k : ℕ),
        kalmanPriorCovSeq pixelTrackF pixelTrackH pixelTrackQ (Rs + Rp) Sigma₀ k = SigmaK →
        (kalmanPriorCovSeq pixelTrackF pixelTrackH pixelTrackQ (Rs + Rp) Sigma₀ (k + 1) -
          SigmaD).PosSemidef := by
  intro Rs Rp SigmaK SigmaD
  have hSigmaK : SigmaK.PosDef :=
    posDef_decoupledTrackMatrix (by norm_num) (by norm_num)
  have hSigmaD : SigmaD.PosDef :=
    posDef_decoupledTrackMatrix (by norm_num) (by norm_num)
  have h0_diag : (0 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h1_diag : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hCov0 : ¬ PrivacyCovFeasible pixelTrackF pixelTrackH pixelTrackQ Rs SigmaK SigmaD 0 := by
    intro h
    have hpsd := (privacyCovFeasible_iff.mp h).2
    have hadd0 : Rs + (0 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![0, 0] := by
      simp [Rs, h0_diag]
    rw [hadd0] at hpsd
    dsimp [SigmaK, SigmaD] at hpsd
    rw [kalmanCovStep_decoupledTrackMatrix (by norm_num), decoupledTrackMatrix_sub] at hpsd
    have h00 := hpsd.diag_nonneg (i := (0 : Fin 4))
    simp only [decoupledTrackMatrix_apply, ↓reduceIte] at h00
    norm_num at h00
  have hS0 : (pixelTrackH * SigmaK * pixelTrackHᵀ + Rs + 0).PosDef := by
    have heq : pixelTrackH * SigmaK * pixelTrackHᵀ + Rs + 0 = Matrix.diagonal ![55, 55] := by
      rw [pixelTrackH_mul_decoupledTrackMatrix_mul_transpose]
      simp [Rs, h0_diag]
    rw [heq, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hLMI0 : ¬ PrivacyLMIFeasible pixelTrackF pixelTrackH pixelTrackQ Rs SigmaK SigmaD 0 := by
    rw [privacyLMIFeasible_iff_privacyCovFeasible pixelTrackF pixelTrackH pixelTrackQ
      Rs SigmaK SigmaD hSigmaK.isHermitian.isSymm hS0]
    exact hCov0
  have hCov1 : PrivacyCovFeasible pixelTrackF pixelTrackH pixelTrackQ Rs SigmaK SigmaD Rp := by
    rw [privacyCovFeasible_iff]
    refine ⟨Matrix.PosSemidef.one, ?_⟩
    have hadd1 : Rs + Rp = Matrix.diagonal ![1, 1] := by
      simp [Rs, Rp, h1_diag]
    rw [hadd1]
    dsimp [SigmaK, SigmaD]
    rw [kalmanCovStep_decoupledTrackMatrix (by norm_num), decoupledTrackMatrix_sub]
    exact (posDef_decoupledTrackMatrix (by norm_num) (by norm_num)).posSemidef
  have hS1 : (pixelTrackH * SigmaK * pixelTrackHᵀ + Rs + Rp).PosDef := by
    have heq : pixelTrackH * SigmaK * pixelTrackHᵀ + Rs + Rp = Matrix.diagonal ![56, 56] := by
      rw [pixelTrackH_mul_decoupledTrackMatrix_mul_transpose]
      simp [Rs, Rp, h1_diag]
      norm_num
    rw [heq, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hLMI1 : PrivacyLMIFeasible pixelTrackF pixelTrackH pixelTrackQ Rs SigmaK SigmaD Rp :=
    (privacyLMIFeasible_iff_privacyCovFeasible pixelTrackF pixelTrackH pixelTrackQ
      Rs SigmaK SigmaD hSigmaK.isHermitian.isSymm hS1).mpr hCov1
  have hSeq : ∀ (Sigma₀ : Matrix (Fin 4) (Fin 4) ℝ) (k : ℕ),
      kalmanPriorCovSeq pixelTrackF pixelTrackH pixelTrackQ (Rs + Rp) Sigma₀ k = SigmaK →
      (kalmanPriorCovSeq pixelTrackF pixelTrackH pixelTrackQ (Rs + Rp) Sigma₀ (k + 1) -
        SigmaD).PosSemidef := by
    intro Sigma₀ k hk
    rw [kalmanPriorCovSeq_succ_eq_kalmanCovStep, hk]
    exact (privacyCovFeasible_iff.mp hCov1).2
  exact ⟨hSigmaK, hSigmaD, hCov0, hLMI0, hLMI1, hCov1, hSeq⟩

end SyntheticVideoTrackingSystem

end Papers.arxiv_2006_08098
