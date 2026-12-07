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

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance
public import Papers.arxiv_2406_19599.PostManoeuvreLaw

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import Papers.arxiv_2406_19599.GaussianMGF

/-!
# Post-Manoeuvre Mean, Second Moments, and Covariance in Log-Polar Coordinates

This module formalizes the exact first and second raw moments and the post-manoeuvre covariance
matrix of a target state vector in Log-Polar Coordinates (LPC) after an instant ownship turn from a
Gaussian prior `N(μ, S)`.

## Main declarations

* `Papers.arxiv_2406_19599.integrable_lpcTurnMap_coord`,
  `Papers.arxiv_2406_19599.integrable_lpcTurnMap_mul`, and
  `Papers.arxiv_2406_19599.memLp_two_id_postManoeuvre_lpc`: integrability and `L²` membership of
  the post-manoeuvre state under `multivariateGaussian μ S`.
* `Papers.arxiv_2406_19599.postManoeuvreMean`,
  `Papers.arxiv_2406_19599.integral_lpcTurnMap_coord`,
  `Papers.arxiv_2406_19599.integral_id_postManoeuvre_lpc`, and coordinate specializations
  `integral_lpcTurnMap_one`, `integral_lpcTurnMap_one_polar`, `integral_lpcTurnMap_two`,
  `integral_lpcTurnMap_two_polar`: exact post-manoeuvre mean vector.
* `Papers.arxiv_2406_19599.integral_lpcTurnMap_mul`,
  `Papers.arxiv_2406_19599.postManoeuvreSecondMoment`,
  `Papers.arxiv_2406_19599.integral_lpcTurnMap_mul_eq`,
  `Papers.arxiv_2406_19599.postManoeuvreCov`,
  `Papers.arxiv_2406_19599.covMatrix_postManoeuvre_lpc`, and
  `Papers.arxiv_2406_19599.posSemidef_postManoeuvreCov`: repaired post-manoeuvre second raw
  moments and exact positive semidefinite covariance matrix.
* `Papers.arxiv_2406_19599.integral_lpcTurnMap_sq` and
  `Papers.arxiv_2406_19599.integral_lpcTurnMap_sq_eq`: diagonal second raw moments.
* `Papers.arxiv_2406_19599.secondMoment_printed_eq_ne`: positive-definite counterexample
  showing that the printed `b_j E[x_j cos(β)/r]` term differs from the true `E[x_j^+ x_k^+]`.

## Source correspondence

Formalizes Section 3.2 (`sec:MeanCovariance`) of Xiourouppa, Mikhin, Humphries, and Maclean
(`arXiv:2406.19599v1`), covering Theorem 1 (`thm:PMMean`, Eqs. `eq:GeneralMean`,
`eq:BetaDotPlusMean`, `eq:ExpectedBetaDot`, `eq:ExpectedBetaDotAlpha`, `eq:ExpectedRhoDot`),
repaired Theorem 2 (`thm:SecondMoment`, Eq. `eq:GeneralXiiXij`), and Corollary 2
(`cor:SecondMomentEqualKJ`, Eq. `eq:GeneralXiiSquared`), building on `turnCoeffA`, `turnCoeffB`,
and `lpcTurnMap_apply_eq` (Eq. `eq:GeneralPosterior`) from
`Papers.arxiv_2406_19599.PostManoeuvreLaw`.

## Formalization Notes

* In Theorem 2 (`\label{thm:SecondMoment}`, Eq. `\label{eq:GeneralXiiXij}`, `arXiv:2406.19599v1`),
  the fifth term on the right-hand side is printed as `+ b_j \mathbb{E}[x_j (\cos \beta)/r]`
  instead of `+ b_j \mathbb{E}[x_k (\cos \beta)/r]`. Here `integral_lpcTurnMap_mul` proves the
  repaired identity with `x k`, and `secondMoment_printed_eq_ne` gives an explicit counterexample
  with positive-definite covariance `S = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_19599

open MeasureTheory ProbabilityTheory Real
open scoped Matrix RealInnerProductSpace

/-! ### Integrability and `L²` Membership Under Gaussian Priors -/

private lemma memLp_two_coord_multivariateGaussian (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 4) ↦ x k) 2 (multivariateGaussian μ S) := by
  simpa only [Function.comp_def, id_eq, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp'
      (IsGaussian.memLp_two_id (μ := multivariateGaussian μ S))

private lemma memLp_two_exp_mul_sin_multivariateGaussian (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-x 3) * Real.sin (x 0)) 2
      (multivariateGaussian μ S) := by
  have hm : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-x 3) * Real.sin (x 0))
      (multivariateGaussian μ S) := by
    fun_prop
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-2 * x 3))
      (multivariateGaussian μ S) := by
    simpa using integrable_exp_mul_cos_multivariateGaussian μ S 2 0
  refine hint.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  have hsq : (Real.exp (-x 3) * Real.sin (x 0)) ^ 2 =
      Real.exp (-2 * x 3) * Real.sin (x 0) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 1
    ring_nf
  rw [Real.norm_of_nonneg (sq_nonneg _), hsq]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.sin_sq_le_one _)

private lemma memLp_two_exp_mul_cos_multivariateGaussian (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-x 3) * Real.cos (x 0)) 2
      (multivariateGaussian μ S) := by
  have hm : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-x 3) * Real.cos (x 0))
      (multivariateGaussian μ S) := by
    fun_prop
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-2 * x 3))
      (multivariateGaussian μ S) := by
    simpa using integrable_exp_mul_cos_multivariateGaussian μ S 2 0
  refine hint.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  have hsq : (Real.exp (-x 3) * Real.cos (x 0)) ^ 2 =
      Real.exp (-2 * x 3) * Real.cos (x 0) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 1
    ring_nf
  rw [Real.norm_of_nonneg (sq_nonneg _), hsq]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_sq_le_one _)

/-- Each coordinate of the LPC instant turn map belongs to `L²` under any multivariate Gaussian
prior `N(μ, S)`. -/
theorem memLp_two_lpcTurnMap_coord (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4) :
    MemLp (fun x ↦ lpcTurnMap Δvx Δvy x k) 2 (multivariateGaussian μ S) := by
  have heq : (fun x ↦ lpcTurnMap Δvx Δvy x k) = fun x ↦
      x k + turnCoeffA Δvx Δvy k * (Real.exp (-x 3) * Real.sin (x 0)) +
        turnCoeffB Δvx Δvy k * (Real.exp (-x 3) * Real.cos (x 0)) := by
    funext x
    exact lpcTurnMap_apply_eq Δvx Δvy x k
  rw [heq]
  exact ((memLp_two_coord_multivariateGaussian μ S k).add
    ((memLp_two_exp_mul_sin_multivariateGaussian μ S).const_mul _)).add
    ((memLp_two_exp_mul_cos_multivariateGaussian μ S).const_mul _)

/-- Each coordinate of the LPC instant turn map is integrable under any multivariate Gaussian
prior `N(μ, S)`. -/
theorem integrable_lpcTurnMap_coord (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4) :
    Integrable (fun x ↦ lpcTurnMap Δvx Δvy x k) (multivariateGaussian μ S) :=
  (memLp_two_lpcTurnMap_coord Δvx Δvy μ S k).integrable one_le_two

/-- Every pairwise product of coordinates of the LPC instant turn map is integrable under any
multivariate Gaussian prior `N(μ, S)`. -/
theorem integrable_lpcTurnMap_mul (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (j k : Fin 4) :
    Integrable (fun x ↦ lpcTurnMap Δvx Δvy x j * lpcTurnMap Δvx Δvy x k)
      (multivariateGaussian μ S) :=
  (memLp_two_lpcTurnMap_coord Δvx Δvy μ S j).integrable_mul
    (memLp_two_lpcTurnMap_coord Δvx Δvy μ S k)

/-- The vector-valued LPC instant turn map belongs to `L²` under any multivariate Gaussian
prior `N(μ, S)`. -/
theorem memLp_two_lpcTurnMap (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    MemLp (lpcTurnMap Δvx Δvy) 2 (multivariateGaussian μ S) := by
  refine (memLp_two_iff_integrable_sq_norm
    (measurable_lpcTurnMap Δvx Δvy).aestronglyMeasurable).mpr ?_
  have hnorm : (fun x ↦ ‖lpcTurnMap Δvx Δvy x‖ ^ 2) = fun x ↦
      ∑ k : Fin 4, lpcTurnMap Δvx Δvy x k * lpcTurnMap Δvx Δvy x k := by
    funext x
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hnorm]
  exact integrable_finsetSum _ fun k _ ↦ integrable_lpcTurnMap_mul Δvx Δvy μ S k k

/-- The vector-valued LPC instant turn map is Bochner integrable under any multivariate Gaussian
prior `N(μ, S)`. -/
theorem integrable_lpcTurnMap (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    Integrable (lpcTurnMap Δvx Δvy) (multivariateGaussian μ S) :=
  (memLp_two_lpcTurnMap Δvx Δvy μ S).integrable one_le_two

/-- The post-manoeuvre LPC pushforward distribution `(multivariateGaussian μ S).map (lpcTurnMap
Δvx Δvy)` has finite second moment (`MemLp id 2`). -/
theorem memLp_two_id_postManoeuvre_lpc (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    MemLp id 2 ((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)) :=
  (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_lpcTurnMap Δvx Δvy).aemeasurable).mpr (memLp_two_lpcTurnMap Δvx Δvy μ S)

/-! ### Theorem 1: Mean of the Post-Manoeuvre Distribution (`thm:PMMean`) -/

/-- Closed-form mean vector `μ⁺` of the post-manoeuvre LPC distribution for Gaussian prior
`N(μ, S)` and ownship velocity change `(Δvx, Δvy)`. -/
def postManoeuvreMean (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun k ↦
    μ k + Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3)) *
      (turnCoeffA Δvx Δvy k * Real.sin (μ 0 - S 0 3) +
       turnCoeffB Δvx Δvy k * Real.cos (μ 0 - S 0 3))

/-- Definitional equality for `postManoeuvreMean`. -/
theorem postManoeuvreMean_def (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    postManoeuvreMean Δvx Δvy μ S =
      WithLp.toLp 2 fun k ↦
        μ k + Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3)) *
          (turnCoeffA Δvx Δvy k * Real.sin (μ 0 - S 0 3) +
           turnCoeffB Δvx Δvy k * Real.cos (μ 0 - S 0 3)) := by
  rfl

/-- Coordinatewise evaluation of `postManoeuvreMean`. -/
@[simp]
theorem postManoeuvreMean_apply (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4) :
    postManoeuvreMean Δvx Δvy μ S k =
      μ k + Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3)) *
        (turnCoeffA Δvx Δvy k * Real.sin (μ 0 - S 0 3) +
         turnCoeffB Δvx Δvy k * Real.cos (μ 0 - S 0 3)) := by
  rfl

/-- Zeroth coordinate (bearing) of `postManoeuvreMean` equals `μ 0`. -/
theorem postManoeuvreMean_zero (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    postManoeuvreMean Δvx Δvy μ S 0 = μ 0 := by
  simp

/-- Third coordinate (log-range) of `postManoeuvreMean` equals `μ 3`. -/
theorem postManoeuvreMean_three (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    postManoeuvreMean Δvx Δvy μ S 3 = μ 3 := by
  simp

/-- Closed-form expected value of each post-manoeuvre LPC coordinate `x_k^+` under `N(μ, S)`. -/
theorem integral_lpcTurnMap_coord (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (k : Fin 4) :
    ∫ x, lpcTurnMap Δvx Δvy x k ∂(multivariateGaussian μ S) =
      μ k + Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3)) *
        (turnCoeffA Δvx Δvy k * Real.sin (μ 0 - S 0 3) +
         turnCoeffB Δvx Δvy k * Real.cos (μ 0 - S 0 3)) := by
  have heq : (fun x ↦ lpcTurnMap Δvx Δvy x k) = fun x ↦
      x k + (turnCoeffA Δvx Δvy k * (Real.exp (-x 3) * Real.sin (x 0)) +
        turnCoeffB Δvx Δvy k * (Real.exp (-x 3) * Real.cos (x 0))) := by
    funext x
    rw [lpcTurnMap_apply_eq, add_assoc]
  have hx : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ x k) (multivariateGaussian μ S) :=
    (memLp_two_coord_multivariateGaussian μ S k).integrable one_le_two
  have hsin : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-x 3) * Real.sin (x 0))
      (multivariateGaussian μ S) := by
    simpa using integrable_exp_mul_sin_multivariateGaussian μ S 1 1
  have hcos : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-x 3) * Real.cos (x 0))
      (multivariateGaussian μ S) := by
    simpa using integrable_exp_mul_cos_multivariateGaussian μ S 1 1
  have ha : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      turnCoeffA Δvx Δvy k * (Real.exp (-x 3) * Real.sin (x 0)))
      (multivariateGaussian μ S) := hsin.const_mul _
  have hb : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      turnCoeffB Δvx Δvy k * (Real.exp (-x 3) * Real.cos (x 0)))
      (multivariateGaussian μ S) := hcos.const_mul _
  have hab : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      turnCoeffA Δvx Δvy k * (Real.exp (-x 3) * Real.sin (x 0)) +
        turnCoeffB Δvx Δvy k * (Real.exp (-x 3) * Real.cos (x 0)))
      (multivariateGaussian μ S) := ha.add hb
  rw [heq, integral_add hx hab, integral_add ha hb,
    integral_const_mul, integral_const_mul,
    TauCeti.Probability.integral_eval_multivariateGaussian]
  have hisin : (∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-x 3) * Real.sin (x 0)
      ∂(multivariateGaussian μ S)) =
      Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3)) * Real.sin (μ 0 - S 0 3) := by
    simpa using integral_exp_mul_sin_multivariateGaussian μ hS 1 1
  have hicos : (∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-x 3) * Real.cos (x 0)
      ∂(multivariateGaussian μ S)) =
      Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3)) * Real.cos (μ 0 - S 0 3) := by
    simpa using integral_exp_mul_cos_multivariateGaussian μ hS 1 1
  rw [hisin, hicos]
  ring

/-- Bochner expectation of `lpcTurnMap Δvx Δvy` under `N(μ, S)` equals `postManoeuvreMean`. -/
theorem integral_lpcTurnMap (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    ∫ x, lpcTurnMap Δvx Δvy x ∂(multivariateGaussian μ S) = postManoeuvreMean Δvx Δvy μ S := by
  ext k
  rw [eval_integral_piLp (fun i ↦ integrable_lpcTurnMap_coord Δvx Δvy μ S i) k,
    integral_lpcTurnMap_coord Δvx Δvy μ hS k, postManoeuvreMean_apply]

/-- Mean of the post-manoeuvre LPC pushforward measure equals `postManoeuvreMean`. -/
theorem integral_id_postManoeuvre_lpc (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    ∫ x, x ∂((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)) =
      postManoeuvreMean Δvx Δvy μ S := by
  change ∫ x, id x ∂((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)) = _
  rw [integral_map (measurable_lpcTurnMap Δvx Δvy).aemeasurable aestronglyMeasurable_id]
  exact integral_lpcTurnMap Δvx Δvy μ hS

/-- Coordinate expectation under the post-manoeuvre LPC pushforward measure. -/
theorem integral_coord_postManoeuvre_lpc (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (k : Fin 4) :
    ∫ x, x k ∂((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)) =
      postManoeuvreMean Δvx Δvy μ S k := by
  rw [integral_map (measurable_lpcTurnMap Δvx Δvy).aemeasurable (by fun_prop),
    integral_lpcTurnMap_coord Δvx Δvy μ hS k, postManoeuvreMean_apply]

/-- Post-manoeuvre mean of bearing (`k = 0`) equals the pre-manoeuvre mean `μ 0`. -/
theorem integral_lpcTurnMap_zero (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    ∫ x, lpcTurnMap Δvx Δvy x 0 ∂(multivariateGaussian μ S) = μ 0 := by
  simp [TauCeti.Probability.integral_eval_multivariateGaussian]

/-- Post-manoeuvre mean of log-range (`k = 3`) equals the pre-manoeuvre mean `μ 3`. -/
theorem integral_lpcTurnMap_three (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    ∫ x, lpcTurnMap Δvx Δvy x 3 ∂(multivariateGaussian μ S) = μ 3 := by
  simp [TauCeti.Probability.integral_eval_multivariateGaussian]

/-- Expectation of the post-manoeuvre bearing rate `β̇⁺` expressed in terms of
`E[e^{-ρ} cos β]` and `E[e^{-ρ} sin β]`. -/
theorem integral_lpcTurnMap_one_eq_sub (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    ∫ x, lpcTurnMap Δvx Δvy x 1 ∂(multivariateGaussian μ S) =
      μ 1 - (Δvx * (∫ x, Real.exp (-x 3) * Real.cos (x 0) ∂(multivariateGaussian μ S)) -
        Δvy * (∫ x, Real.exp (-x 3) * Real.sin (x 0) ∂(multivariateGaussian μ S))) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 4) ↦ lpcTurnMap Δvx Δvy x 1) = fun x ↦
      x 1 - (Δvx * (Real.exp (-x 3) * Real.cos (x 0)) -
        Δvy * (Real.exp (-x 3) * Real.sin (x 0))) := by
    funext x
    rw [lpcTurnMap_apply_eq]
    simp
    ring
  have hx : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1) (multivariateGaussian μ S) :=
    (memLp_two_coord_multivariateGaussian μ S 1).integrable one_le_two
  have hcos : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-x 3) * Real.cos (x 0))
      (multivariateGaussian μ S) := by
    simpa using integrable_exp_mul_cos_multivariateGaussian μ S 1 1
  have hsin : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-x 3) * Real.sin (x 0))
      (multivariateGaussian μ S) := by
    simpa using integrable_exp_mul_sin_multivariateGaussian μ S 1 1
  have hc' : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      Δvx * (Real.exp (-x 3) * Real.cos (x 0))) (multivariateGaussian μ S) := hcos.const_mul _
  have hs' : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      Δvy * (Real.exp (-x 3) * Real.sin (x 0))) (multivariateGaussian μ S) := hsin.const_mul _
  have hcs : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      Δvx * (Real.exp (-x 3) * Real.cos (x 0)) -
        Δvy * (Real.exp (-x 3) * Real.sin (x 0))) (multivariateGaussian μ S) := hc'.sub hs'
  rw [heq, integral_sub hx hcs, integral_sub hc' hs',
    integral_const_mul, integral_const_mul,
    TauCeti.Probability.integral_eval_multivariateGaussian]

/-- Closed-form post-manoeuvre expected bearing rate `E[β̇⁺]`. -/
theorem integral_lpcTurnMap_one (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    ∫ x, lpcTurnMap Δvx Δvy x 1 ∂(multivariateGaussian μ S) =
      μ 1 - (Δvx * Real.cos (μ 0 - S 0 3) - Δvy * Real.sin (μ 0 - S 0 3)) *
        Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3)) := by
  rw [integral_lpcTurnMap_coord Δvx Δvy μ hS 1, turnCoeffA_one, turnCoeffB_one]
  ring

/-- Angle-parameterized closed-form expected bearing rate `E[β̇⁺]` for `Δvx = Δv cos α` and
`Δvy = Δv sin α`. -/
theorem integral_lpcTurnMap_one_polar (Δv α : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    ∫ x, lpcTurnMap (Δv * Real.cos α) (Δv * Real.sin α) x 1 ∂(multivariateGaussian μ S) =
      μ 1 - Δv * Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3)) *
        Real.cos (α + μ 0 - S 0 3) := by
  rw [integral_lpcTurnMap_one (Δv * Real.cos α) (Δv * Real.sin α) μ hS]
  have hcos : Real.cos (α + μ 0 - S 0 3) =
      Real.cos α * Real.cos (μ 0 - S 0 3) - Real.sin α * Real.sin (μ 0 - S 0 3) := by
    rw [show α + μ 0 - S 0 3 = α + (μ 0 - S 0 3) by ring, Real.cos_add]
  rw [hcos]
  ring

/-- Integral decomposition for the post-manoeuvre scaled range rate `ρ̇⁺` in terms of
`E[e^{-ρ} sin β]` and `E[e^{-ρ} cos β]`. -/
theorem integral_lpcTurnMap_two_eq_sub (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    ∫ x, lpcTurnMap Δvx Δvy x 2 ∂(multivariateGaussian μ S) =
      μ 2 - (Δvx * (∫ x, Real.exp (-x 3) * Real.sin (x 0) ∂(multivariateGaussian μ S)) +
        Δvy * (∫ x, Real.exp (-x 3) * Real.cos (x 0) ∂(multivariateGaussian μ S))) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 4) ↦ lpcTurnMap Δvx Δvy x 2) = fun x ↦
      x 2 - (Δvx * (Real.exp (-x 3) * Real.sin (x 0)) +
        Δvy * (Real.exp (-x 3) * Real.cos (x 0))) := by
    funext x
    rw [lpcTurnMap_apply_eq]
    simp
    ring
  have hx : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2) (multivariateGaussian μ S) :=
    (memLp_two_coord_multivariateGaussian μ S 2).integrable one_le_two
  have hsin : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-x 3) * Real.sin (x 0))
      (multivariateGaussian μ S) := by
    simpa using integrable_exp_mul_sin_multivariateGaussian μ S 1 1
  have hcos : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-x 3) * Real.cos (x 0))
      (multivariateGaussian μ S) := by
    simpa using integrable_exp_mul_cos_multivariateGaussian μ S 1 1
  have hs' : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      Δvx * (Real.exp (-x 3) * Real.sin (x 0))) (multivariateGaussian μ S) := hsin.const_mul _
  have hc' : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      Δvy * (Real.exp (-x 3) * Real.cos (x 0))) (multivariateGaussian μ S) := hcos.const_mul _
  have hsc : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      Δvx * (Real.exp (-x 3) * Real.sin (x 0)) +
        Δvy * (Real.exp (-x 3) * Real.cos (x 0))) (multivariateGaussian μ S) := hs'.add hc'
  rw [heq, integral_sub hx hsc, integral_add hs' hc',
    integral_const_mul, integral_const_mul,
    TauCeti.Probability.integral_eval_multivariateGaussian]

/-- Closed-form post-manoeuvre expected scaled range rate `E[ρ̇⁺]`. -/
theorem integral_lpcTurnMap_two (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    ∫ x, lpcTurnMap Δvx Δvy x 2 ∂(multivariateGaussian μ S) =
      μ 2 - (Δvx * Real.sin (μ 0 - S 0 3) + Δvy * Real.cos (μ 0 - S 0 3)) *
        Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3)) := by
  rw [integral_lpcTurnMap_coord Δvx Δvy μ hS 2, turnCoeffA_two, turnCoeffB_two]
  ring

/-- Angle-parameterized closed-form expected scaled range rate `E[ρ̇⁺]` for `Δvx = Δv cos α`
and `Δvy = Δv sin α`. -/
theorem integral_lpcTurnMap_two_polar (Δv α : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    ∫ x, lpcTurnMap (Δv * Real.cos α) (Δv * Real.sin α) x 2 ∂(multivariateGaussian μ S) =
      μ 2 - Δv * Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3)) *
        Real.sin (α + μ 0 - S 0 3) := by
  rw [integral_lpcTurnMap_two (Δv * Real.cos α) (Δv * Real.sin α) μ hS]
  have hsin : Real.sin (α + μ 0 - S 0 3) =
      Real.sin α * Real.cos (μ 0 - S 0 3) + Real.cos α * Real.sin (μ 0 - S 0 3) := by
    rw [show α + μ 0 - S 0 3 = α + (μ 0 - S 0 3) by ring, Real.sin_add]
  rw [hsin]
  ring

/-! ### Repaired Theorem 2 (`thm:SecondMoment`), Covariance Matrix, and Corollary 2 -/

/-- Second raw moment of a pair of coordinates under a multivariate Gaussian prior:
`E[x_j x_k] = S j k + μ j * μ k`. -/
theorem integral_coord_mul_coord_multivariateGaussian (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (j k : Fin 4) :
    ∫ x, x j * x k ∂(multivariateGaussian μ S) = S j k + μ j * μ k := by
  have hj := memLp_two_coord_multivariateGaussian μ S j
  have hk := memLp_two_coord_multivariateGaussian μ S k
  have hcov : cov[fun x : EuclideanSpace ℝ (Fin 4) ↦ x j,
      fun x : EuclideanSpace ℝ (Fin 4) ↦ x k; multivariateGaussian μ S] = S j k :=
    covariance_eval_multivariateGaussian hS j k
  rw [covariance_eq_sub hj hk] at hcov
  change (∫ x, x j * x k ∂(multivariateGaussian μ S)) -
      (∫ x, x j ∂(multivariateGaussian μ S)) * (∫ x, x k ∂(multivariateGaussian μ S)) =
      S j k at hcov
  rw [TauCeti.Probability.integral_eval_multivariateGaussian,
    TauCeti.Probability.integral_eval_multivariateGaussian] at hcov
  linarith

private lemma lpcTurnMap_mul_pointwise (Δvx Δvy : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (j k : Fin 4) :
    lpcTurnMap Δvx Δvy x j * lpcTurnMap Δvx Δvy x k =
      x j * x k
        + turnCoeffA Δvx Δvy k * (x j * Real.exp (-x 3) * Real.sin (x 0))
        + turnCoeffB Δvx Δvy k * (x j * Real.exp (-x 3) * Real.cos (x 0))
        + turnCoeffA Δvx Δvy j * (x k * Real.exp (-x 3) * Real.sin (x 0))
        + turnCoeffB Δvx Δvy j * (x k * Real.exp (-x 3) * Real.cos (x 0))
        + ((turnCoeffA Δvx Δvy j * turnCoeffA Δvx Δvy k +
            turnCoeffB Δvx Δvy j * turnCoeffB Δvx Δvy k) / 2) * Real.exp (-2 * x 3)
        + ((turnCoeffB Δvx Δvy j * turnCoeffB Δvx Δvy k -
            turnCoeffA Δvx Δvy j * turnCoeffA Δvx Δvy k) / 2) *
              (Real.exp (-2 * x 3) * Real.cos (2 * x 0))
        + ((turnCoeffA Δvx Δvy j * turnCoeffB Δvx Δvy k +
            turnCoeffA Δvx Δvy k * turnCoeffB Δvx Δvy j) / 2) *
              (Real.exp (-2 * x 3) * Real.sin (2 * x 0)) := by
  rw [lpcTurnMap_apply_eq, lpcTurnMap_apply_eq]
  have hexp : Real.exp (-x 3) * Real.exp (-x 3) = Real.exp (-2 * x 3) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsin2 : Real.sin (x 0) * Real.sin (x 0) = (1 - Real.cos (2 * x 0)) / 2 := by
    rw [← sq, Real.sin_sq_eq_half_sub]
    ring
  have hcos2 : Real.cos (x 0) * Real.cos (x 0) = (1 + Real.cos (2 * x 0)) / 2 := by
    rw [← sq, Real.cos_two_mul]
    ring
  have hsincos : Real.sin (x 0) * Real.cos (x 0) = Real.sin (2 * x 0) / 2 := by
    rw [Real.sin_two_mul]
    ring
  calc (x j + turnCoeffA Δvx Δvy j * (Real.exp (-x 3) * Real.sin (x 0)) +
          turnCoeffB Δvx Δvy j * (Real.exp (-x 3) * Real.cos (x 0))) *
        (x k + turnCoeffA Δvx Δvy k * (Real.exp (-x 3) * Real.sin (x 0)) +
          turnCoeffB Δvx Δvy k * (Real.exp (-x 3) * Real.cos (x 0)))
      = x j * x k
          + turnCoeffA Δvx Δvy k * (x j * Real.exp (-x 3) * Real.sin (x 0))
          + turnCoeffB Δvx Δvy k * (x j * Real.exp (-x 3) * Real.cos (x 0))
          + turnCoeffA Δvx Δvy j * (x k * Real.exp (-x 3) * Real.sin (x 0))
          + turnCoeffB Δvx Δvy j * (x k * Real.exp (-x 3) * Real.cos (x 0))
          + (turnCoeffA Δvx Δvy j * turnCoeffA Δvx Δvy k) *
              ((Real.exp (-x 3) * Real.exp (-x 3)) * (Real.sin (x 0) * Real.sin (x 0)))
          + (turnCoeffB Δvx Δvy j * turnCoeffB Δvx Δvy k) *
              ((Real.exp (-x 3) * Real.exp (-x 3)) * (Real.cos (x 0) * Real.cos (x 0)))
          + (turnCoeffA Δvx Δvy j * turnCoeffB Δvx Δvy k +
              turnCoeffA Δvx Δvy k * turnCoeffB Δvx Δvy j) *
              ((Real.exp (-x 3) * Real.exp (-x 3)) * (Real.sin (x 0) * Real.cos (x 0))) := by
        ring
    _ = _ := by
        rw [hexp, hsin2, hcos2, hsincos]
        ring

/-- Exact decomposition of the post-manoeuvre second raw moment `E[x_j^+ x_k^+]` into linear,
coordinate-weighted trigonometric-exponential, and quadratic inverse-range expectations. -/
theorem integral_lpcTurnMap_mul (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (j k : Fin 4) :
    ∫ x, lpcTurnMap Δvx Δvy x j * lpcTurnMap Δvx Δvy x k ∂(multivariateGaussian μ S) =
      (∫ x, x j * x k ∂(multivariateGaussian μ S))
        + turnCoeffA Δvx Δvy k *
            (∫ x, x j * Real.exp (-x 3) * Real.sin (x 0) ∂(multivariateGaussian μ S))
        + turnCoeffB Δvx Δvy k *
            (∫ x, x j * Real.exp (-x 3) * Real.cos (x 0) ∂(multivariateGaussian μ S))
        + turnCoeffA Δvx Δvy j *
            (∫ x, x k * Real.exp (-x 3) * Real.sin (x 0) ∂(multivariateGaussian μ S))
        + turnCoeffB Δvx Δvy j *
            (∫ x, x k * Real.exp (-x 3) * Real.cos (x 0) ∂(multivariateGaussian μ S))
        + ((turnCoeffA Δvx Δvy j * turnCoeffA Δvx Δvy k +
            turnCoeffB Δvx Δvy j * turnCoeffB Δvx Δvy k) / 2) *
            (∫ x, Real.exp (-2 * x 3) ∂(multivariateGaussian μ S))
        + ((turnCoeffB Δvx Δvy j * turnCoeffB Δvx Δvy k -
            turnCoeffA Δvx Δvy j * turnCoeffA Δvx Δvy k) / 2) *
            (∫ x, Real.exp (-2 * x 3) * Real.cos (2 * x 0) ∂(multivariateGaussian μ S))
        + ((turnCoeffA Δvx Δvy j * turnCoeffB Δvx Δvy k +
            turnCoeffA Δvx Δvy k * turnCoeffB Δvx Δvy j) / 2) *
            (∫ x, Real.exp (-2 * x 3) * Real.sin (2 * x 0) ∂(multivariateGaussian μ S)) := by
  let ν := multivariateGaussian μ S
  have h0 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ x j * x k) ν :=
    (memLp_two_coord_multivariateGaussian μ S j).integrable_mul
      (memLp_two_coord_multivariateGaussian μ S k)
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      x j * Real.exp (-x 3) * Real.sin (x 0)) ν := by
    simpa using integrable_coord_mul_exp_mul_sin_multivariateGaussian μ S 1 1 j
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      x j * Real.exp (-x 3) * Real.cos (x 0)) ν := by
    simpa using integrable_coord_mul_exp_mul_cos_multivariateGaussian μ S 1 1 j
  have h3 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      x k * Real.exp (-x 3) * Real.sin (x 0)) ν := by
    simpa using integrable_coord_mul_exp_mul_sin_multivariateGaussian μ S 1 1 k
  have h4 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      x k * Real.exp (-x 3) * Real.cos (x 0)) ν := by
    simpa using integrable_coord_mul_exp_mul_cos_multivariateGaussian μ S 1 1 k
  have h5 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-2 * x 3)) ν := by
    simpa using integrable_exp_mul_cos_multivariateGaussian μ S 2 0
  have h6 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      Real.exp (-2 * x 3) * Real.cos (2 * x 0)) ν := by
    simpa using integrable_exp_mul_cos_multivariateGaussian μ S 2 2
  have h7 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      Real.exp (-2 * x 3) * Real.sin (2 * x 0)) ν := by
    simpa using integrable_exp_mul_sin_multivariateGaussian μ S 2 2
  have heq : (fun x ↦ lpcTurnMap Δvx Δvy x j * lpcTurnMap Δvx Δvy x k) = fun x ↦
      x j * x k
        + turnCoeffA Δvx Δvy k * (x j * Real.exp (-x 3) * Real.sin (x 0))
        + turnCoeffB Δvx Δvy k * (x j * Real.exp (-x 3) * Real.cos (x 0))
        + turnCoeffA Δvx Δvy j * (x k * Real.exp (-x 3) * Real.sin (x 0))
        + turnCoeffB Δvx Δvy j * (x k * Real.exp (-x 3) * Real.cos (x 0))
        + ((turnCoeffA Δvx Δvy j * turnCoeffA Δvx Δvy k +
            turnCoeffB Δvx Δvy j * turnCoeffB Δvx Δvy k) / 2) * Real.exp (-2 * x 3)
        + ((turnCoeffB Δvx Δvy j * turnCoeffB Δvx Δvy k -
            turnCoeffA Δvx Δvy j * turnCoeffA Δvx Δvy k) / 2) *
              (Real.exp (-2 * x 3) * Real.cos (2 * x 0))
        + ((turnCoeffA Δvx Δvy j * turnCoeffB Δvx Δvy k +
            turnCoeffA Δvx Δvy k * turnCoeffB Δvx Δvy j) / 2) *
              (Real.exp (-2 * x 3) * Real.sin (2 * x 0)) := by
    funext x
    exact lpcTurnMap_mul_pointwise Δvx Δvy x j k
  rw [heq]
  have h1c := h1.const_mul (turnCoeffA Δvx Δvy k)
  have h2c := h2.const_mul (turnCoeffB Δvx Δvy k)
  have h3c := h3.const_mul (turnCoeffA Δvx Δvy j)
  have h4c := h4.const_mul (turnCoeffB Δvx Δvy j)
  have h5c := h5.const_mul
    ((turnCoeffA Δvx Δvy j * turnCoeffA Δvx Δvy k +
      turnCoeffB Δvx Δvy j * turnCoeffB Δvx Δvy k) / 2)
  have h6c := h6.const_mul
    ((turnCoeffB Δvx Δvy j * turnCoeffB Δvx Δvy k -
      turnCoeffA Δvx Δvy j * turnCoeffA Δvx Δvy k) / 2)
  have h7c := h7.const_mul
    ((turnCoeffA Δvx Δvy j * turnCoeffB Δvx Δvy k +
      turnCoeffA Δvx Δvy k * turnCoeffB Δvx Δvy j) / 2)
  have h01 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ x j * x k +
      turnCoeffA Δvx Δvy k * (x j * Real.exp (-x 3) * Real.sin (x 0))) ν := h0.add h1c
  have h02 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ x j * x k +
      turnCoeffA Δvx Δvy k * (x j * Real.exp (-x 3) * Real.sin (x 0)) +
      turnCoeffB Δvx Δvy k * (x j * Real.exp (-x 3) * Real.cos (x 0))) ν := h01.add h2c
  have h03 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ x j * x k +
      turnCoeffA Δvx Δvy k * (x j * Real.exp (-x 3) * Real.sin (x 0)) +
      turnCoeffB Δvx Δvy k * (x j * Real.exp (-x 3) * Real.cos (x 0)) +
      turnCoeffA Δvx Δvy j * (x k * Real.exp (-x 3) * Real.sin (x 0))) ν := h02.add h3c
  have h04 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ x j * x k +
      turnCoeffA Δvx Δvy k * (x j * Real.exp (-x 3) * Real.sin (x 0)) +
      turnCoeffB Δvx Δvy k * (x j * Real.exp (-x 3) * Real.cos (x 0)) +
      turnCoeffA Δvx Δvy j * (x k * Real.exp (-x 3) * Real.sin (x 0)) +
      turnCoeffB Δvx Δvy j * (x k * Real.exp (-x 3) * Real.cos (x 0))) ν := h03.add h4c
  have h05 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ x j * x k +
      turnCoeffA Δvx Δvy k * (x j * Real.exp (-x 3) * Real.sin (x 0)) +
      turnCoeffB Δvx Δvy k * (x j * Real.exp (-x 3) * Real.cos (x 0)) +
      turnCoeffA Δvx Δvy j * (x k * Real.exp (-x 3) * Real.sin (x 0)) +
      turnCoeffB Δvx Δvy j * (x k * Real.exp (-x 3) * Real.cos (x 0)) +
      ((turnCoeffA Δvx Δvy j * turnCoeffA Δvx Δvy k +
        turnCoeffB Δvx Δvy j * turnCoeffB Δvx Δvy k) / 2) * Real.exp (-2 * x 3)) ν := h04.add h5c
  have h06 : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ x j * x k +
      turnCoeffA Δvx Δvy k * (x j * Real.exp (-x 3) * Real.sin (x 0)) +
      turnCoeffB Δvx Δvy k * (x j * Real.exp (-x 3) * Real.cos (x 0)) +
      turnCoeffA Δvx Δvy j * (x k * Real.exp (-x 3) * Real.sin (x 0)) +
      turnCoeffB Δvx Δvy j * (x k * Real.exp (-x 3) * Real.cos (x 0)) +
      ((turnCoeffA Δvx Δvy j * turnCoeffA Δvx Δvy k +
        turnCoeffB Δvx Δvy j * turnCoeffB Δvx Δvy k) / 2) * Real.exp (-2 * x 3) +
      ((turnCoeffB Δvx Δvy j * turnCoeffB Δvx Δvy k -
        turnCoeffA Δvx Δvy j * turnCoeffA Δvx Δvy k) / 2) *
          (Real.exp (-2 * x 3) * Real.cos (2 * x 0))) ν := h05.add h6c
  rw [integral_add h06 h7c, integral_add h05 h6c, integral_add h04 h5c,
    integral_add h03 h4c, integral_add h02 h3c, integral_add h01 h2c, integral_add h0 h1c]
  simp only [integral_const_mul]
  dsimp only [ν]

/-- Closed-form second raw moment `E[x_j^+ x_k^+]` of the post-manoeuvre LPC distribution for a
Gaussian prior `N(μ, S)` and ownship velocity change `(Δvx, Δvy)`. -/
def postManoeuvreSecondMoment (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (j k : Fin 4) : ℝ :=
  let a := turnCoeffA Δvx Δvy
  let b := turnCoeffB Δvx Δvy
  let e1 := Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3))
  let θ1 := μ 0 - S 0 3
  let c1 := e1 * Real.cos θ1
  let s1 := e1 * Real.sin θ1
  let e20 := Real.exp (-2 * μ 3 + 2 * S 3 3)
  let e22 := Real.exp (-2 * μ 3 - 2 * (S 0 0 - S 3 3))
  let θ2 := 2 * μ 0 - 4 * S 0 3
  let c2 := e22 * Real.cos θ2
  let s2 := e22 * Real.sin θ2
  (S j k + μ j * μ k)
    + a k * ((μ j - S 3 j) * s1 + S 0 j * c1)
    + b k * ((μ j - S 3 j) * c1 - S 0 j * s1)
    + a j * ((μ k - S 3 k) * s1 + S 0 k * c1)
    + b j * ((μ k - S 3 k) * c1 - S 0 k * s1)
    + ((a j * a k + b j * b k) / 2) * e20
    + ((b j * b k - a j * a k) / 2) * c2
    + ((a j * b k + a k * b j) / 2) * s2

/-- Unapplied definitional equality for `postManoeuvreSecondMoment`. -/
theorem postManoeuvreSecondMoment_def (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    postManoeuvreSecondMoment Δvx Δvy μ S = fun j k ↦
      let a := turnCoeffA Δvx Δvy
      let b := turnCoeffB Δvx Δvy
      let e1 := Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3))
      let θ1 := μ 0 - S 0 3
      let c1 := e1 * Real.cos θ1
      let s1 := e1 * Real.sin θ1
      let e20 := Real.exp (-2 * μ 3 + 2 * S 3 3)
      let e22 := Real.exp (-2 * μ 3 - 2 * (S 0 0 - S 3 3))
      let θ2 := 2 * μ 0 - 4 * S 0 3
      let c2 := e22 * Real.cos θ2
      let s2 := e22 * Real.sin θ2
      (S j k + μ j * μ k)
        + a k * ((μ j - S 3 j) * s1 + S 0 j * c1)
        + b k * ((μ j - S 3 j) * c1 - S 0 j * s1)
        + a j * ((μ k - S 3 k) * s1 + S 0 k * c1)
        + b j * ((μ k - S 3 k) * c1 - S 0 k * s1)
        + ((a j * a k + b j * b k) / 2) * e20
        + ((b j * b k - a j * a k) / 2) * c2
        + ((a j * b k + a k * b j) / 2) * s2 := by
  rfl

/-- Applied definitional equality for `postManoeuvreSecondMoment`. -/
@[simp]
theorem postManoeuvreSecondMoment_apply (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (j k : Fin 4) :
    postManoeuvreSecondMoment Δvx Δvy μ S j k =
      let a := turnCoeffA Δvx Δvy
      let b := turnCoeffB Δvx Δvy
      let e1 := Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3))
      let θ1 := μ 0 - S 0 3
      let c1 := e1 * Real.cos θ1
      let s1 := e1 * Real.sin θ1
      let e20 := Real.exp (-2 * μ 3 + 2 * S 3 3)
      let e22 := Real.exp (-2 * μ 3 - 2 * (S 0 0 - S 3 3))
      let θ2 := 2 * μ 0 - 4 * S 0 3
      let c2 := e22 * Real.cos θ2
      let s2 := e22 * Real.sin θ2
      (S j k + μ j * μ k)
        + a k * ((μ j - S 3 j) * s1 + S 0 j * c1)
        + b k * ((μ j - S 3 j) * c1 - S 0 j * s1)
        + a j * ((μ k - S 3 k) * s1 + S 0 k * c1)
        + b j * ((μ k - S 3 k) * c1 - S 0 k * s1)
        + ((a j * a k + b j * b k) / 2) * e20
        + ((b j * b k - a j * a k) / 2) * c2
        + ((a j * b k + a k * b j) / 2) * s2 := by
  rfl

/-- Closed-form evaluation of `E[x_j^+ x_k^+]` for positive semidefinite covariance `S`. -/
theorem integral_lpcTurnMap_mul_eq (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (j k : Fin 4) :
    ∫ x, lpcTurnMap Δvx Δvy x j * lpcTurnMap Δvx Δvy x k ∂(multivariateGaussian μ S) =
      postManoeuvreSecondMoment Δvx Δvy μ S j k := by
  rw [integral_lpcTurnMap_mul, integral_coord_mul_coord_multivariateGaussian μ hS j k]
  have hc11 : (∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-x 3) * Real.cos (x 0)
      ∂(multivariateGaussian μ S)) =
      Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3)) * Real.cos (μ 0 - S 0 3) := by
    simpa using integral_exp_mul_cos_multivariateGaussian μ hS 1 1
  have hs11 : (∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-x 3) * Real.sin (x 0)
      ∂(multivariateGaussian μ S)) =
      Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3)) * Real.sin (μ 0 - S 0 3) := by
    simpa using integral_exp_mul_sin_multivariateGaussian μ hS 1 1
  have hmc : ∀ i : Fin 4, (∫ x : EuclideanSpace ℝ (Fin 4),
      x i * Real.exp (-x 3) * Real.cos (x 0) ∂(multivariateGaussian μ S)) =
      (μ i - S 3 i) * (Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3)) * Real.cos (μ 0 - S 0 3)) -
        S 0 i * (Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3)) * Real.sin (μ 0 - S 0 3)) := by
    intro i
    simpa [hc11, hs11] using integral_coord_mul_exp_mul_cos_multivariateGaussian μ hS 1 1 i
  have hms : ∀ i : Fin 4, (∫ x : EuclideanSpace ℝ (Fin 4),
      x i * Real.exp (-x 3) * Real.sin (x 0) ∂(multivariateGaussian μ S)) =
      (μ i - S 3 i) * (Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3)) * Real.sin (μ 0 - S 0 3)) +
        S 0 i * (Real.exp (-μ 3 - (1 / 2 : ℝ) * (S 0 0 - S 3 3)) * Real.cos (μ 0 - S 0 3)) := by
    intro i
    simpa [hc11, hs11] using integral_coord_mul_exp_mul_sin_multivariateGaussian μ hS 1 1 i
  have he20 : (∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-2 * x 3) ∂(multivariateGaussian μ S)) =
      Real.exp (-2 * μ 3 + 2 * S 3 3) := by
    have hraw := integral_exp_mul_cos_multivariateGaussian μ hS 2 0
    simp only [zero_mul, Real.cos_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, mul_zero] at hraw
    rw [hraw]
    congr 1
    ring
  have hc22 : (∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-2 * x 3) * Real.cos (2 * x 0)
      ∂(multivariateGaussian μ S)) =
      Real.exp (-2 * μ 3 - 2 * (S 0 0 - S 3 3)) * Real.cos (2 * μ 0 - 4 * S 0 3) := by
    have hraw := integral_exp_mul_cos_multivariateGaussian μ hS 2 2
    have heq : (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-2 * x 3) * Real.cos (2 * x 0)) =
        fun x ↦ Real.exp (-(2 : ℝ) * x 3) * Real.cos ((2 : ℝ) * x 0) := by
      funext x
      rw [neg_mul]
    rw [heq, hraw]
    congr 1
    · congr 1; ring
    · congr 1; ring
  have hs22 : (∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-2 * x 3) * Real.sin (2 * x 0)
      ∂(multivariateGaussian μ S)) =
      Real.exp (-2 * μ 3 - 2 * (S 0 0 - S 3 3)) * Real.sin (2 * μ 0 - 4 * S 0 3) := by
    have hraw := integral_exp_mul_sin_multivariateGaussian μ hS 2 2
    have heq : (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-2 * x 3) * Real.sin (2 * x 0)) =
        fun x ↦ Real.exp (-(2 : ℝ) * x 3) * Real.sin ((2 : ℝ) * x 0) := by
      funext x
      rw [neg_mul]
    rw [heq, hraw]
    congr 1
    · congr 1; ring
    · congr 1; ring
  rw [hms j, hmc j, hms k, hmc k, he20, hc22, hs22, postManoeuvreSecondMoment_apply]

/-- Second raw moment of coordinate pairs under the post-manoeuvre LPC pushforward measure. -/
theorem integral_coord_mul_postManoeuvre_lpc (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (j k : Fin 4) :
    ∫ x, x j * x k ∂((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)) =
      postManoeuvreSecondMoment Δvx Δvy μ S j k := by
  rw [integral_map (measurable_lpcTurnMap Δvx Δvy).aemeasurable (by fun_prop)]
  exact integral_lpcTurnMap_mul_eq Δvx Δvy μ hS j k

/-- Closed-form post-manoeuvre covariance matrix `Σ⁺` in LPC:
`Σ⁺_{jk} = E[x_j^+ x_k^+] - μ_j^+ μ_k^+`. -/
def postManoeuvreCov (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun j k ↦
    postManoeuvreSecondMoment Δvx Δvy μ S j k -
      postManoeuvreMean Δvx Δvy μ S j * postManoeuvreMean Δvx Δvy μ S k

/-- Unapplied definitional equality for `postManoeuvreCov`. -/
theorem postManoeuvreCov_def (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    postManoeuvreCov Δvx Δvy μ S = fun j k ↦
      postManoeuvreSecondMoment Δvx Δvy μ S j k -
        postManoeuvreMean Δvx Δvy μ S j * postManoeuvreMean Δvx Δvy μ S k := by
  rfl

/-- Coordinatewise evaluation of `postManoeuvreCov`. -/
@[simp]
theorem postManoeuvreCov_apply (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (j k : Fin 4) :
    postManoeuvreCov Δvx Δvy μ S j k =
      postManoeuvreSecondMoment Δvx Δvy μ S j k -
        postManoeuvreMean Δvx Δvy μ S j * postManoeuvreMean Δvx Δvy μ S k := by
  rfl

/-- The covariance matrix of the post-manoeuvre LPC pushforward law equals `postManoeuvreCov`. -/
theorem covMatrix_postManoeuvre_lpc (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    TauCeti.covMatrix ((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)) =
      postManoeuvreCov Δvx Δvy μ S := by
  let ν := (multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)
  have hprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_lpcTurnMap Δvx Δvy).aemeasurable).mpr
      inferInstance
  have hmem : MemLp id 2 ν := memLp_two_id_postManoeuvre_lpc Δvx Δvy μ S
  ext j k
  have hj : MemLp (fun z : EuclideanSpace ℝ (Fin 4) ↦ z j) 2 ν := by
    simpa only [Function.comp_def, id_eq, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hmem
  have hk : MemLp (fun z : EuclideanSpace ℝ (Fin 4) ↦ z k) 2 ν := by
    simpa only [Function.comp_def, id_eq, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hmem
  rw [TauCeti.covMatrix_apply, covariance_eq_sub hj hk]
  change (∫ z, z j * z k ∂ν) - (∫ z, z j ∂ν) * (∫ z, z k ∂ν) =
    postManoeuvreCov Δvx Δvy μ S j k
  rw [integral_coord_mul_postManoeuvre_lpc Δvx Δvy μ hS j k,
    integral_coord_postManoeuvre_lpc Δvx Δvy μ hS j,
    integral_coord_postManoeuvre_lpc Δvx Δvy μ hS k,
    postManoeuvreCov_apply]

/-- The closed-form post-manoeuvre covariance matrix `postManoeuvreCov` is positive semidefinite
whenever the Gaussian prior covariance `S` is positive semidefinite. -/
theorem posSemidef_postManoeuvreCov (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    (postManoeuvreCov Δvx Δvy μ S).PosSemidef := by
  rw [← covMatrix_postManoeuvre_lpc Δvx Δvy μ hS]
  have hprob : IsProbabilityMeasure ((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_lpcTurnMap Δvx Δvy).aemeasurable).mpr
      inferInstance
  exact TauCeti.posSemidef_covMatrix _ (memLp_two_id_postManoeuvre_lpc Δvx Δvy μ S)

/-- Bearing marginal variance `(0, 0)` in `postManoeuvreCov` equals `S 0 0`. -/
theorem postManoeuvreCov_zero_zero (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    postManoeuvreCov Δvx Δvy μ S 0 0 = S 0 0 := by
  simp

/-- Log-range marginal variance `(3, 3)` in `postManoeuvreCov` equals `S 3 3`. -/
theorem postManoeuvreCov_three_three (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    postManoeuvreCov Δvx Δvy μ S 3 3 = S 3 3 := by
  simp

/-- Bearing–log-range covariance `(0, 3)` in `postManoeuvreCov` equals `S 0 3`. -/
theorem postManoeuvreCov_zero_three (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    postManoeuvreCov Δvx Δvy μ S 0 3 = S 0 3 := by
  simp

/-- Diagonal second raw moment `E[(x_j^+)^2]` of a post-manoeuvre LPC coordinate. -/
theorem integral_lpcTurnMap_sq (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
    ∫ x, (lpcTurnMap Δvx Δvy x j) ^ 2 ∂(multivariateGaussian μ S) =
      (∫ x, (x j) ^ 2 ∂(multivariateGaussian μ S))
        + 2 * turnCoeffA Δvx Δvy j *
            (∫ x, x j * Real.exp (-x 3) * Real.sin (x 0) ∂(multivariateGaussian μ S))
        + 2 * turnCoeffB Δvx Δvy j *
            (∫ x, x j * Real.exp (-x 3) * Real.cos (x 0) ∂(multivariateGaussian μ S))
        + ((turnCoeffA Δvx Δvy j ^ 2 + turnCoeffB Δvx Δvy j ^ 2) / 2) *
            (∫ x, Real.exp (-2 * x 3) ∂(multivariateGaussian μ S))
        + ((turnCoeffB Δvx Δvy j ^ 2 - turnCoeffA Δvx Δvy j ^ 2) / 2) *
            (∫ x, Real.exp (-2 * x 3) * Real.cos (2 * x 0) ∂(multivariateGaussian μ S))
        + turnCoeffA Δvx Δvy j * turnCoeffB Δvx Δvy j *
            (∫ x, Real.exp (-2 * x 3) * Real.sin (2 * x 0) ∂(multivariateGaussian μ S)) := by
  have hmul := integral_lpcTurnMap_mul Δvx Δvy μ S j j
  simp_rw [← sq] at hmul
  rw [hmul]
  ring

/-- Closed-form diagonal second raw moment `E[(x_j^+)^2]` under `S.PosSemidef`. -/
theorem integral_lpcTurnMap_sq_eq (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (j : Fin 4) :
    ∫ x, (lpcTurnMap Δvx Δvy x j) ^ 2 ∂(multivariateGaussian μ S) =
      postManoeuvreSecondMoment Δvx Δvy μ S j j := by
  simp_rw [sq]
  exact integral_lpcTurnMap_mul_eq Δvx Δvy μ hS j j

/-! ### Counterexample to the Printed Second-Moment Typo -/

/-- Counterexample showing that replacing `+ b_j E[x_k cos(β)/r]` by `+ b_j E[x_j cos(β)/r]`
differs strictly from the true second raw moment `E[x_j^+ x_k^+]` on a nondegenerate Gaussian prior
with positive-definite covariance `S = 1`. Specifically, for `μ = ![0, 1, 0, 0]`, `S = 1`,
`Δvx = 1`, `Δvy = 0`, `j = 1`, `k = 0`, the true expectation is `0` while the unindexed `x_1`
expression evaluates to `-1`. -/
theorem secondMoment_printed_eq_ne :
    let μ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, 0, 0]
    let S : Matrix (Fin 4) (Fin 4) ℝ := 1
    let a := turnCoeffA 1 0
    let b := turnCoeffB 1 0
    S.PosDef ∧
      ∫ x, lpcTurnMap 1 0 x 1 * lpcTurnMap 1 0 x 0 ∂(multivariateGaussian μ S) ≠
        (∫ x, x 1 * x 0 ∂(multivariateGaussian μ S))
          + a 0 * (∫ x, x 1 * Real.exp (-x 3) * Real.sin (x 0) ∂(multivariateGaussian μ S))
          + b 0 * (∫ x, x 1 * Real.exp (-x 3) * Real.cos (x 0) ∂(multivariateGaussian μ S))
          + a 1 * (∫ x, x 0 * Real.exp (-x 3) * Real.sin (x 0) ∂(multivariateGaussian μ S))
          + b 1 * (∫ x, x 1 * Real.exp (-x 3) * Real.cos (x 0) ∂(multivariateGaussian μ S))
          + ((a 1 * a 0 + b 1 * b 0) / 2) *
              (∫ x, Real.exp (-2 * x 3) ∂(multivariateGaussian μ S))
          + ((b 1 * b 0 - a 1 * a 0) / 2) *
              (∫ x, Real.exp (-2 * x 3) * Real.cos (2 * x 0) ∂(multivariateGaussian μ S))
          + ((a 1 * b 0 + a 0 * b 1) / 2) *
              (∫ x, Real.exp (-2 * x 3) * Real.sin (2 * x 0) ∂(multivariateGaussian μ S)) := by
  let μ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, 0, 0]
  let S : Matrix (Fin 4) (Fin 4) ℝ := 1
  have hS_pos : S.PosDef := Matrix.PosDef.one
  have hS : S.PosSemidef := hS_pos.posSemidef
  refine ⟨hS_pos, ?_⟩
  have hlhs : (∫ x, lpcTurnMap 1 0 x 1 * lpcTurnMap 1 0 x 0 ∂(multivariateGaussian μ S)) = 0 := by
    rw [integral_lpcTurnMap_mul_eq 1 0 μ hS 1 0]
    simp [μ, S]
  have h10 : (∫ x, x 1 * x 0 ∂(multivariateGaussian μ S)) = 0 := by
    rw [integral_coord_mul_coord_multivariateGaussian μ hS 1 0]
    simp [μ, S]
  have hc11 : (∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-x 3) * Real.cos (x 0)
      ∂(multivariateGaussian μ S)) = 1 := by
    simpa [μ, S] using integral_exp_mul_cos_multivariateGaussian μ hS 1 1
  have hs11 : (∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-x 3) * Real.sin (x 0)
      ∂(multivariateGaussian μ S)) = 0 := by
    simpa [μ, S] using integral_exp_mul_sin_multivariateGaussian μ hS 1 1
  have hm1c : (∫ x : EuclideanSpace ℝ (Fin 4), x 1 * Real.exp (-x 3) * Real.cos (x 0)
      ∂(multivariateGaussian μ S)) = 1 := by
    have hraw := integral_coord_mul_exp_mul_cos_multivariateGaussian μ hS 1 1 1
    simpa [μ, S, hc11, hs11] using hraw
  rw [hlhs, h10, hm1c]
  simp

end Papers.arxiv_2406_19599
