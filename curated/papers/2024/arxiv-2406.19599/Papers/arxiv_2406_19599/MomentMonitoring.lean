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

public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2406_19599.HigherMoments
public import Papers.arxiv_2406_19599.PostManoeuvreMoments
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.OddMoments

/-!
# Non-Gaussianity Moment Monitoring and Range Error Initialisation in Log-Polar Coordinates

This module formalizes the third- and fourth-order central moment Gaussianity monitoring metrics
and the log-range error initialisation analysis for bearings-only tracking in Log-Polar
Coordinates (LPC), all under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Central moment tensors and Gaussianity metrics**: `thirdCentralTensor`, `fourthCentralTensor`,
  `gaussianityMetricM3`, `gaussianityMetricM4`, `gaussianityMetricM3_nonneg`,
  `gaussianityMetricM4_nonneg`, `thirdCentralTensor_multivariateGaussian_eq_zero`,
  `gaussianityMetricM3_multivariateGaussian`, `gaussianityMetricM3_eq_zero_of_isGaussian`,
  `fourthCentralTensor_multivariateGaussian_eq`, `gaussianityMetricM4_eq_zero_of_isGaussian`,
  `gaussianityMetricM4_multivariateGaussian`, and
  `fourthCentralTensor_covMatrix_multivariateGaussian_eq`.
* **Closed-form post-manoeuvre central moments and metrics**: `tupleExponents`,
  `sum_tupleExponents`, `prod_eq_prod_pow_tupleExponents`,
  `fourthCentralTensor_matchedGaussian_postManoeuvre_lpc`,
  `thirdCentralTensor_postManoeuvre_lpc_eq`, `fourthCentralTensor_postManoeuvre_lpc_eq`,
  `gaussianityMetricM3_postManoeuvre_lpc_eq`, and `gaussianityMetricM4_postManoeuvre_lpc_eq`,
  wiring the monitoring metrics `M₃` and `M₄` directly to `postManoeuvreMean`, `postManoeuvreCov`,
  `momentIndexSet`, `momentSinCoeff`, `momentCosCoeff`, `expectedSinMoment`, and
  `expectedCosMoment`.
* **Positive-definite non-Gaussianity witnesses**: `gaussianityMetricM3_postManoeuvre_pos`,
  `not_isGaussian_postManoeuvre_unit`, and `gaussianityMetricM4_postManoeuvre_pos`.
* **Range error initialisation**: `initialMean`, `initialCovariance`,
  `initialCovariance_posSemidef`, `initialCovariance_posDef`,
  `map_exp_initialPrior_eq_logNormalMeasure`, `integral_exp_initialPrior`,
  `variance_exp_initialPrior`, `relVariance_exp_initialPrior`,
  `tendsto_variance_exp_initialPrior_ratio`, `logRangeVar_sub_bound`,
  `initialRangeVar_approx_bound`, `tendsto_logRangeVar_div_sq`, and
  `tendsto_initialRangeVar_ratio`.

## Source correspondence

From `templateArxiv.tex` (`arXiv:2406.19599v1`):
* Subsection 4.2, and `\label{eq:M4}`:
  `thirdCentralTensor`, `fourthCentralTensor`, `gaussianityMetricM3`, `gaussianityMetricM4`,
  their identical vanishing on Gaussian measures, their closed-form evaluations on the
  post-manoeuvre LPC pushforward distribution via the first-, second-, and higher-order moment
  formulas, and strict positivity witnesses under a positive-definite Gaussian prior.
* Subsection 4.3: `initialMean`, `initialCovariance`,
  `initialCovariance_posSemidef`, `initialCovariance_posDef`,
  `map_exp_initialPrior_eq_logNormalMeasure`, `integral_exp_initialPrior`,
  `variance_exp_initialPrior`, `relVariance_exp_initialPrior`,
  `tendsto_variance_exp_initialPrior_ratio`, `logRangeVar_sub_bound`,
  `initialRangeVar_approx_bound`, `tendsto_logRangeVar_div_sq`, and
  `tendsto_initialRangeVar_ratio`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Matrix Real RealInnerProductSpace Topology

namespace Papers.arxiv_2406_19599

/-! ### 1. Gaussianity Monitoring via Third and Fourth Central Moments -/

section MomentMonitoring

/-- Third-order central moment tensor `𝔼[(x - μ)⊗³]` of a measure `ν` on `ℝ⁴`, indexed by
`(Fin 3 → Fin 4)`. -/
def thirdCentralTensor (ν : Measure (EuclideanSpace ℝ (Fin 4))) : ((_ : Fin 3) → Fin 4) → ℝ :=
  fun idx ↦ let m := ∫ x, x ∂ν; ∫ x, ∏ k : Fin 3, (x (idx k) - m (idx k)) ∂ν

/-- Definitional unfolding of `thirdCentralTensor`. -/
theorem thirdCentralTensor_def (ν : Measure (EuclideanSpace ℝ (Fin 4))) :
    thirdCentralTensor ν = fun idx ↦
      let m := ∫ x, x ∂ν; ∫ x, ∏ k : Fin 3, (x (idx k) - m (idx k)) ∂ν := by rfl

/-- Coordinate evaluation of `thirdCentralTensor` at a three-index tuple `idx`. -/
@[simp]
theorem thirdCentralTensor_apply (ν : Measure (EuclideanSpace ℝ (Fin 4)))
    (idx : (_ : Fin 3) → Fin 4) :
    thirdCentralTensor ν idx =
      ∫ x, ∏ k : Fin 3, (x (idx k) - (∫ y, y ∂ν) (idx k)) ∂ν := by rfl

/-- Fourth-order central moment tensor `𝔼[(x - μ)⊗⁴]` of a measure `ν` on `ℝ⁴`, indexed by
`(Fin 4 → Fin 4)`. -/
def fourthCentralTensor (ν : Measure (EuclideanSpace ℝ (Fin 4))) : ((_ : Fin 4) → Fin 4) → ℝ :=
  fun idx ↦ let m := ∫ x, x ∂ν; ∫ x, ∏ k : Fin 4, (x (idx k) - m (idx k)) ∂ν

/-- Definitional unfolding of `fourthCentralTensor`. -/
theorem fourthCentralTensor_def (ν : Measure (EuclideanSpace ℝ (Fin 4))) :
    fourthCentralTensor ν = fun idx ↦
      let m := ∫ x, x ∂ν; ∫ x, ∏ k : Fin 4, (x (idx k) - m (idx k)) ∂ν := by rfl

/-- Coordinate evaluation of `fourthCentralTensor` at a four-index tuple `idx`. -/
@[simp]
theorem fourthCentralTensor_apply (ν : Measure (EuclideanSpace ℝ (Fin 4)))
    (idx : (_ : Fin 4) → Fin 4) :
    fourthCentralTensor ν idx =
      ∫ x, ∏ k : Fin 4, (x (idx k) - (∫ y, y ∂ν) (idx k)) ∂ν := by rfl

/-- Third-moment Gaussianity monitoring metric `M₃ = ‖𝔼[(x - μ)⊗³]‖_F`. -/
def gaussianityMetricM3 (ν : Measure (EuclideanSpace ℝ (Fin 4))) : ℝ :=
  Matrix.frobeniusNorm (thirdCentralTensor ν)

/-- Definitional unfolding of `gaussianityMetricM3`. -/
theorem gaussianityMetricM3_def (ν : Measure (EuclideanSpace ℝ (Fin 4))) :
    gaussianityMetricM3 ν = Matrix.frobeniusNorm (thirdCentralTensor ν) := by rfl

/-- Fourth-moment Gaussianity monitoring metric `M₄ = ‖𝔼[(x - μ)⊗⁴] - 𝔼[(y - μ)⊗⁴]‖_F` where
`y ~ N(μ, Σ)` matches the first two moments of `ν`. -/
def gaussianityMetricM4 (ν : Measure (EuclideanSpace ℝ (Fin 4))) : ℝ :=
  Matrix.frobeniusNorm
    (fourthCentralTensor ν -
      fourthCentralTensor (multivariateGaussian (∫ x, x ∂ν) (TauCeti.covMatrix ν)))

/-- Definitional unfolding of `gaussianityMetricM4`. -/
theorem gaussianityMetricM4_def (ν : Measure (EuclideanSpace ℝ (Fin 4))) :
    gaussianityMetricM4 ν = Matrix.frobeniusNorm
      (fourthCentralTensor ν -
        fourthCentralTensor (multivariateGaussian (∫ x, x ∂ν) (TauCeti.covMatrix ν))) := by rfl

/-- The third-moment Gaussianity metric `M₃` is always nonnegative. -/
theorem gaussianityMetricM3_nonneg (ν : Measure (EuclideanSpace ℝ (Fin 4))) :
    0 ≤ gaussianityMetricM3 ν := Matrix.frobeniusNorm_nonneg _

/-- The fourth-moment Gaussianity metric `M₄` is always nonnegative. -/
theorem gaussianityMetricM4_nonneg (ν : Measure (EuclideanSpace ℝ (Fin 4))) :
    0 ≤ gaussianityMetricM4 ν := Matrix.frobeniusNorm_nonneg _

/-- Every multivariate Gaussian distribution has identically zero third central moment tensor. -/
@[simp]
theorem thirdCentralTensor_multivariateGaussian_eq_zero (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    thirdCentralTensor (multivariateGaussian μ S) = 0 := by
  ext idx
  rw [thirdCentralTensor_apply, integral_id_multivariateGaussian]
  exact TauCeti.Probability.integral_prod_sub_multivariateGaussian_eq_zero_of_odd
    μ S Finset.univ idx (by decide)

/-- The metric `M₃` vanishes identically on every multivariate Gaussian distribution. -/
@[simp]
theorem gaussianityMetricM3_multivariateGaussian (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    gaussianityMetricM3 (multivariateGaussian μ S) = 0 := by
  rw [gaussianityMetricM3_def, thirdCentralTensor_multivariateGaussian_eq_zero,
    Matrix.frobeniusNorm_zero]

/-- The metric `M₃` vanishes for every Gaussian measure on `ℝ⁴`. -/
theorem gaussianityMetricM3_eq_zero_of_isGaussian (ν : Measure (EuclideanSpace ℝ (Fin 4)))
    [IsGaussian ν] :
    gaussianityMetricM3 ν = 0 := by
  rw [gaussianityMetricM3_def]
  have hzero : thirdCentralTensor ν = 0 := by
    ext idx
    rw [thirdCentralTensor_apply]
    have hmean : ∀ k : Fin 3, ν[EuclideanSpace.proj (idx k)] = (∫ y, y ∂ν) (idx k) := fun k ↦ by
      simpa [EuclideanSpace.coe_proj] using IsGaussian.integral_dual (μ := ν)
        (EuclideanSpace.proj (idx k))
    have hodd := IsGaussian.integral_prod_sub_dual_eq_zero_of_odd ν
      (Finset.univ : Finset (Fin 3)) (fun k ↦ EuclideanSpace.proj (idx k)) (by decide)
    simp_rw [hmean] at hodd
    simpa [EuclideanSpace.coe_proj] using hodd
  rw [hzero, Matrix.frobeniusNorm_zero]

/-- Isserlis' formula for the fourth central moment tensor of a multivariate Gaussian `N(μ, S)`
with positive semidefinite covariance `S`. -/
theorem fourthCentralTensor_multivariateGaussian_eq (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (idx : (_ : Fin 4) → Fin 4) :
    fourthCentralTensor (multivariateGaussian μ S) idx =
      S (idx 0) (idx 1) * S (idx 2) (idx 3) +
      S (idx 0) (idx 2) * S (idx 1) (idx 3) +
      S (idx 0) (idx 3) * S (idx 1) (idx 2) := by
  rw [fourthCentralTensor_apply, integral_id_multivariateGaussian]
  simp only [Fin.prod_univ_four]
  exact TauCeti.Probability.integral_mul_mul_mul_sub_multivariateGaussian
    μ hS (idx 0) (idx 1) (idx 2) (idx 3)

private lemma eq_multivariateGaussian_integral_covMatrix
    (ν : Measure (EuclideanSpace ℝ (Fin 4))) [IsGaussian ν] :
    ν = multivariateGaussian (∫ x, x ∂ν) (TauCeti.covMatrix ν) := by
  have hS : (TauCeti.covMatrix ν).PosSemidef :=
    TauCeti.posSemidef_covMatrix ν IsGaussian.memLp_two_id
  apply IsGaussian.ext
  · exact integral_id_multivariateGaussian.symm
  · ext x y
    rw [TauCeti.covarianceBilin_eq_covMatrix ν IsGaussian.memLp_two_id x y,
      ProbabilityTheory.covarianceBilin_multivariateGaussian hS x y]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    exact congrArg (x.ofLp ⬝ᵥ ·)
      (Matrix.ofLp_toLpLin (p := 2) (q := 2) (TauCeti.covMatrix ν) y)

/-- The metric `M₄` vanishes identically on every Gaussian measure on `ℝ⁴`. -/
theorem gaussianityMetricM4_eq_zero_of_isGaussian (ν : Measure (EuclideanSpace ℝ (Fin 4)))
    [IsGaussian ν] :
    gaussianityMetricM4 ν = 0 := by
  rw [gaussianityMetricM4_def]
  conv_lhs => arg 1; arg 1; rw [eq_multivariateGaussian_integral_covMatrix ν]
  rw [sub_self, Matrix.frobeniusNorm_zero]

/-- The metric `M₄` vanishes identically on every multivariate Gaussian distribution `N(μ, S)`. -/
@[simp]
theorem gaussianityMetricM4_multivariateGaussian (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    gaussianityMetricM4 (multivariateGaussian μ S) = 0 :=
  gaussianityMetricM4_eq_zero_of_isGaussian (multivariateGaussian μ S)

/-- Explicit Isserlis formula for the moment-matched Gaussian fourth central tensor in `M₄`. -/
theorem fourthCentralTensor_covMatrix_multivariateGaussian_eq (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (idx : (_ : Fin 4) → Fin 4) :
    fourthCentralTensor
        (multivariateGaussian (∫ x, x ∂multivariateGaussian μ S)
          (TauCeti.covMatrix (multivariateGaussian μ S))) idx =
      S (idx 0) (idx 1) * S (idx 2) (idx 3) +
      S (idx 0) (idx 2) * S (idx 1) (idx 3) +
      S (idx 0) (idx 3) * S (idx 1) (idx 2) := by
  rw [integral_id_multivariateGaussian, TauCeti.Probability.covMatrix_multivariateGaussian μ hS]
  exact fourthCentralTensor_multivariateGaussian_eq μ hS idx

/-! #### Closed-Form Post-Manoeuvre Central Moments and Monitoring Metrics -/

/-- Closed-form Isserlis evaluation of the moment-matched Gaussian fourth central moment tensor
`𝔼[(y - μ⁺)⊗⁴]` for `y ~ N(μ⁺, Σ⁺)` matching the post-manoeuvre LPC distribution. -/
theorem fourthCentralTensor_matchedGaussian_postManoeuvre_lpc (Δvx Δvy : ℝ)
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (idx : (_ : Fin 4) → Fin 4) :
    fourthCentralTensor
        (multivariateGaussian
          (∫ x, x ∂((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)))
          (TauCeti.covMatrix ((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy))))
        idx =
      postManoeuvreCov Δvx Δvy μ S (idx 0) (idx 1) *
          postManoeuvreCov Δvx Δvy μ S (idx 2) (idx 3) +
        postManoeuvreCov Δvx Δvy μ S (idx 0) (idx 2) *
          postManoeuvreCov Δvx Δvy μ S (idx 1) (idx 3) +
        postManoeuvreCov Δvx Δvy μ S (idx 0) (idx 3) *
          postManoeuvreCov Δvx Δvy μ S (idx 1) (idx 2) := by
  rw [integral_id_postManoeuvre_lpc Δvx Δvy μ hS, covMatrix_postManoeuvre_lpc Δvx Δvy μ hS]
  exact fourthCentralTensor_multivariateGaussian_eq
    (postManoeuvreMean Δvx Δvy μ S) (posSemidef_postManoeuvreCov Δvx Δvy μ hS) idx

/-- Coordinate-occurrence exponent multi-index counting how many indices `k ∈ s` map to each
state coordinate `j : Fin 4` under `idx : Fin r → Fin 4`. -/
def tupleExponents {r : ℕ} (idx : Fin r → Fin 4) (s : Finset (Fin r)) : Fin 4 → ℕ :=
  fun j ↦ (s.filter fun k ↦ idx k = j).card

/-- Definitional unfolding of `tupleExponents`. -/
theorem tupleExponents_def {r : ℕ} (idx : Fin r → Fin 4) (s : Finset (Fin r)) :
    tupleExponents idx s = fun j ↦ (s.filter fun k ↦ idx k = j).card := by rfl

/-- Coordinatewise evaluation of `tupleExponents`. -/
@[simp]
theorem tupleExponents_apply {r : ℕ} (idx : Fin r → Fin 4) (s : Finset (Fin r)) (j : Fin 4) :
    tupleExponents idx s j = (s.filter fun k ↦ idx k = j).card := by rfl

/-- On the empty index subset, `tupleExponents` vanishes identically. -/
@[simp]
theorem tupleExponents_empty {r : ℕ} (idx : Fin r → Fin 4) :
    tupleExponents idx ∅ = 0 := by
  ext j
  simp

/-- Summing `tupleExponents idx s` over all four state coordinates recovers `s.card`. -/
theorem sum_tupleExponents {r : ℕ} (idx : Fin r → Fin 4) (s : Finset (Fin r)) :
    ∑ j : Fin 4, tupleExponents idx s j = s.card := by
  simp only [tupleExponents_apply]
  exact (Finset.card_eq_sum_card_fiberwise (f := idx) (t := Finset.univ)
    fun k _ ↦ Finset.mem_univ (idx k)).symm

/-- Reindexing a product of `y (idx k)` over `k ∈ s` into a four-coordinate monomial product with
exponent multi-index `tupleExponents idx s`. -/
theorem prod_eq_prod_pow_tupleExponents {r : ℕ} {M : Type*} [CommMonoid M] (y : Fin 4 → M)
    (idx : Fin r → Fin 4) (s : Finset (Fin r)) :
    (∏ k ∈ s, y (idx k)) = ∏ j : Fin 4, y j ^ tupleExponents idx s j := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := idx) (t := Finset.univ)
    (fun k _ ↦ Finset.mem_univ (idx k)) (fun k ↦ y (idx k))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hcongr : (∏ k ∈ s.filter (fun k ↦ idx k = j), y (idx k)) =
      ∏ _k ∈ s.filter (fun k ↦ idx k = j), y j :=
    Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
  rw [hcongr, Finset.prod_const, tupleExponents_apply]

private lemma prod_sub_eq_sum_finset {r : ℕ} (y m : Fin 4 → ℝ) (idx : Fin r → Fin 4) :
    (∏ k : Fin r, (y (idx k) - m (idx k))) =
      ∑ s : Finset (Fin r),
        (-1 : ℝ) ^ (r - s.card) * (∏ k ∈ sᶜ, m (idx k)) * (∏ k ∈ s, y (idx k)) := by
  have hsub : (∏ k : Fin r, (y (idx k) - m (idx k))) =
      ∏ k ∈ (Finset.univ : Finset (Fin r)), (y (idx k) + -m (idx k)) :=
    Finset.prod_congr rfl fun _ _ ↦ sub_eq_add_neg _ _
  rw [hsub, Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcompl : (Finset.univ : Finset (Fin r)) \ s = sᶜ := by ext k; simp
  have hneg : (∏ k ∈ sᶜ, -m (idx k)) = (-1 : ℝ) ^ (r - s.card) * ∏ k ∈ sᶜ, m (idx k) := by
    have hmul : (∏ k ∈ sᶜ, -m (idx k)) = ∏ k ∈ sᶜ, ((-1 : ℝ) * m (idx k)) :=
      Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [hmul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  rw [hcompl, hneg]
  ring

private lemma centralProd_postManoeuvre_lpc_eq {r : ℕ} (Δvx Δvy : ℝ)
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (idx : Fin r → Fin 4) :
    ∫ y : EuclideanSpace ℝ (Fin 4),
        (∏ k : Fin r,
          (y (idx k) -
            (∫ z, z ∂((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy))) (idx k)))
        ∂((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)) =
      ∑ s : Finset (Fin r),
        (-1 : ℝ) ^ (r - s.card) * (∏ k ∈ sᶜ, postManoeuvreMean Δvx Δvy μ S (idx k)) *
          ∑ pm ∈ momentIndexSet (tupleExponents idx s), ∑ n ∈ Finset.range (pm.2 + 1),
            (momentSinCoeff (turnCoeffA Δvx Δvy) (turnCoeffB Δvx Δvy)
                (tupleExponents idx s) pm.1 pm.2 n *
              expectedSinMoment μ S pm.1 pm.2 n +
            momentCosCoeff (turnCoeffA Δvx Δvy) (turnCoeffB Δvx Δvy)
                (tupleExponents idx s) pm.1 pm.2 n *
              expectedCosMoment μ S pm.1 pm.2 n) := by
  rw [integral_id_postManoeuvre_lpc Δvx Δvy μ hS]
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        ∏ k : Fin r, (y (idx k) - postManoeuvreMean Δvx Δvy μ S (idx k)))
      ((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)) :=
    (Finset.measurable_prod Finset.univ fun k _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (idx k)).continuous.sub
        continuous_const).measurable).aestronglyMeasurable
  rw [integral_map (measurable_lpcTurnMap Δvx Δvy).aemeasurable hmeas]
  have hcongr : (∫ x : EuclideanSpace ℝ (Fin 4),
      (∏ k : Fin r, (lpcTurnMap Δvx Δvy x (idx k) - postManoeuvreMean Δvx Δvy μ S (idx k)))
      ∂(multivariateGaussian μ S)) =
      ∫ x : EuclideanSpace ℝ (Fin 4),
        (∑ s : Finset (Fin r),
          ((-1 : ℝ) ^ (r - s.card) * ∏ k ∈ sᶜ, postManoeuvreMean Δvx Δvy μ S (idx k)) *
            (∏ j : Fin 4, lpcTurnMap Δvx Δvy x j ^ tupleExponents idx s j))
        ∂(multivariateGaussian μ S) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [prod_sub_eq_sum_finset (fun j ↦ lpcTurnMap Δvx Δvy x j)
      (fun j ↦ postManoeuvreMean Δvx Δvy μ S j) idx]
    exact Finset.sum_congr rfl fun s _ ↦
      congrArg (_ * ·)
        (prod_eq_prod_pow_tupleExponents (fun j ↦ lpcTurnMap Δvx Δvy x j) idx s)
  rw [hcongr, integral_finsetSum Finset.univ fun s _ ↦
    (integrable_prod_pow_lpcTurnMap Δvx Δvy (tupleExponents idx s) μ S).const_mul _]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_const_mul, integral_lpcTurnMap_prod_pow_eq_sum Δvx Δvy μ S (tupleExponents idx s)]

/-- Closed-form expansion of the third central moment tensor `𝔼[(x⁺ - μ⁺)⊗³]` of the
post-manoeuvre LPC distribution in terms of `postManoeuvreMean` and the elementary Gaussian
trigonometric-exponential moments `expectedSinMoment` and `expectedCosMoment`. -/
theorem thirdCentralTensor_postManoeuvre_lpc_eq (Δvx Δvy : ℝ)
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (idx : (_ : Fin 3) → Fin 4) :
    thirdCentralTensor ((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)) idx =
      ∑ s : Finset (Fin 3),
        (-1 : ℝ) ^ (3 - s.card) * (∏ k ∈ sᶜ, postManoeuvreMean Δvx Δvy μ S (idx k)) *
          ∑ pm ∈ momentIndexSet (tupleExponents idx s), ∑ n ∈ Finset.range (pm.2 + 1),
            (momentSinCoeff (turnCoeffA Δvx Δvy) (turnCoeffB Δvx Δvy)
                (tupleExponents idx s) pm.1 pm.2 n *
              expectedSinMoment μ S pm.1 pm.2 n +
            momentCosCoeff (turnCoeffA Δvx Δvy) (turnCoeffB Δvx Δvy)
                (tupleExponents idx s) pm.1 pm.2 n *
              expectedCosMoment μ S pm.1 pm.2 n) := by
  rw [thirdCentralTensor_apply]
  exact centralProd_postManoeuvre_lpc_eq Δvx Δvy μ hS idx

/-- Closed-form expansion of the fourth central moment tensor `𝔼[(x⁺ - μ⁺)⊗⁴]` of the
post-manoeuvre LPC distribution in terms of `postManoeuvreMean` and the elementary Gaussian
trigonometric-exponential moments `expectedSinMoment` and `expectedCosMoment`. -/
theorem fourthCentralTensor_postManoeuvre_lpc_eq (Δvx Δvy : ℝ)
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (idx : (_ : Fin 4) → Fin 4) :
    fourthCentralTensor ((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)) idx =
      ∑ s : Finset (Fin 4),
        (-1 : ℝ) ^ (4 - s.card) * (∏ k ∈ sᶜ, postManoeuvreMean Δvx Δvy μ S (idx k)) *
          ∑ pm ∈ momentIndexSet (tupleExponents idx s), ∑ n ∈ Finset.range (pm.2 + 1),
            (momentSinCoeff (turnCoeffA Δvx Δvy) (turnCoeffB Δvx Δvy)
                (tupleExponents idx s) pm.1 pm.2 n *
              expectedSinMoment μ S pm.1 pm.2 n +
            momentCosCoeff (turnCoeffA Δvx Δvy) (turnCoeffB Δvx Δvy)
                (tupleExponents idx s) pm.1 pm.2 n *
              expectedCosMoment μ S pm.1 pm.2 n) := by
  rw [fourthCentralTensor_apply]
  exact centralProd_postManoeuvre_lpc_eq Δvx Δvy μ hS idx

/-- Closed-form evaluation of the third-moment Gaussianity monitoring metric `M₃` on the
post-manoeuvre LPC distribution `(multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)`. -/
theorem gaussianityMetricM3_postManoeuvre_lpc_eq (Δvx Δvy : ℝ)
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    gaussianityMetricM3 ((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)) =
      Matrix.frobeniusNorm fun idx : (_ : Fin 3) → Fin 4 ↦
        ∑ s : Finset (Fin 3),
          (-1 : ℝ) ^ (3 - s.card) * (∏ k ∈ sᶜ, postManoeuvreMean Δvx Δvy μ S (idx k)) *
            ∑ pm ∈ momentIndexSet (tupleExponents idx s), ∑ n ∈ Finset.range (pm.2 + 1),
              (momentSinCoeff (turnCoeffA Δvx Δvy) (turnCoeffB Δvx Δvy)
                  (tupleExponents idx s) pm.1 pm.2 n *
                expectedSinMoment μ S pm.1 pm.2 n +
              momentCosCoeff (turnCoeffA Δvx Δvy) (turnCoeffB Δvx Δvy)
                  (tupleExponents idx s) pm.1 pm.2 n *
                expectedCosMoment μ S pm.1 pm.2 n) := by
  rw [gaussianityMetricM3_def]
  congr 1
  ext idx
  exact thirdCentralTensor_postManoeuvre_lpc_eq Δvx Δvy μ hS idx

/-- Closed-form evaluation of the fourth-moment Gaussianity monitoring metric `M₄` on the
post-manoeuvre LPC distribution `(multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)`, combining
the higher-moment sum expansion with the Isserlis tensor of `postManoeuvreCov`. -/
theorem gaussianityMetricM4_postManoeuvre_lpc_eq (Δvx Δvy : ℝ)
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    gaussianityMetricM4 ((multivariateGaussian μ S).map (lpcTurnMap Δvx Δvy)) =
      Matrix.frobeniusNorm fun idx : (_ : Fin 4) → Fin 4 ↦
        (∑ s : Finset (Fin 4),
          (-1 : ℝ) ^ (4 - s.card) * (∏ k ∈ sᶜ, postManoeuvreMean Δvx Δvy μ S (idx k)) *
            ∑ pm ∈ momentIndexSet (tupleExponents idx s), ∑ n ∈ Finset.range (pm.2 + 1),
              (momentSinCoeff (turnCoeffA Δvx Δvy) (turnCoeffB Δvx Δvy)
                  (tupleExponents idx s) pm.1 pm.2 n *
                expectedSinMoment μ S pm.1 pm.2 n +
              momentCosCoeff (turnCoeffA Δvx Δvy) (turnCoeffB Δvx Δvy)
                  (tupleExponents idx s) pm.1 pm.2 n *
                expectedCosMoment μ S pm.1 pm.2 n)) -
          (postManoeuvreCov Δvx Δvy μ S (idx 0) (idx 1) *
              postManoeuvreCov Δvx Δvy μ S (idx 2) (idx 3) +
            postManoeuvreCov Δvx Δvy μ S (idx 0) (idx 2) *
              postManoeuvreCov Δvx Δvy μ S (idx 1) (idx 3) +
            postManoeuvreCov Δvx Δvy μ S (idx 0) (idx 3) *
              postManoeuvreCov Δvx Δvy μ S (idx 1) (idx 2)) := by
  rw [gaussianityMetricM4_def]
  congr 1
  ext idx
  rw [Pi.sub_apply, fourthCentralTensor_postManoeuvre_lpc_eq Δvx Δvy μ hS idx,
    fourthCentralTensor_matchedGaussian_postManoeuvre_lpc Δvx Δvy μ hS idx]

/-! #### Positive-Definite Non-Gaussianity Witnesses -/

private def witnessTilt (m n : ℝ) : Fin 4 → ℂ :=
  fun i ↦ if i = 0 then Complex.I * n else if i = 3 then -(m : ℂ) else 0

private lemma witnessTilt_sum (m n : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (∑ i : Fin 4, witnessTilt m n i * (x i : ℂ)) = -(m : ℂ) * x 3 + Complex.I * n * x 0 := by
  simp only [Fin.sum_univ_four, witnessTilt]; norm_num; ring

private lemma cexp_witnessTilt_re (k : ℕ) (m n : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0) * (x 1 : ℂ) ^ k).re =
      x 1 ^ k * Real.exp (-m * x 3) * Real.cos (n * x 0) := by
  have harg : -(m : ℂ) * (x 3 : ℂ) + Complex.I * (n : ℂ) * (x 0 : ℂ) =
      ((-m * x 3 : ℝ) : ℂ) + ((n * x 0 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have he : Complex.exp ((-m * x 3 : ℝ) : ℂ) *
      (Complex.cos ((n * x 0 : ℝ) : ℂ) + Complex.sin ((n * x 0 : ℝ) : ℂ) * Complex.I) =
      ((Real.exp (-m * x 3) * Real.cos (n * x 0) : ℝ) : ℂ) +
        ((Real.exp (-m * x 3) * Real.sin (n * x 0) : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  rw [harg, Complex.exp_add_mul_I, he, ← Complex.ofReal_pow, mul_comm, Complex.re_ofReal_mul,
    Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  ring

private def evalCoord1Mom : ℕ → ℝ | 0 => 1 | 2 => 1 | 4 => 3 | _ => 0

private def trigMonom (t : ℝ × ℕ × ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  t.1 * (x 1 ^ t.2.1 * Real.exp (-t.2.2.1 * x 3) * Real.cos (t.2.2.2 * x 0))

private lemma cos_sq_eq (θ : ℝ) : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by
  rw [Real.cos_sq]; ring

private lemma cos_cube_eq (θ : ℝ) :
    Real.cos θ ^ 3 = (3 * Real.cos θ + Real.cos (3 * θ)) / 4 := by linarith [Real.cos_three_mul θ]

private lemma cos_fourth_eq (θ : ℝ) :
    Real.cos θ ^ 4 = (3 + 4 * Real.cos (2 * θ) + Real.cos (4 * θ)) / 8 := by
  have hc2 : Real.cos (2 * θ) ^ 2 = (1 + Real.cos (4 * θ)) / 2 := by
    rw [cos_sq_eq, show 2 * (2 * θ) = 4 * θ by ring]
  calc Real.cos θ ^ 4 = (Real.cos θ ^ 2) ^ 2 := by ring
    _ = (1 + 2 * Real.cos (2 * θ) + Real.cos (2 * θ) ^ 2) / 4 := by rw [cos_sq_eq]; ring
    _ = _ := by rw [hc2]; ring

private lemma exp_neg_pow_eq (r : ℝ) (k : ℕ) : Real.exp (-r) ^ k = Real.exp (-(k : ℝ) * r) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma integrable_coord1_cexp (k : ℕ) (m n : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
        Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0) * (x 1 : ℂ) ^ k)
      (multivariateGaussian 0 (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
  refine (integrable_prod_pow_mul_cexp_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4))
    (1 : Matrix (Fin 4) (Fin 4) ℝ) (Finsupp.single (1 : Fin 4) k)
    (witnessTilt m n)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  have hprod : (∏ i : Fin 4, (x i : ℂ) ^ (Finsupp.single (1 : Fin 4) k i)) = (x 1 : ℂ) ^ k := by
    rw [Fin.prod_univ_four]; simp
  change (∏ i : Fin 4, (x i : ℂ) ^ (Finsupp.single (1 : Fin 4) k i)) *
      Complex.exp (∑ i : Fin 4, witnessTilt m n i * (x i : ℂ)) = _
  rw [hprod, witnessTilt_sum m n x, mul_comm]

private lemma integrable_coord1_pow_mul_exp_cos (k : ℕ) (m n : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
        x 1 ^ k * Real.exp (-m * x 3) * Real.cos (n * x 0))
      (multivariateGaussian 0 (1 : Matrix (Fin 4) (Fin 4) ℝ)) :=
  (integrable_coord1_cexp k m n).re.congr
    (Filter.Eventually.of_forall fun x ↦ cexp_witnessTilt_re k m n x)

private lemma integral_coord1_pow_mul_exp_cos_re (k : ℕ) (m n : ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin 4),
        Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0) * (x 1 : ℂ) ^ k
        ∂(multivariateGaussian 0 (1 : Matrix (Fin 4) (Fin 4) ℝ))).re =
      ∫ x : EuclideanSpace ℝ (Fin 4),
        x 1 ^ k * Real.exp (-m * x 3) * Real.cos (n * x 0)
        ∂(multivariateGaussian 0 (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
  have hre : (∫ x, (Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0) * (x 1 : ℂ) ^ k).re
        ∂(multivariateGaussian 0 (1 : Matrix (Fin 4) (Fin 4) ℝ))) =
      (∫ x, Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0) * (x 1 : ℂ) ^ k
        ∂(multivariateGaussian 0 (1 : Matrix (Fin 4) (Fin 4) ℝ))).re :=
    integral_re (integrable_coord1_cexp k m n)
  rw [← hre]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ cexp_witnessTilt_re k m n x)

private lemma integral_coord1_pow_mul_cexp_succ_succ (k : ℕ) (m n : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 4),
        Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0) * (x 1 : ℂ) ^ (k + 2)
        ∂(multivariateGaussian 0 (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
      ((k + 1 : ℕ) : ℂ) * ∫ x : EuclideanSpace ℝ (Fin 4),
        Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0) * (x 1 : ℂ) ^ k
        ∂(multivariateGaussian 0 (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
  have hrec := integral_cexp_mul_prod_pow_rec (0 : EuclideanSpace ℝ (Fin 4))
    Matrix.PosSemidef.one (Finsupp.single (1 : Fin 4) (k + 2)) (witnessTilt m n) 1 (by simp)
  have hprod_id : ∀ (r : ℕ) (x : EuclideanSpace ℝ (Fin 4)),
      (∏ i : Fin 4, (x i : ℂ) ^ (Finsupp.single (1 : Fin 4) r i)) = (x 1 : ℂ) ^ r := fun r x ↦ by
    rw [Fin.prod_univ_four]; simp
  have hsub2 : Finsupp.single (1 : Fin 4) (k + 2) - Finsupp.single (1 : Fin 4) 2 =
      Finsupp.single (1 : Fin 4) k := by ext i; by_cases hi : i = 1 <;> simp [hi]
  have hfirst : ((0 : EuclideanSpace ℝ (Fin 4)) 1 : ℂ) +
      ∑ j : Fin 4, ((1 : Matrix (Fin 4) (Fin 4) ℝ) 1 j : ℂ) * witnessTilt m n j = 0 := by
    simp [Fin.sum_univ_four, witnessTilt]
  have hthird : ∑ j ∈ Finset.univ.erase (1 : Fin 4),
      ((Finsupp.single (1 : Fin 4) (k + 2) j : ℕ) : ℂ) * ((1 : Matrix (Fin 4) (Fin 4) ℝ) j 1 : ℂ) *
        ∫ x : EuclideanSpace ℝ (Fin 4),
          Complex.exp (∑ i : Fin 4, witnessTilt m n i * (x i : ℂ)) *
            (∏ i : Fin 4, (x i : ℂ) ^ (((Finsupp.single (1 : Fin 4) (k + 2) -
              Finsupp.single j 1 - Finsupp.single (1 : Fin 4) 1) : Fin 4 →₀ ℕ) i))
          ∂(multivariateGaussian 0 (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [hfirst, zero_mul, zero_add, hthird, add_zero, hsub2] at hrec
  simp only [Finsupp.single_eq_same, Matrix.one_apply_eq, Complex.ofReal_one, mul_one] at hrec
  rw [show k + 2 - 1 = k + 1 by omega] at hrec
  simpa only [witnessTilt_sum, hprod_id] using hrec

private lemma integral_coord1_one_mul_cexp (m n : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 4),
        Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0) * (x 1 : ℂ)
        ∂(multivariateGaussian 0 (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 0 := by
  have hcoord := integral_coord_mul_cexp_sum_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 4)) Matrix.PosSemidef.one (witnessTilt m n) 1
  have hzero : ((0 : EuclideanSpace ℝ (Fin 4)) 1 : ℂ) +
      ∑ l : Fin 4, ((1 : Matrix (Fin 4) (Fin 4) ℝ) 1 l : ℂ) * witnessTilt m n l = 0 := by
    simp [Fin.sum_univ_four, witnessTilt]
  rw [hzero, zero_mul] at hcoord
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans hcoord
  rw [witnessTilt_sum m n x, mul_comm]

private lemma integral_coord1_pow_mul_exp_cos_of_le (k : ℕ) (hk : k ≤ 4) (m n : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 4), x 1 ^ k * Real.exp (-m * x 3) * Real.cos (n * x 0)
        ∂(multivariateGaussian 0 (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
      evalCoord1Mom k * Real.exp ((m ^ 2 - n ^ 2) / 2) := by
  have h0 : ∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-m * x 3) * Real.cos (n * x 0)
      ∂(multivariateGaussian 0 (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
      Real.exp ((m ^ 2 - n ^ 2) / 2) := by
    have h := integral_exp_mul_cos_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 4)) Matrix.PosSemidef.one m n
    simp only [PiLp.zero_apply, mul_zero, zero_sub, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 4) ≠ 3), sub_zero, Real.cos_zero, mul_one] at h
    convert h using 2; ring
  have h2 : ∫ x : EuclideanSpace ℝ (Fin 4), x 1 ^ 2 * Real.exp (-m * x 3) * Real.cos (n * x 0)
      ∂(multivariateGaussian 0 (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
      Real.exp ((m ^ 2 - n ^ 2) / 2) := by
    have h := congrArg Complex.re (integral_coord1_pow_mul_cexp_succ_succ 0 m n)
    simp only [zero_add, Nat.cast_one, one_mul, pow_zero, mul_one] at h
    have hr := integral_coord1_pow_mul_exp_cos_re 0 m n
    simp only [pow_zero, mul_one, one_mul] at hr
    rw [integral_coord1_pow_mul_exp_cos_re 2 m n, hr, h0] at h; exact h
  interval_cases k
  · simp only [pow_zero, one_mul, evalCoord1Mom]; exact h0
  · have h := congrArg Complex.re (integral_coord1_one_mul_cexp m n)
    have hr := integral_coord1_pow_mul_exp_cos_re 1 m n
    simp only [pow_one] at hr; simpa [evalCoord1Mom] using hr.symm.trans h
  · simpa [evalCoord1Mom] using h2
  · have h := congrArg Complex.re (integral_coord1_pow_mul_cexp_succ_succ 1 m n)
    rw [integral_coord1_pow_mul_exp_cos_re 3 m n] at h
    simp only [pow_one, integral_coord1_one_mul_cexp, mul_zero] at h
    simpa [evalCoord1Mom] using h
  · have h := congrArg Complex.re (integral_coord1_pow_mul_cexp_succ_succ 2 m n)
    rw [integral_coord1_pow_mul_exp_cos_re 4 m n] at h
    have hre2 : ((((2 : ℕ) + 1 : ℕ) : ℂ) * ∫ x : EuclideanSpace ℝ (Fin 4),
          Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0) * (x 1 : ℂ) ^ 2
          ∂(multivariateGaussian 0 (1 : Matrix (Fin 4) (Fin 4) ℝ))).re =
        3 * Real.exp ((m ^ 2 - n ^ 2) / 2) := by
      rw [show (((2 : ℕ) + 1 : ℕ) : ℂ) = (3 : ℝ) by norm_num, Complex.re_ofReal_mul,
        integral_coord1_pow_mul_exp_cos_re 2 m n, h2]
    simpa [evalCoord1Mom] using h.trans hre2

private lemma integral_sum_trigMonom_eval (l : List (ℝ × ℕ × ℝ × ℝ)) (hl : ∀ t ∈ l, t.2.1 ≤ 4) :
    Integrable (fun x ↦ (l.map fun t ↦ trigMonom t x).sum)
      (multivariateGaussian 0 (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
    ∫ x, (l.map fun t ↦ trigMonom t x).sum
      ∂(multivariateGaussian 0 (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
      (l.map fun t ↦
        t.1 * (evalCoord1Mom t.2.1 * Real.exp ((t.2.2.1 ^ 2 - t.2.2.2 ^ 2) / 2))).sum := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    have ih' := ih fun s hs ↦ hl s (by simp [hs])
    simp only [List.map_cons, List.sum_cons]
    have ht : Integrable (fun x ↦ trigMonom t x)
        (multivariateGaussian 0 (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
      simpa only [trigMonom] using
        (integrable_coord1_pow_mul_exp_cos t.2.1 t.2.2.1 t.2.2.2).const_mul t.1
    refine ⟨(ht.add ih'.1).congr (Filter.Eventually.of_forall fun x ↦ Pi.add_apply _ _ x), ?_⟩
    rw [integral_add ht ih'.1, ← ih'.2]
    congr 1
    simpa only [trigMonom] using (integral_const_mul t.1 _).trans
      (congrArg (t.1 * ·)
        (integral_coord1_pow_mul_exp_cos_of_le t.2.1 (hl t (by simp)) t.2.2.1 t.2.2.2))

private lemma witness_mean_one :
    (∫ y : EuclideanSpace ℝ (Fin 4), y
      ∂((multivariateGaussian 0 (1 : Matrix (Fin 4) (Fin 4) ℝ)).map (lpcTurnMap 1 0))) 1 = -1 := by
  rw [integral_id_postManoeuvre_lpc 1 0 0 Matrix.PosSemidef.one, postManoeuvreMean_apply]
  simp only [PiLp.zero_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 4) ≠ 3), turnCoeffA_one, turnCoeffB_one]
  norm_num

private lemma witness_thirdCentralTensor_111 :
    thirdCentralTensor
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4))
          (1 : Matrix (Fin 4) (Fin 4) ℝ)).map (lpcTurnMap 1 0))
        (fun _ ↦ 1) = -(3 / 4 : ℝ) * (Real.exp 2 - 1) ^ 2 := by
  let ν₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4)) (1 : Matrix (Fin 4) (Fin 4) ℝ)
  let ν := ν₀.map (lpcTurnMap 1 0)
  rw [thirdCentralTensor_apply, witness_mean_one]
  simp only [Fin.prod_univ_three, sub_neg_eq_add]
  have hmap : (∫ y : EuclideanSpace ℝ (Fin 4), (y 1 + 1) * (y 1 + 1) * (y 1 + 1) ∂ν) =
      ∫ x : EuclideanSpace ℝ (Fin 4), (x 1 + (1 - Real.exp (-x 3) * Real.cos (x 0))) ^ 3 ∂ν₀ := by
    rw [integral_map (measurable_lpcTurnMap 1 0).aemeasurable (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [lpcTurnMap_apply_one, lpcTurnPerturbBeta_apply, one_mul, zero_mul, sub_zero]
    ring
  let l₃ : List (ℝ × ℕ × ℝ × ℝ) :=
    [(1, 3, 0, 0), (3, 2, 0, 0), (-3, 2, 1, 1), (3, 1, 0, 0), (-6, 1, 1, 1),
      (3 / 2, 1, 2, 0), (3 / 2, 1, 2, 2), (1, 0, 0, 0), (-3, 0, 1, 1),
      (3 / 2, 0, 2, 0), (3 / 2, 0, 2, 2), (-3 / 4, 0, 3, 1), (-1 / 4, 0, 3, 3)]
  have hcub : ∀ x : EuclideanSpace ℝ (Fin 4),
      (x 1 + (1 - Real.exp (-x 3) * Real.cos (x 0))) ^ 3 =
        (l₃.map fun t ↦ trigMonom t x).sum := by
    intro x
    dsimp only [l₃, trigMonom, List.map, List.sum_cons, List.sum_nil]
    simp only [neg_zero, zero_mul, Real.exp_zero, Real.cos_zero, mul_one, one_mul, pow_zero,
      pow_one]
    calc (x 1 + (1 - Real.exp (-x 3) * Real.cos (x 0))) ^ 3
        = x 1 ^ 3 + 3 * x 1 ^ 2 - 3 * (x 1 ^ 2 * Real.exp (-x 3) * Real.cos (x 0)) +
            3 * x 1 - 6 * (x 1 * Real.exp (-x 3) * Real.cos (x 0)) +
            3 * (x 1 * Real.exp (-x 3) ^ 2 * Real.cos (x 0) ^ 2) +
            (1 - 3 * (Real.exp (-x 3) * Real.cos (x 0)) +
              3 * (Real.exp (-x 3) ^ 2 * Real.cos (x 0) ^ 2) -
              Real.exp (-x 3) ^ 3 * Real.cos (x 0) ^ 3) := by ring
      _ = _ := by
          rw [cos_sq_eq, cos_cube_eq, exp_neg_pow_eq (x 3) 2, exp_neg_pow_eq (x 3) 3]
          norm_num; ring
  rw [hmap, show (fun x ↦ (x 1 + (1 - Real.exp (-x 3) * Real.cos (x 0))) ^ 3) =
      fun x ↦ (l₃.map fun t ↦ trigMonom t x).sum from funext hcub,
    (integral_sum_trigMonom_eval l₃ (by simp [l₃])).2]
  dsimp only [l₃, evalCoord1Mom, List.map, List.sum_cons, List.sum_nil]
  norm_num
  rw [show Real.exp 4 = Real.exp 2 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]; ring

/-- Non-vacuity and non-Gaussianity witness: for the nondegenerate unit Gaussian prior `N(0, I)`
and ownship turn `Δvx = 1, Δvy = 0`, the third-moment metric `M₃` is strictly positive. -/
theorem gaussianityMetricM3_postManoeuvre_pos :
    0 < gaussianityMetricM3
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4))
        (1 : Matrix (Fin 4) (Fin 4) ℝ)).map (lpcTurnMap 1 0)) := by
  have hne : thirdCentralTensor
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4))
        (1 : Matrix (Fin 4) (Fin 4) ℝ)).map (lpcTurnMap 1 0)) ≠ 0 := by
    intro h0
    have h111 := congrFun h0 (fun _ ↦ 1)
    rw [witness_thirdCentralTensor_111] at h111; simp only [Pi.zero_apply] at h111
    have hsq : 0 < (Real.exp 2 - 1) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num)))
    linarith
  rw [gaussianityMetricM3_def]
  exact lt_of_le_of_ne (Matrix.frobeniusNorm_nonneg _)
    (Ne.symm (mt (Matrix.frobeniusNorm_eq_zero _).mp hne))

/-- Non-Gaussianity of the post-manoeuvre distribution
`(multivariateGaussian 0 1).map (lpcTurnMap 1 0)` for the unit Gaussian prior and unit ownship
velocity change along the first axis, witnessed by the strict positivity of `M₃`. -/
theorem not_isGaussian_postManoeuvre_unit :
    ¬ IsGaussian ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4))
      (1 : Matrix (Fin 4) (Fin 4) ℝ)).map (lpcTurnMap 1 0)) := by
  intro hg
  have h0 := gaussianityMetricM3_eq_zero_of_isGaussian
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4))
      (1 : Matrix (Fin 4) (Fin 4) ℝ)).map (lpcTurnMap 1 0))
  linarith [gaussianityMetricM3_postManoeuvre_pos]

/-- Non-vacuity witness for `M₄`: for the nondegenerate unit Gaussian prior `N(0, I)` and
ownship turn `Δvx = 1, Δvy = 0`, the fourth-moment metric `M₄` is strictly positive. -/
theorem gaussianityMetricM4_postManoeuvre_pos :
    0 < gaussianityMetricM4
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4))
        (1 : Matrix (Fin 4) (Fin 4) ℝ)).map (lpcTurnMap 1 0)) := by
  let ν₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4)) (1 : Matrix (Fin 4) (Fin 4) ℝ)
  let ν := ν₀.map (lpcTurnMap 1 0)
  have hcov11 : postManoeuvreCov 1 0 0 (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 1 =
      (1 / 2 : ℝ) * (Real.exp 2 + 1) := by
    simp only [postManoeuvreCov_apply, postManoeuvreSecondMoment_apply, postManoeuvreMean_apply,
      turnCoeffA_one, turnCoeffB_one, PiLp.zero_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 4) ≠ 3),
      Matrix.one_apply_ne (by decide : (0 : Fin 4) ≠ 1),
      Matrix.one_apply_ne (by decide : (3 : Fin 4) ≠ 1)]
    norm_num
    ring
  have hgauss_1111 :
      fourthCentralTensor (multivariateGaussian (∫ y, y ∂ν) (TauCeti.covMatrix ν))
        (fun _ ↦ 1) = (3 / 4 : ℝ) * (Real.exp 2 + 1) ^ 2 := by
    rw [fourthCentralTensor_matchedGaussian_postManoeuvre_lpc 1 0 0 Matrix.PosSemidef.one, hcov11]
    ring
  have hnu_1111 : fourthCentralTensor ν (fun _ ↦ 1) =
      (3 / 8 : ℝ) * Real.exp 8 + (1 / 2 : ℝ) * Real.exp 6 - 3 * Real.exp 4 +
        6 * Real.exp 2 - 7 / 8 := by
    rw [fourthCentralTensor_apply, witness_mean_one]
    simp only [Fin.prod_univ_four, sub_neg_eq_add]
    rw [integral_map (measurable_lpcTurnMap 1 0).aemeasurable (by fun_prop)]
    have hmap4 : (fun x : EuclideanSpace ℝ (Fin 4) ↦
        (lpcTurnMap 1 0 x 1 + 1) * (lpcTurnMap 1 0 x 1 + 1) *
          (lpcTurnMap 1 0 x 1 + 1) * (lpcTurnMap 1 0 x 1 + 1)) =
        fun x ↦ (x 1 + (1 - Real.exp (-x 3) * Real.cos (x 0))) ^ 4 := funext fun x ↦ by
      simp only [lpcTurnMap_apply_one, lpcTurnPerturbBeta_apply, one_mul, zero_mul, sub_zero]
      ring
    let l₄ : List (ℝ × ℕ × ℝ × ℝ) :=
      [(1, 4, 0, 0), (6, 2, 0, 0), (-12, 2, 1, 1), (3, 2, 2, 0), (3, 2, 2, 2),
        (4, 3, 0, 0), (-4, 3, 1, 1), (4, 1, 0, 0), (-12, 1, 1, 1), (6, 1, 2, 0),
        (6, 1, 2, 2), (-3, 1, 3, 1), (-1, 1, 3, 3), (1, 0, 0, 0), (-4, 0, 1, 1),
        (3, 0, 2, 0), (3, 0, 2, 2), (-3, 0, 3, 1), (-1, 0, 3, 3),
        (3 / 8, 0, 4, 0), (1 / 2, 0, 4, 2), (1 / 8, 0, 4, 4)]
    have hexp4 : ∀ x : EuclideanSpace ℝ (Fin 4),
        (x 1 + (1 - Real.exp (-x 3) * Real.cos (x 0))) ^ 4 =
          (l₄.map fun t ↦ trigMonom t x).sum := by
      intro x
      dsimp only [l₄, trigMonom, List.map, List.sum_cons, List.sum_nil]
      simp only [neg_zero, zero_mul, Real.exp_zero, Real.cos_zero, mul_one, one_mul, pow_zero,
        pow_one]
      calc (x 1 + (1 - Real.exp (-x 3) * Real.cos (x 0))) ^ 4
          = (x 1 ^ 4 + 6 * x 1 ^ 2 * (1 - 2 * (Real.exp (-x 3) * Real.cos (x 0)) +
              Real.exp (-x 3) ^ 2 * Real.cos (x 0) ^ 2)) +
            (4 * x 1 ^ 3 - 4 * (x 1 ^ 3 * Real.exp (-x 3) * Real.cos (x 0)) +
              4 * x 1 * (1 - 3 * (Real.exp (-x 3) * Real.cos (x 0)) +
                3 * (Real.exp (-x 3) ^ 2 * Real.cos (x 0) ^ 2) -
                Real.exp (-x 3) ^ 3 * Real.cos (x 0) ^ 3)) +
            (1 - 4 * (Real.exp (-x 3) * Real.cos (x 0)) +
              6 * (Real.exp (-x 3) ^ 2 * Real.cos (x 0) ^ 2) -
              4 * (Real.exp (-x 3) ^ 3 * Real.cos (x 0) ^ 3) +
              Real.exp (-x 3) ^ 4 * Real.cos (x 0) ^ 4) := by ring
        _ = _ := by
            rw [cos_sq_eq, cos_cube_eq, cos_fourth_eq, exp_neg_pow_eq (x 3) 2,
              exp_neg_pow_eq (x 3) 3, exp_neg_pow_eq (x 3) 4]
            norm_num; ring
    rw [hmap4, show (fun x ↦ (x 1 + (1 - Real.exp (-x 3) * Real.cos (x 0))) ^ 4) =
        fun x ↦ (l₄.map fun t ↦ trigMonom t x).sum from funext hexp4,
      (integral_sum_trigMonom_eval l₄ (by simp [l₄])).2]
    dsimp only [l₄, evalCoord1Mom, List.map, List.sum_cons, List.sum_nil]
    norm_num; ring
  have hne : fourthCentralTensor ν -
      fourthCentralTensor (multivariateGaussian (∫ y, y ∂ν) (TauCeti.covMatrix ν)) ≠ 0 := by
    intro h0
    have h1111 := congrFun h0 (fun _ ↦ 1)
    simp only [Pi.sub_apply, Pi.zero_apply] at h1111
    rw [hnu_1111, hgauss_1111] at h1111
    have he1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have he2 : (4 : ℝ) < Real.exp 2 := by
      rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]; nlinarith
    have he4 : Real.exp 4 = Real.exp 2 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have he6 : Real.exp 6 = Real.exp 2 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have he8 : Real.exp 8 = Real.exp 2 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he4, he6, he8] at h1111
    have hpos_poly : 0 < (3 / 8 : ℝ) * Real.exp 2 ^ 2 * (Real.exp 2 ^ 2 - 10) +
        (1 / 2 : ℝ) * Real.exp 2 ^ 3 + ((9 / 2 : ℝ) * Real.exp 2 - 13 / 8) := by
      have h10 : 0 < Real.exp 2 ^ 2 - 10 := by nlinarith
      have hlin : 0 < (9 / 2 : ℝ) * Real.exp 2 - 13 / 8 := by linarith
      positivity
    linarith
  rw [gaussianityMetricM4_def]
  exact lt_of_le_of_ne (Matrix.frobeniusNorm_nonneg _)
    (Ne.symm (mt (Matrix.frobeniusNorm_eq_zero _).mp hne))

end MomentMonitoring

/-! ### 2. Range Error Initialisation -/

section RangeInitialisation

/-- Initial filter mean `[β₀, 0, 0, log r₀]` in LPC constructed from initial measured bearing `β₀`
and initial range `r₀`. -/
def initialMean (β₀ r₀ : ℝ) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![β₀, 0, 0, Real.log r₀]

/-- Definitional unfolding of `initialMean`. -/
theorem initialMean_def (β₀ r₀ : ℝ) :
    initialMean β₀ r₀ = WithLp.toLp 2 ![β₀, 0, 0, Real.log r₀] := by rfl

/-- Zeroth coordinate (bearing) of `initialMean`. -/
@[simp] theorem initialMean_apply_zero (β₀ r₀ : ℝ) : initialMean β₀ r₀ 0 = β₀ := by
  simp [initialMean_def]

/-- First coordinate (bearing rate) of `initialMean`. -/
@[simp] theorem initialMean_apply_one (β₀ r₀ : ℝ) : initialMean β₀ r₀ 1 = 0 := by
  simp [initialMean_def]

/-- Second coordinate (scaled range rate) of `initialMean`. -/
@[simp] theorem initialMean_apply_two (β₀ r₀ : ℝ) : initialMean β₀ r₀ 2 = 0 := by
  simp [initialMean_def]

/-- Third coordinate (log-range) of `initialMean`. -/
@[simp] theorem initialMean_apply_three (β₀ r₀ : ℝ) : initialMean β₀ r₀ 3 = Real.log r₀ := by
  simp [initialMean_def]

/-- Initial diagonal covariance matrix `Σ₀` in LPC with bearing variance `σβ`, rate variances
`(vMax / r₀) ^ 2`, and log-range variance `Real.log (1 + δr ^ 2)`. -/
def initialCovariance (σβ vMax r₀ δr : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![σβ, (vMax / r₀) ^ 2, (vMax / r₀) ^ 2, Real.log (1 + δr ^ 2)]

/-- Definitional unfolding of `initialCovariance`. -/
theorem initialCovariance_def (σβ vMax r₀ δr : ℝ) :
    initialCovariance σβ vMax r₀ δr =
      Matrix.diagonal ![σβ, (vMax / r₀) ^ 2, (vMax / r₀) ^ 2, Real.log (1 + δr ^ 2)] := by rfl

/-- Entrywise evaluation of `initialCovariance`. -/
@[simp]
theorem initialCovariance_apply (σβ vMax r₀ δr : ℝ) (i j : Fin 4) :
    initialCovariance σβ vMax r₀ δr i j =
      if i = j then ![σβ, (vMax / r₀) ^ 2, (vMax / r₀) ^ 2, Real.log (1 + δr ^ 2)] i else 0 := by
  rw [initialCovariance_def, Matrix.diagonal_apply]

/-- The initial covariance `initialCovariance σβ vMax r₀ δr` is positive semidefinite whenever
`0 ≤ σβ`. -/
theorem initialCovariance_posSemidef {σβ : ℝ} (hσ : 0 ≤ σβ) (vMax r₀ δr : ℝ) :
    (initialCovariance σβ vMax r₀ δr).PosSemidef := by
  rw [initialCovariance_def]
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  fin_cases i
  · exact hσ
  · exact sq_nonneg _
  · exact sq_nonneg _
  · exact Real.log_nonneg (by linarith [sq_nonneg δr])

/-- The initial covariance `initialCovariance σβ vMax r₀ δr` is strictly positive definite whenever
`0 < σβ`, `vMax ≠ 0`, `r₀ ≠ 0`, and `δr ≠ 0`. -/
theorem initialCovariance_posDef {σβ vMax r₀ δr : ℝ} (hσ : 0 < σβ) (hv : vMax ≠ 0) (hr : r₀ ≠ 0)
    (hδ : δr ≠ 0) :
    (initialCovariance σβ vMax r₀ δr).PosDef := by
  rw [initialCovariance_def]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i
  · exact hσ
  · exact sq_pos_of_ne_zero (div_ne_zero hv hr)
  · exact sq_pos_of_ne_zero (div_ne_zero hv hr)
  · exact Real.log_pos (by linarith [sq_pos_of_ne_zero hδ])

/-- Pushforward law of the physical range `r = exp (x 3)` under the initial Gaussian LPC prior
`multivariateGaussian (initialMean β₀ r₀) (initialCovariance σβ vMax r₀ δr)` equals the canonical
log-normal distribution `TauCeti.Probability.logNormalMeasure` with parameters `log r₀` and
`(log (1 + δr ^ 2)).toNNReal`. -/
theorem map_exp_initialPrior_eq_logNormalMeasure (β₀ : ℝ) {σβ : ℝ} (hσ : 0 ≤ σβ)
    (vMax r₀ δr : ℝ) :
    (multivariateGaussian (initialMean β₀ r₀)
      (initialCovariance σβ vMax r₀ δr)).map (fun x ↦ Real.exp (x 3)) =
      TauCeti.Probability.logNormalMeasure (Real.log r₀) (Real.log (1 + δr ^ 2)).toNNReal := by
  have hS := initialCovariance_posSemidef hσ vMax r₀ δr
  have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := initialMean β₀ r₀) hS (i := 3)
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous.measurable
  rw [show (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (x 3)) =
      Real.exp ∘ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 3) from rfl,
    ← Measure.map_map Real.measurable_exp hmeas, hmp.map_eq,
    TauCeti.Probability.logNormalMeasure_map_exp]
  simp [initialMean_apply_three, initialCovariance_apply]

/-- Exact expectation of the physical range `r = exp (x 3)` under the initial Gaussian LPC prior:
`𝔼[exp (x 3)] = r₀ * √(1 + δr ^ 2)` for `0 ≤ σβ` and `0 < r₀`. -/
theorem integral_exp_initialPrior (β₀ : ℝ) {σβ : ℝ} (hσ : 0 ≤ σβ) (vMax : ℝ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (δr : ℝ) :
    ∫ x, Real.exp (x 3) ∂multivariateGaussian (initialMean β₀ r₀)
      (initialCovariance σβ vMax r₀ δr) = r₀ * Real.sqrt (1 + δr ^ 2) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (x 3)) :=
    Real.measurable_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous.measurable
  have hmap := map_exp_initialPrior_eq_logNormalMeasure β₀ hσ vMax r₀ δr
  have hint : ∫ y, y ∂(multivariateGaussian (initialMean β₀ r₀)
      (initialCovariance σβ vMax r₀ δr)).map (fun x ↦ Real.exp (x 3)) =
      ∫ x, Real.exp (x 3) ∂multivariateGaussian (initialMean β₀ r₀)
        (initialCovariance σβ vMax r₀ δr) :=
    integral_map hmeas.aemeasurable aestronglyMeasurable_id
  rw [← hint, hmap, TauCeti.Probability.integral_id_logNormalMeasure]
  have hlog_nn : 0 ≤ Real.log (1 + δr ^ 2) := Real.log_nonneg (by linarith [sq_nonneg δr])
  have h1 : 0 < 1 + δr ^ 2 := by positivity
  rw [Real.coe_toNNReal _ hlog_nn, Real.exp_add, Real.exp_log hr₀]
  congr 1
  rw [← Real.sqrt_sq (Real.exp_nonneg (Real.log (1 + δr ^ 2) / 2))]
  congr 1
  rw [sq, ← Real.exp_add, add_halves, Real.exp_log h1]

/-- Exact variance of the physical range `r = exp (x 3)` under the initial Gaussian LPC prior:
`Var[exp (x 3)] = (r₀ * δr) ^ 2 * (1 + δr ^ 2)` for `0 ≤ σβ` and `0 < r₀`. Because the initial
log-range mean is `log r₀` with variance `σ_{rr} = log (1 + δr ^ 2)`, the exact range variance
exceeds `(r₀ * δr) ^ 2` by the fourth-order term `r₀ ^ 2 * δr ^ 4`. -/
theorem variance_exp_initialPrior (β₀ : ℝ) {σβ : ℝ} (hσ : 0 ≤ σβ) (vMax : ℝ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (δr : ℝ) :
    Var[fun x ↦ Real.exp (x 3);
      multivariateGaussian (initialMean β₀ r₀) (initialCovariance σβ vMax r₀ δr)] =
      (r₀ * δr) ^ 2 * (1 + δr ^ 2) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (x 3)) :=
    Real.measurable_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous.measurable
  have hmap := map_exp_initialPrior_eq_logNormalMeasure β₀ hσ vMax r₀ δr
  have hvar : Var[id; (multivariateGaussian (initialMean β₀ r₀)
      (initialCovariance σβ vMax r₀ δr)).map (fun x ↦ Real.exp (x 3))] =
      Var[fun x ↦ Real.exp (x 3);
        multivariateGaussian (initialMean β₀ r₀) (initialCovariance σβ vMax r₀ δr)] :=
    ProbabilityTheory.variance_map aemeasurable_id hmeas.aemeasurable
  rw [← hvar, hmap, TauCeti.Probability.variance_id_logNormalMeasure]
  have hlog_nn : 0 ≤ Real.log (1 + δr ^ 2) := Real.log_nonneg (by linarith [sq_nonneg δr])
  have h1 : 0 < 1 + δr ^ 2 := by positivity
  rw [Real.coe_toNNReal _ hlog_nn, Real.exp_add, Real.exp_log h1,
    show 2 * Real.log r₀ = Real.log (r₀ ^ 2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (sq_pos_of_pos hr₀)]
  ring

/-- Exact squared coefficient of variation (relative variance) of the physical range `r = exp (x 3)`
under the initial Gaussian LPC prior: `Var[exp (x 3)] / (𝔼[exp (x 3)]) ^ 2 = δr ^ 2` for `0 ≤ σβ`
and `0 < r₀`. -/
theorem relVariance_exp_initialPrior (β₀ : ℝ) {σβ : ℝ} (hσ : 0 ≤ σβ) (vMax : ℝ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (δr : ℝ) :
    let ν₀ := multivariateGaussian (initialMean β₀ r₀) (initialCovariance σβ vMax r₀ δr)
    Var[fun x ↦ Real.exp (x 3); ν₀] / (∫ x, Real.exp (x 3) ∂ν₀) ^ 2 = δr ^ 2 := by
  dsimp only
  rw [variance_exp_initialPrior β₀ hσ vMax hr₀ δr, integral_exp_initialPrior β₀ hσ vMax hr₀ δr,
    mul_pow r₀ (Real.sqrt (1 + δr ^ 2)) 2, Real.sq_sqrt (by positivity : 0 ≤ 1 + δr ^ 2)]
  have hr2 : r₀ ^ 2 ≠ 0 := pow_ne_zero 2 hr₀.ne'
  have h1 : 1 + δr ^ 2 ≠ 0 := ne_of_gt (by positivity)
  field_simp [hr2, h1]

/-- Small-error asymptotic for the exact range variance under the initial Gaussian LPC prior: as
`δr → 0` (`δr ≠ 0`), `Var[exp (x 3)] / (r₀ * δr) ^ 2 = 1 + δr ^ 2 → 1` for `0 ≤ σβ` and `0 < r₀`,
confirming that `(r₀ * δr) ^ 2` matches the range variance in the small-error limit while diverging
by `r₀ ^ 2 * δr ^ 4` for larger `δr`. -/
theorem tendsto_variance_exp_initialPrior_ratio (β₀ : ℝ) {σβ : ℝ} (hσ : 0 ≤ σβ) (vMax : ℝ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Tendsto (fun δr : ℝ ↦
      Var[fun x ↦ Real.exp (x 3);
        multivariateGaussian (initialMean β₀ r₀) (initialCovariance σβ vMax r₀ δr)] /
        (r₀ * δr) ^ 2)
      (nhdsWithin 0 {0}ᶜ) (𝓝 1) := by
  have hcont : Continuous (fun δr : ℝ ↦ 1 + δr ^ 2) := by fun_prop
  have hlim : Tendsto (fun δr : ℝ ↦ 1 + δr ^ 2) (nhdsWithin 0 {0}ᶜ) (𝓝 1) := by
    simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δr hδr
  rw [variance_exp_initialPrior β₀ hσ vMax hr₀ δr]
  have hden : (r₀ * δr) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hr₀.ne' hδr)
  exact (mul_div_cancel_left₀ (1 + δr ^ 2) hden).symm

private lemma log_one_add_lower_bound {t : ℝ} (ht : 0 ≤ t) : t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  let g : ℝ → ℝ := fun u ↦ Real.log (1 + u) - (u - u ^ 2 / 2)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    ContinuousOn.sub (Real.continuousOn_log.comp (by fun_prop) fun u hu ↦
      ne_of_gt (by linarith [Set.mem_Ici.mp hu])) (by fun_prop)
  have hg_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt g (u ^ 2 / (1 + u)) u := by
    intro u hu
    have hu1 : 1 + u ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp hu])
    have hlog : HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) (1 / (1 + u)) u := by
      simpa using (((hasDerivAt_id u).const_add 1).log hu1)
    have hpoly : HasDerivAt (fun v : ℝ ↦ v - v ^ 2 / 2) (1 - 2 * u ^ (2 - 1) / 2) u :=
      ((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).div_const 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    convert (hlog.sub hpoly).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) using 1
    field_simp [hu1]; norm_num; ring
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Ici (0 : ℝ))) := by
    rw [interior_Ici]; exact fun u hu ↦ (hg_deriv u hu).differentiableAt.differentiableWithinAt
  have hg_nonneg : ∀ u ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv g u := by
    rw [interior_Ici]; intro u hu
    rw [(hg_deriv u hu).deriv]; exact div_nonneg (sq_nonneg u) (by linarith [Set.mem_Ioi.mp hu])
  have h0 := monotoneOn_of_deriv_nonneg (convex_Ici 0) hg_cont hg_diff hg_nonneg
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  dsimp [g] at h0
  simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0
  linarith

/-- Quantitative quadratic error bound for `σ_{rr} = log (1 + δr ^ 2)`:
`0 ≤ δr ^ 2 - Real.log (1 + δr ^ 2) ≤ δr ^ 4 / 2`. -/
theorem logRangeVar_sub_bound (δr : ℝ) :
    0 ≤ δr ^ 2 - Real.log (1 + δr ^ 2) ∧ δr ^ 2 - Real.log (1 + δr ^ 2) ≤ δr ^ 4 / 2 := by
  have hup : Real.log (1 + δr ^ 2) ≤ δr ^ 2 := by
    simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + δr ^ 2)
  have hlo : δr ^ 2 - δr ^ 4 / 2 ≤ Real.log (1 + δr ^ 2) := by
    simpa [show (δr ^ 2) ^ 2 = δr ^ 4 by ring] using log_one_add_lower_bound (sq_nonneg δr)
  exact ⟨sub_nonneg.mpr hup, by linarith⟩

/-- Quantitative approximation bound between `r₀ ^ 2 * log (1 + δr ^ 2)` and `(r₀ * δr) ^ 2`. -/
theorem initialRangeVar_approx_bound (r₀ δr : ℝ) :
    |r₀ ^ 2 * Real.log (1 + δr ^ 2) - (r₀ * δr) ^ 2| ≤ r₀ ^ 2 * δr ^ 4 / 2 := by
  obtain ⟨h0, h1⟩ := logRangeVar_sub_bound δr
  rw [show r₀ ^ 2 * Real.log (1 + δr ^ 2) - (r₀ * δr) ^ 2 =
      -(r₀ ^ 2 * (δr ^ 2 - Real.log (1 + δr ^ 2))) by ring,
    abs_neg, abs_mul, abs_of_nonneg (sq_nonneg r₀), abs_of_nonneg h0]
  nlinarith [sq_nonneg r₀]

/-- Small-error asymptotic for log-range variance: `log (1 + δr ^ 2) / δr ^ 2 → 1` as
`δr → 0` (`δr ≠ 0`). -/
theorem tendsto_logRangeVar_div_sq :
    Tendsto (fun δr : ℝ ↦ Real.log (1 + δr ^ 2) / δr ^ 2) (nhdsWithin 0 {0}ᶜ) (𝓝 1) := by
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦
    ⟨Real.sqrt (2 * ε), Real.sqrt_pos.mpr (by positivity), fun {δr} hδ0 hδ ↦ ?_⟩
  have hsq_pos : 0 < δr ^ 2 := sq_pos_of_ne_zero hδ0
  obtain ⟨h0, h1⟩ := logRangeVar_sub_bound δr
  have hdist : dist (Real.log (1 + δr ^ 2) / δr ^ 2) 1 ≤ δr ^ 2 / 2 := by
    rw [Real.dist_eq, abs_sub_comm,
      show 1 - Real.log (1 + δr ^ 2) / δr ^ 2 = (δr ^ 2 - Real.log (1 + δr ^ 2)) / δr ^ 2 by
        rw [sub_div, div_self hsq_pos.ne'],
      abs_div, abs_of_nonneg h0, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
    linarith
  rw [Real.dist_eq, sub_zero] at hδ
  have habs := pow_lt_pow_left₀ hδ (abs_nonneg δr) (by norm_num : 2 ≠ 0)
  rw [sq_abs, Real.sq_sqrt (by positivity)] at habs
  linarith

/-- Small-error asymptotic for range variance initialisation: as the relative range error `δr → 0`
(`δr ≠ 0`), the ratio `r₀ ^ 2 * log (1 + δr ^ 2) / (r₀ * δr) ^ 2` converges to `1` for any
nonzero initial range `r₀`. -/
theorem tendsto_initialRangeVar_ratio {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    Tendsto (fun δr : ℝ ↦ r₀ ^ 2 * Real.log (1 + δr ^ 2) / (r₀ * δr) ^ 2)
      (nhdsWithin 0 {0}ᶜ) (𝓝 1) := by
  refine tendsto_logRangeVar_div_sq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δr _
  have hr2 : r₀ ^ 2 ≠ 0 := pow_ne_zero 2 hr₀
  calc Real.log (1 + δr ^ 2) / δr ^ 2
      = (r₀ ^ 2 * Real.log (1 + δr ^ 2)) / (r₀ ^ 2 * δr ^ 2) := by field_simp [hr2]
    _ = r₀ ^ 2 * Real.log (1 + δr ^ 2) / (r₀ * δr) ^ 2 := by ring

end RangeInitialisation

end Papers.arxiv_2406_19599
