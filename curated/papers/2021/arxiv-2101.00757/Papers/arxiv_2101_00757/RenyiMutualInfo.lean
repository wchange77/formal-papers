module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yarong Luo, Jianlang Hu, Chi Guo, "Kalman
   Filter from the Mutual Information Perspective", arXiv:2101.00757 (v1),
   https://arxiv.org/abs/2101.00757. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Differential
public import PaperLib.InformationTheory.Renyi.EntropyPower
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2101_00757.ShannonMutualInfo
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Rényi Mutual Information for Multivariate Gaussians and the Kalman Filter

This module formalizes multivariate Gaussian Rényi differential entropy of order `α`, its direct
derivation from `InformationTheory.renyiDiffEntropy` and `InformationTheory.diffRenyiEntropyMeasure`
applied to `TauCeti.Probability.multivariateGaussianPDFReal` and
`ProbabilityTheory.multivariateGaussian`, Rényi mutual information of jointly Gaussian random
vectors, invariance of Gaussian mutual information across all Rényi orders `α > 0`, the `α → 1`
Shannon entropy limit, optimality of the classical Kalman gain under Rényi mutual information
maximization, and a concrete `2 × 1` discrete-time benchmark instantiation from Luo, Hu, and Guo,
*Kalman Filter from the Mutual Information Perspective* (`arXiv:2101.00757v1`, Section 3).

## Main declarations

* `gaussianRenyiEntropy`, `gaussianRenyiEntropy_def`, `gaussianRenyiEntropy_one`,
  `gaussianRenyiEntropy_of_ne_one`: Rényi differential entropy of order `α` guarded at `α = 1`
  by `gaussianEntropy S` and equal for `α ≠ 1` to
  `(1 / 2) * log ((2 * π) ^ d * α ^ (d / (α - 1)) * det S)` (`\label{Renyi_joint_pdf}`).
* `gaussianRenyiEntropy_eq_abs`, `gaussianRenyiEntropy_eq_shannon_add`: positivity inside the
  logarithm and exact decomposition into Shannon differential entropy plus order-`α` offset.
* `renyiDiffEntropy_multivariateGaussianPDFReal`, `diffRenyiEntropyMeasure_multivariateGaussian`:
  closed-form derivation of `gaussianRenyiEntropy` directly from
  `InformationTheory.renyiDiffEntropy` on `TauCeti.Probability.multivariateGaussianPDFReal` and
  `InformationTheory.diffRenyiEntropyMeasure` on `ProbabilityTheory.multivariateGaussian`.
* `tendsto_gaussianRenyiEntropy_one`: convergence of Gaussian Rényi differential entropy to
  Shannon differential entropy as `α → 1`.
* `gaussianRenyiMutualInfo`, `gaussianRenyiMutualInfo_def`: joint Gaussian Rényi mutual
  information `I_R^α(X, Y) = H_R^α(X) + H_R^α(Y) - H_R^α(X, Y)` (`\label{Renyi_joint_pdf}`).
* `gaussianRenyiMutualInfo_eq_shannon`, `gaussianRenyiMutualInfo_nonneg`,
  `gaussianRenyiMutualInfo_eq_zero_iff`: exact equality `I_R^α(X, Y) = I(X, Y)` for every
  order `α > 0` (`\label{Renyi_joint_pdf}`), nonnegativity, and zero characterization.
* `kalmanRenyiMutualInfo`, `kalmanRenyiMutualInfo_def`,
  `coe_kalmanRenyiMutualInfo_eq_diffRenyiEntropyMeasure_sub`,
  `kalmanRenyiMutualInfo_eq_shannon`, `kalmanRenyiMutualInfo_le_kalmanGain`,
  `kalmanRenyiMutualInfo_eq_iff`: equality with Shannon Kalman mutual information and unique
  global maximization at `kalmanGain P H R`.
* `benchmarkP`, `benchmarkH`, `benchmarkR`, `benchmarkP_posDef`, `benchmarkR_posDef`,
  `benchmarkKalmanGain_eq`, `benchmarkMutualInfo_pos`, `benchmarkRenyiMutualInfo_pos`: concrete
  non-vacuity verification on a `2`-state, `1`-measurement linear Gaussian system.

## Source correspondence

* Equation `(\ref{Renyi_joint_pdf})` and Section 3 (`ref.tex:196-210`) in
  `ref.tex`.
-/

public section

open Matrix Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2101_00757

section GaussianRenyiEntropy

/-- Rényi differential entropy of order `α` for a multivariate Gaussian distribution with
covariance matrix `S`, guarded at `α = 1` by `gaussianEntropy S` and equal for `α ≠ 1` to
`H_R^α(X) = (1 / 2) * log ((2 * π) ^ d * α ^ (d / (α - 1)) * det S)`
(`\label{Renyi_joint_pdf}`). -/
noncomputable def gaussianRenyiEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (S : Matrix ι ι ℝ) : ℝ :=
  if α = 1 then gaussianEntropy S
  else (1 / 2 : ℝ) *
    Real.log ((2 * Real.pi) ^ Fintype.card ι * α ^ ((Fintype.card ι : ℝ) / (α - 1)) * S.det)

lemma gaussianRenyiEntropy_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (S : Matrix ι ι ℝ) :
    gaussianRenyiEntropy α S =
      if α = 1 then gaussianEntropy S
      else (1 / 2 : ℝ) *
        Real.log
          ((2 * Real.pi) ^ Fintype.card ι * α ^ ((Fintype.card ι : ℝ) / (α - 1)) * S.det) := by
  unfold gaussianRenyiEntropy; rfl

@[simp]
theorem gaussianRenyiEntropy_one {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    gaussianRenyiEntropy 1 S = gaussianEntropy S := by
  rw [gaussianRenyiEntropy_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

theorem gaussianRenyiEntropy_of_ne_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} (hα₁ : α ≠ 1) (S : Matrix ι ι ℝ) :
    gaussianRenyiEntropy α S =
      (1 / 2 : ℝ) *
        Real.log
          ((2 * Real.pi) ^ Fintype.card ι * α ^ ((Fintype.card ι : ℝ) / (α - 1)) * S.det) := by
  rw [gaussianRenyiEntropy_def, ite_eq_right_iff.mpr fun h ↦ absurd h hα₁]

/-- When `0 < α`, `α ≠ 1`, and `S` is positive definite, the argument inside `gaussianRenyiEntropy`
is strictly positive, matching the absolute-value expression in `\label{Renyi_joint_pdf}`. -/
theorem gaussianRenyiEntropy_eq_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    gaussianRenyiEntropy α S =
      (1 / 2 : ℝ) *
        Real.log
          |(2 * Real.pi) ^ Fintype.card ι * α ^ ((Fintype.card ι : ℝ) / (α - 1)) * S.det| := by
  have h2pi : 0 < (2 * Real.pi) ^ Fintype.card ι := pow_pos (by positivity) _
  have hrpow : 0 < α ^ ((Fintype.card ι : ℝ) / (α - 1)) := Real.rpow_pos_of_pos hα _
  have hpos :
      0 < (2 * Real.pi) ^ Fintype.card ι * α ^ ((Fintype.card ι : ℝ) / (α - 1)) * S.det :=
    mul_pos (mul_pos h2pi hrpow) hS.det_pos
  rw [gaussianRenyiEntropy_of_ne_one hα₁, abs_of_pos hpos]

/-- Exact relation between Gaussian Rényi differential entropy of order `α` (`0 < α`, `α ≠ 1`) and
Shannon differential entropy (`S.PosDef`). -/
theorem gaussianRenyiEntropy_eq_shannon_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≠ 1) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    gaussianRenyiEntropy α S =
      gaussianEntropy S + (Fintype.card ι : ℝ) / 2 * (Real.log α / (α - 1) - 1) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h2pi_pow : (2 * Real.pi) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ h2pi.ne'
  have hrpow : α ^ ((Fintype.card ι : ℝ) / (α - 1)) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  rw [gaussianRenyiEntropy_of_ne_one hα₁, gaussianEntropy_eq_add_log_det hS,
    Real.log_mul (mul_ne_zero h2pi_pow hrpow) hS.det_pos.ne',
    Real.log_mul h2pi_pow hrpow, Real.log_pow, Real.log_rpow hα]
  ring

/-- As `α → 1` (`α ≠ 1`), Gaussian Rényi differential entropy converges to Gaussian Shannon
differential entropy. -/
theorem tendsto_gaussianRenyiEntropy_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Tendsto (fun α : ℝ ↦ gaussianRenyiEntropy α S) (nhdsWithin 1 {1}ᶜ)
      (nhds (gaussianEntropy S)) := by
  have hslope : Tendsto (fun α : ℝ ↦ Real.log α / (α - 1)) (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
    have hd : HasDerivAt Real.log (1 : ℝ)⁻¹ 1 := Real.hasDerivAt_log one_ne_zero
    rw [inv_one, hasDerivAt_iff_tendsto_slope] at hd
    refine hd.congr fun α ↦ ?_
    simp [slope_def_field, Real.log_one]
  have hcont : Continuous
      (fun u : ℝ ↦ gaussianEntropy S + (Fintype.card ι : ℝ) / 2 * (u - 1)) := by
    fun_prop
  have hlim : Tendsto
      (fun α : ℝ ↦ gaussianEntropy S + (Fintype.card ι : ℝ) / 2 * (Real.log α / (α - 1) - 1))
      (nhdsWithin 1 {1}ᶜ) (nhds (gaussianEntropy S)) := by
    have h0 := (hcont.tendsto 1).comp hslope
    have h1 :
        gaussianEntropy S + (Fintype.card ι : ℝ) / 2 * ((1 : ℝ) - 1) = gaussianEntropy S := by
      ring
    rwa [h1] at h0
  refine hlim.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with α hα_ne hα_pos
  exact (gaussianRenyiEntropy_eq_shannon_add hα_pos hα_ne hS).symm

end GaussianRenyiEntropy

section MultivariateGaussianRenyiMeasure

private lemma integral_multivariateGaussianPDFReal_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume ∧
      ∫ x, TauCeti.Probability.multivariateGaussianPDFReal m S x = 1 := by
  have hint : Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume := by
    refine (Measure.integrable_toReal_rnDeriv
      (μ := ProbabilityTheory.multivariateGaussian m S) (ν := volume)).congr ?_
    filter_upwards [TauCeti.Probability.rnDeriv_multivariateGaussian hS m] with x hx
    rw [hx, TauCeti.Probability.toReal_multivariateGaussianPDF]
  have h1 : ∫ x, ((ProbabilityTheory.multivariateGaussian m S).rnDeriv volume x).toReal =
      (ProbabilityTheory.multivariateGaussian m S).real Set.univ :=
    Measure.integral_toReal_rnDeriv
      (InformationTheory.multivariateGaussian_absolutelyContinuous_volume m hS)
  rw [probReal_univ] at h1
  refine ⟨hint, ?_⟩
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.rnDeriv_multivariateGaussian hS m] with x hx
  rw [hx, TauCeti.Probability.toReal_multivariateGaussianPDF]

private lemma inv_smul_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} (hα : 0 < α) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (α⁻¹ • S)⁻¹ = α • S⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have hmul : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα.ne', one_smul, hmul]

private lemma multivariateGaussianPDFReal_rpow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ ι) :
    (TauCeti.Probability.multivariateGaussianPDFReal m S x) ^ α =
      (((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) ^ α *
        ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          (α⁻¹ • S).det ^ (-(1 : ℝ) / 2))⁻¹) *
        TauCeti.Probability.multivariateGaussianPDFReal m (α⁻¹ • S) x := by
  have hSα : (α⁻¹ • S).PosDef := hS.smul (inv_pos.mpr hα)
  let C₁ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  let C₂ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (α⁻¹ • S).det ^ (-(1 : ℝ) / 2)
  have hC₁ : 0 < C₁ := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos hS.det_pos _)
  have hC₂ : 0 < C₂ := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos hSα.det_pos _)
  have hlin : (α • S⁻¹).toEuclideanLin (x - m) = α • (S⁻¹.toEuclideanLin (x - m)) := by
    ext i
    simp
  have hquad : -⟪x - m, (α⁻¹ • S)⁻¹.toEuclideanLin (x - m)⟫ / 2 =
      (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) * α := by
    rw [inv_smul_posDef hα hS, hlin, inner_smul_right]
    ring
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  change (C₁ * Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2)) ^ α =
    (C₁ ^ α * C₂⁻¹) * (C₂ * Real.exp (-⟪x - m, (α⁻¹ • S)⁻¹.toEuclideanLin (x - m)⟫ / 2))
  rw [Real.mul_rpow hC₁.le (Real.exp_nonneg _), ← Real.exp_mul, hquad]
  calc C₁ ^ α * Real.exp ((-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) * α)
      = C₁ ^ α * (C₂⁻¹ * C₂) * Real.exp ((-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) * α) := by
          rw [inv_mul_cancel₀ hC₂.ne', mul_one]
    _ = C₁ ^ α * C₂⁻¹ * (C₂ * Real.exp ((-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) * α)) := by
          ring

private lemma integrable_and_integral_rpow_multivariateGaussianPDFReal {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
        (TauCeti.Probability.multivariateGaussianPDFReal m S x) ^ α) volume ∧
      (∫ x : EuclideanSpace ℝ ι,
        (TauCeti.Probability.multivariateGaussianPDFReal m S x) ^ α) =
        ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) ^ α *
          ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
            (α⁻¹ • S).det ^ (-(1 : ℝ) / 2))⁻¹ := by
  have hSα : (α⁻¹ • S).PosDef := hS.smul (inv_pos.mpr hα)
  obtain ⟨hint, h1⟩ := integral_multivariateGaussianPDFReal_eq_one m hSα
  set c : ℝ := ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) ^ α *
    ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (α⁻¹ • S).det ^ (-(1 : ℝ) / 2))⁻¹
  have hfun : (fun x : EuclideanSpace ℝ ι ↦
      (TauCeti.Probability.multivariateGaussianPDFReal m S x) ^ α) =
      fun x ↦ c * TauCeti.Probability.multivariateGaussianPDFReal m (α⁻¹ • S) x :=
    funext (multivariateGaussianPDFReal_rpow_eq m hS hα)
  rw [hfun]
  exact ⟨hint.const_mul c, by rw [integral_const_mul, h1, mul_one]⟩

private lemma integrable_multivariateGaussianPDFReal_mul_log {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
      TauCeti.Probability.multivariateGaussianPDFReal m S x *
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x)) volume := by
  let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos hS.det_pos _)
  have hlog : (fun x : EuclideanSpace ℝ ι ↦
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x)) =
      fun x ↦ Real.log C + (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) := by
    ext x
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hint_gauss : Integrable (fun x : EuclideanSpace ℝ ι ↦
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal m S x))
      (ProbabilityTheory.multivariateGaussian m S) := by
    rw [hlog]
    exact (integrable_const _).add
      ((InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
        IsGaussian.memLp_two_id S⁻¹ m).neg.div_const 2)
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity (m := m) hS,
    TauCeti.Probability.multivariateGaussianPDF_def,
    integrable_withDensity_iff
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint_gauss
  refine hint_gauss.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S x),
    mul_comm]

/-- Measure-level Rényi differential entropy `InformationTheory.diffRenyiEntropyMeasure` of a
nondegenerate multivariate Gaussian `ProbabilityTheory.multivariateGaussian m S` equals
`((gaussianRenyiEntropy α S : ℝ) : EReal)` for every `0 < α` (`\label{Renyi_joint_pdf}`). -/
theorem diffRenyiEntropyMeasure_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 < α) :
    InformationTheory.diffRenyiEntropyMeasure (ENNReal.ofReal α)
      (ProbabilityTheory.multivariateGaussian m S) =
      ((gaussianRenyiEntropy α S : ℝ) : EReal) := by
  by_cases hα₁ : α = 1
  · subst hα₁
    simp only [ENNReal.ofReal_one, gaussianRenyiEntropy_one]
    rw [InformationTheory.diffRenyiEntropyMeasure_of_ac (1 : ℝ≥0∞)
        (InformationTheory.multivariateGaussian_absolutelyContinuous_volume m hS)]
    simp only [one_ne_zero, ↓reduceIte, ← InformationTheory.relDiffEntropy_def,
      ← InformationTheory.multivariateDiffEntropy_def,
      ← coe_gaussianEntropy_eq_multivariateDiffEntropy m hS]
  · obtain ⟨hint, hint_val⟩ := integrable_and_integral_rpow_multivariateGaussianPDFReal m hS hα
    have hSα : (α⁻¹ • S).PosDef := hS.smul (inv_pos.mpr hα)
    have h2pi : 0 < 2 * Real.pi := by positivity
    let C₁ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
    let C₂ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (α⁻¹ • S).det ^ (-(1 : ℝ) / 2)
    have hC₁ : 0 < C₁ := mul_pos (Real.rpow_pos_of_pos h2pi _) (Real.rpow_pos_of_pos hS.det_pos _)
    have hC₂ : 0 < C₂ := mul_pos (Real.rpow_pos_of_pos h2pi _) (Real.rpow_pos_of_pos hSα.det_pos _)
    have hpos : 0 < ∫ x : EuclideanSpace ℝ ι,
        (TauCeti.Probability.multivariateGaussianPDFReal m S x) ^ α := by
      rw [hint_val]
      exact mul_pos (Real.rpow_pos_of_pos hC₁ _) (inv_pos.mpr hC₂)
    have hfin : InformationTheory.renyiDiffEntropy α
        (TauCeti.Probability.multivariateGaussianPDFReal m S) = gaussianRenyiEntropy α S := by
      have hdet_smul : (α⁻¹ • S).det = (α⁻¹) ^ Fintype.card ι * S.det :=
        Matrix.det_smul S (α⁻¹)
      have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα₁)
      have hα_sub : α - 1 ≠ 0 := sub_ne_zero.mpr hα₁
      rw [InformationTheory.renyiDiffEntropy_of_ne_one hα₁, hint_val]
      change (1 - α)⁻¹ * Real.log (C₁ ^ α * C₂⁻¹) = _
      rw [Real.log_mul (Real.rpow_pos_of_pos hC₁ _).ne' (inv_pos.mpr hC₂).ne',
        Real.log_rpow hC₁, Real.log_inv]
      have hlogC₁ : Real.log C₁ =
          (-(Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) +
            (-(1 : ℝ) / 2) * Real.log S.det := by
        dsimp only [C₁]
        rw [Real.log_mul (Real.rpow_pos_of_pos h2pi _).ne' (Real.rpow_pos_of_pos hS.det_pos _).ne',
          Real.log_rpow h2pi, Real.log_rpow hS.det_pos]
      have hlogC₂ : Real.log C₂ =
          (-(Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) +
            (-(1 : ℝ) / 2) * (-(Fintype.card ι : ℝ) * Real.log α + Real.log S.det) := by
        dsimp only [C₂]
        rw [Real.log_mul (Real.rpow_pos_of_pos h2pi _).ne' (Real.rpow_pos_of_pos hSα.det_pos _).ne',
          Real.log_rpow h2pi, Real.log_rpow hSα.det_pos, hdet_smul,
          Real.log_mul (pow_ne_zero _ (inv_ne_zero hα.ne')) hS.det_pos.ne',
          Real.log_pow, Real.log_inv]
        ring
      rw [hlogC₁, hlogC₂, gaussianRenyiEntropy_eq_shannon_add hα hα₁ hS,
        gaussianEntropy_eq_add_log_det hS]
      field_simp [h1α, hα_sub]
      ring
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity (m := m) hS,
      TauCeti.Probability.multivariateGaussianPDF_def,
      InformationTheory.diffRenyiEntropyMeasure_withDensity_ofReal _
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aemeasurable,
      InformationTheory.extendedDiffRenyiEntropy_ofReal_eq_renyiDiffEntropy hα hα₁
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S) hint hpos,
      hfin]

/-- Closed-form Euclidean Rényi differential entropy `InformationTheory.renyiDiffEntropy α` of the
nondegenerate multivariate Gaussian density `TauCeti.Probability.multivariateGaussianPDFReal m S`
for every `0 < α` (`\label{Renyi_joint_pdf}`). -/
theorem renyiDiffEntropy_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 < α) :
    InformationTheory.renyiDiffEntropy α
      (TauCeti.Probability.multivariateGaussianPDFReal m S) = gaussianRenyiEntropy α S := by
  by_cases hα₁ : α = 1
  · subst hα₁
    rw [InformationTheory.renyiDiffEntropy_one, gaussianRenyiEntropy_one]
    have h1 : ((InformationTheory.shannonDiffEntropy
        (TauCeti.Probability.multivariateGaussianPDFReal m S) : ℝ) : EReal) =
        ((gaussianEntropy S : ℝ) : EReal) := by
      rw [← InformationTheory.extendedDiffRenyiEntropy_one_of_integrable
            (.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S))
            (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aemeasurable
            (integrable_multivariateGaussianPDFReal_mul_log m hS),
        ← InformationTheory.diffRenyiEntropyMeasure_withDensity_ofReal 1
            (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aemeasurable,
        ← TauCeti.Probability.multivariateGaussianPDF_def,
        ← TauCeti.Probability.multivariateGaussian_eq_withDensity (m := m) hS,
        ← ENNReal.ofReal_one,
        diffRenyiEntropyMeasure_multivariateGaussian m hS zero_lt_one,
        gaussianRenyiEntropy_one]
    exact EReal.coe_eq_coe_iff.mp h1
  · have h1 : ((InformationTheory.renyiDiffEntropy α
        (TauCeti.Probability.multivariateGaussianPDFReal m S) : ℝ) : EReal) =
        ((gaussianRenyiEntropy α S : ℝ) : EReal) := by
      obtain ⟨hint, hint_val⟩ :=
        integrable_and_integral_rpow_multivariateGaussianPDFReal m hS hα
      have hSα : (α⁻¹ • S).PosDef := hS.smul (inv_pos.mpr hα)
      have h2pi : 0 < 2 * Real.pi := by positivity
      let C₁ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
      let C₂ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (α⁻¹ • S).det ^ (-(1 : ℝ) / 2)
      have hC₁ : 0 < C₁ := mul_pos (Real.rpow_pos_of_pos h2pi _) (Real.rpow_pos_of_pos hS.det_pos _)
      have hC₂ : 0 < C₂ :=
        mul_pos (Real.rpow_pos_of_pos h2pi _) (Real.rpow_pos_of_pos hSα.det_pos _)
      have hpos : 0 < ∫ x : EuclideanSpace ℝ ι,
          (TauCeti.Probability.multivariateGaussianPDFReal m S x) ^ α := by
        rw [hint_val]
        exact mul_pos (Real.rpow_pos_of_pos hC₁ _) (inv_pos.mpr hC₂)
      rw [← InformationTheory.extendedDiffRenyiEntropy_ofReal_eq_renyiDiffEntropy hα hα₁
            (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S) hint hpos,
        ← InformationTheory.diffRenyiEntropyMeasure_withDensity_ofReal (ENNReal.ofReal α)
            (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aemeasurable,
        ← TauCeti.Probability.multivariateGaussianPDF_def,
        ← TauCeti.Probability.multivariateGaussian_eq_withDensity (m := m) hS,
        diffRenyiEntropyMeasure_multivariateGaussian m hS hα]
    exact EReal.coe_eq_coe_iff.mp h1

end MultivariateGaussianRenyiMeasure

section GaussianRenyiMutualInfo

/-- Joint Gaussian Rényi mutual information of order `α`:
`I_R^α(X, Y) = H_R^α(X) + H_R^α(Y) - H_R^α(X, Y)` (`\label{Renyi_joint_pdf}`). -/
noncomputable def gaussianRenyiMutualInfo {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (α : ℝ)
    (Sxx : Matrix ι ι ℝ) (Syy : Matrix κ κ ℝ) (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : ℝ :=
  gaussianRenyiEntropy α Sxx + gaussianRenyiEntropy α Syy - gaussianRenyiEntropy α S

lemma gaussianRenyiMutualInfo_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (α : ℝ)
    (Sxx : Matrix ι ι ℝ) (Syy : Matrix κ κ ℝ) (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    gaussianRenyiMutualInfo α Sxx Syy S =
      gaussianRenyiEntropy α Sxx + gaussianRenyiEntropy α Syy -
        gaussianRenyiEntropy α S := by
  unfold gaussianRenyiMutualInfo; rfl

/-- Invariance of joint Gaussian mutual information across Rényi orders (`\label{Renyi_joint_pdf}`):
for every `α > 0`, `I_R^α(X, Y) = I(X, Y)`. -/
theorem gaussianRenyiMutualInfo_eq_shannon {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {α : ℝ} (hα : 0 < α)
    {Sxx : Matrix ι ι ℝ} {Syy : Matrix κ κ ℝ} {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hxx : Sxx.PosDef) (hyy : Syy.PosDef) (hS : S.PosDef) :
    gaussianRenyiMutualInfo α Sxx Syy S = gaussianMutualInfo Sxx Syy S := by
  by_cases hα₁ : α = 1
  · subst hα₁
    simp [gaussianRenyiMutualInfo_def, gaussianMutualInfo_def]
  · rw [gaussianRenyiMutualInfo_def,
      gaussianRenyiEntropy_eq_shannon_add hα hα₁ hxx,
      gaussianRenyiEntropy_eq_shannon_add hα hα₁ hyy,
      gaussianRenyiEntropy_eq_shannon_add hα hα₁ hS,
      gaussianMutualInfo_def, Fintype.card_sum, Nat.cast_add]
    ring

/-- Nonnegativity of joint Gaussian Rényi mutual information for any order `α > 0`. -/
theorem gaussianRenyiMutualInfo_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {α : ℝ} (hα : 0 < α)
    {Sxx : Matrix ι ι ℝ} {Syy : Matrix κ κ ℝ} {Sxy : Matrix ι κ ℝ}
    (hS : (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy).PosDef) :
    0 ≤ gaussianRenyiMutualInfo α Sxx Syy (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy) := by
  have hxx : Sxx.PosDef := posDef_topLeft_of_fromBlocks hS
  have hyy : Syy.PosDef := posDef_bottomRight_of_fromBlocks hS
  rw [gaussianRenyiMutualInfo_eq_shannon hα hxx hyy hS]
  exact gaussianMutualInfo_nonneg hS

/-- Joint Gaussian Rényi mutual information vanishes if and only if `Sxy = 0`. -/
theorem gaussianRenyiMutualInfo_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {α : ℝ} (hα : 0 < α)
    {Sxx : Matrix ι ι ℝ} {Syy : Matrix κ κ ℝ} {Sxy : Matrix ι κ ℝ}
    (hS : (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy).PosDef) :
    gaussianRenyiMutualInfo α Sxx Syy (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy) = 0 ↔
      Sxy = 0 := by
  have hxx : Sxx.PosDef := posDef_topLeft_of_fromBlocks hS
  have hyy : Syy.PosDef := posDef_bottomRight_of_fromBlocks hS
  rw [gaussianRenyiMutualInfo_eq_shannon hα hxx hyy hS]
  exact gaussianMutualInfo_eq_zero_iff hS

end GaussianRenyiMutualInfo

section KalmanRenyiMutualInformation

/-- Gain-parameterized Rényi mutual information of order `α` between the predicted state and
the measurement in the Kalman filter update (Section 3, `ref.tex:209`). -/
noncomputable def kalmanRenyiMutualInfo {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (α : ℝ) (P : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (R : Matrix κ κ ℝ) (K : Matrix ι κ ℝ) : ℝ :=
  gaussianRenyiEntropy α P - gaussianRenyiEntropy α (josephCov P H R K)

lemma kalmanRenyiMutualInfo_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (α : ℝ) (P : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (R : Matrix κ κ ℝ) (K : Matrix ι κ ℝ) :
    kalmanRenyiMutualInfo α P H R K =
      gaussianRenyiEntropy α P - gaussianRenyiEntropy α (josephCov P H R K) := by
  unfold kalmanRenyiMutualInfo; rfl

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Measure-level Rényi entropy reduction identity (Section 3, `ref.tex:209`): for the
discrete-time state-space model `X_k ~ 𝒩(x_pred, P)` and `Z_k = H X_k + V_k`,
`kalmanRenyiMutualInfo α P H R K` equals the difference in
`InformationTheory.diffRenyiEntropyMeasure` of order `α > 0` between `X_k` and
`X_k - \hat{X}_k(K)`. -/
theorem coe_kalmanRenyiMutualInfo_eq_diffRenyiEntropyMeasure_sub {Ω : Type*} [MeasurableSpace Ω]
    {Prob : Measure Ω} [DecidableEq κ] {α : ℝ} (hα : 0 < α)
    {x_pred : EuclideanSpace ℝ ι} {P : Matrix ι ι ℝ} (H : Matrix κ ι ℝ)
    {R : Matrix κ κ ℝ} (K : Matrix ι κ ℝ)
    {X : Ω → EuclideanSpace ℝ ι} {V : Ω → EuclideanSpace ℝ κ}
    (hP : P.PosDef) (hR : R.PosDef)
    (hX : HasLaw X (ProbabilityTheory.multivariateGaussian x_pred P) Prob)
    (hV : HasLaw V (ProbabilityTheory.multivariateGaussian 0 R) Prob)
    (hXV : IndepFun X V Prob) :
    ((kalmanRenyiMutualInfo α P H R K : ℝ) : EReal) =
      InformationTheory.diffRenyiEntropyMeasure (ENNReal.ofReal α) (Prob.map X) -
        InformationTheory.diffRenyiEntropyMeasure (ENNReal.ofReal α)
          (Prob.map (stateEstimationError H K x_pred X V)) := by
  have hK : (josephCov P H R K).PosDef := josephCov_posDef hP hR K
  have herr := hasLaw_stateEstimationError H K hP.posSemidef hR.posSemidef hX hV hXV
  rw [kalmanRenyiMutualInfo_def, EReal.coe_sub,
    ← diffRenyiEntropyMeasure_multivariateGaussian x_pred hP hα,
    ← diffRenyiEntropyMeasure_multivariateGaussian 0 hK hα,
    hX.map_eq, herr.map_eq]

/-- Equality of Kalman Rényi mutual information of order `α > 0` and Shannon Kalman mutual
information (Section 3, `ref.tex:209`). -/
theorem kalmanRenyiMutualInfo_eq_shannon {α : ℝ} (hα : 0 < α)
    {P : Matrix ι ι ℝ} {H : Matrix κ ι ℝ} {R : Matrix κ κ ℝ}
    (hP : P.PosDef) (hR : R.PosDef) (K : Matrix ι κ ℝ) :
    kalmanRenyiMutualInfo α P H R K = kalmanMutualInfo P H R K := by
  by_cases hα₁ : α = 1
  · subst hα₁
    rw [kalmanRenyiMutualInfo_def, gaussianRenyiEntropy_one, gaussianRenyiEntropy_one,
      kalmanMutualInfo_eq_entropy_sub hP hR K]
  · have hK : (josephCov P H R K).PosDef := josephCov_posDef hP hR K
    rw [kalmanRenyiMutualInfo_def,
      gaussianRenyiEntropy_eq_shannon_add hα hα₁ hP,
      gaussianRenyiEntropy_eq_shannon_add hα hα₁ hK,
      gaussianEntropy_eq_add_log_det hP,
      gaussianEntropy_eq_add_log_det hK,
      kalmanMutualInfo_def, Real.log_div hP.det_pos.ne' hK.det_pos.ne']
    ring

/-- Global maximization of Rényi mutual information (Section 3, `ref.tex:209`): for every `α > 0`
and every gain matrix `K`, `kalmanRenyiMutualInfo α P H R K ≤ kalmanRenyiMutualInfo α P H R K*`. -/
theorem kalmanRenyiMutualInfo_le_kalmanGain [DecidableEq κ] {α : ℝ} (hα : 0 < α)
    {P : Matrix ι ι ℝ} {H : Matrix κ ι ℝ} {R : Matrix κ κ ℝ}
    (hP : P.PosDef) (hR : R.PosDef) (K : Matrix ι κ ℝ) :
    kalmanRenyiMutualInfo α P H R K ≤ kalmanRenyiMutualInfo α P H R (kalmanGain P H R) := by
  rw [kalmanRenyiMutualInfo_eq_shannon hα hP hR K,
    kalmanRenyiMutualInfo_eq_shannon hα hP hR (kalmanGain P H R)]
  exact kalmanMutualInfo_le_kalmanGain hP hR K

/-- Uniqueness of the Rényi-mutual-information-maximizing gain:
`kalmanRenyiMutualInfo α P H R K = kalmanRenyiMutualInfo α P H R K*` if and only if
`K = kalmanGain P H R` (Section 3, `ref.tex:209`). -/
theorem kalmanRenyiMutualInfo_eq_iff [DecidableEq κ] {α : ℝ} (hα : 0 < α)
    {P : Matrix ι ι ℝ} {H : Matrix κ ι ℝ} {R : Matrix κ κ ℝ}
    (hP : P.PosDef) (hR : R.PosDef) (K : Matrix ι κ ℝ) :
    kalmanRenyiMutualInfo α P H R K = kalmanRenyiMutualInfo α P H R (kalmanGain P H R) ↔
      K = kalmanGain P H R := by
  rw [kalmanRenyiMutualInfo_eq_shannon hα hP hR K,
    kalmanRenyiMutualInfo_eq_shannon hα hP hR (kalmanGain P H R)]
  exact kalmanMutualInfo_eq_iff hP hR K

end KalmanRenyiMutualInformation

section BenchmarkSystem

/-- Concrete `2 × 2` positive definite a priori state covariance `diag(2, 1)`. -/
def benchmarkP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![2, 1]

/-- Concrete `1 × 2` measurement matrix `[1, 0]`. -/
def benchmarkH : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![1, 0]]

/-- Concrete `1 × 1` positive definite measurement noise covariance `[2]`. -/
def benchmarkR : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.diagonal ![2]

/-- `benchmarkP` is strictly positive definite. -/
theorem benchmarkP_posDef : benchmarkP.PosDef := by
  rw [benchmarkP, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

/-- `benchmarkR` is strictly positive definite. -/
theorem benchmarkR_posDef : benchmarkR.PosDef := by
  rw [benchmarkR, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i
  norm_num

/-- On the benchmark system, the optimal Kalman gain equals `[[1 / 2], [0]]`. -/
theorem benchmarkKalmanGain_eq :
    kalmanGain benchmarkP benchmarkH benchmarkR = Matrix.of ![![(1 / 2 : ℝ)], ![0]] := by
  have hS : innovationCov benchmarkP benchmarkH benchmarkR = Matrix.diagonal ![4] := by
    ext i j
    fin_cases i; fin_cases j
    simp only [innovationCov_def, benchmarkP, benchmarkH, benchmarkR, Matrix.add_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hS_inv : (innovationCov benchmarkP benchmarkH benchmarkR)⁻¹ =
      Matrix.diagonal ![(1 / 4 : ℝ)] := by
    rw [hS, Matrix.inv_diagonal]
    have hu : IsUnit (![4] : Fin 1 → ℝ) := Pi.isUnit_iff.mpr fun i ↦ by fin_cases i; norm_num
    ext i j
    fin_cases i; fin_cases j
    simp [Ring.inverse, hu]
  rw [kalmanGain_def, hS_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [benchmarkP, benchmarkH, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    norm_num

/-- On the benchmark system, the optimal Kalman gain achieves strictly positive Shannon mutual
information `(1 / 2) * log 2 > 0`. -/
theorem benchmarkMutualInfo_pos :
    0 < kalmanMutualInfo benchmarkP benchmarkH benchmarkR
      (kalmanGain benchmarkP benchmarkH benchmarkR) := by
  have hzero : kalmanMutualInfo benchmarkP benchmarkH benchmarkR 0 = 0 := by
    have hj0 : josephCov benchmarkP benchmarkH benchmarkR 0 = benchmarkP := by
      simp [josephCov_def]
    rw [kalmanMutualInfo_def, hj0, div_self benchmarkP_posDef.det_pos.ne', Real.log_one, mul_zero]
  have hne : (0 : Matrix (Fin 2) (Fin 1) ℝ) ≠ kalmanGain benchmarkP benchmarkH benchmarkR := by
    rw [benchmarkKalmanGain_eq]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  have hle := kalmanMutualInfo_le_kalmanGain (H := benchmarkH) benchmarkP_posDef benchmarkR_posDef 0
  have hne_mi : kalmanMutualInfo benchmarkP benchmarkH benchmarkR 0 ≠
      kalmanMutualInfo benchmarkP benchmarkH benchmarkR
        (kalmanGain benchmarkP benchmarkH benchmarkR) :=
    mt (kalmanMutualInfo_eq_iff (H := benchmarkH) benchmarkP_posDef benchmarkR_posDef 0).mp hne
  rw [hzero] at hle hne_mi
  exact lt_of_le_of_ne hle hne_mi

/-- On the benchmark system, Rényi mutual information of order `α = 2` is strictly positive. -/
theorem benchmarkRenyiMutualInfo_pos :
    0 < kalmanRenyiMutualInfo 2 benchmarkP benchmarkH benchmarkR
      (kalmanGain benchmarkP benchmarkH benchmarkR) := by
  rw [kalmanRenyiMutualInfo_eq_shannon (by norm_num) benchmarkP_posDef benchmarkR_posDef]
  exact benchmarkMutualInfo_pos

end BenchmarkSystem

end Papers.arxiv_2101_00757
