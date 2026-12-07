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

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.ComplexMGF
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.MixedMoments
public import TauCeti.Probability.Distributions.Gaussian.Transforms

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Generalised Gaussian Moment-Generating Function

This module formalizes the complex-argument moment-generating function (GGMGF) of a multivariate
Gaussian distribution, its first-order and iterated single-coordinate derivatives under the integral
sign with respect to complex tilting parameters, and its trigonometric-exponential specializations
in four-dimensional log-polar coordinates `(β, β̇, ρ̇, ρ)`. Multi-index partial derivatives and the
higher-order recurrence (Lemma 2) live in `Papers.arxiv_2406_19599.GaussianPartialDeriv`.

## Main declarations

* `Papers.arxiv_2406_19599.integrable_cexp_sum_multivariateGaussian`: integrability of complex
  linear-exponential functions under a multivariate Gaussian measure.
* `Papers.arxiv_2406_19599.ggmgfExponent`, `Papers.arxiv_2406_19599.ggmgf`, and
  `Papers.arxiv_2406_19599.generalisedGaussianMGF`: closed-form formula for the multivariate
  Gaussian moment-generating function evaluated at a complex vector `h : ι → ℂ`.
* `Papers.arxiv_2406_19599.integrable_prod_pow_mul_exp_multivariateGaussian`,
  `Papers.arxiv_2406_19599.hasDerivAt_integral_prod_pow_mul_cexp`, and
  `Papers.arxiv_2406_19599.hasDerivAt_ggmgf`: integrability and complex differentiation under the
  integral sign for multi-index polynomial-exponential integrands and the GGMGF.
* `Papers.arxiv_2406_19599.integral_coord_mul_cexp_sum_multivariateGaussian`: first-order
  coordinate-weighted tilted moment identity (Lemma 1).
* `Papers.arxiv_2406_19599.integral_exp_mul_cexp_multivariateGaussian`,
  `Papers.arxiv_2406_19599.integral_exp_mul_cos_multivariateGaussian`, and
  `Papers.arxiv_2406_19599.integral_exp_mul_sin_multivariateGaussian`: closed-form expectations
  of `exp (-m * ρ) * exp (I * n * β)`, `exp (-m * ρ) * cos (n * β)`, and
  `exp (-m * ρ) * sin (n * β)` on `EuclideanSpace ℝ (Fin 4)`.
* `Papers.arxiv_2406_19599.integral_coord_mul_exp_mul_cexp_multivariateGaussian`,
  `Papers.arxiv_2406_19599.integral_coord_mul_exp_mul_cos_multivariateGaussian`, and
  `Papers.arxiv_2406_19599.integral_coord_mul_exp_mul_sin_multivariateGaussian`: first-order
  coordinate-weighted trigonometric-exponential moments in log-polar coordinates.

## Source correspondence

Formalizes Proposition 3 (Eq. `eq:GeneralMVG`), Corollary 1 (Eqs. `eq:ExpMN` and `eq:hInGGMGF`),
and Lemma 1 (Eq. `eq:PartialDerivative`) of Xiourouppa, Mikhin, Humphries, and Maclean
(`arXiv:2406.19599v1`, Section III).

## Formalization Notes

None in the results covered by this module (the Lemma 2 erratum and counterexample are in
`Papers.arxiv_2406_19599.GaussianPartialDeriv`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2406_19599

private lemma posSemidef_symm {ι : Type*} {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    S i j = S j i := by
  simpa using hS.isHermitian.apply j i

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma cexp_sum_norm_eq (h : ι → ℂ) (x : EuclideanSpace ℝ ι) :
    ‖Complex.exp (∑ i, h i * (x i : ℂ))‖ = Real.exp (∑ i, (h i).re * x i) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]

/-- Every product of coordinate powers and a real exponential of a linear functional is integrable
under every multivariate Gaussian measure. -/
theorem integrable_prod_pow_mul_exp_multivariateGaussian
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (p : ι → ℕ) (θ : ι → ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ (∏ i, |x i| ^ p i) * Real.exp (∑ i, θ i * x i))
      (multivariateGaussian μ S) := by
  let ν := multivariateGaussian μ S
  let f : EuclideanSpace ℝ ι → ℝ := fun x ↦ ∏ i, |x i| ^ p i
  let g : EuclideanSpace ℝ ι → ℝ := fun x ↦ Real.exp (∑ i, θ i * x i)
  have hf_meas : AEStronglyMeasurable f ν :=
    (Finset.measurable_prod Finset.univ fun i _ ↦
      (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)).measurable.pow_const
        _).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g ν := by fun_prop
  have hf_sq : Integrable (fun x ↦ f x ^ 2) ν := by
    refine (TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian μ 0 S
      (fun i ↦ 2 * p i)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [f, PiLp.zero_apply, sub_zero]; rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [pow_mul, ← sq_abs (x i), ← pow_mul, mul_comm 2 (p i), pow_mul]
  have hg_sq : Integrable (fun x ↦ g x ^ 2) ν := by
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ 2 * θ i)
    have hv := TauCeti.Probability.integrableExpSet_inner_multivariateGaussian μ v S
    have h1 : (1 : ℝ) ∈ integrableExpSet (fun x ↦ ⟪v, x⟫) ν := by rw [hv]; trivial
    simp only [integrableExpSet, Set.mem_ofPred_eq, one_mul] at h1
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    simp only [g, ← Real.exp_nat_mul, Nat.cast_ofNat, Finset.mul_sum, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, v]
    exact congrArg Real.exp (Finset.sum_congr rfl fun i _ ↦ by ring)
  exact ((memLp_two_iff_integrable_sq hf_meas).2 hf_sq).integrable_mul
    ((memLp_two_iff_integrable_sq hg_meas).2 hg_sq)

/-- Every product of coordinate powers and a complex exponential of a linear functional is
integrable under every multivariate Gaussian measure. -/
theorem integrable_prod_pow_mul_cexp_multivariateGaussian
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (p : ι → ℕ) (h : ι → ℂ) :
    Integrable
      (fun x : EuclideanSpace ℝ ι ↦ (∏ i, (x i : ℂ) ^ p i) * Complex.exp (∑ i, h i * (x i : ℂ)))
      (multivariateGaussian μ S) := by
  have hm : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ ι ↦ (∏ i, (x i : ℂ) ^ p i) * Complex.exp (∑ i, h i * (x i : ℂ)))
      (multivariateGaussian μ S) := by
    refine Measurable.aestronglyMeasurable
      ((Finset.measurable_prod Finset.univ fun i _ ↦ ?_).mul ?_)
    · exact ((Complex.continuous_ofReal.comp
        (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)).measurable).pow_const _
    · exact Complex.continuous_exp.measurable.comp
        (Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul ((Complex.continuous_ofReal.comp
            (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i)).measurable))
  refine (integrable_norm_iff hm).mp
    ((integrable_prod_pow_mul_exp_multivariateGaussian μ S p (fun i ↦ (h i).re)).congr
      (ae_of_all _ fun x ↦ ?_))
  dsimp only; rw [norm_mul, cexp_sum_norm_eq]; simp

/-- The complex exponential of any complex linear functional is integrable under every
multivariate Gaussian measure. -/
theorem integrable_cexp_sum_multivariateGaussian
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (h : ι → ℂ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Complex.exp (∑ i, h i * (x i : ℂ)))
      (multivariateGaussian μ S) := by
  simpa using integrable_prod_pow_mul_cexp_multivariateGaussian μ S (fun _ ↦ 0) h

/-- Generalised Gaussian moment-generating function: for `μ : EuclideanSpace ℝ ι`, positive
semidefinite covariance `S : Matrix ι ι ℝ`, and complex argument `h : ι → ℂ`,
`∫ x, exp (∑ i, h i * x i) ∂(multivariateGaussian μ S)` equals
`exp ((∑ i, μ i * h i) + (1 / 2) * ∑ i, ∑ j, h i * S i j * h j)`. -/
theorem generalisedGaussianMGF (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (h : ι → ℂ) :
    ∫ x : EuclideanSpace ℝ ι, Complex.exp (∑ i, h i * (x i : ℂ)) ∂(multivariateGaussian μ S) =
      Complex.exp ((∑ i, (μ i : ℂ) * h i) +
        (1 / 2 : ℂ) * ∑ i, ∑ j, h i * (S i j : ℂ) * h j) := by
  let Q : Matrix ι ι ℝ := CFC.sqrt S
  let T : (ι → ℝ) → EuclideanSpace ℝ ι :=
    fun y ↦ μ + Matrix.toEuclideanCLM (𝕜 := ℝ) Q (WithLp.toLp 2 y)
  have hmeas : multivariateGaussian μ S =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map T := by
    have hshift : (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map (fun z ↦ μ + z) =
        multivariateGaussian μ S := by
      simpa using TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ ι) hS μ 1
    have hpi : stdGaussian (EuclideanSpace ℝ ι) =
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (WithLp.toLp 2) :=
      map_pi_eq_stdGaussian.symm
    rw [← hshift, TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S, hpi,
      Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [hmeas, integral_map (by fun_prop) (by fun_prop)]
  let c : ℂ := ∑ i, (μ i : ℂ) * h i
  let w : ι → ℂ := fun j ↦ ∑ i, h i * (Q i j : ℂ)
  have hint_eq : (fun y : ι → ℝ ↦ Complex.exp (∑ i, h i * (T y i : ℂ))) =
      fun y : ι → ℝ ↦ Complex.exp c * ∏ j, Complex.exp (w j * (y j : ℂ)) := by
    ext y; rw [← Complex.exp_sum, ← Complex.exp_add]; congr 1
    have hT : ∀ i, (T y i : ℂ) = (μ i : ℂ) + ∑ j, (Q i j : ℂ) * (y j : ℂ) := fun i ↦ by
      have hcoord : (Matrix.toEuclideanCLM (𝕜 := ℝ) Q (WithLp.toLp 2 y)) i =
          ∑ j, Q i j * y j := by
        simpa using Matrix.toEuclideanCLM_apply_apply (𝕜 := ℝ) Q (WithLp.toLp 2 y) i
      simp only [T, PiLp.add_apply, hcoord, Complex.ofReal_add, Complex.ofReal_sum,
        Complex.ofReal_mul]
    simp_rw [hT, mul_add, Finset.sum_add_distrib, mul_comm (h _) (μ _ : ℂ)]; congr 1
    simp only [Finset.mul_sum, ← mul_assoc]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm)
  rw [hint_eq, integral_const_mul,
    integral_fintype_prod_eq_prod (f := fun j (y : ℝ) ↦ Complex.exp (w j * (y : ℂ)))]
  have hprod : (∏ j, ∫ y : ℝ, Complex.exp (w j * (y : ℂ)) ∂gaussianReal 0 1) =
      Complex.exp ((1 / 2 : ℂ) * ∑ i, ∑ k, h i * (S i k : ℂ) * h k) := by
    have hfactor : ∀ j, (∫ y : ℝ, Complex.exp (w j * (y : ℂ)) ∂gaussianReal 0 1) =
        Complex.exp ((1 / 2 : ℂ) * (w j * w j)) := fun j ↦ by
      change complexMGF id (gaussianReal 0 1) (w j) = _; rw [complexMGF_id_gaussianReal]; congr 1
      simp only [Complex.ofReal_zero, mul_zero, NNReal.coe_one, Complex.ofReal_one, one_mul,
        zero_add]; ring
    simp_rw [hfactor, ← Complex.exp_sum, ← Finset.mul_sum]; congr 2
    have hQsymm : ∀ j k, Q j k = Q k j := fun j k ↦ by
      simpa using (CFC.sqrt_nonneg S).isHermitian.apply k j
    have hQQ : Q * Q = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
    calc ∑ j, w j * w j
        = ∑ j, (∑ i, h i * (Q i j : ℂ)) * (∑ k, h k * (Q k j : ℂ)) := rfl
      _ = ∑ j, ∑ i, ∑ k, h i * (Q i j : ℂ) * (h k * (Q k j : ℂ)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i, ∑ k, h i * (∑ j, (Q i j : ℂ) * (Q k j : ℂ)) * h k := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          calc ∑ j, h i * (Q i j : ℂ) * (h k * (Q k j : ℂ))
              = ∑ j, h i * ((Q i j : ℂ) * (Q k j : ℂ)) * h k :=
                  Finset.sum_congr rfl fun j _ ↦ by ring
            _ = h i * (∑ j, (Q i j : ℂ) * (Q k j : ℂ)) * h k := by
                  rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i, ∑ k, h i * (S i k : ℂ) * h k := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hsumQ : (∑ j, (Q i j : ℂ) * (Q k j : ℂ)) = (S i k : ℂ) := by
            have hreal : ∑ j, Q i j * Q k j = S i k :=
              calc ∑ j, Q i j * Q k j
                  = ∑ j, Q i j * Q j k := Finset.sum_congr rfl fun j _ ↦ by rw [hQsymm k j]
                _ = (Q * Q) i k := Matrix.mul_apply.symm
                _ = S i k := congrFun (congrFun hQQ i) k
            exact_mod_cast hreal
          rw [hsumQ]
  rw [hprod, ← Complex.exp_add]

private lemma exp_re_mul_le_add_exp (a b x : ℝ) (hab : |a - b| ≤ 1) :
    Real.exp (a * x) ≤ Real.exp ((b + 1) * x) + Real.exp ((b - 1) * x) := by
  have h1 : b - 1 ≤ a := by linarith [abs_sub_le_iff.mp hab]
  have h2 : a ≤ b + 1 := by linarith [abs_sub_le_iff.mp hab]
  rcases le_total 0 x with hx | hx
  · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

private lemma sum_update_eq (h : ι → ℂ) (k : ι) (z : ℂ) (x : EuclideanSpace ℝ ι) :
    z * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ) =
      ∑ i, Function.update h k z i * (x i : ℂ) := by
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Function.update h k z i * (x i : ℂ))
    (Finset.mem_univ k), Function.update_self]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

/-- Differentiation under the integral sign with respect to the `k`-th complex tilting parameter
for multi-index polynomial-exponential integrands under a multivariate Gaussian measure. -/
theorem hasDerivAt_integral_prod_pow_mul_cexp
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (p : ι → ℕ) (k : ι) (h : ι → ℂ) :
    HasDerivAt
      (fun z : ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
        (∏ i, (x i : ℂ) ^ p i) *
          Complex.exp (z * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ))
        ∂(multivariateGaussian μ S))
      (∫ x : EuclideanSpace ℝ ι,
        (∏ i, (x i : ℂ) ^ (p i + if i = k then 1 else 0)) * Complex.exp (∑ i, h i * (x i : ℂ))
        ∂(multivariateGaussian μ S))
      (h k) := by
  let ν := multivariateGaussian μ S
  let F : ℂ → EuclideanSpace ℝ ι → ℂ := fun z x ↦
    (∏ i, (x i : ℂ) ^ p i) *
      Complex.exp (z * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ))
  let q : ι → ℕ := fun i ↦ p i + if i = k then 1 else 0
  let F' : ℂ → EuclideanSpace ℝ ι → ℂ := fun z x ↦
    (∏ i, (x i : ℂ) ^ q i) *
      Complex.exp (z * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ))
  let θ1 : ι → ℝ := fun i ↦ if i = k then (h k).re + 1 else (h i).re
  let θ2 : ι → ℝ := fun i ↦ if i = k then (h k).re - 1 else (h i).re
  let bound : EuclideanSpace ℝ ι → ℝ := fun x ↦
    (∏ i, |x i| ^ q i) * Real.exp (∑ i, θ1 i * x i) +
      (∏ i, |x i| ^ q i) * Real.exp (∑ i, θ2 i * x i)
  have hF_int : Integrable (F (h k)) ν := by
    refine (integrable_prod_pow_mul_cexp_multivariateGaussian μ S p h).congr
      (ae_of_all _ fun x ↦ ?_)
    simp only [F, sum_update_eq, Function.update_eq_self]
  have hbound_int : Integrable bound ν :=
    (integrable_prod_pow_mul_exp_multivariateGaussian μ S q θ1).add
      (integrable_prod_pow_mul_exp_multivariateGaussian μ S q θ2)
  have h_bound : ∀ᵐ x ∂ν, ∀ z ∈ Metric.ball (h k) 1, ‖F' z x‖ ≤ bound x := by
    refine ae_of_all _ fun x z hz ↦ ?_
    have hzre : |z.re - (h k).re| ≤ 1 :=
      (Complex.abs_re_le_norm (z - h k)).trans (dist_eq_norm z (h k) ▸ (Metric.mem_ball.mp hz).le)
    have hexp_le := exp_re_mul_le_add_exp z.re (h k).re (x k) hzre
    have hnormF' : ‖F' z x‖ =
        (∏ i, |x i| ^ q i) *
          (Real.exp (z.re * x k) * Real.exp (∑ j ∈ Finset.univ.erase k, (h j).re * x j)) := by
      simp only [F', norm_mul, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.re_sum, Real.exp_add]
    have hprod_nonneg : 0 ≤ (∏ i, |x i| ^ q i) *
        Real.exp (∑ j ∈ Finset.univ.erase k, (h j).re * x j) := by positivity
    rw [hnormF']
    have hstep := mul_le_mul_of_nonneg_right hexp_le hprod_nonneg
    have hθ1 : ∀ y : EuclideanSpace ℝ ι,
        Real.exp (((h k).re + 1) * y k) * Real.exp (∑ j ∈ Finset.univ.erase k, (h j).re * y j) =
          Real.exp (∑ i, θ1 i * y i) := fun y ↦ by
      rw [← Real.exp_add, ← Finset.add_sum_erase Finset.univ (fun i ↦ θ1 i * y i)
        (Finset.mem_univ k)]; simp only [θ1, ↓reduceIte]; congr 2
      exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    have hθ2 : ∀ y : EuclideanSpace ℝ ι,
        Real.exp (((h k).re - 1) * y k) * Real.exp (∑ j ∈ Finset.univ.erase k, (h j).re * y j) =
          Real.exp (∑ i, θ2 i * y i) := fun y ↦ by
      rw [← Real.exp_add, ← Finset.add_sum_erase Finset.univ (fun i ↦ θ2 i * y i)
        (Finset.mem_univ k)]; simp only [θ2, ↓reduceIte]; congr 2
      exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    calc (∏ i, |x i| ^ q i) *
            (Real.exp (z.re * x k) * Real.exp (∑ j ∈ Finset.univ.erase k, (h j).re * x j))
        = (Real.exp (z.re * x k)) *
            ((∏ i, |x i| ^ q i) * Real.exp (∑ j ∈ Finset.univ.erase k, (h j).re * x j)) := by ring
      _ ≤ (Real.exp (((h k).re + 1) * x k) + Real.exp (((h k).re - 1) * x k)) *
            ((∏ i, |x i| ^ q i) * Real.exp (∑ j ∈ Finset.univ.erase k, (h j).re * x j)) := hstep
      _ = (∏ i, |x i| ^ q i) *
            (Real.exp (((h k).re + 1) * x k) *
              Real.exp (∑ j ∈ Finset.univ.erase k, (h j).re * x j)) +
          (∏ i, |x i| ^ q i) *
            (Real.exp (((h k).re - 1) * x k) *
              Real.exp (∑ j ∈ Finset.univ.erase k, (h j).re * x j)) := by ring
      _ = bound x := by rw [hθ1 x, hθ2 x]
  have h_diff : ∀ᵐ x ∂ν, ∀ z ∈ Metric.ball (h k) 1, HasDerivAt (F · x) (F' z x) z := by
    refine ae_of_all _ fun x z _ ↦ ?_
    have hprod_q : (∏ i, (x i : ℂ) ^ q i) = (∏ i, (x i : ℂ) ^ p i) * (x k : ℂ) := by
      simp only [q, pow_add, Finset.prod_mul_distrib]; congr 1
      rw [Finset.prod_eq_single k]; · simp
      · intro b _ hb; simp [hb]
      · simp
    have hexp_d : HasDerivAt
        (fun w : ℂ ↦ Complex.exp (w * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ)))
        (Complex.exp (z * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ)) * (x k : ℂ))
        z := by
      have hlin : HasDerivAt
          (fun w : ℂ ↦ w * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ))
          (x k : ℂ) z := by
        simpa using ((hasDerivAt_id z).mul_const (x k : ℂ)).add_const
          (∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ))
      exact hlin.cexp
    have hmul := hexp_d.const_mul (∏ i, (x i : ℂ) ^ p i)
    have hrhs : (∏ i, (x i : ℂ) ^ p i) *
        (Complex.exp (z * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ)) * (x k : ℂ)) =
        F' z x := by dsimp only [F']; rw [hprod_q]; ring
    rwa [hrhs] at hmul
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (h k) zero_lt_one)
    (Filter.Eventually.of_forall fun z ↦ by fun_prop)
    hF_int (by fun_prop) h_bound hbound_int h_diff).2
  have hcongr : (∫ x : EuclideanSpace ℝ ι, F' (h k) x ∂ν) =
      ∫ x : EuclideanSpace ℝ ι,
        (∏ i, (x i : ℂ) ^ q i) * Complex.exp (∑ i, h i * (x i : ℂ)) ∂ν :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [F', sum_update_eq, Function.update_eq_self])
  rwa [hcongr] at hres

/-- Derivative of the multi-index tilted Gaussian integral with respect to the `k`-th complex
tilting parameter. -/
theorem deriv_integral_prod_pow_mul_cexp
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (p : ι →₀ ℕ) (k : ι) (h : ι → ℂ) :
    deriv (fun z : ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
      (∏ i, (x i : ℂ) ^ p i) *
        Complex.exp (z * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ))
      ∂(multivariateGaussian μ S)) (h k) =
    ∫ x : EuclideanSpace ℝ ι,
      (∏ i, (x i : ℂ) ^ ((p + Finsupp.single k (1 : ℕ)) i)) * Complex.exp (∑ i, h i * (x i : ℂ))
      ∂(multivariateGaussian μ S) := by
  refine (hasDerivAt_integral_prod_pow_mul_cexp μ S p k h).deriv.trans
    (integral_congr_ae (ae_of_all _ fun x ↦
      congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ ?_)))
  by_cases hik : i = k <;> simp [hik]

/-- Iterated derivative of order `m` of the multi-index tilted Gaussian integral with respect to
the `k`-th complex tilting parameter. -/
theorem iteratedDeriv_integral_prod_pow_mul_cexp
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (m : ℕ) (p : ι →₀ ℕ) (k : ι) (h : ι → ℂ) :
    iteratedDeriv m (fun z : ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
      (∏ i, (x i : ℂ) ^ p i) *
        Complex.exp (z * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ))
      ∂(multivariateGaussian μ S)) (h k) =
    ∫ x : EuclideanSpace ℝ ι,
      (∏ i, (x i : ℂ) ^ ((p + Finsupp.single k m) i)) * Complex.exp (∑ i, h i * (x i : ℂ))
      ∂(multivariateGaussian μ S) := by
  induction m generalizing h with
  | zero =>
    simp only [iteratedDeriv_zero, Finsupp.single_zero, add_zero]
    exact integral_congr_ae (ae_of_all _ fun x ↦ congrArg ((∏ i, (x i : ℂ) ^ p i) * Complex.exp ·)
      (Finset.add_sum_erase Finset.univ (fun i ↦ h i * (x i : ℂ)) (Finset.mem_univ k)))
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv m (fun z : ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
        (∏ i, (x i : ℂ) ^ p i) *
          Complex.exp (z * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ))
        ∂(multivariateGaussian μ S)) =
        fun z : ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
          (∏ i, (x i : ℂ) ^ ((p + Finsupp.single k m) i)) *
            Complex.exp (z * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ))
          ∂(multivariateGaussian μ S) := by
      ext z
      have hupd_eq : (fun z_1 : ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
          (∏ i, (x i : ℂ) ^ p i) *
            Complex.exp (z_1 * (x k : ℂ) + ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ))
          ∂(multivariateGaussian μ S)) =
          fun z_1 : ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
            (∏ i, (x i : ℂ) ^ p i) *
              Complex.exp (z_1 * (x k : ℂ) +
                ∑ j ∈ Finset.univ.erase k, Function.update h k z j * (x j : ℂ))
            ∂(multivariateGaussian μ S) := by
        ext z_1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
        have hsum_upd : ∑ j ∈ Finset.univ.erase k, h j * (x j : ℂ) =
            ∑ j ∈ Finset.univ.erase k, Function.update h k z j * (x j : ℂ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hsum_upd]
      rw [hupd_eq]
      have hupd := ih (Function.update h k z)
      simp only [Function.update_self] at hupd
      refine hupd.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
      refine congrArg ((∏ i, (x i : ℂ) ^ ((p + Finsupp.single k m) i)) * Complex.exp ·) ?_
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Function.update h k z i * (x i : ℂ))
        (Finset.mem_univ k), Function.update_self]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    rw [heq, deriv_integral_prod_pow_mul_cexp]
    refine integral_congr_ae (ae_of_all _ fun x ↦ congrArg (· * _)
      (Finset.prod_congr rfl fun i _ ↦ ?_))
    rw [add_assoc, ← Finsupp.single_add]

omit [DecidableEq ι] in
/-- Quadratic-linear exponent `(∑ i, μ i * h i) + (1 / 2) * ∑ i, ∑ j, h i * S i j * h j` of the
generalised Gaussian moment-generating function. -/
def ggmgfExponent (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (h : ι → ℂ) : ℂ :=
  (∑ i, (μ i : ℂ) * h i) + (1 / 2 : ℂ) * ∑ i, ∑ j, h i * (S i j : ℂ) * h j

omit [DecidableEq ι] in
/-- Definitional equality for `ggmgfExponent`. -/
theorem ggmgfExponent_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    ggmgfExponent μ S = fun h : ι → ℂ ↦
      (∑ i, (μ i : ℂ) * h i) + (1 / 2 : ℂ) * ∑ i, ∑ j, h i * (S i j : ℂ) * h j := by
  rfl

omit [DecidableEq ι] in
/-- Applied formula for `ggmgfExponent`. -/
@[simp]
theorem ggmgfExponent_apply (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (h : ι → ℂ) :
    ggmgfExponent μ S h =
      (∑ i, (μ i : ℂ) * h i) + (1 / 2 : ℂ) * ∑ i, ∑ j, h i * (S i j : ℂ) * h j := by
  rfl

omit [DecidableEq ι] in
/-- Closed-form complex-argument generalised Gaussian moment-generating function
`Φ(h) = exp ((∑ i, μ i * h i) + (1 / 2) * ∑ i, ∑ j, h i * S i j * h j)`. -/
def ggmgf (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (h : ι → ℂ) : ℂ :=
  Complex.exp (ggmgfExponent μ S h)

omit [DecidableEq ι] in
/-- Definitional equality for `ggmgf`. -/
theorem ggmgf_def (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    ggmgf μ S = fun h : ι → ℂ ↦ Complex.exp (ggmgfExponent μ S h) := by
  rfl

omit [DecidableEq ι] in
/-- Applied formula for `ggmgf`. -/
@[simp]
theorem ggmgf_apply (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (h : ι → ℂ) :
    ggmgf μ S h = Complex.exp (ggmgfExponent μ S h) := by
  rfl

/-- Expectation of `exp (∑ i, h i * x i)` under `multivariateGaussian μ S` equals `ggmgf μ S h`. -/
theorem generalisedGaussianMGF_eq_ggmgf (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (h : ι → ℂ) :
    ∫ x : EuclideanSpace ℝ ι, Complex.exp (∑ i, h i * (x i : ℂ)) ∂(multivariateGaussian μ S) =
      ggmgf μ S h :=
  generalisedGaussianMGF μ hS h

/-- Complex derivative of `ggmgf μ S` along the `k`-th tilting coordinate. -/
theorem hasDerivAt_ggmgf
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (h : ι → ℂ) (k : ι) :
    HasDerivAt (fun z : ℂ ↦ ggmgf μ S (Function.update h k z))
      (((μ k : ℂ) + ∑ j, (S k j : ℂ) * h j) * ggmgf μ S h) (h k) := by
  let s := Finset.univ.erase k
  have hlin : HasDerivAt
      (fun z : ℂ ↦ ∑ i, (μ i : ℂ) * Function.update h k z i) (μ k : ℂ) (h k) := by
    have heq : (fun z : ℂ ↦ ∑ i, (μ i : ℂ) * Function.update h k z i) =
        fun z : ℂ ↦ (μ k : ℂ) * z + ∑ i ∈ s, (μ i : ℂ) * h i := by
      ext z; rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (μ i : ℂ) * Function.update h k z i)
        (Finset.mem_univ k), Function.update_self]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
    rw [heq]
    simpa using ((hasDerivAt_id (h k)).const_mul (μ k : ℂ)).add_const
      (∑ i ∈ s, (μ i : ℂ) * h i)
  have hquad : HasDerivAt
      (fun z : ℂ ↦ (1 / 2 : ℂ) * ∑ i, ∑ j,
        Function.update h k z i * (S i j : ℂ) * Function.update h k z j)
      (∑ j, (S k j : ℂ) * h j) (h k) := by
    let c₂ : ℂ := S k k
    let c₁ : ℂ := ∑ j ∈ s, (S k j : ℂ) * h j
    let c₀ : ℂ := ∑ i ∈ s, ∑ j ∈ s, h i * (S i j : ℂ) * h j
    have heq : (fun z : ℂ ↦ (1 / 2 : ℂ) * ∑ i, ∑ j,
        Function.update h k z i * (S i j : ℂ) * Function.update h k z j) =
        fun z : ℂ ↦ (1 / 2 : ℂ) * (c₂ * z ^ 2 + 2 * c₁ * z + c₀) := by
      ext z; congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
      have hrow : (∑ j ∈ s, z * (S k j : ℂ) * Function.update h k z j) = c₁ * z := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; ring
      have hcol : (∑ i ∈ s, ∑ j, Function.update h k z i * (S i j : ℂ) * Function.update h k z j) =
          c₁ * z + c₀ := by
        have hsplit : ∀ i ∈ s,
            (∑ j, Function.update h k z i * (S i j : ℂ) * Function.update h k z j) =
              (S k i : ℂ) * h i * z + ∑ j ∈ s, h i * (S i j : ℂ) * h j := fun i hi ↦ by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self,
            Function.update_of_ne (Finset.ne_of_mem_erase hi), posSemidef_symm hS i k]
          congr 1; · ring
          · exact Finset.sum_congr rfl fun j hj ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hrow, hcol]; ring
    rw [heq]
    have hd_poly : HasDerivAt (fun z : ℂ ↦ (1 / 2 : ℂ) * (c₂ * z ^ 2 + 2 * c₁ * z + c₀))
        ((1 / 2 : ℂ) * (c₂ * (2 * h k) + 2 * c₁)) (h k) := by
      have hd1 : HasDerivAt (fun z : ℂ ↦ c₂ * z ^ 2) (c₂ * (2 * h k)) (h k) := by
        simpa using (hasDerivAt_pow 2 (h k)).const_mul c₂
      have hd2 : HasDerivAt (fun z : ℂ ↦ 2 * c₁ * z) (2 * c₁) (h k) := by
        simpa using (hasDerivAt_id (h k)).const_mul (2 * c₁)
      exact ((hd1.add hd2).add_const c₀).const_mul (1 / 2 : ℂ)
    have hrhs : (1 / 2 : ℂ) * (c₂ * (2 * h k) + 2 * c₁) = ∑ j, (S k j : ℂ) * h j := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (S k j : ℂ) * h j) (Finset.mem_univ k)]
      simp only [c₂, c₁, s]; ring
    rwa [hrhs] at hd_poly
  have hexp := (hlin.fun_add hquad).cexp
  have hfn : (fun z : ℂ ↦ Complex.exp
      ((∑ i, (μ i : ℂ) * Function.update h k z i) +
        (1 / 2 : ℂ) * ∑ i, ∑ j,
          Function.update h k z i * (S i j : ℂ) * Function.update h k z j)) =
      fun z : ℂ ↦ ggmgf μ S (Function.update h k z) := by
    ext z; simp [ggmgf, ggmgfExponent]
  rw [hfn] at hexp
  have hval : (∑ i, (μ i : ℂ) * Function.update h k (h k) i) +
      (1 / 2 : ℂ) * ∑ i, ∑ j,
        Function.update h k (h k) i * (S i j : ℂ) * Function.update h k (h k) j =
      ggmgfExponent μ S h := by simp only [Function.update_eq_self, ggmgfExponent_apply]
  rw [hval, mul_comm] at hexp
  simpa only [ggmgf_apply] using hexp

/-- First-order coordinate-weighted complex exponential moment of a multivariate Gaussian
distribution for a general complex tilting vector `h : ι → ℂ`. -/
theorem integral_coord_mul_cexp_sum_multivariateGaussian
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (h : ι → ℂ) (j : ι) :
    ∫ x : EuclideanSpace ℝ ι, (x j : ℂ) * Complex.exp (∑ i, h i * (x i : ℂ))
      ∂(multivariateGaussian μ S) =
    ((μ j : ℂ) + ∑ l, (S j l : ℂ) * h l) *
      ∫ x : EuclideanSpace ℝ ι, Complex.exp (∑ i, h i * (x i : ℂ))
        ∂(multivariateGaussian μ S) := by
  have hd_int := hasDerivAt_integral_prod_pow_mul_cexp μ S (fun _ ↦ 0) j h
  have hd_mgf := hasDerivAt_ggmgf μ hS h j
  have hfn_eq : (fun z : ℂ ↦ ∫ x : EuclideanSpace ℝ ι,
      (∏ i, (x i : ℂ) ^ (0 : ℕ)) *
        Complex.exp (z * (x j : ℂ) + ∑ l ∈ Finset.univ.erase j, h l * (x l : ℂ))
      ∂(multivariateGaussian μ S)) =
      fun z : ℂ ↦ ggmgf μ S (Function.update h j z) := by
    ext z
    have hcongr : (∫ x : EuclideanSpace ℝ ι, (∏ i, (x i : ℂ) ^ (0 : ℕ)) *
        Complex.exp (z * (x j : ℂ) + ∑ l ∈ Finset.univ.erase j, h l * (x l : ℂ))
        ∂(multivariateGaussian μ S)) =
        ∫ x : EuclideanSpace ℝ ι, Complex.exp (∑ i, Function.update h j z i * (x i : ℂ))
        ∂(multivariateGaussian μ S) := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      simp only [pow_zero, Finset.prod_const_one, one_mul, sum_update_eq]
    rw [hcongr, generalisedGaussianMGF_eq_ggmgf μ hS]
  rw [hfn_eq] at hd_int
  have huniq := hd_int.unique hd_mgf
  have hlhs : (∫ x : EuclideanSpace ℝ ι,
      (∏ i, (x i : ℂ) ^ ((0 : ℕ) + if i = j then 1 else 0)) * Complex.exp (∑ i, h i * (x i : ℂ))
      ∂(multivariateGaussian μ S)) =
      ∫ x : EuclideanSpace ℝ ι, (x j : ℂ) * Complex.exp (∑ i, h i * (x i : ℂ))
      ∂(multivariateGaussian μ S) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    congr 1
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · simp
  rw [hlhs, ← generalisedGaussianMGF_eq_ggmgf μ hS h] at huniq
  exact huniq

end General

section Fin4Specializations

private def lpcTilt (m n : ℝ) : Fin 4 → ℂ := ![Complex.I * n, 0, 0, -(m : ℂ)]

private lemma lpcTilt_sum_eq (m n : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (∑ i : Fin 4, lpcTilt m n i * (x i : ℂ)) = -(m : ℂ) * x 3 + Complex.I * n * x 0 := by
  rw [Fin.sum_univ_four]
  change (Complex.I * n) * (x 0 : ℂ) + 0 * (x 1 : ℂ) + 0 * (x 2 : ℂ) + -(m : ℂ) * (x 3 : ℂ) = _
  ring

private lemma cexp_neg_add_I_re_im (a b : ℝ) :
    (Complex.exp ((a : ℂ) + (b : ℂ) * Complex.I)).re = Real.exp a * Real.cos b ∧
      (Complex.exp ((a : ℂ) + (b : ℂ) * Complex.I)).im = Real.exp a * Real.sin b := by
  rw [Complex.exp_add_mul_I]
  simp [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma lpc_cexp_re_im (m n : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)).re =
        Real.exp (-m * x 3) * Real.cos (n * x 0) ∧
      (Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)).im =
        Real.exp (-m * x 3) * Real.sin (n * x 0) := by
  have harg : -(m : ℂ) * (x 3 : ℂ) + Complex.I * (n : ℂ) * (x 0 : ℂ) =
      ((-m * x 3 : ℝ) : ℂ) + ((n * x 0 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg]; exact cexp_neg_add_I_re_im (-m * x 3) (n * x 0)

/-- Integrability of `Complex.exp (-m * x 3 + I * n * x 0)` under a 4D multivariate Gaussian. -/
theorem integrable_exp_mul_cexp_multivariateGaussian
    (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) (m n : ℝ) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0))
      (multivariateGaussian μ S) := by
  refine (integrable_cexp_sum_multivariateGaussian μ S (lpcTilt m n)).congr
    (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [lpcTilt_sum_eq]

/-- Integrability of `Real.exp (-m * x 3) * Real.cos (n * x 0)` under a 4D multivariate
Gaussian. -/
theorem integrable_exp_mul_cos_multivariateGaussian
    (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) (m n : ℝ) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-m * x 3) * Real.cos (n * x 0))
      (multivariateGaussian μ S) :=
  (integrable_exp_mul_cexp_multivariateGaussian μ S m n).re.congr
    (ae_of_all _ fun x ↦ (lpc_cexp_re_im m n x).1)

/-- Integrability of `Real.exp (-m * x 3) * Real.sin (n * x 0)` under a 4D multivariate
Gaussian. -/
theorem integrable_exp_mul_sin_multivariateGaussian
    (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) (m n : ℝ) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-m * x 3) * Real.sin (n * x 0))
      (multivariateGaussian μ S) :=
  (integrable_exp_mul_cexp_multivariateGaussian μ S m n).im.congr
    (ae_of_all _ fun x ↦ (lpc_cexp_re_im m n x).2)

/-- Closed-form complex exponential moment `∫ x, exp (-m * x 3 + I * n * x 0)` under a 4D
multivariate Gaussian with positive semidefinite covariance `S`. -/
theorem integral_exp_mul_cexp_multivariateGaussian
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (m n : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 4), Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)
      ∂(multivariateGaussian μ S) =
    Complex.exp (-(m : ℂ) * μ 3 - (1 / 2 : ℂ) * ((n : ℂ) ^ 2 * S 0 0 - (m : ℂ) ^ 2 * S 3 3) +
      Complex.I * (n * μ 0 - m * n * S 0 3)) := by
  have hmgf := generalisedGaussianMGF μ hS (lpcTilt m n)
  have hcongr : (∫ x : EuclideanSpace ℝ (Fin 4),
      Complex.exp (∑ i, lpcTilt m n i * (x i : ℂ)) ∂(multivariateGaussian μ S)) =
      ∫ x : EuclideanSpace ℝ (Fin 4), Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)
        ∂(multivariateGaussian μ S) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [lpcTilt_sum_eq])
  rw [hcongr] at hmgf; rw [hmgf]; congr 1
  have h0 : lpcTilt m n 0 = Complex.I * n := rfl
  have h1 : lpcTilt m n 1 = 0 := rfl
  have h2 : lpcTilt m n 2 = 0 := rfl
  have h3 : lpcTilt m n 3 = -(m : ℂ) := rfl
  simp only [Fin.sum_univ_four, h0, h1, h2, h3, mul_zero, zero_mul, add_zero]
  rw [posSemidef_symm hS 3 0]; ring_nf; simp only [Complex.I_sq]; ring

private lemma lpc_rhs_re_im (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ)
    (m n : ℝ) :
    (Complex.exp (-(m : ℂ) * μ 3 - (1 / 2 : ℂ) * ((n : ℂ) ^ 2 * S 0 0 - (m : ℂ) ^ 2 * S 3 3) +
        Complex.I * (n * μ 0 - m * n * S 0 3))).re =
      Real.exp (-m * μ 3 - (1 / 2 : ℝ) * (n ^ 2 * S 0 0 - m ^ 2 * S 3 3)) *
        Real.cos (n * μ 0 - m * n * S 0 3) ∧
    (Complex.exp (-(m : ℂ) * μ 3 - (1 / 2 : ℂ) * ((n : ℂ) ^ 2 * S 0 0 - (m : ℂ) ^ 2 * S 3 3) +
        Complex.I * (n * μ 0 - m * n * S 0 3))).im =
      Real.exp (-m * μ 3 - (1 / 2 : ℝ) * (n ^ 2 * S 0 0 - m ^ 2 * S 3 3)) *
        Real.sin (n * μ 0 - m * n * S 0 3) := by
  have harg : -(m : ℂ) * μ 3 - (1 / 2 : ℂ) * ((n : ℂ) ^ 2 * S 0 0 - (m : ℂ) ^ 2 * S 3 3) +
      Complex.I * (n * μ 0 - m * n * S 0 3) =
      ((-m * μ 3 - (1 / 2 : ℝ) * (n ^ 2 * S 0 0 - m ^ 2 * S 3 3) : ℝ) : ℂ) +
        ((n * μ 0 - m * n * S 0 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg]; exact cexp_neg_add_I_re_im _ _

/-- Closed-form expectation `∫ x, exp (-m * x 3) * cos (n * x 0)` under a 4D multivariate
Gaussian with positive semidefinite covariance `S`. -/
theorem integral_exp_mul_cos_multivariateGaussian
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (m n : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-m * x 3) * Real.cos (n * x 0)
      ∂(multivariateGaussian μ S) =
    Real.exp (-m * μ 3 - (1 / 2 : ℝ) * (n ^ 2 * S 0 0 - m ^ 2 * S 3 3)) *
      Real.cos (n * μ 0 - m * n * S 0 3) := by
  have hint := integrable_exp_mul_cexp_multivariateGaussian μ S m n
  have hre : (∫ x : EuclideanSpace ℝ (Fin 4),
      Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0) ∂(multivariateGaussian μ S)).re =
      ∫ x : EuclideanSpace ℝ (Fin 4),
        (Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)).re
        ∂(multivariateGaussian μ S) := (integral_re hint).symm
  have hcongr : (∫ x : EuclideanSpace ℝ (Fin 4),
      (Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)).re ∂(multivariateGaussian μ S)) =
      ∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-m * x 3) * Real.cos (n * x 0)
        ∂(multivariateGaussian μ S) :=
    integral_congr_ae (ae_of_all _ fun x ↦ (lpc_cexp_re_im m n x).1)
  rw [← hcongr, ← hre, integral_exp_mul_cexp_multivariateGaussian μ hS m n]
  exact (lpc_rhs_re_im μ S m n).1

/-- Closed-form expectation `∫ x, exp (-m * x 3) * sin (n * x 0)` under a 4D multivariate
Gaussian with positive semidefinite covariance `S`. -/
theorem integral_exp_mul_sin_multivariateGaussian
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (m n : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-m * x 3) * Real.sin (n * x 0)
      ∂(multivariateGaussian μ S) =
    Real.exp (-m * μ 3 - (1 / 2 : ℝ) * (n ^ 2 * S 0 0 - m ^ 2 * S 3 3)) *
      Real.sin (n * μ 0 - m * n * S 0 3) := by
  have hint := integrable_exp_mul_cexp_multivariateGaussian μ S m n
  have him : (∫ x : EuclideanSpace ℝ (Fin 4),
      Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0) ∂(multivariateGaussian μ S)).im =
      ∫ x : EuclideanSpace ℝ (Fin 4),
        (Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)).im
        ∂(multivariateGaussian μ S) := (integral_im hint).symm
  have hcongr : (∫ x : EuclideanSpace ℝ (Fin 4),
      (Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)).im ∂(multivariateGaussian μ S)) =
      ∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-m * x 3) * Real.sin (n * x 0)
        ∂(multivariateGaussian μ S) :=
    integral_congr_ae (ae_of_all _ fun x ↦ (lpc_cexp_re_im m n x).2)
  rw [← hcongr, ← him, integral_exp_mul_cexp_multivariateGaussian μ hS m n]
  exact (lpc_rhs_re_im μ S m n).2

/-- Integrability of `(x j : ℂ) * Complex.exp (-m * x 3 + I * n * x 0)` under a 4D multivariate
Gaussian. -/
theorem integrable_coord_mul_exp_mul_cexp_multivariateGaussian
    (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) (m n : ℝ) (j : Fin 4) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin 4) ↦
        (x j : ℂ) * Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0))
      (multivariateGaussian μ S) := by
  refine (integrable_prod_pow_mul_cexp_multivariateGaussian μ S
    (Finsupp.single j (1 : ℕ)) (lpcTilt m n)).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [lpcTilt_sum_eq]; congr 1
  rw [Finset.prod_eq_single j]; · simp
  · intro i _ hij; simp [hij]
  · simp

/-- Integrability of `x j * Real.exp (-m * x 3) * Real.cos (n * x 0)` under a 4D multivariate
Gaussian. -/
theorem integrable_coord_mul_exp_mul_cos_multivariateGaussian
    (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) (m n : ℝ) (j : Fin 4) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin 4) ↦
        x j * Real.exp (-m * x 3) * Real.cos (n * x 0))
      (multivariateGaussian μ S) := by
  refine (integrable_coord_mul_exp_mul_cexp_multivariateGaussian μ S m n j).re.congr
    (ae_of_all _ fun x ↦ ?_)
  change ((x j : ℂ) * Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)).re = _
  rw [Complex.re_ofReal_mul, (lpc_cexp_re_im m n x).1, ← mul_assoc]

/-- Integrability of `x j * Real.exp (-m * x 3) * Real.sin (n * x 0)` under a 4D multivariate
Gaussian. -/
theorem integrable_coord_mul_exp_mul_sin_multivariateGaussian
    (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) (m n : ℝ) (j : Fin 4) :
    Integrable
      (fun x : EuclideanSpace ℝ (Fin 4) ↦
        x j * Real.exp (-m * x 3) * Real.sin (n * x 0))
      (multivariateGaussian μ S) := by
  refine (integrable_coord_mul_exp_mul_cexp_multivariateGaussian μ S m n j).im.congr
    (ae_of_all _ fun x ↦ ?_)
  change ((x j : ℂ) * Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)).im = _
  rw [Complex.im_ofReal_mul, (lpc_cexp_re_im m n x).2, ← mul_assoc]

/-- First-order coordinate-weighted complex exponential moment in 4D log-polar coordinates:
`∫ x, x j * exp (-m * x 3 + I * n * x 0)` equals
`(μ j - m * S 3 j + I * n * S 0 j) * ∫ x, exp (-m * x 3 + I * n * x 0)`. -/
theorem integral_coord_mul_exp_mul_cexp_multivariateGaussian
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (m n : ℝ) (j : Fin 4) :
    ∫ x : EuclideanSpace ℝ (Fin 4),
      (x j : ℂ) * Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)
      ∂(multivariateGaussian μ S) =
    ((μ j : ℂ) - m * S 3 j + Complex.I * n * S 0 j) *
      ∫ x : EuclideanSpace ℝ (Fin 4), Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)
        ∂(multivariateGaussian μ S) := by
  have h1 := integral_coord_mul_cexp_sum_multivariateGaussian μ hS (lpcTilt m n) j
  have hcongr1 : (∫ x : EuclideanSpace ℝ (Fin 4),
      (x j : ℂ) * Complex.exp (∑ i, lpcTilt m n i * (x i : ℂ)) ∂(multivariateGaussian μ S)) =
      ∫ x : EuclideanSpace ℝ (Fin 4),
        (x j : ℂ) * Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)
        ∂(multivariateGaussian μ S) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [lpcTilt_sum_eq])
  have hcongr2 : (∫ x : EuclideanSpace ℝ (Fin 4),
      Complex.exp (∑ i, lpcTilt m n i * (x i : ℂ)) ∂(multivariateGaussian μ S)) =
      ∫ x : EuclideanSpace ℝ (Fin 4), Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)
        ∂(multivariateGaussian μ S) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [lpcTilt_sum_eq])
  rw [hcongr1, hcongr2] at h1; rw [h1]; congr 1
  have h0 : lpcTilt m n 0 = Complex.I * n := rfl
  have h1' : lpcTilt m n 1 = 0 := rfl
  have h2 : lpcTilt m n 2 = 0 := rfl
  have h3 : lpcTilt m n 3 = -(m : ℂ) := rfl
  rw [posSemidef_symm hS 3 j, posSemidef_symm hS 0 j]
  simp only [Fin.sum_univ_four, h0, h1', h2, h3, mul_zero, add_zero]; ring

private lemma lpc_coord_rhs_re_im (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ)
    (m n : ℝ) (j : Fin 4) (z : ℂ) :
    (((μ j : ℂ) - m * S 3 j + Complex.I * n * S 0 j) * z).re =
        (μ j - m * S 3 j) * z.re - (n * S 0 j) * z.im ∧
      (((μ j : ℂ) - m * S 3 j + Complex.I * n * S 0 j) * z).im =
        (μ j - m * S 3 j) * z.im + (n * S 0 j) * z.re := by
  have hcoeff : ((μ j : ℂ) - m * S 3 j + Complex.I * n * S 0 j) =
      ((μ j - m * S 3 j : ℝ) : ℂ) + ((n * S 0 j : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hcoeff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, zero_mul,
    add_zero]
  exact ⟨by ring, by ring⟩

/-- Real part of the first-order coordinate-weighted moment in 4D log-polar coordinates,
expressing `∫ x, x j * exp (-m * x 3) * cos (n * x 0)` in terms of the cosine and sine
moments. -/
theorem integral_coord_mul_exp_mul_cos_multivariateGaussian
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (m n : ℝ) (j : Fin 4) :
    ∫ x : EuclideanSpace ℝ (Fin 4), x j * Real.exp (-m * x 3) * Real.cos (n * x 0)
      ∂(multivariateGaussian μ S) =
    (μ j - m * S 3 j) *
        (∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-m * x 3) * Real.cos (n * x 0)
          ∂(multivariateGaussian μ S)) -
      (n * S 0 j) *
        (∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-m * x 3) * Real.sin (n * x 0)
          ∂(multivariateGaussian μ S)) := by
  have hint_prod := integrable_coord_mul_exp_mul_cexp_multivariateGaussian μ S m n j
  have hint_exp := integrable_exp_mul_cexp_multivariateGaussian μ S m n
  have hre : (∫ x : EuclideanSpace ℝ (Fin 4),
      (x j : ℂ) * Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)
      ∂(multivariateGaussian μ S)).re =
      ∫ x : EuclideanSpace ℝ (Fin 4),
        ((x j : ℂ) * Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)).re
        ∂(multivariateGaussian μ S) := (integral_re hint_prod).symm
  have hcongr_lhs : (∫ x : EuclideanSpace ℝ (Fin 4),
      ((x j : ℂ) * Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)).re
      ∂(multivariateGaussian μ S)) =
      ∫ x : EuclideanSpace ℝ (Fin 4), x j * Real.exp (-m * x 3) * Real.cos (n * x 0)
        ∂(multivariateGaussian μ S) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change ((x j : ℂ) * Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)).re = _
    rw [Complex.re_ofReal_mul, (lpc_cexp_re_im m n x).1, ← mul_assoc]
  rw [← hcongr_lhs, ← hre, integral_coord_mul_exp_mul_cexp_multivariateGaussian μ hS m n j,
    (lpc_coord_rhs_re_im μ S m n j _).1]
  have hre_exp : (∫ x : EuclideanSpace ℝ (Fin 4),
      Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0) ∂(multivariateGaussian μ S)).re =
      ∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-m * x 3) * Real.cos (n * x 0)
        ∂(multivariateGaussian μ S) :=
    (integral_re hint_exp).symm.trans
      (integral_congr_ae (ae_of_all _ fun x ↦ (lpc_cexp_re_im m n x).1))
  have him_exp : (∫ x : EuclideanSpace ℝ (Fin 4),
      Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0) ∂(multivariateGaussian μ S)).im =
      ∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-m * x 3) * Real.sin (n * x 0)
        ∂(multivariateGaussian μ S) :=
    (integral_im hint_exp).symm.trans
      (integral_congr_ae (ae_of_all _ fun x ↦ (lpc_cexp_re_im m n x).2))
  rw [hre_exp, him_exp]

/-- Imaginary part of the first-order coordinate-weighted moment in 4D log-polar coordinates,
expressing `∫ x, x j * exp (-m * x 3) * sin (n * x 0)` in terms of the sine and cosine
moments. -/
theorem integral_coord_mul_exp_mul_sin_multivariateGaussian
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (m n : ℝ) (j : Fin 4) :
    ∫ x : EuclideanSpace ℝ (Fin 4), x j * Real.exp (-m * x 3) * Real.sin (n * x 0)
      ∂(multivariateGaussian μ S) =
    (μ j - m * S 3 j) *
        (∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-m * x 3) * Real.sin (n * x 0)
          ∂(multivariateGaussian μ S)) +
      (n * S 0 j) *
        (∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-m * x 3) * Real.cos (n * x 0)
          ∂(multivariateGaussian μ S)) := by
  have hint_prod := integrable_coord_mul_exp_mul_cexp_multivariateGaussian μ S m n j
  have hint_exp := integrable_exp_mul_cexp_multivariateGaussian μ S m n
  have him : (∫ x : EuclideanSpace ℝ (Fin 4),
      (x j : ℂ) * Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)
      ∂(multivariateGaussian μ S)).im =
      ∫ x : EuclideanSpace ℝ (Fin 4),
        ((x j : ℂ) * Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)).im
        ∂(multivariateGaussian μ S) := (integral_im hint_prod).symm
  have hcongr_lhs : (∫ x : EuclideanSpace ℝ (Fin 4),
      ((x j : ℂ) * Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)).im
      ∂(multivariateGaussian μ S)) =
      ∫ x : EuclideanSpace ℝ (Fin 4), x j * Real.exp (-m * x 3) * Real.sin (n * x 0)
        ∂(multivariateGaussian μ S) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change ((x j : ℂ) * Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0)).im = _
    rw [Complex.im_ofReal_mul, (lpc_cexp_re_im m n x).2, ← mul_assoc]
  rw [← hcongr_lhs, ← him, integral_coord_mul_exp_mul_cexp_multivariateGaussian μ hS m n j,
    (lpc_coord_rhs_re_im μ S m n j _).2]
  have hre_exp : (∫ x : EuclideanSpace ℝ (Fin 4),
      Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0) ∂(multivariateGaussian μ S)).re =
      ∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-m * x 3) * Real.cos (n * x 0)
        ∂(multivariateGaussian μ S) :=
    (integral_re hint_exp).symm.trans
      (integral_congr_ae (ae_of_all _ fun x ↦ (lpc_cexp_re_im m n x).1))
  have him_exp : (∫ x : EuclideanSpace ℝ (Fin 4),
      Complex.exp (-(m : ℂ) * x 3 + Complex.I * n * x 0) ∂(multivariateGaussian μ S)).im =
      ∫ x : EuclideanSpace ℝ (Fin 4), Real.exp (-m * x 3) * Real.sin (n * x 0)
        ∂(multivariateGaussian μ S) :=
    (integral_im hint_exp).symm.trans
      (integral_congr_ae (ae_of_all _ fun x ↦ (lpc_cexp_re_im m n x).2))
  rw [hre_exp, him_exp]

end Fin4Specializations

end Papers.arxiv_2406_19599
