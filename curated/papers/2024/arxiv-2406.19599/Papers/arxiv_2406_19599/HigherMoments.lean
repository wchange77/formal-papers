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
public import Papers.arxiv_2406_19599.GaussianPartialDeriv
public import Papers.arxiv_2406_19599.PostManoeuvreLaw

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Higher-Order Raw Moments of the Post-Manoeuvre Distribution in Log-Polar Coordinates

This module formalizes the general `N`-th raw moment expansion of the post-manoeuvre state
distribution in Log-Polar Coordinates (LPC) and the recursive closed-form evaluation of the
elementary trigonometric-exponential Gaussian moments via the generalised Gaussian
moment-generating function, all under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). For the explicit Appendix B evaluation of the third raw bearing-rate moment, see
`Papers.arxiv_2406_19599.ThirdBearingRate`.

## Main declarations

* `Papers.arxiv_2406_19599.expectedSinMoment` and
  `Papers.arxiv_2406_19599.expectedCosMoment`: elementary pre-manoeuvre moments
  `E^{(s)}_{p,m,n}` and `E^{(c)}_{p,m,n}` from Eq. `eq:ExpectedNotation`, together with
  integrability theorems, closed-form evaluations via `tiltedMomentPoly`, real recursive
  relations, and closed-form scalar formulas for orders `≤ 3`.
* `Papers.arxiv_2406_19599.trigPowerSinCoeff` and
  `Papers.arxiv_2406_19599.trigPowerCosCoeff`: constructive trigonometric power-reduction
  coefficients converting `sin θ ^ c * cos θ ^ d` into a linear combination of `sin (n * θ)`
  and `cos (n * θ)` for `0 ≤ n ≤ c + d`.
* `Papers.arxiv_2406_19599.momentIndexSet`, `Papers.arxiv_2406_19599.momentSinCoeff`,
  `Papers.arxiv_2406_19599.momentCosCoeff`,
  `Papers.arxiv_2406_19599.integral_lpcTurnMap_prod_pow_eq_product`, and
  `Papers.arxiv_2406_19599.integral_lpcTurnMap_prod_pow_eq_sum`: Proposition 4
  (`prop:GeneralNthMoment`), giving both the product expansion (Eq. `eq:NthMomentAsProduct`) and
  the explicit linear-combination decomposition (Eq. `eq:NthMomentAsSum`) with coefficients
  depending only on `(Δvx, Δvy, q)` (independent of `(μ, S)`), plus closed-form evaluation via
  `tiltedMomentPoly`.

## Source correspondence

Formalizes Section 3.3 (`sec:HigherMoments`, Proposition 4 `prop:GeneralNthMoment`, Eqs.
`eq:NthMomentAsProduct`, `eq:ExpectedNotation`, `eq:NthMomentAsSum`, and the recursive
substitution of `h = [in, 0, 0, -m]` into `eq:ExpectedStateExp`) of Xiourouppa, Mikhin, Humphries,
and Maclean (`arXiv:2406.19599v1`). Appendix B (`app:ExampleMoment`, Eq. `eq:ThirdRawBearingRate`)
is formalized separately in `Papers.arxiv_2406_19599.ThirdBearingRate`.

## Formalization Notes

None in Section 3.3 Proposition 4 (see `Papers.arxiv_2406_19599.GaussianPartialDeriv` for
Lemma 2 and `Papers.arxiv_2406_19599.ThirdBearingRate` for Appendix B).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2406_19599

/-! ### Private Tilting and Symmetry Helpers -/

private lemma posSemidef_symm_hm {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (i j : Fin 4) : S i j = S j i := by
  simpa using hS.isHermitian.apply j i

private def tiltVec (m n : ℕ) : Fin 4 → ℂ := ![Complex.I * (n : ℂ), 0, 0, -(m : ℂ)]

private lemma tiltVec_sum_eq (m n : ℕ) (x : EuclideanSpace ℝ (Fin 4)) :
    (∑ i : Fin 4, tiltVec m n i * (x i : ℂ)) =
      -(m : ℂ) * (x 3 : ℂ) + Complex.I * (n : ℂ) * (x 0 : ℂ) := by
  rw [Fin.sum_univ_four]
  change Complex.I * (n : ℂ) * (x 0 : ℂ) + 0 * (x 1 : ℂ) + 0 * (x 2 : ℂ) +
    -(m : ℂ) * (x 3 : ℂ) = _
  ring

private lemma prod_cexp_tiltVec_re_im (p : Fin 4 → ℕ) (m n : ℕ) (x : EuclideanSpace ℝ (Fin 4)) :
    ((∏ k : Fin 4, (x k : ℂ) ^ p k) *
        Complex.exp (∑ i : Fin 4, tiltVec m n i * (x i : ℂ))).re =
      (∏ k : Fin 4, x k ^ p k) * Real.exp (-(m : ℝ) * x 3) * Real.cos ((n : ℝ) * x 0) ∧
    ((∏ k : Fin 4, (x k : ℂ) ^ p k) *
        Complex.exp (∑ i : Fin 4, tiltVec m n i * (x i : ℂ))).im =
      (∏ k : Fin 4, x k ^ p k) * Real.exp (-(m : ℝ) * x 3) * Real.sin ((n : ℝ) * x 0) := by
  have hprod : (∏ k : Fin 4, (x k : ℂ) ^ p k) = ((∏ k : Fin 4, x k ^ p k : ℝ) : ℂ) := by
    push_cast; rfl
  have hexp : Complex.exp (∑ i : Fin 4, tiltVec m n i * (x i : ℂ)) =
      Complex.exp ((((-(m : ℝ) * x 3 : ℝ)) : ℂ) + (((n : ℝ) * x 0 : ℝ) : ℂ) * Complex.I) := by
    rw [tiltVec_sum_eq]; congr 1; push_cast; ring
  rw [hprod, hexp, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_re,
    mul_zero, sub_zero, zero_mul, add_zero, Complex.mul_im, Complex.add_im, Complex.I_im, mul_one]
  exact ⟨by ring, by ring⟩

/-! ### 1. Elementary Trigonometric-Exponential Gaussian Moments -/

/-- Elementary sine-weighted pre-manoeuvre Gaussian moment `E^{(s)}_{p,m,n}`:
`𝔼[(∏ k, x k ^ p k) * exp (-m * x 3) * sin (n * x 0)]`. -/
def expectedSinMoment (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ)
    (p : Fin 4 → ℕ) (m n : ℕ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin 4),
    (∏ k : Fin 4, x k ^ p k) * Real.exp (-(m : ℝ) * x 3) * Real.sin ((n : ℝ) * x 0)
    ∂(multivariateGaussian μ S)

/-- Definitional equality for `expectedSinMoment`. -/
theorem expectedSinMoment_def :
    expectedSinMoment = fun (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ)
        (p : Fin 4 → ℕ) (m n : ℕ) ↦ ∫ x : EuclideanSpace ℝ (Fin 4),
      (∏ k : Fin 4, x k ^ p k) * Real.exp (-(m : ℝ) * x 3) * Real.sin ((n : ℝ) * x 0)
      ∂(multivariateGaussian μ S) := by rfl

/-- Applied formula for `expectedSinMoment`. -/
@[simp]
theorem expectedSinMoment_apply (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ)
    (p : Fin 4 → ℕ) (m n : ℕ) :
    expectedSinMoment μ S p m n = ∫ x : EuclideanSpace ℝ (Fin 4),
      (∏ k : Fin 4, x k ^ p k) * Real.exp (-(m : ℝ) * x 3) * Real.sin ((n : ℝ) * x 0)
      ∂(multivariateGaussian μ S) := by rfl

/-- Elementary cosine-weighted pre-manoeuvre Gaussian moment `E^{(c)}_{p,m,n}`:
`𝔼[(∏ k, x k ^ p k) * exp (-m * x 3) * cos (n * x 0)]`. -/
def expectedCosMoment (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ)
    (p : Fin 4 → ℕ) (m n : ℕ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin 4),
    (∏ k : Fin 4, x k ^ p k) * Real.exp (-(m : ℝ) * x 3) * Real.cos ((n : ℝ) * x 0)
    ∂(multivariateGaussian μ S)

/-- Definitional equality for `expectedCosMoment`. -/
theorem expectedCosMoment_def :
    expectedCosMoment = fun (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ)
        (p : Fin 4 → ℕ) (m n : ℕ) ↦ ∫ x : EuclideanSpace ℝ (Fin 4),
      (∏ k : Fin 4, x k ^ p k) * Real.exp (-(m : ℝ) * x 3) * Real.cos ((n : ℝ) * x 0)
      ∂(multivariateGaussian μ S) := by rfl

/-- Applied formula for `expectedCosMoment`. -/
@[simp]
theorem expectedCosMoment_apply (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ)
    (p : Fin 4 → ℕ) (m n : ℕ) :
    expectedCosMoment μ S p m n = ∫ x : EuclideanSpace ℝ (Fin 4),
      (∏ k : Fin 4, x k ^ p k) * Real.exp (-(m : ℝ) * x 3) * Real.cos ((n : ℝ) * x 0)
      ∂(multivariateGaussian μ S) := by rfl

/-- At frequency `n = 0`, `expectedSinMoment` vanishes identically. -/
theorem expectedSinMoment_zero_freq (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ)
    (p : Fin 4 → ℕ) (m : ℕ) : expectedSinMoment μ S p m 0 = 0 := by simp

/-- At `m = 0, n = 0`, `expectedCosMoment` reduces to the raw monomial moment. -/
theorem expectedCosMoment_zero_zero (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ)
    (p : Fin 4 → ℕ) : expectedCosMoment μ S p 0 0 =
      ∫ x : EuclideanSpace ℝ (Fin 4), (∏ k : Fin 4, x k ^ p k) ∂(multivariateGaussian μ S) := by
  simp

/-- Every multi-index polynomial-exponential-cosine integrand is integrable under any 4D
multivariate Gaussian distribution. -/
theorem integrable_prod_pow_mul_exp_mul_cos_multivariateGaussian
    (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → ℕ) (m n : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      (∏ k : Fin 4, x k ^ p k) * Real.exp (-(m : ℝ) * x 3) * Real.cos ((n : ℝ) * x 0))
      (multivariateGaussian μ S) :=
  (integrable_prod_pow_mul_cexp_multivariateGaussian μ S p (tiltVec m n)).re.congr
    (ae_of_all _ fun x ↦ (prod_cexp_tiltVec_re_im p m n x).1)

/-- Every multi-index polynomial-exponential-sine integrand is integrable under any 4D
multivariate Gaussian distribution. -/
theorem integrable_prod_pow_mul_exp_mul_sin_multivariateGaussian
    (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → ℕ) (m n : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      (∏ k : Fin 4, x k ^ p k) * Real.exp (-(m : ℝ) * x 3) * Real.sin ((n : ℝ) * x 0))
      (multivariateGaussian μ S) :=
  (integrable_prod_pow_mul_cexp_multivariateGaussian μ S p (tiltVec m n)).im.congr
    (ae_of_all _ fun x ↦ (prod_cexp_tiltVec_re_im p m n x).2)

private lemma mgfExponent_tiltVec_eq (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (m n : ℕ) :
    (∑ i : Fin 4, (μ i : ℂ) * tiltVec m n i) +
        (1 / 2 : ℂ) * ∑ i : Fin 4, ∑ j : Fin 4, tiltVec m n i * (S i j : ℂ) * tiltVec m n j =
      -(m : ℂ) * (μ 3 : ℂ) -
        (1 / 2 : ℂ) * ((n : ℂ) ^ 2 * (S 0 0 : ℂ) - (m : ℂ) ^ 2 * (S 3 3 : ℂ)) +
        Complex.I * ((n : ℂ) * (μ 0 : ℂ) - (m : ℂ) * (n : ℂ) * (S 0 3 : ℂ)) := by
  have h0 : tiltVec m n 0 = Complex.I * (n : ℂ) := rfl
  have h1 : tiltVec m n 1 = 0 := rfl
  have h2 : tiltVec m n 2 = 0 := rfl
  have h3 : tiltVec m n 3 = -(m : ℂ) := rfl
  simp only [Fin.sum_univ_four, h0, h1, h2, h3, mul_zero, zero_mul, add_zero]
  rw [posSemidef_symm_hm hS 3 0]
  calc (μ 0 : ℂ) * (Complex.I * ↑n) + (μ 3 : ℂ) * -↑m +
      1 / 2 * ((Complex.I * ↑n * ↑(S 0 0) * (Complex.I * ↑n) +
          Complex.I * ↑n * ↑(S 0 3) * -↑m) +
        (-(m : ℂ) * ↑(S 0 3) * (Complex.I * ↑n) + -(m : ℂ) * ↑(S 3 3) * -↑m))
      = -(m : ℂ) * ↑(μ 3) + 1 / 2 * (Complex.I ^ 2 * (n : ℂ) ^ 2 * ↑(S 0 0) +
          (m : ℂ) ^ 2 * ↑(S 3 3)) +
        Complex.I * ((n : ℂ) * ↑(μ 0) - (m : ℂ) * ↑n * ↑(S 0 3)) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

private lemma integral_prod_pow_mul_cexp_tiltVec_re_im (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → ℕ) (m n : ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin 4),
        (∏ k : Fin 4, (x k : ℂ) ^ p k) * Complex.exp (∑ i : Fin 4, tiltVec m n i * (x i : ℂ))
        ∂(multivariateGaussian μ S)).re = expectedCosMoment μ S p m n ∧
    (∫ x : EuclideanSpace ℝ (Fin 4),
        (∏ k : Fin 4, (x k : ℂ) ^ p k) * Complex.exp (∑ i : Fin 4, tiltVec m n i * (x i : ℂ))
        ∂(multivariateGaussian μ S)).im = expectedSinMoment μ S p m n := by
  have hint := integrable_prod_pow_mul_cexp_multivariateGaussian μ S p (tiltVec m n)
  have hre : (∫ x : EuclideanSpace ℝ (Fin 4),
      (∏ k : Fin 4, (x k : ℂ) ^ p k) * Complex.exp (∑ i : Fin 4, tiltVec m n i * (x i : ℂ))
      ∂(multivariateGaussian μ S)).re =
      ∫ x : EuclideanSpace ℝ (Fin 4),
        ((∏ k : Fin 4, (x k : ℂ) ^ p k) *
          Complex.exp (∑ i : Fin 4, tiltVec m n i * (x i : ℂ))).re
        ∂(multivariateGaussian μ S) := (integral_re hint).symm
  have him : (∫ x : EuclideanSpace ℝ (Fin 4),
      (∏ k : Fin 4, (x k : ℂ) ^ p k) * Complex.exp (∑ i : Fin 4, tiltVec m n i * (x i : ℂ))
      ∂(multivariateGaussian μ S)).im =
      ∫ x : EuclideanSpace ℝ (Fin 4),
        ((∏ k : Fin 4, (x k : ℂ) ^ p k) *
          Complex.exp (∑ i : Fin 4, tiltVec m n i * (x i : ℂ))).im
        ∂(multivariateGaussian μ S) := (integral_im hint).symm
  refine ⟨hre.trans ?_, him.trans ?_⟩
  · rw [expectedCosMoment_apply]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (prod_cexp_tiltVec_re_im p m n x).1)
  · rw [expectedSinMoment_apply]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (prod_cexp_tiltVec_re_im p m n x).2)

private lemma integral_prod_pow_mul_cexp_tiltVec_eq (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (p : Fin 4 → ℕ) (m n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 4),
        (∏ k : Fin 4, (x k : ℂ) ^ p k) * Complex.exp (∑ i : Fin 4, tiltVec m n i * (x i : ℂ))
        ∂(multivariateGaussian μ S) =
      tiltedMomentPoly μ S (Finsupp.equivFunOnFinite.symm p)
          ![Complex.I * (n : ℂ), 0, 0, -(m : ℂ)] *
        Complex.exp (-(m : ℂ) * (μ 3 : ℂ) -
          (1 / 2 : ℂ) * ((n : ℂ) ^ 2 * (S 0 0 : ℂ) - (m : ℂ) ^ 2 * (S 3 3 : ℂ)) +
          Complex.I * ((n : ℂ) * (μ 0 : ℂ) - (m : ℂ) * (n : ℂ) * (S 0 3 : ℂ))) := by
  let p' : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm p
  have hp' : ∀ i, p' i = p i := fun _ ↦ rfl
  have hcongr : (∫ x : EuclideanSpace ℝ (Fin 4),
      ((∏ k : Fin 4, (x k : ℂ) ^ p k) * Complex.exp (∑ i : Fin 4, tiltVec m n i * (x i : ℂ)))
      ∂(multivariateGaussian μ S)) =
      ∫ x : EuclideanSpace ℝ (Fin 4),
        ((∏ k : Fin 4, (x k : ℂ) ^ p' k) * Complex.exp (∑ i : Fin 4, tiltVec m n i * (x i : ℂ)))
        ∂(multivariateGaussian μ S) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); simp_rw [hp']
  rw [hcongr, integral_prod_pow_mul_cexp_eq_tiltedMomentPoly μ hS p' (tiltVec m n),
    mgfExponent_tiltVec_eq μ hS m n]; rfl

/-- Closed-form evaluation of `expectedCosMoment` as the real part of the tilted moment
polynomial multiplied by the 4D trigonometric-exponential GGMGF. -/
theorem expectedCosMoment_eq_re_tiltedMomentPoly
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (p : Fin 4 → ℕ) (m n : ℕ) :
    expectedCosMoment μ S p m n =
      (tiltedMomentPoly μ S (Finsupp.equivFunOnFinite.symm p)
          ![Complex.I * (n : ℂ), 0, 0, -(m : ℂ)] *
        Complex.exp (-(m : ℂ) * (μ 3 : ℂ) -
          (1 / 2 : ℂ) * ((n : ℂ) ^ 2 * (S 0 0 : ℂ) - (m : ℂ) ^ 2 * (S 3 3 : ℂ)) +
          Complex.I * ((n : ℂ) * (μ 0 : ℂ) - (m : ℂ) * (n : ℂ) * (S 0 3 : ℂ)))).re := by
  rw [← (integral_prod_pow_mul_cexp_tiltVec_re_im μ S p m n).1,
    integral_prod_pow_mul_cexp_tiltVec_eq μ hS p m n]

/-- Closed-form evaluation of `expectedSinMoment` as the imaginary part of the tilted moment
polynomial multiplied by the 4D trigonometric-exponential GGMGF. -/
theorem expectedSinMoment_eq_im_tiltedMomentPoly
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (p : Fin 4 → ℕ) (m n : ℕ) :
    expectedSinMoment μ S p m n =
      (tiltedMomentPoly μ S (Finsupp.equivFunOnFinite.symm p)
          ![Complex.I * (n : ℂ), 0, 0, -(m : ℂ)] *
        Complex.exp (-(m : ℂ) * (μ 3 : ℂ) -
          (1 / 2 : ℂ) * ((n : ℂ) ^ 2 * (S 0 0 : ℂ) - (m : ℂ) ^ 2 * (S 3 3 : ℂ)) +
          Complex.I * ((n : ℂ) * (μ 0 : ℂ) - (m : ℂ) * (n : ℂ) * (S 0 3 : ℂ)))).im := by
  rw [← (integral_prod_pow_mul_cexp_tiltVec_re_im μ S p m n).2,
    integral_prod_pow_mul_cexp_tiltVec_eq μ hS p m n]

/-- Base-case closed form for `expectedCosMoment` at `p = 0`. -/
theorem expectedCosMoment_zero (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (m n : ℕ) :
    expectedCosMoment μ S 0 m n =
      Real.exp (-(m : ℝ) * μ 3 - (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * S 0 0 - (m : ℝ) ^ 2 * S 3 3)) *
        Real.cos ((n : ℝ) * μ 0 - (m : ℝ) * (n : ℝ) * S 0 3) := by
  rw [expectedCosMoment_apply]
  simpa [Pi.zero_apply] using integral_exp_mul_cos_multivariateGaussian μ hS m n

/-- Base-case closed form for `expectedSinMoment` at `p = 0`. -/
theorem expectedSinMoment_zero (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (m n : ℕ) :
    expectedSinMoment μ S 0 m n =
      Real.exp (-(m : ℝ) * μ 3 - (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * S 0 0 - (m : ℝ) ^ 2 * S 3 3)) *
        Real.sin ((n : ℝ) * μ 0 - (m : ℝ) * (n : ℝ) * S 0 3) := by
  rw [expectedSinMoment_apply]
  simpa [Pi.zero_apply] using integral_exp_mul_sin_multivariateGaussian μ hS m n

private lemma cexp_mul_prod_pow_integral_eq (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (q : Fin 4 → ℕ) (m n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 4),
      Complex.exp (∑ i : Fin 4, tiltVec m n i * (x i : ℂ)) *
        (∏ k : Fin 4, (x k : ℂ) ^ q k) ∂(multivariateGaussian μ S) =
      (expectedCosMoment μ S q m n : ℂ) + Complex.I * (expectedSinMoment μ S q m n : ℂ) := by
  have hcomm : (∫ x : EuclideanSpace ℝ (Fin 4),
      Complex.exp (∑ i : Fin 4, tiltVec m n i * (x i : ℂ)) *
        (∏ k : Fin 4, (x k : ℂ) ^ q k) ∂(multivariateGaussian μ S)) =
      ∫ x : EuclideanSpace ℝ (Fin 4),
        (∏ k : Fin 4, (x k : ℂ) ^ q k) *
          Complex.exp (∑ i : Fin 4, tiltVec m n i * (x i : ℂ)) ∂(multivariateGaussian μ S) :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have hri := integral_prod_pow_mul_cexp_tiltVec_re_im μ S q m n
  rw [hcomm]; exact Complex.ext (by simp [hri.1]) (by simp [hri.2])

private lemma tiltCoeff_eq (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (m n : ℕ) (k : Fin 4) :
    (μ k : ℂ) + ∑ j : Fin 4, (S k j : ℂ) * tiltVec m n j =
      ((μ k - (m : ℝ) * S 3 k : ℝ) : ℂ) + ((n : ℝ) * S 0 k : ℝ) * Complex.I := by
  rw [Fin.sum_univ_four, posSemidef_symm_hm hS k 3, posSemidef_symm_hm hS k 0]
  change (μ k : ℂ) + ((S 0 k : ℂ) * (Complex.I * (n : ℂ)) + (S k 1 : ℂ) * 0 +
    (S k 2 : ℂ) * 0 + (S 3 k : ℂ) * -(m : ℂ)) = _
  push_cast; ring

private lemma sub_single_coe_eq (p : Fin 4 → ℕ) (k : Fin 4) (c : ℕ) :
    ((Finsupp.equivFunOnFinite.symm p - Finsupp.single k c : Fin 4 →₀ ℕ) : Fin 4 → ℕ) =
      fun i ↦ if i = k then p k - c else p i := by
  ext i; by_cases hik : i = k <;> simp [hik]

private lemma sub_single_single_coe_eq (p : Fin 4 → ℕ) {j k : Fin 4} (hjk : j ≠ k) :
    ((Finsupp.equivFunOnFinite.symm p - Finsupp.single j (1 : ℕ) - Finsupp.single k (1 : ℕ) :
        Fin 4 →₀ ℕ) : Fin 4 → ℕ) =
      fun i ↦ if i = j then p j - 1 else if i = k then p k - 1 else p i := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [hjk]
  · by_cases hik : i = k
    · subst hik; simp [hij]
    · simp [hij, hik]

private lemma cexp_rec_eq (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (p : Fin 4 → ℕ) (m n : ℕ) (k : Fin 4) (hk : 1 ≤ p k) :
    (expectedCosMoment μ S p m n : ℂ) + Complex.I * (expectedSinMoment μ S p m n : ℂ) =
      (((μ k - (m : ℝ) * S 3 k : ℝ) : ℂ) + ((n : ℝ) * S 0 k : ℝ) * Complex.I) *
          ((expectedCosMoment μ S (fun i ↦ if i = k then p k - 1 else p i) m n : ℂ) +
            Complex.I *
              (expectedSinMoment μ S (fun i ↦ if i = k then p k - 1 else p i) m n : ℂ)) +
        (((p k - 1 : ℕ) : ℝ) * S k k : ℝ) *
          ((expectedCosMoment μ S (fun i ↦ if i = k then p k - 2 else p i) m n : ℂ) +
            Complex.I *
              (expectedSinMoment μ S (fun i ↦ if i = k then p k - 2 else p i) m n : ℂ)) +
        ∑ j ∈ Finset.univ.erase k,
          ((p j : ℝ) * S j k : ℝ) *
            ((expectedCosMoment μ S
                (fun i ↦ if i = j then p j - 1 else if i = k then p k - 1 else p i) m n : ℂ) +
              Complex.I *
                (expectedSinMoment μ S
                  (fun i ↦ if i = j then p j - 1 else if i = k then p k - 1 else p i) m n :
                  ℂ)) := by
  let p' : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm p
  have hrec := integral_cexp_mul_prod_pow_rec μ hS p' (tiltVec m n) k hk
  have hp'_fun : (⇑p' : Fin 4 → ℕ) = p := rfl
  rw [cexp_mul_prod_pow_integral_eq, hp'_fun, tiltCoeff_eq μ hS m n k,
    cexp_mul_prod_pow_integral_eq, sub_single_coe_eq p k 1,
    cexp_mul_prod_pow_integral_eq, sub_single_coe_eq p k 2] at hrec
  rw [hrec]
  congr 1
  · congr 1
    push_cast; rfl
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [cexp_mul_prod_pow_integral_eq, sub_single_single_coe_eq p (Finset.ne_of_mem_erase hj)]
    push_cast; rfl

/-- Recursive formula for `expectedCosMoment` along any coordinate `k` with `1 ≤ p k`, obtained
from the complex tilted-moment recurrence at `h = [in, 0, 0, -m]`. -/
theorem expectedCosMoment_rec (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (p : Fin 4 → ℕ) (m n : ℕ) (k : Fin 4) (hk : 1 ≤ p k) :
    expectedCosMoment μ S p m n =
      (μ k - (m : ℝ) * S 3 k) *
          expectedCosMoment μ S (fun i ↦ if i = k then p k - 1 else p i) m n -
        ((n : ℝ) * S 0 k) * expectedSinMoment μ S (fun i ↦ if i = k then p k - 1 else p i) m n +
        ((p k - 1 : ℕ) : ℝ) * S k k *
          expectedCosMoment μ S (fun i ↦ if i = k then p k - 2 else p i) m n +
        ∑ j ∈ Finset.univ.erase k, (p j : ℝ) * S j k * expectedCosMoment μ S
          (fun i ↦ if i = j then p j - 1 else if i = k then p k - 1 else p i) m n := by
  have h := congrArg Complex.re (cexp_rec_eq μ hS p m n k hk)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, one_mul,
    Complex.re_sum] at h
  rw [h]; ring

/-- Recursive formula for `expectedSinMoment` along any coordinate `k` with `1 ≤ p k`, obtained
from the complex tilted-moment recurrence at `h = [in, 0, 0, -m]`. -/
theorem expectedSinMoment_rec (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (p : Fin 4 → ℕ) (m n : ℕ) (k : Fin 4) (hk : 1 ≤ p k) :
    expectedSinMoment μ S p m n =
      (μ k - (m : ℝ) * S 3 k) *
          expectedSinMoment μ S (fun i ↦ if i = k then p k - 1 else p i) m n +
        ((n : ℝ) * S 0 k) * expectedCosMoment μ S (fun i ↦ if i = k then p k - 1 else p i) m n +
        ((p k - 1 : ℕ) : ℝ) * S k k *
          expectedSinMoment μ S (fun i ↦ if i = k then p k - 2 else p i) m n +
        ∑ j ∈ Finset.univ.erase k, (p j : ℝ) * S j k * expectedSinMoment μ S
          (fun i ↦ if i = j then p j - 1 else if i = k then p k - 1 else p i) m n := by
  have h := congrArg Complex.im (cexp_rec_eq μ hS p m n k hk)
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re,
    Complex.I_im, mul_zero, Complex.ofReal_re, one_mul, Complex.add_re, Complex.mul_re,
    sub_zero, zero_mul, add_zero, Complex.im_sum] at h
  rw [h]; ring

/-- Closed-form scalar evaluation of `expectedCosMoment` for a single coordinate power `1`. -/
theorem expectedCosMoment_single_one (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (k : Fin 4) (m n : ℕ) :
    expectedCosMoment μ S (fun i ↦ if i = k then 1 else 0) m n =
      (μ k - (m : ℝ) * S 3 k) * expectedCosMoment μ S 0 m n -
        ((n : ℝ) * S 0 k) * expectedSinMoment μ S 0 m n := by
  have h := expectedCosMoment_rec μ hS (fun i ↦ if i = k then 1 else 0) m n k (by simp)
  simp only [↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at h
  rwa [Finset.sum_eq_zero (fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]), add_zero,
    show (fun i : Fin 4 ↦ if i = k then (0 : ℕ) else if i = k then 1 else 0) = 0 by
      ext i; split_ifs <;> rfl] at h

/-- Closed-form scalar evaluation of `expectedSinMoment` for a single coordinate power `1`. -/
theorem expectedSinMoment_single_one (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (k : Fin 4) (m n : ℕ) :
    expectedSinMoment μ S (fun i ↦ if i = k then 1 else 0) m n =
      (μ k - (m : ℝ) * S 3 k) * expectedSinMoment μ S 0 m n +
        ((n : ℝ) * S 0 k) * expectedCosMoment μ S 0 m n := by
  have h := expectedSinMoment_rec μ hS (fun i ↦ if i = k then 1 else 0) m n k (by simp)
  simp only [↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at h
  rwa [Finset.sum_eq_zero (fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]), add_zero,
    show (fun i : Fin 4 ↦ if i = k then (0 : ℕ) else if i = k then 1 else 0) = 0 by
      ext i; split_ifs <;> rfl] at h

/-- Closed-form scalar evaluation of `expectedCosMoment` for a single coordinate power `2`. -/
theorem expectedCosMoment_single_two (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (k : Fin 4) (m n : ℕ) :
    expectedCosMoment μ S (fun i ↦ if i = k then 2 else 0) m n =
      ((μ k - (m : ℝ) * S 3 k) ^ 2 - ((n : ℝ) * S 0 k) ^ 2 + S k k) *
          expectedCosMoment μ S 0 m n -
        2 * (μ k - (m : ℝ) * S 3 k) * ((n : ℝ) * S 0 k) * expectedSinMoment μ S 0 m n := by
  have h := expectedCosMoment_rec μ hS (fun i ↦ if i = k then 2 else 0) m n k (by simp)
  simp only [↓reduceIte] at h
  rw [Finset.sum_eq_zero (fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]), add_zero,
    show (fun i : Fin 4 ↦ if i = k then (2 : ℕ) - 1 else if i = k then 2 else 0) =
      fun i ↦ if i = k then 1 else 0 by ext i; split_ifs <;> rfl,
    show (fun i : Fin 4 ↦ if i = k then (2 : ℕ) - 2 else if i = k then 2 else 0) = 0 by
      ext i; split_ifs <;> rfl,
    expectedCosMoment_single_one μ hS k m n, expectedSinMoment_single_one μ hS k m n] at h
  rw [h]; norm_num; ring

/-- Closed-form scalar evaluation of `expectedSinMoment` for a single coordinate power `2`. -/
theorem expectedSinMoment_single_two (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (k : Fin 4) (m n : ℕ) :
    expectedSinMoment μ S (fun i ↦ if i = k then 2 else 0) m n =
      ((μ k - (m : ℝ) * S 3 k) ^ 2 - ((n : ℝ) * S 0 k) ^ 2 + S k k) *
          expectedSinMoment μ S 0 m n +
        2 * (μ k - (m : ℝ) * S 3 k) * ((n : ℝ) * S 0 k) * expectedCosMoment μ S 0 m n := by
  have h := expectedSinMoment_rec μ hS (fun i ↦ if i = k then 2 else 0) m n k (by simp)
  simp only [↓reduceIte] at h
  rw [Finset.sum_eq_zero (fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]), add_zero,
    show (fun i : Fin 4 ↦ if i = k then (2 : ℕ) - 1 else if i = k then 2 else 0) =
      fun i ↦ if i = k then 1 else 0 by ext i; split_ifs <;> rfl,
    show (fun i : Fin 4 ↦ if i = k then (2 : ℕ) - 2 else if i = k then 2 else 0) = 0 by
      ext i; split_ifs <;> rfl,
    expectedCosMoment_single_one μ hS k m n, expectedSinMoment_single_one μ hS k m n] at h
  rw [h]; norm_num; ring

/-- Closed-form scalar evaluation of the unweighted third raw moment `𝔼[x_k ^ 3]`. -/
theorem expectedCosMoment_single_three_zero_zero (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (k : Fin 4) :
    expectedCosMoment μ S (fun i ↦ if i = k then 3 else 0) 0 0 =
      (μ k ^ 2 + S k k) * μ k + 2 * μ k * S k k := by
  have h := expectedCosMoment_rec μ hS (fun i ↦ if i = k then 3 else 0) 0 0 k (by simp)
  simp only [↓reduceIte] at h
  rw [Finset.sum_eq_zero (fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]), add_zero,
    show (fun i : Fin 4 ↦ if i = k then (3 : ℕ) - 1 else if i = k then 3 else 0) =
      fun i ↦ if i = k then 2 else 0 by ext i; split_ifs <;> rfl,
    show (fun i : Fin 4 ↦ if i = k then (3 : ℕ) - 2 else if i = k then 3 else 0) =
      fun i ↦ if i = k then 1 else 0 by ext i; split_ifs <;> rfl,
    expectedCosMoment_single_two μ hS k 0 0, expectedCosMoment_single_one μ hS k 0 0,
    expectedCosMoment_zero μ hS 0 0] at h
  simp only [Nat.cast_zero, zero_mul, sub_zero, expectedSinMoment_zero_freq,
    mul_zero, neg_zero, Real.cos_zero, mul_one] at h
  rw [h]; norm_num; ring

/-! ### 2. Trigonometric Power Reduction and Proposition 4 (`prop:GeneralNthMoment`) -/

private def stepMulCos (sc : (ℕ → ℝ) × (ℕ → ℝ)) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (fun k ↦ (if k ≤ 1 then 0 else (1 / 2 : ℝ) * sc.1 (k - 1)) +
      (if k = 0 then 0 else (1 / 2 : ℝ) * sc.1 (k + 1)),
   fun k ↦ (if k = 0 then 0 else if k = 1 then sc.2 0 else (1 / 2 : ℝ) * sc.2 (k - 1)) +
      (1 / 2 : ℝ) * sc.2 (k + 1))

private def stepMulSin (sc : (ℕ → ℝ) × (ℕ → ℝ)) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (fun k ↦ (if k = 0 then 0 else if k = 1 then sc.2 0 else (1 / 2 : ℝ) * sc.2 (k - 1)) +
      (if k = 0 then 0 else -(1 / 2 : ℝ) * sc.2 (k + 1)),
   fun k ↦ (if k ≤ 1 then 0 else -(1 / 2 : ℝ) * sc.1 (k - 1)) + (1 / 2 : ℝ) * sc.1 (k + 1))

private def trigPowerPair (c d : ℕ) : (ℕ → ℝ) × (ℕ → ℝ) :=
  Nat.iterate stepMulCos d (Nat.iterate stepMulSin c (fun _ ↦ 0, fun n ↦ if n = 0 then 1 else 0))

private lemma stepMulCos_support {m : ℕ} {sc : (ℕ → ℝ) × (ℕ → ℝ)}
    (hs : ∀ n, m < n → sc.1 n = 0) (hc : ∀ n, m < n → sc.2 n = 0) :
    (∀ n, m + 1 < n → (stepMulCos sc).1 n = 0) ∧ (∀ n, m + 1 < n → (stepMulCos sc).2 n = 0) := by
  constructor <;> intro n hn
  · simp only [stepMulCos, show ¬ n ≤ 1 by omega, ↓reduceIte, show n ≠ 0 by omega]
    rw [hs (n - 1) (by omega), hs (n + 1) (by omega)]; ring
  · simp only [stepMulCos, show n ≠ 0 by omega, show n ≠ 1 by omega, ↓reduceIte]
    rw [hc (n - 1) (by omega), hc (n + 1) (by omega)]; ring

private lemma stepMulSin_support {m : ℕ} {sc : (ℕ → ℝ) × (ℕ → ℝ)}
    (hs : ∀ n, m < n → sc.1 n = 0) (hc : ∀ n, m < n → sc.2 n = 0) :
    (∀ n, m + 1 < n → (stepMulSin sc).1 n = 0) ∧ (∀ n, m + 1 < n → (stepMulSin sc).2 n = 0) := by
  constructor <;> intro n hn
  · simp only [stepMulSin, show n ≠ 0 by omega, show n ≠ 1 by omega, ↓reduceIte]
    rw [hc (n - 1) (by omega), hc (n + 1) (by omega)]; ring
  · simp only [stepMulSin, show ¬ n ≤ 1 by omega, ↓reduceIte]
    rw [hs (n - 1) (by omega), hs (n + 1) (by omega)]; ring

private lemma sum_up_shift (f g : ℕ → ℝ) (m : ℕ) (hf0 : f 0 = 0) :
    ∑ k ∈ Finset.range (m + 2), f k * g k =
      ∑ n ∈ Finset.range (m + 1), f (n + 1) * g (n + 1) := by
  rw [Finset.sum_range_succ', hf0, zero_mul, add_zero]

private lemma sum_dn_shift_const (f g : ℕ → ℝ) (m : ℕ) (hm1 : f (m + 1) = 0)
    (hm2 : f (m + 2) = 0) (c : ℝ) :
    ∑ k ∈ Finset.range (m + 2), (c * f (k + 1)) * g k =
      ∑ n ∈ Finset.range (m + 1), if n = 0 then 0 else c * f n * g (n - 1) := by
  have h1 : ∑ k ∈ Finset.range (m + 2), (c * f (k + 1)) * g k =
      ∑ k ∈ Finset.range m, (c * f (k + 1)) * g k := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hm1, hm2]; ring
  rw [h1, Finset.sum_range_succ']; simp

private lemma sum_dn_shift_ite (f g : ℕ → ℝ) (m : ℕ) (hg0 : g 0 = 0)
    (hm1 : f (m + 1) = 0) (hm2 : f (m + 2) = 0) (c : ℝ) :
    ∑ k ∈ Finset.range (m + 2), (if k = 0 then 0 else c * f (k + 1)) * g k =
      ∑ n ∈ Finset.range (m + 1), if n = 0 then 0 else c * f n * g (n - 1) := by
  have h0 : ∑ k ∈ Finset.range (m + 2), (if k = 0 then 0 else c * f (k + 1)) * g k =
      ∑ k ∈ Finset.range m, c * f (k + 1) * g k := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have ht1 : (if m + 1 = 0 then 0 else c * f (m + 1 + 1)) * g (m + 1) = 0 := by
      split_ifs <;> simp [hm2]
    have ht2 : (if m = 0 then 0 else c * f (m + 1)) * g m = 0 := by split_ifs <;> simp [hm1]
    rw [ht1, ht2, add_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = 0 <;> simp [hk, hg0]
  rw [h0, Finset.sum_range_succ']; simp

private lemma stepMulCos_eval {m : ℕ} {sc : (ℕ → ℝ) × (ℕ → ℝ)}
    (hs : ∀ n, m < n → sc.1 n = 0) (hc : ∀ n, m < n → sc.2 n = 0) (θ : ℝ) :
    ∑ k ∈ Finset.range (m + 2),
        ((stepMulCos sc).1 k * Real.sin ((k : ℝ) * θ) +
          (stepMulCos sc).2 k * Real.cos ((k : ℝ) * θ)) =
      (∑ n ∈ Finset.range (m + 1),
        (sc.1 n * Real.sin ((n : ℝ) * θ) + sc.2 n * Real.cos ((n : ℝ) * θ))) *
        Real.cos θ := by
  have hsin_sum :
      ∑ k ∈ Finset.range (m + 2), (stepMulCos sc).1 k * Real.sin ((k : ℝ) * θ) =
        ∑ n ∈ Finset.range (m + 1), sc.1 n * Real.sin ((n : ℝ) * θ) * Real.cos θ := by
    simp_rw [stepMulCos, add_mul]
    rw [Finset.sum_add_distrib,
      sum_up_shift (fun k ↦ if k ≤ 1 then 0 else (1 / 2 : ℝ) * sc.1 (k - 1)) _ m (by simp),
      sum_dn_shift_ite sc.1 _ m (by simp) (hs _ (by omega)) (hs _ (by omega)) (1 / 2 : ℝ),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rcases n with _ | _ | n
    · simp
    · simp only [Nat.reduceLeDiff, ↓reduceIte, zero_mul, one_ne_zero, Nat.cast_one, one_mul,
        Nat.sub_self, Nat.cast_zero, Real.sin_zero, mul_zero, zero_add]
      rw [show ((2 : ℕ) : ℝ) * θ = 2 * θ by norm_num, Real.sin_two_mul]; ring
    · have hne1 : ¬ n + 3 ≤ 1 := by omega
      simp only [hne1, ↓reduceIte, show n + 2 - 1 = n + 1 by omega,
        show n + 2 ≠ 0 by omega, Nat.add_sub_cancel]
      have ha1 : ((n + 3 : ℕ) : ℝ) * θ = ((n + 2 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have ha2 : ((n + 1 : ℕ) : ℝ) * θ = ((n + 2 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [ha1, ha2, Real.sin_add, Real.sin_sub]; ring
  have hcos_sum :
      ∑ k ∈ Finset.range (m + 2), (stepMulCos sc).2 k * Real.cos ((k : ℝ) * θ) =
        ∑ n ∈ Finset.range (m + 1), sc.2 n * Real.cos ((n : ℝ) * θ) * Real.cos θ := by
    simp_rw [stepMulCos, add_mul]
    rw [Finset.sum_add_distrib,
      sum_up_shift
        (fun k ↦ if k = 0 then 0 else if k = 1 then sc.2 0 else (1 / 2 : ℝ) * sc.2 (k - 1))
        _ m (by simp),
      sum_dn_shift_const sc.2 _ m (hc _ (by omega)) (hc _ (by omega)) (1 / 2 : ℝ),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rcases n with _ | n
    · simp
    · simp only [show n + 1 ≠ 0 by omega, show n + 2 ≠ 0 by omega,
        show n + 2 ≠ 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      have ha1 : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have ha2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [ha1, ha2, Real.cos_add, Real.cos_sub]; ring
  rw [Finset.sum_add_distrib, hsin_sum, hcos_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

private lemma stepMulSin_eval {m : ℕ} {sc : (ℕ → ℝ) × (ℕ → ℝ)}
    (hs : ∀ n, m < n → sc.1 n = 0) (hc : ∀ n, m < n → sc.2 n = 0) (θ : ℝ) :
    ∑ k ∈ Finset.range (m + 2),
        ((stepMulSin sc).1 k * Real.sin ((k : ℝ) * θ) +
          (stepMulSin sc).2 k * Real.cos ((k : ℝ) * θ)) =
      (∑ n ∈ Finset.range (m + 1),
        (sc.1 n * Real.sin ((n : ℝ) * θ) + sc.2 n * Real.cos ((n : ℝ) * θ))) *
        Real.sin θ := by
  have hsin_sum :
      ∑ k ∈ Finset.range (m + 2), (stepMulSin sc).1 k * Real.sin ((k : ℝ) * θ) =
        ∑ n ∈ Finset.range (m + 1), sc.2 n * Real.cos ((n : ℝ) * θ) * Real.sin θ := by
    simp_rw [stepMulSin, add_mul]
    rw [Finset.sum_add_distrib,
      sum_up_shift
        (fun k ↦ if k = 0 then 0 else if k = 1 then sc.2 0 else (1 / 2 : ℝ) * sc.2 (k - 1))
        _ m (by simp),
      sum_dn_shift_ite sc.2 _ m (by simp) (hc _ (by omega)) (hc _ (by omega)) (-(1 / 2 : ℝ)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rcases n with _ | n
    · simp
    · simp only [show n + 1 ≠ 0 by omega, show n + 2 ≠ 0 by omega,
        show n + 2 ≠ 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      have ha1 : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have ha2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [ha1, ha2, Real.sin_add, Real.sin_sub]; ring
  have hcos_sum :
      ∑ k ∈ Finset.range (m + 2), (stepMulSin sc).2 k * Real.cos ((k : ℝ) * θ) =
        ∑ n ∈ Finset.range (m + 1), sc.1 n * Real.sin ((n : ℝ) * θ) * Real.sin θ := by
    simp_rw [stepMulSin, add_mul]
    rw [Finset.sum_add_distrib,
      sum_up_shift (fun k ↦ if k ≤ 1 then 0 else -(1 / 2 : ℝ) * sc.1 (k - 1)) _ m (by simp),
      sum_dn_shift_const sc.1 _ m (hs _ (by omega)) (hs _ (by omega)) (1 / 2 : ℝ),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rcases n with _ | _ | n
    · simp
    · simp only [Nat.reduceLeDiff, ↓reduceIte, zero_mul, one_ne_zero, Nat.cast_one, one_mul,
        Nat.sub_self, Nat.cast_zero, Real.cos_zero, zero_add]
      have hsub : 1 + 1 - 1 = 1 := rfl
      have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [hsub, show ((2 : ℕ) : ℝ) * θ = 2 * θ by norm_num, Real.cos_two_mul, hcos2]; ring
    · have hne1 : ¬ n + 3 ≤ 1 := by omega
      simp only [hne1, ↓reduceIte, show n + 2 ≠ 0 by omega, Nat.add_sub_cancel]
      have ha1 : ((n + 3 : ℕ) : ℝ) * θ = ((n + 2 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have ha2 : ((n + 1 : ℕ) : ℝ) * θ = ((n + 2 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [ha1, ha2, Real.cos_add, Real.cos_sub]; ring
  rw [Finset.sum_add_distrib, hsin_sum, hcos_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

private lemma trigPowerPair_support_and_eval (c d : ℕ) :
    ((∀ n, c + d < n → (trigPowerPair c d).1 n = 0) ∧
        (∀ n, c + d < n → (trigPowerPair c d).2 n = 0)) ∧
      ∀ θ : ℝ, Real.sin θ ^ c * Real.cos θ ^ d =
        ∑ n ∈ Finset.range (c + d + 1),
          ((trigPowerPair c d).1 n * Real.sin ((n : ℝ) * θ) +
            (trigPowerPair c d).2 n * Real.cos ((n : ℝ) * θ)) := by
  induction d with
  | zero =>
    induction c with
    | zero =>
      refine ⟨⟨fun _ _ ↦ rfl, fun n hn ↦ ?_⟩, fun θ ↦ by simp [trigPowerPair]⟩
      simp [trigPowerPair, show n ≠ 0 by omega]
    | succ c ihc =>
      rcases ihc with ⟨⟨ihs, ihc_sup⟩, iheval⟩
      simp only [Nat.add_zero] at ihs ihc_sup iheval
      have hiter : trigPowerPair (c + 1) 0 = stepMulSin (trigPowerPair c 0) := by
        simp [trigPowerPair, Function.iterate_succ_apply']
      rw [hiter]
      refine ⟨stepMulSin_support ihs ihc_sup, fun θ ↦ ?_⟩
      calc Real.sin θ ^ (c + 1) * Real.cos θ ^ 0
          = (Real.sin θ ^ c * Real.cos θ ^ 0) * Real.sin θ := by rw [pow_succ]; ring
        _ = (∑ n ∈ Finset.range (c + 1),
              ((trigPowerPair c 0).1 n * Real.sin ((n : ℝ) * θ) +
                (trigPowerPair c 0).2 n * Real.cos ((n : ℝ) * θ))) * Real.sin θ := by
            rw [iheval θ]
        _ = _ := (stepMulSin_eval ihs ihc_sup θ).symm
  | succ d ihd =>
    rcases ihd with ⟨⟨ihs, ihc_sup⟩, iheval⟩
    have hiter : trigPowerPair c (d + 1) = stepMulCos (trigPowerPair c d) := by
      simp [trigPowerPair, Function.iterate_succ_apply']
    rw [hiter]
    refine ⟨stepMulCos_support ihs ihc_sup, fun θ ↦ ?_⟩
    calc Real.sin θ ^ c * Real.cos θ ^ (d + 1)
        = (Real.sin θ ^ c * Real.cos θ ^ d) * Real.cos θ := by rw [pow_succ]; ring
      _ = (∑ n ∈ Finset.range (c + d + 1),
            ((trigPowerPair c d).1 n * Real.sin ((n : ℝ) * θ) +
              (trigPowerPair c d).2 n * Real.cos ((n : ℝ) * θ))) * Real.cos θ := by
          rw [iheval θ]
      _ = ∑ n ∈ Finset.range (c + (d + 1) + 1),
            ((stepMulCos (trigPowerPair c d)).1 n * Real.sin ((n : ℝ) * θ) +
              (stepMulCos (trigPowerPair c d)).2 n * Real.cos ((n : ℝ) * θ)) := by
          simpa [add_assoc] using (stepMulCos_eval ihs ihc_sup θ).symm

/-- Coefficient of `sin (n * θ)` in the trigonometric reduction of `sin θ ^ c * cos θ ^ d`. -/
def trigPowerSinCoeff (c d n : ℕ) : ℝ := (trigPowerPair c d).1 n

/-- Coefficient of `cos (n * θ)` in the trigonometric reduction of `sin θ ^ c * cos θ ^ d`. -/
def trigPowerCosCoeff (c d n : ℕ) : ℝ := (trigPowerPair c d).2 n

/-- Base value of `trigPowerSinCoeff` at `c = 0, d = 0`. -/
@[simp]
theorem trigPowerSinCoeff_zero_zero (n : ℕ) : trigPowerSinCoeff 0 0 n = 0 := by
  simp [trigPowerSinCoeff, trigPowerPair]

/-- Base value of `trigPowerCosCoeff` at `c = 0, d = 0`. -/
@[simp]
theorem trigPowerCosCoeff_zero_zero (n : ℕ) :
    trigPowerCosCoeff 0 0 n = if n = 0 then 1 else 0 := by
  simp [trigPowerCosCoeff, trigPowerPair]

/-- High-harmonic vanishing for `trigPowerSinCoeff` whenever `c + d < n`. -/
theorem trigPowerSinCoeff_eq_zero_of_lt {c d n : ℕ} (hn : c + d < n) :
    trigPowerSinCoeff c d n = 0 :=
  (trigPowerPair_support_and_eval c d).1.1 n hn

/-- High-harmonic vanishing for `trigPowerCosCoeff` whenever `c + d < n`. -/
theorem trigPowerCosCoeff_eq_zero_of_lt {c d n : ℕ} (hn : c + d < n) :
    trigPowerCosCoeff c d n = 0 :=
  (trigPowerPair_support_and_eval c d).1.2 n hn

/-- Trigonometric power-reduction identity: `sin θ ^ c * cos θ ^ d` decomposes as a finite
linear combination of `sin (n * θ)` and `cos (n * θ)` for `0 ≤ n ≤ c + d`. -/
theorem sin_pow_mul_cos_pow_eq_sum (c d : ℕ) (θ : ℝ) :
    Real.sin θ ^ c * Real.cos θ ^ d =
      ∑ n ∈ Finset.range (c + d + 1),
        (trigPowerSinCoeff c d n * Real.sin ((n : ℝ) * θ) +
          trigPowerCosCoeff c d n * Real.cos ((n : ℝ) * θ)) := by
  simpa [trigPowerSinCoeff, trigPowerCosCoeff] using (trigPowerPair_support_and_eval c d).2 θ

/-- Finite index set of pairs `(p, m)` satisfying `(∑ k, p k) + m = ∑ k, q k` for the
post-manoeuvre raw moment expansion. -/
def momentIndexSet (q : Fin 4 → ℕ) : Finset ((Fin 4 → ℕ) × ℕ) :=
  ((Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (∑ k, q k + 1)) ×ˢ
      Finset.range (∑ k, q k + 1)).filter fun pm ↦ (∑ k, pm.1 k) + pm.2 = ∑ k, q k

/-- Definitional equality for `momentIndexSet`. -/
theorem momentIndexSet_def :
    momentIndexSet = fun (q : Fin 4 → ℕ) ↦
      ((Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (∑ k, q k + 1)) ×ˢ
          Finset.range (∑ k, q k + 1)).filter fun pm ↦ (∑ k, pm.1 k) + pm.2 = ∑ k, q k := by rfl

/-- Membership characterization of `momentIndexSet q`: `(p, m) ∈ momentIndexSet q` if and only
if `(∑ k, p k) + m = ∑ k, q k`. -/
@[simp]
theorem mem_momentIndexSet {q : Fin 4 → ℕ} {pm : (Fin 4 → ℕ) × ℕ} :
    pm ∈ momentIndexSet q ↔ (∑ k, pm.1 k) + pm.2 = ∑ k, q k := by
  rw [momentIndexSet]
  simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun k ↦ ?_, by omega⟩, h⟩⟩
  have hk_le : pm.1 k ≤ ∑ i, pm.1 i :=
    Finset.single_le_sum (f := pm.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  omega

/-- Explicit sine-moment coefficient `S^{(q)}_{p,m,n}` for `expectedSinMoment` in the `N`-th raw
moment expansion, depending only on `(a, b, q, p, m, n)`. -/
def momentSinCoeff (a b : Fin 4 → ℝ) (q p : Fin 4 → ℕ) (m n : ℕ) : ℝ :=
  if (∀ k, p k ≤ q k) ∧ m = ∑ k, (q k - p k) then
    ∑ c ∈ Fintype.piFinset (fun k : Fin 4 ↦ Finset.range (q k - p k + 1)),
      (∏ k : Fin 4, ((q k).choose (p k) : ℝ) * ((q k - p k).choose (c k) : ℝ) *
          a k ^ c k * b k ^ (q k - p k - c k)) *
        trigPowerSinCoeff (∑ k, c k) (∑ k, (q k - p k - c k)) n
  else 0

/-- Definitional equality for `momentSinCoeff`. -/
theorem momentSinCoeff_def :
    momentSinCoeff = fun (a b : Fin 4 → ℝ) (q p : Fin 4 → ℕ) (m n : ℕ) ↦
      if (∀ k, p k ≤ q k) ∧ m = ∑ k, (q k - p k) then
        ∑ c ∈ Fintype.piFinset (fun k : Fin 4 ↦ Finset.range (q k - p k + 1)),
          (∏ k : Fin 4, ((q k).choose (p k) : ℝ) * ((q k - p k).choose (c k) : ℝ) *
              a k ^ c k * b k ^ (q k - p k - c k)) *
            trigPowerSinCoeff (∑ k, c k) (∑ k, (q k - p k - c k)) n
      else 0 := by rfl

/-- Applied formula for `momentSinCoeff`. -/
@[simp]
theorem momentSinCoeff_apply (a b : Fin 4 → ℝ) (q p : Fin 4 → ℕ) (m n : ℕ) :
    momentSinCoeff a b q p m n =
      if (∀ k, p k ≤ q k) ∧ m = ∑ k, (q k - p k) then
        ∑ c ∈ Fintype.piFinset (fun k : Fin 4 ↦ Finset.range (q k - p k + 1)),
          (∏ k : Fin 4, ((q k).choose (p k) : ℝ) * ((q k - p k).choose (c k) : ℝ) *
              a k ^ c k * b k ^ (q k - p k - c k)) *
            trigPowerSinCoeff (∑ k, c k) (∑ k, (q k - p k - c k)) n
      else 0 := by rfl

/-- Explicit cosine-moment coefficient `C^{(q)}_{p,m,n}` for `expectedCosMoment` in the `N`-th raw
moment expansion, depending only on `(a, b, q, p, m, n)`. -/
def momentCosCoeff (a b : Fin 4 → ℝ) (q p : Fin 4 → ℕ) (m n : ℕ) : ℝ :=
  if (∀ k, p k ≤ q k) ∧ m = ∑ k, (q k - p k) then
    ∑ c ∈ Fintype.piFinset (fun k : Fin 4 ↦ Finset.range (q k - p k + 1)),
      (∏ k : Fin 4, ((q k).choose (p k) : ℝ) * ((q k - p k).choose (c k) : ℝ) *
          a k ^ c k * b k ^ (q k - p k - c k)) *
        trigPowerCosCoeff (∑ k, c k) (∑ k, (q k - p k - c k)) n
  else 0

/-- Definitional equality for `momentCosCoeff`. -/
theorem momentCosCoeff_def :
    momentCosCoeff = fun (a b : Fin 4 → ℝ) (q p : Fin 4 → ℕ) (m n : ℕ) ↦
      if (∀ k, p k ≤ q k) ∧ m = ∑ k, (q k - p k) then
        ∑ c ∈ Fintype.piFinset (fun k : Fin 4 ↦ Finset.range (q k - p k + 1)),
          (∏ k : Fin 4, ((q k).choose (p k) : ℝ) * ((q k - p k).choose (c k) : ℝ) *
              a k ^ c k * b k ^ (q k - p k - c k)) *
            trigPowerCosCoeff (∑ k, c k) (∑ k, (q k - p k - c k)) n
      else 0 := by rfl

/-- Applied formula for `momentCosCoeff`. -/
@[simp]
theorem momentCosCoeff_apply (a b : Fin 4 → ℝ) (q p : Fin 4 → ℕ) (m n : ℕ) :
    momentCosCoeff a b q p m n =
      if (∀ k, p k ≤ q k) ∧ m = ∑ k, (q k - p k) then
        ∑ c ∈ Fintype.piFinset (fun k : Fin 4 ↦ Finset.range (q k - p k + 1)),
          (∏ k : Fin 4, ((q k).choose (p k) : ℝ) * ((q k - p k).choose (c k) : ℝ) *
              a k ^ c k * b k ^ (q k - p k - c k)) *
            trigPowerCosCoeff (∑ k, c k) (∑ k, (q k - p k - c k)) n
      else 0 := by rfl

/-- Pointwise expansion of the general post-manoeuvre state monomial product into elementary
exponential-trigonometric monomials. -/
theorem prod_turnTerm_pow_eq_sum (a b : Fin 4 → ℝ) (q : Fin 4 → ℕ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (∏ k : Fin 4, (x k + a k * Real.exp (-x 3) * Real.sin (x 0) +
        b k * Real.exp (-x 3) * Real.cos (x 0)) ^ q k) =
      ∑ pm ∈ momentIndexSet q, ∑ n ∈ Finset.range (pm.2 + 1),
        (momentSinCoeff a b q pm.1 pm.2 n *
            ((∏ k : Fin 4, x k ^ pm.1 k) * Real.exp (-(pm.2 : ℝ) * x 3) *
              Real.sin ((n : ℝ) * x 0)) +
          momentCosCoeff a b q pm.1 pm.2 n *
            ((∏ k : Fin 4, x k ^ pm.1 k) * Real.exp (-(pm.2 : ℝ) * x 3) *
              Real.cos ((n : ℝ) * x 0))) := by
  let E : ℝ := Real.exp (-x 3)
  let S₀ : ℝ := Real.sin (x 0)
  let C₀ : ℝ := Real.cos (x 0)
  let term : (Fin 4 → ℕ) × ℕ → ℝ := fun pm ↦ ∑ n ∈ Finset.range (pm.2 + 1),
    (momentSinCoeff a b q pm.1 pm.2 n *
        ((∏ k : Fin 4, x k ^ pm.1 k) * Real.exp (-(pm.2 : ℝ) * x 3) * Real.sin ((n : ℝ) * x 0)) +
      momentCosCoeff a b q pm.1 pm.2 n *
        ((∏ k : Fin 4, x k ^ pm.1 k) * Real.exp (-(pm.2 : ℝ) * x 3) * Real.cos ((n : ℝ) * x 0)))
  have h1 : (∏ k : Fin 4, (x k + a k * E * S₀ + b k * E * C₀) ^ q k) =
      ∑ p ∈ Fintype.piFinset (fun k : Fin 4 ↦ Finset.range (q k + 1)),
        ∏ k : Fin 4, ((q k).choose (p k) : ℝ) * x k ^ p k *
          (a k * E * S₀ + b k * E * C₀) ^ (q k - p k) := by
    have hpow : ∀ k : Fin 4, (x k + a k * E * S₀ + b k * E * C₀) ^ q k =
        ∑ i ∈ Finset.range (q k + 1), ((q k).choose i : ℝ) * x k ^ i *
          (a k * E * S₀ + b k * E * C₀) ^ (q k - i) := fun k ↦ by
      rw [add_assoc, add_pow]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hpow]; exact Finset.prod_univ_sum _ _
  have h2 : ∀ p ∈ Fintype.piFinset (fun k : Fin 4 ↦ Finset.range (q k + 1)),
      (∏ k : Fin 4, ((q k).choose (p k) : ℝ) * x k ^ p k *
          (a k * E * S₀ + b k * E * C₀) ^ (q k - p k)) = term (p, ∑ k, (q k - p k)) := by
    intro p hp
    have hple : ∀ k, p k ≤ q k := fun k ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hp k))
    have hpow2 : ∀ k : Fin 4,
        ((q k).choose (p k) : ℝ) * x k ^ p k * (a k * E * S₀ + b k * E * C₀) ^ (q k - p k) =
          ∑ j ∈ Finset.range (q k - p k + 1),
            (((q k).choose (p k) : ℝ) * ((q k - p k).choose j : ℝ) *
                a k ^ j * b k ^ (q k - p k - j)) *
              x k ^ p k * (E ^ j * E ^ (q k - p k - j)) * (S₀ ^ j * C₀ ^ (q k - p k - j)) := by
      intro k; rw [add_pow, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hpow2]; rw [Finset.prod_univ_sum]
    have hfactor : ∀ c ∈ Fintype.piFinset (fun k : Fin 4 ↦ Finset.range (q k - p k + 1)),
        (∏ k : Fin 4, (((q k).choose (p k) : ℝ) * ((q k - p k).choose (c k) : ℝ) *
              a k ^ c k * b k ^ (q k - p k - c k)) *
            x k ^ p k * (E ^ c k * E ^ (q k - p k - c k)) *
            (S₀ ^ c k * C₀ ^ (q k - p k - c k))) =
          ∑ n ∈ Finset.range ((∑ k, (q k - p k)) + 1),
            ((∏ k : Fin 4, ((q k).choose (p k) : ℝ) * ((q k - p k).choose (c k) : ℝ) *
                  a k ^ c k * b k ^ (q k - p k - c k)) *
                trigPowerSinCoeff (∑ k, c k) (∑ k, (q k - p k - c k)) n *
                ((∏ k : Fin 4, x k ^ p k) * Real.exp (-((∑ k, (q k - p k) : ℕ) : ℝ) * x 3) *
                  Real.sin ((n : ℝ) * x 0)) +
              (∏ k : Fin 4, ((q k).choose (p k) : ℝ) * ((q k - p k).choose (c k) : ℝ) *
                  a k ^ c k * b k ^ (q k - p k - c k)) *
                trigPowerCosCoeff (∑ k, c k) (∑ k, (q k - p k - c k)) n *
                ((∏ k : Fin 4, x k ^ p k) * Real.exp (-((∑ k, (q k - p k) : ℕ) : ℝ) * x 3) *
                  Real.cos ((n : ℝ) * x 0))) := by
      intro c hc; rw [Fintype.mem_piFinset] at hc
      let coeff : Fin 4 → ℝ := fun k ↦ ((q k).choose (p k) : ℝ) * ((q k - p k).choose (c k) : ℝ) *
        a k ^ c k * b k ^ (q k - p k - c k)
      have hcd : (∑ k, c k) + ∑ k, (q k - p k - c k) = ∑ k, (q k - p k) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦
          Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hc k)))
      have hE : (∏ k : Fin 4, E ^ c k * E ^ (q k - p k - c k)) =
          Real.exp (-((∑ k, (q k - p k) : ℕ) : ℝ) * x 3) := by
        have hEk : ∀ k : Fin 4, E ^ c k * E ^ (q k - p k - c k) = E ^ (q k - p k) := fun k ↦ by
          rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hc k)))]
        simp_rw [hEk, Finset.prod_pow_eq_pow_sum]; rw [← Real.exp_nat_mul]; congr 1; ring
      have hSC : (∏ k : Fin 4, S₀ ^ c k * C₀ ^ (q k - p k - c k)) =
          S₀ ^ (∑ k, c k) * C₀ ^ (∑ k, (q k - p k - c k)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
      have hsplit : (∏ k : Fin 4, coeff k * x k ^ p k * (E ^ c k * E ^ (q k - p k - c k)) *
            (S₀ ^ c k * C₀ ^ (q k - p k - c k))) =
          (∏ k : Fin 4, coeff k) * (∏ k : Fin 4, x k ^ p k) *
            (∏ k : Fin 4, E ^ c k * E ^ (q k - p k - c k)) *
            (∏ k : Fin 4, S₀ ^ c k * C₀ ^ (q k - p k - c k)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have htrig := sin_pow_mul_cos_pow_eq_sum (∑ k, c k) (∑ k, (q k - p k - c k)) (x 0)
      rw [hcd] at htrig
      change (∏ k : Fin 4, coeff k * x k ^ p k * (E ^ c k * E ^ (q k - p k - c k)) *
          (S₀ ^ c k * C₀ ^ (q k - p k - c k))) = _
      rw [hsplit, hE, hSC, htrig, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [coeff]; ring
    rw [Finset.sum_congr rfl hfactor, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    simp [hple]
  rw [h1, Finset.sum_congr rfl h2]
  let cond : (Fin 4 → ℕ) × ℕ → Prop := fun pm ↦ (∀ k, pm.1 k ≤ q k) ∧ pm.2 = ∑ k, (q k - pm.1 k)
  classical
  have hfilter : ∑ pm ∈ momentIndexSet q, term pm =
      ∑ pm ∈ (momentIndexSet q).filter cond, term pm := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun pm _ ↦ ?_
    by_cases hc : cond pm
    · exact (ite_eq_left_iff.mpr fun hnc ↦ (hnc hc).elim).symm
    · rw [ite_eq_right_iff.mpr fun hc' ↦ (hc hc').elim]
      simp [term, cond, hc]
  change _ = ∑ pm ∈ momentIndexSet q, term pm
  rw [hfilter]
  refine Finset.sum_bij' (fun p _ ↦ (p, ∑ k, (q k - p k))) (fun pm _ ↦ pm.1)
    (fun p hp ↦ ?_) (fun pm hpm ↦ ?_) (fun _ _ ↦ rfl) (fun pm hpm ↦ ?_) (fun _ _ ↦ rfl)
  · have hple : ∀ k, p k ≤ q k := fun k ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hp k))
    have hsum : (∑ k, p k) + ∑ k, (q k - p k) = ∑ k, q k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ Nat.add_sub_of_le (hple k)
    exact Finset.mem_filter.mpr ⟨mem_momentIndexSet.mpr hsum, hple, rfl⟩
  · exact Fintype.mem_piFinset.mpr fun k ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_filter.mp hpm).2.1 k))
  · exact Prod.ext rfl ((Finset.mem_filter.mp hpm).2.2.symm)

private lemma integrable_moment_inner (a b : Fin 4 → ℝ) (q : Fin 4 → ℕ)
    (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) (pm : (Fin 4 → ℕ) × ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ ∑ n ∈ Finset.range (pm.2 + 1),
      (momentSinCoeff a b q pm.1 pm.2 n *
          ((∏ k : Fin 4, x k ^ pm.1 k) * Real.exp (-(pm.2 : ℝ) * x 3) *
            Real.sin ((n : ℝ) * x 0)) +
        momentCosCoeff a b q pm.1 pm.2 n *
          ((∏ k : Fin 4, x k ^ pm.1 k) * Real.exp (-(pm.2 : ℝ) * x 3) *
            Real.cos ((n : ℝ) * x 0))))
      (multivariateGaussian μ S) :=
  integrable_finsetSum _ fun n _ ↦
    ((integrable_prod_pow_mul_exp_mul_sin_multivariateGaussian μ S pm.1 pm.2 n).const_mul _).add
      ((integrable_prod_pow_mul_exp_mul_cos_multivariateGaussian μ S pm.1 pm.2 n).const_mul _)

/-- Integrability of the general post-manoeuvre monomial product under any 4D multivariate
Gaussian distribution. -/
theorem integrable_prod_turnTerm_pow (a b : Fin 4 → ℝ) (q : Fin 4 → ℕ)
    (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ ∏ k : Fin 4,
      (x k + a k * Real.exp (-x 3) * Real.sin (x 0) +
        b k * Real.exp (-x 3) * Real.cos (x 0)) ^ q k)
      (multivariateGaussian μ S) :=
  (integrable_finsetSum _ fun pm _ ↦ integrable_moment_inner a b q μ S pm).congr
    (ae_of_all _ fun x ↦ (prod_turnTerm_pow_eq_sum a b q x).symm)

/-- Integrability of any post-manoeuvre state monomial product under `lpcTurnMap` and any 4D
multivariate Gaussian distribution. -/
theorem integrable_prod_pow_lpcTurnMap (Δvx Δvy : ℝ) (q : Fin 4 → ℕ)
    (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ ∏ k : Fin 4, lpcTurnMap Δvx Δvy x k ^ q k)
      (multivariateGaussian μ S) :=
  (integrable_prod_turnTerm_pow (turnCoeffA Δvx Δvy) (turnCoeffB Δvx Δvy) q μ S).congr
    (ae_of_all _ fun x ↦ Finset.prod_congr rfl fun k _ ↦ by
      rw [lpcTurnMap_apply_eq, mul_assoc, mul_assoc])

/-- Product expansion of the `N`-th raw moment of the post-manoeuvre LPC state in terms of the
pre-manoeuvre state coordinates and inverse-range trigonometric perturbations. -/
theorem integral_lpcTurnMap_prod_pow_eq_product (Δvx Δvy : ℝ)
    (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) (q : Fin 4 → ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 4),
        (∏ k : Fin 4, lpcTurnMap Δvx Δvy x k ^ q k) ∂(multivariateGaussian μ S) =
      ∫ x : EuclideanSpace ℝ (Fin 4),
        (∏ k : Fin 4,
          (x k + turnCoeffA Δvx Δvy k * Real.exp (-x 3) * Real.sin (x 0) +
            turnCoeffB Δvx Δvy k * Real.exp (-x 3) * Real.cos (x 0)) ^ q k)
        ∂(multivariateGaussian μ S) :=
  integral_congr_ae
    (ae_of_all _ fun x ↦ Finset.prod_congr rfl fun k _ ↦ by
      rw [lpcTurnMap_apply_eq, mul_assoc, mul_assoc])

/-- Linear-combination decomposition of the `N`-th raw moment into `expectedSinMoment` and
`expectedCosMoment` for arbitrary perturbation coefficients `a b : Fin 4 → ℝ`. -/
theorem integral_turnExpansion_prod_pow_eq_sum (a b : Fin 4 → ℝ)
    (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) (q : Fin 4 → ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 4),
        (∏ k : Fin 4,
          (x k + a k * Real.exp (-x 3) * Real.sin (x 0) +
            b k * Real.exp (-x 3) * Real.cos (x 0)) ^ q k)
        ∂(multivariateGaussian μ S) =
      ∑ pm ∈ momentIndexSet q, ∑ n ∈ Finset.range (pm.2 + 1),
        (momentSinCoeff a b q pm.1 pm.2 n * expectedSinMoment μ S pm.1 pm.2 n +
          momentCosCoeff a b q pm.1 pm.2 n * expectedCosMoment μ S pm.1 pm.2 n) := by
  rw [integral_congr_ae (ae_of_all _ fun x ↦ prod_turnTerm_pow_eq_sum a b q x),
    integral_finsetSum _ (fun pm _ ↦ integrable_moment_inner a b q μ S pm)]
  refine Finset.sum_congr rfl fun pm _ ↦ ?_
  have hint_n : ∀ n ∈ Finset.range (pm.2 + 1), Integrable
      (fun x : EuclideanSpace ℝ (Fin 4) ↦
        momentSinCoeff a b q pm.1 pm.2 n *
            ((∏ k : Fin 4, x k ^ pm.1 k) * Real.exp (-(pm.2 : ℝ) * x 3) *
              Real.sin ((n : ℝ) * x 0)) +
          momentCosCoeff a b q pm.1 pm.2 n *
            ((∏ k : Fin 4, x k ^ pm.1 k) * Real.exp (-(pm.2 : ℝ) * x 3) *
              Real.cos ((n : ℝ) * x 0)))
      (multivariateGaussian μ S) := fun n _ ↦
    ((integrable_prod_pow_mul_exp_mul_sin_multivariateGaussian μ S pm.1 pm.2 n).const_mul _).add
      ((integrable_prod_pow_mul_exp_mul_cos_multivariateGaussian μ S pm.1 pm.2 n).const_mul _)
  rw [integral_finsetSum (Finset.range (pm.2 + 1)) hint_n]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_add
      ((integrable_prod_pow_mul_exp_mul_sin_multivariateGaussian μ S pm.1 pm.2 n).const_mul _)
      ((integrable_prod_pow_mul_exp_mul_cos_multivariateGaussian μ S pm.1 pm.2 n).const_mul _),
    integral_const_mul, integral_const_mul, expectedSinMoment_apply, expectedCosMoment_apply]

/-- Every `N`-th raw moment of the post-manoeuvre LPC state is an explicit linear combination of
`expectedSinMoment` and `expectedCosMoment` over `(p, m)` with `(∑ k, p k) + m = ∑ k, q k` and
`n ≤ m`, with coefficients depending only on `(Δvx, Δvy, q)` (independent of `(μ, S)`). -/
theorem integral_lpcTurnMap_prod_pow_eq_sum (Δvx Δvy : ℝ)
    (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) (q : Fin 4 → ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 4),
        (∏ k : Fin 4, lpcTurnMap Δvx Δvy x k ^ q k) ∂(multivariateGaussian μ S) =
      ∑ pm ∈ momentIndexSet q, ∑ n ∈ Finset.range (pm.2 + 1),
        (momentSinCoeff (turnCoeffA Δvx Δvy) (turnCoeffB Δvx Δvy) q pm.1 pm.2 n *
            expectedSinMoment μ S pm.1 pm.2 n +
          momentCosCoeff (turnCoeffA Δvx Δvy) (turnCoeffB Δvx Δvy) q pm.1 pm.2 n *
            expectedCosMoment μ S pm.1 pm.2 n) := by
  rw [integral_lpcTurnMap_prod_pow_eq_product,
    integral_turnExpansion_prod_pow_eq_sum (turnCoeffA Δvx Δvy) (turnCoeffB Δvx Δvy) μ S q]

/-- Closed-form evaluation of any `N`-th raw moment of `lpcTurnMap` in terms of
`tiltedMomentPoly` and the 4D trigonometric-exponential GGMGF. -/
theorem integral_lpcTurnMap_prod_pow_eq_tiltedMomentPoly (Δvx Δvy : ℝ)
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (q : Fin 4 → ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 4),
        (∏ k : Fin 4, lpcTurnMap Δvx Δvy x k ^ q k) ∂(multivariateGaussian μ S) =
      ∑ pm ∈ momentIndexSet q, ∑ n ∈ Finset.range (pm.2 + 1),
        (momentSinCoeff (turnCoeffA Δvx Δvy) (turnCoeffB Δvx Δvy) q pm.1 pm.2 n *
            (tiltedMomentPoly μ S (Finsupp.equivFunOnFinite.symm pm.1)
                ![Complex.I * (n : ℂ), 0, 0, -(pm.2 : ℂ)] *
              Complex.exp (-(pm.2 : ℂ) * (μ 3 : ℂ) -
                (1 / 2 : ℂ) * ((n : ℂ) ^ 2 * (S 0 0 : ℂ) - (pm.2 : ℂ) ^ 2 * (S 3 3 : ℂ)) +
                Complex.I * ((n : ℂ) * (μ 0 : ℂ) - (pm.2 : ℂ) * (n : ℂ) * (S 0 3 : ℂ)))).im +
          momentCosCoeff (turnCoeffA Δvx Δvy) (turnCoeffB Δvx Δvy) q pm.1 pm.2 n *
            (tiltedMomentPoly μ S (Finsupp.equivFunOnFinite.symm pm.1)
                ![Complex.I * (n : ℂ), 0, 0, -(pm.2 : ℂ)] *
              Complex.exp (-(pm.2 : ℂ) * (μ 3 : ℂ) -
                (1 / 2 : ℂ) * ((n : ℂ) ^ 2 * (S 0 0 : ℂ) - (pm.2 : ℂ) ^ 2 * (S 3 3 : ℂ)) +
                Complex.I * ((n : ℂ) * (μ 0 : ℂ) - (pm.2 : ℂ) * (n : ℂ) * (S 0 3 : ℂ)))).re) := by
  rw [integral_lpcTurnMap_prod_pow_eq_sum]
  refine Finset.sum_congr rfl fun pm _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [expectedSinMoment_eq_im_tiltedMomentPoly μ hS pm.1 pm.2 n,
    expectedCosMoment_eq_re_tiltedMomentPoly μ hS pm.1 pm.2 n]

end Papers.arxiv_2406_19599
