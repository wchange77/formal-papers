module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sunder Ram Krishnan,
"Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective",
arXiv:2509.17886, https://arxiv.org/abs/2509.17886.
Original paper copyright (c) 2026 Sunder Ram Krishnan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2509_17886.HigherOrderBounds

import PaperLib.Analysis.Calculus.FaaDiBrunoExt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# One-Parameter Curved Normal Family: Model, Scores, Moments, and $L^2(\mu)$ Jet Regularity

Model-level formalization of Section 5, Example 1 ("One-parameter curved normal family",
`CRB.tex:932–964`) of Sunder Ram Krishnan, *Improving Cramér--Rao Bound And Its Variants: An
Extrinsic Geometry Perspective* (`CRB.tex`, `arXiv:2509.17886`).

We define the one-parameter Gaussian family $\mathcal{N}(\theta, 1 + \theta^2)$ ($\theta \in
\mathbb{R}$) relative to Lebesgue measure `volume` with strictly positive density
$$f(\theta, x) = \frac{1}{\sqrt{2\pi(1 + \theta^2)}}
  \exp\!\left(-\frac{(x - \theta)^2}{2(1 + \theta^2)}\right)$$
and location-equivariant unbiased estimator $T(x) = x$, identify its induced distribution with
Mathlib's `ProbabilityTheory.gaussianReal`, compute closed-form expressions for the raw scores
$Y_1, Y_2$ and pointwise jets $\eta_1, \eta_2$, build the centered eighth-degree Gaussian moment
engine, and instantiate both `IsRegularStatisticalModel volume curvedNormalDensity 2 θ` (including
ambient $L^2(\mu)$ Fréchet differentiability `hasDerivAt_jetLp` via local Gaussian-envelope
domination) and `IsUnbiasedRegularEstimator volume curvedNormalDensity θ curvedNormalEstimator`.

## Main declarations

- `Papers.arxiv_2509_17886.curvedNormalVar`, `Papers.arxiv_2509_17886.curvedNormalVarNNReal`,
  `Papers.arxiv_2509_17886.curvedNormalDensity`,
  `Papers.arxiv_2509_17886.curvedNormalEstimator`,
  `Papers.arxiv_2509_17886.curvedNormalDensity_eq_gaussianPDFReal`,
  `Papers.arxiv_2509_17886.densityMeasure_curvedNormalDensity_eq_gaussianReal`.
- `Papers.arxiv_2509_17886.rawScore_curvedNormal_one`,
  `Papers.arxiv_2509_17886.rawScore_curvedNormal_two`,
  `Papers.arxiv_2509_17886.pointwiseJet_curvedNormal_one`,
  `Papers.arxiv_2509_17886.pointwiseJet_curvedNormal_two`.
- `Papers.arxiv_2509_17886.curvedNormalScoreOnePoly`,
  `Papers.arxiv_2509_17886.curvedNormalScoreTwoPoly`,
  `Papers.arxiv_2509_17886.memLp_two_of_poly_curvedNormal`,
  `Papers.arxiv_2509_17886.integrable_of_poly_curvedNormal`,
  `Papers.arxiv_2509_17886.integral_eq_of_centered_poly8`.
- `Papers.arxiv_2509_17886.isRegularStatisticalModel_curvedNormal`,
  `Papers.arxiv_2509_17886.isUnbiasedRegularEstimator_curvedNormal`,
  `Papers.arxiv_2509_17886.variance_curvedNormalEstimator`.

## Source correspondence

Source file: `CRB.tex` (`arXiv:2509.17886`, Section 5, Example 1):
- Density, variance $B(\theta) = 1 + \theta^2$, and estimator $T(X) = X$ (`CRB.tex:933–962`):
  `curvedNormalVar`, `curvedNormalDensity`, `curvedNormalEstimator`,
  `curvedNormalDensity_eq_gaussianPDFReal`, `densityMeasure_curvedNormalDensity_eq_gaussianReal`,
  `isRegularStatisticalModel_curvedNormal`, `isUnbiasedRegularEstimator_curvedNormal`,
  `variance_curvedNormalEstimator`.
- Raw score formulas `\label{eq:Y1}`, `\label{eq:Y2}` and jet fields (`CRB.tex:945–958`):
  `rawScore_curvedNormal_one`, `rawScore_curvedNormal_two`,
  `pointwiseJet_curvedNormal_one`, `pointwiseJet_curvedNormal_two`.
- Centered Gaussian moment formulae up to degree $8$ (`CRB.tex:963–964`):
  `memLp_two_of_poly_curvedNormal`, `integrable_of_poly_curvedNormal`,
  `integral_eq_of_centered_poly8`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17886

open MeasureTheory ProbabilityTheory Combinatorics Filter
open scoped InnerProductSpace Matrix Topology ENNReal NNReal Nat Submodule

/-! ### 1. Curved normal model definitions and Gaussian measure identification -/

/-- Variance function $B(\theta) = 1 + \theta^2$ of the one-parameter curved normal family
$\mathcal{N}(\theta, 1 + \theta^2)$. -/
def curvedNormalVar (θ : ℝ) : ℝ := 1 + θ ^ 2

/-- Definitional equation for `curvedNormalVar`. -/
theorem curvedNormalVar_def (θ : ℝ) : curvedNormalVar θ = 1 + θ ^ 2 := by rfl

@[simp, grind =]
theorem curvedNormalVar_zero : curvedNormalVar 0 = 1 := by simp [curvedNormalVar_def]

/-- The curved normal variance $B(\theta) = 1 + \theta^2$ is strictly positive. -/
theorem curvedNormalVar_pos (θ : ℝ) : 0 < curvedNormalVar θ := by
  rw [curvedNormalVar_def]; positivity

/-- The curved normal variance $B(\theta) = 1 + \theta^2$ is nonzero. -/
theorem curvedNormalVar_ne_zero (θ : ℝ) : curvedNormalVar θ ≠ 0 := (curvedNormalVar_pos θ).ne'

/-- Nonnegative-real variance parameter $\langle 1 + \theta^2, \cdot \rangle \in \mathbb{R}_{\ge 0}$
of the curved normal family. -/
def curvedNormalVarNNReal (θ : ℝ) : NNReal := ⟨1 + θ ^ 2, by positivity⟩

/-- Definitional equation for `curvedNormalVarNNReal`. -/
theorem curvedNormalVarNNReal_def (θ : ℝ) :
    curvedNormalVarNNReal θ = ⟨1 + θ ^ 2, by positivity⟩ := by rfl

@[simp, grind =]
theorem coe_curvedNormalVarNNReal (θ : ℝ) :
    ((curvedNormalVarNNReal θ : NNReal) : ℝ) = 1 + θ ^ 2 := by rfl

/-- The `NNReal` variance parameter of the curved normal family is strictly positive. -/
theorem curvedNormalVarNNReal_pos (θ : ℝ) : 0 < curvedNormalVarNNReal θ := by
  exact_mod_cast curvedNormalVar_pos θ

/-- The `NNReal` variance parameter of the curved normal family is nonzero. -/
theorem curvedNormalVarNNReal_ne_zero (θ : ℝ) : curvedNormalVarNNReal θ ≠ 0 :=
  (curvedNormalVarNNReal_pos θ).ne'

/-- Lebesgue density of the one-parameter curved normal law $\mathcal{N}(\theta, 1 + \theta^2)$:
$$f(\theta, x) = \bigl(\sqrt{2\pi(1+\theta^2)}\bigr)^{-1}
  \exp\!\left(-\frac{(x-\theta)^2}{2(1+\theta^2)}\right).$$ -/
def curvedNormalDensity (θ x : ℝ) : ℝ :=
  (√(2 * Real.pi * (1 + θ ^ 2)))⁻¹ * Real.exp (-(x - θ) ^ 2 / (2 * (1 + θ ^ 2)))

/-- Unapplied definitional equation for `curvedNormalDensity`. -/
theorem curvedNormalDensity_def (θ : ℝ) :
    curvedNormalDensity θ = fun x ↦
      (√(2 * Real.pi * (1 + θ ^ 2)))⁻¹ * Real.exp (-(x - θ) ^ 2 / (2 * (1 + θ ^ 2))) := by rfl

/-- Pointwise evaluation equation for `curvedNormalDensity`. -/
theorem curvedNormalDensity_apply (θ x : ℝ) :
    curvedNormalDensity θ x =
      (√(2 * Real.pi * (1 + θ ^ 2)))⁻¹ * Real.exp (-(x - θ) ^ 2 / (2 * (1 + θ ^ 2))) := by rfl

/-- The curved normal density is strictly positive everywhere on $\mathbb{R} \times \mathbb{R}$. -/
theorem curvedNormalDensity_pos (θ x : ℝ) : 0 < curvedNormalDensity θ x := by
  rw [curvedNormalDensity_apply]; positivity

/-- Identification of `curvedNormalDensity` with Mathlib's Gaussian probability density function
`gaussianPDFReal θ (curvedNormalVarNNReal θ)`. -/
theorem curvedNormalDensity_eq_gaussianPDFReal (θ x : ℝ) :
    curvedNormalDensity θ x =
      ProbabilityTheory.gaussianPDFReal θ (curvedNormalVarNNReal θ) x := by
  rw [curvedNormalDensity_apply, ProbabilityTheory.gaussianPDFReal_def, coe_curvedNormalVarNNReal]

/-- The induced probability measure `densityMeasure volume curvedNormalDensity θ` coincides with the
real Gaussian law `gaussianReal θ (curvedNormalVarNNReal θ)`. -/
theorem densityMeasure_curvedNormalDensity_eq_gaussianReal (θ : ℝ) :
    densityMeasure volume curvedNormalDensity θ =
      ProbabilityTheory.gaussianReal θ (curvedNormalVarNNReal θ) := by
  rw [densityMeasure_def,
    ProbabilityTheory.gaussianReal_of_var_ne_zero θ (curvedNormalVarNNReal_ne_zero θ),
    ProbabilityTheory.gaussianPDF_def]
  simp only [curvedNormalDensity_eq_gaussianPDFReal]

/-- The location-equivariant unbiased estimator $T(x) = x$ of $\theta$ for the curved normal
family. -/
def curvedNormalEstimator (x : ℝ) : ℝ := x

/-- Unapplied definitional equation for `curvedNormalEstimator`. -/
theorem curvedNormalEstimator_def : curvedNormalEstimator = fun x : ℝ ↦ x := by rfl

@[simp, grind =]
theorem curvedNormalEstimator_apply (x : ℝ) : curvedNormalEstimator x = x := by rfl

/-! ### 2. Smoothness, raw score formulas (`eq:Y1`, `eq:Y2`), and pointwise jets -/

private lemma contDiff_curvedNormalDensity (x : ℝ) :
    ContDiff ℝ ⊤ (fun t ↦ curvedNormalDensity t x) := by
  rw [contDiff_iff_contDiffAt]; intro t
  have h1 : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ 2 * Real.pi * (1 + s ^ 2)) t := by fun_prop
  have hsqrt : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ √(2 * Real.pi * (1 + s ^ 2))) t :=
    (Real.contDiffAt_sqrt (by positivity)).comp t h1
  have hinv : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ (√(2 * Real.pi * (1 + s ^ 2)))⁻¹) t :=
    hsqrt.inv (by positivity)
  have hexp_arg : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ -(x - s) ^ 2 / (2 * (1 + s ^ 2))) t :=
    (by fun_prop : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ -(x - s) ^ 2) t).div
      (by fun_prop : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ 2 * (1 + s ^ 2)) t) (by positivity)
  simpa only [curvedNormalDensity_apply] using hinv.mul hexp_arg.exp

private lemma log_curvedNormalDensity (θ x : ℝ) :
    Real.log (curvedNormalDensity θ x) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log (1 + θ ^ 2) -
        (x - θ) ^ 2 / (2 * (1 + θ ^ 2)) := by
  rw [curvedNormalDensity_apply, Real.log_mul (by positivity) (by positivity), Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp]
  ring

private lemma hasDerivAt_one_add_sq (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * θ) θ := by
  convert ((hasDerivAt_id' θ).fun_pow 2).const_add (1 : ℝ) using 1; ring

private lemma hasDerivAt_sub_sq (θ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (x - t) ^ 2) (-2 * (x - θ)) θ := by
  convert ((hasDerivAt_id' θ).const_sub x).fun_pow 2 using 1; ring

private lemma hasDerivAt_log_curvedNormalDensity (θ x : ℝ) :
    HasDerivAt (fun t ↦ Real.log (curvedNormalDensity t x))
      (-θ / (1 + θ ^ 2) + (x - θ) / (1 + θ ^ 2) + θ * (x - θ) ^ 2 / (1 + θ ^ 2) ^ 2) θ := by
  have h1 := hasDerivAt_one_add_sq θ
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t ^ 2)) (2 * θ / (1 + θ ^ 2)) θ :=
    h1.log (by positivity)
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t ^ 2)) (4 * θ) θ := by
    convert h1.const_mul (2 : ℝ) using 1; ring
  have hquot := (hasDerivAt_sub_sq θ x).div hden (by positivity)
  have hcomb := ((hasDerivAt_const θ (-(1 / 2 : ℝ) * Real.log (2 * Real.pi))).sub
    (hlog.const_mul (1 / 2 : ℝ))).sub hquot
  convert hcomb using 1
  · ext t; exact log_curvedNormalDensity t x
  · have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp; ring

/-- First-order raw score of the curved normal family:
$$Y_1(x; \theta) = -\frac{\theta}{B} + \frac{x - \theta}{B} + \frac{\theta (x - \theta)^2}{B^2},
  \qquad B = 1 + \theta^2.$$ -/
theorem rawScore_curvedNormal_one (θ x : ℝ) :
    rawScore curvedNormalDensity 1 θ x =
      -θ / curvedNormalVar θ + (x - θ) / curvedNormalVar θ +
        θ * (x - θ) ^ 2 / curvedNormalVar θ ^ 2 := by
  rw [rawScore_apply, iteratedDeriv_one, curvedNormalVar_def]
  exact (hasDerivAt_log_curvedNormalDensity θ x).deriv

/-- Second-order raw score of the curved normal family:
$$Y_2(x; \theta) = -\frac{2}{B^2} - \frac{4\theta}{B^2}(x - \theta) +
  \frac{1 - 3\theta^2}{B^3}(x - \theta)^2, \qquad B = 1 + \theta^2.$$ -/
theorem rawScore_curvedNormal_two (θ x : ℝ) :
    rawScore curvedNormalDensity 2 θ x =
      -2 / curvedNormalVar θ ^ 2 - 4 * θ / curvedNormalVar θ ^ 2 * (x - θ) +
        (1 - 3 * θ ^ 2) / curvedNormalVar θ ^ 3 * (x - θ) ^ 2 := by
  rw [rawScore_apply, iteratedDeriv_succ, iteratedDeriv_one, curvedNormalVar_def]
  have hfun : deriv (fun s ↦ Real.log (curvedNormalDensity s x)) =
      fun t ↦ ((x - 2 * t) * (1 + t ^ 2) + t * (x - t) ^ 2) / (1 + t ^ 2) ^ 2 := by
    ext t; rw [(hasDerivAt_log_curvedNormalDensity t x).deriv]
    have hBt : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp; ring
  rw [hfun]
  have hB := hasDerivAt_one_add_sq θ
  have hlin : HasDerivAt (fun t : ℝ ↦ x - 2 * t) (-2) θ := by
    simpa only [id_eq, mul_one, neg_mul] using ((hasDerivAt_id' θ).const_mul (2 : ℝ)).const_sub x
  have hN : HasDerivAt (fun t : ℝ ↦ (x - 2 * t) * (1 + t ^ 2) + t * (x - t) ^ 2)
      ((-2) * (1 + θ ^ 2) + (x - 2 * θ) * (2 * θ) +
        (1 * (x - θ) ^ 2 + θ * (-2 * (x - θ)))) θ :=
    (hlin.mul hB).add ((hasDerivAt_id θ).mul (hasDerivAt_sub_sq θ x))
  have hQ : HasDerivAt
      (fun t ↦ ((x - 2 * t) * (1 + t ^ 2) + t * (x - t) ^ 2) / (1 + t ^ 2) ^ 2) _ θ :=
    hN.div (hB.fun_pow 2) (by positivity)
  rw [hQ.deriv]
  have hB0 : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- First-order pointwise jet of the curved normal family (`CRB.tex:956`):
$\eta_1(x; \theta) = \frac{1}{2} Y_1(x; \theta) s_\theta(x)$. -/
theorem pointwiseJet_curvedNormal_one (θ x : ℝ) :
    pointwiseJet curvedNormalDensity 1 θ x =
      sqrtDensity curvedNormalDensity θ x *
        ((1 / 2 : ℝ) * rawScore curvedNormalDensity 1 θ x) := by
  have hcd : ContDiffAt ℝ 1 (fun t ↦ curvedNormalDensity t x) θ :=
    (contDiff_curvedNormalDensity x).contDiffAt.of_le le_top
  rw [pointwiseJet_apply, sqrtDensity_apply,
    Real.iteratedDeriv_sqrt_one hcd (curvedNormalDensity_pos θ x), rawScore_apply]

/-- Second-order pointwise jet of the curved normal family (`CRB.tex:957`):
$\eta_2(x; \theta) = \bigl(\frac{1}{4} Y_1(x; \theta)^2 + \frac{1}{2} Y_2(x; \theta)\bigr)
s_\theta(x)$. -/
theorem pointwiseJet_curvedNormal_two (θ x : ℝ) :
    pointwiseJet curvedNormalDensity 2 θ x =
      sqrtDensity curvedNormalDensity θ x *
        ((1 / 4 : ℝ) * rawScore curvedNormalDensity 1 θ x ^ 2 +
          (1 / 2 : ℝ) * rawScore curvedNormalDensity 2 θ x) := by
  have hcd : ContDiffAt ℝ 2 (fun t ↦ curvedNormalDensity t x) θ :=
    (contDiff_curvedNormalDensity x).contDiffAt.of_le le_top
  rw [pointwiseJet_apply, sqrtDensity_apply,
    Real.iteratedDeriv_sqrt_two hcd (curvedNormalDensity_pos θ x), rawScore_apply, rawScore_apply]

private lemma deriv_curvedNormalDensity_eq_mul_rawScore (θ x : ℝ) :
    deriv (fun t ↦ curvedNormalDensity t x) θ =
      curvedNormalDensity θ x * rawScore curvedNormalDensity 1 θ x := by
  have hdiff : DifferentiableAt ℝ (fun t ↦ curvedNormalDensity t x) θ :=
    (contDiff_curvedNormalDensity x).contDiffAt.differentiableAt (by simp)
  have hpos := (curvedNormalDensity_pos θ x).ne'
  rw [rawScore_apply, iteratedDeriv_one, deriv.log hdiff hpos, mul_div_cancel₀ _ hpos]

/-! ### 3. Centered Gaussian polynomial `MemLp`, integrability, and moment engine -/

/-- Quadratic polynomial in $x$ representing the first-order curved normal score $Y_1(x; \theta)$.
-/
def curvedNormalScoreOnePoly (θ : ℝ) : Polynomial ℝ :=
  Polynomial.C (-θ / curvedNormalVar θ) +
    Polynomial.C (1 / curvedNormalVar θ) * (Polynomial.X - Polynomial.C θ) +
    Polynomial.C (θ / curvedNormalVar θ ^ 2) * (Polynomial.X - Polynomial.C θ) ^ 2

/-- Definitional equation for `curvedNormalScoreOnePoly`. -/
theorem curvedNormalScoreOnePoly_def (θ : ℝ) :
    curvedNormalScoreOnePoly θ =
      Polynomial.C (-θ / curvedNormalVar θ) +
        Polynomial.C (1 / curvedNormalVar θ) * (Polynomial.X - Polynomial.C θ) +
        Polynomial.C (θ / curvedNormalVar θ ^ 2) * (Polynomial.X - Polynomial.C θ) ^ 2 := by rfl

@[simp, grind =]
theorem eval_curvedNormalScoreOnePoly (θ x : ℝ) :
    (curvedNormalScoreOnePoly θ).eval x = rawScore curvedNormalDensity 1 θ x := by
  simp only [curvedNormalScoreOnePoly_def, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    rawScore_curvedNormal_one]
  ring

/-- Quadratic polynomial in $x$ representing the second-order curved normal score $Y_2(x; \theta)$.
-/
def curvedNormalScoreTwoPoly (θ : ℝ) : Polynomial ℝ :=
  Polynomial.C (-2 / curvedNormalVar θ ^ 2) -
    Polynomial.C (4 * θ / curvedNormalVar θ ^ 2) * (Polynomial.X - Polynomial.C θ) +
    Polynomial.C ((1 - 3 * θ ^ 2) / curvedNormalVar θ ^ 3) * (Polynomial.X - Polynomial.C θ) ^ 2

/-- Definitional equation for `curvedNormalScoreTwoPoly`. -/
theorem curvedNormalScoreTwoPoly_def (θ : ℝ) :
    curvedNormalScoreTwoPoly θ =
      Polynomial.C (-2 / curvedNormalVar θ ^ 2) -
        Polynomial.C (4 * θ / curvedNormalVar θ ^ 2) * (Polynomial.X - Polynomial.C θ) +
        Polynomial.C ((1 - 3 * θ ^ 2) / curvedNormalVar θ ^ 3) *
          (Polynomial.X - Polynomial.C θ) ^ 2 := by rfl

@[simp, grind =]
theorem eval_curvedNormalScoreTwoPoly (θ x : ℝ) :
    (curvedNormalScoreTwoPoly θ).eval x = rawScore curvedNormalDensity 2 θ x := by
  simp only [curvedNormalScoreTwoPoly_def, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    rawScore_curvedNormal_two]

/-- Every polynomial function of $x$ lies in $L^2(P_\theta)$ under the curved normal law. -/
theorem memLp_two_of_poly_curvedNormal (θ : ℝ) (q : Polynomial ℝ) {g : ℝ → ℝ}
    (hg : ∀ x, g x = q.eval x) :
    MemLp g 2 (densityMeasure volume curvedNormalDensity θ) := by
  rw [densityMeasure_curvedNormalDensity_eq_gaussianReal]
  exact (TauCeti.memLp_two_eval_gaussianReal θ (curvedNormalVarNNReal θ) q).ae_eq
    (Filter.Eventually.of_forall fun x ↦ (hg x).symm)

/-- Every polynomial function of $x$ is integrable under the curved normal law $P_\theta$. -/
theorem integrable_of_poly_curvedNormal (θ : ℝ) (q : Polynomial ℝ) {g : ℝ → ℝ}
    (hg : ∀ x, g x = q.eval x) :
    Integrable g (densityMeasure volume curvedNormalDensity θ) := by
  have hlp := memLp_two_of_poly_curvedNormal θ q hg
  rw [densityMeasure_curvedNormalDensity_eq_gaussianReal] at hlp ⊢
  exact hlp.integrable one_le_two

private lemma integrable_sub_pow_curvedNormal (θ : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ (x - θ) ^ n) (densityMeasure volume curvedNormalDensity θ) :=
  integrable_of_poly_curvedNormal θ ((Polynomial.X - Polynomial.C θ) ^ n) (fun x ↦ by simp)

private lemma integral_sub_pow_odd_gaussianReal (m : ℝ) (v : NNReal) (n : ℕ) :
    ∫ x, (x - m) ^ (2 * n + 1) ∂ProbabilityTheory.gaussianReal m v = 0 := by
  have hmap : ∫ x, (x - m) ^ (2 * n + 1) ∂ProbabilityTheory.gaussianReal m v =
      ∫ x, x ^ (2 * n + 1) ∂ProbabilityTheory.gaussianReal 0 v := by
    rw [← MeasureTheory.integral_map (f := fun x ↦ x ^ (2 * n + 1)) (by fun_prop) (by fun_prop),
      ProbabilityTheory.gaussianReal_map_sub_const, sub_self]
  rw [hmap]
  have hneg : ∫ x, x ^ (2 * n + 1) ∂ProbabilityTheory.gaussianReal 0 v =
      -(∫ x, x ^ (2 * n + 1) ∂ProbabilityTheory.gaussianReal 0 v) := by
    calc
      ∫ x, x ^ (2 * n + 1) ∂ProbabilityTheory.gaussianReal 0 v
        = ∫ x, x ^ (2 * n + 1) ∂(ProbabilityTheory.gaussianReal 0 v).map (fun x : ℝ ↦ -x) := by
            rw [ProbabilityTheory.gaussianReal_map_neg, neg_zero]
      _ = ∫ x, (-x) ^ (2 * n + 1) ∂ProbabilityTheory.gaussianReal 0 v := by
            rw [MeasureTheory.integral_map (by fun_prop) (by fun_prop)]
      _ = ∫ x, -(x ^ (2 * n + 1)) ∂ProbabilityTheory.gaussianReal 0 v := by
            congr with x; exact (odd_two_mul_add_one n).neg_pow x
      _ = -(∫ x, x ^ (2 * n + 1) ∂ProbabilityTheory.gaussianReal 0 v) := integral_neg _
  linarith

/-- Closed-form expectation of any centered polynomial up to degree $8$ in $U = x - \theta$ under
the curved normal law $\mathcal{N}(\theta, 1 + \theta^2)$ (`CRB.tex:963–964`), substituting
$\mathbb{E}_\theta[U^{2k+1}] = 0$ and $\mathbb{E}_\theta[U^2] = B$,
$\mathbb{E}_\theta[U^4] = 3B^2$, $\mathbb{E}_\theta[U^6] = 15B^3$,
$\mathbb{E}_\theta[U^8] = 105B^4$ with $B = 1 + \theta^2$. -/
theorem integral_eq_of_centered_poly8 {θ c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : ℝ} {g : ℝ → ℝ}
    (hg : ∀ x, g x = c₀ + c₁ * (x - θ) + c₂ * (x - θ) ^ 2 + c₃ * (x - θ) ^ 3 +
      c₄ * (x - θ) ^ 4 + c₅ * (x - θ) ^ 5 + c₆ * (x - θ) ^ 6 +
      c₇ * (x - θ) ^ 7 + c₈ * (x - θ) ^ 8) :
    ∫ x, g x ∂(densityMeasure volume curvedNormalDensity θ) =
      c₀ + c₂ * (1 + θ ^ 2) + 3 * c₄ * (1 + θ ^ 2) ^ 2 +
        15 * c₆ * (1 + θ ^ 2) ^ 3 + 105 * c₈ * (1 + θ ^ 2) ^ 4 := by
  let P := densityMeasure volume curvedNormalDensity θ
  have hi (n : ℕ) (c : ℝ) : Integrable (fun x ↦ c * (x - θ) ^ n) P :=
    (integrable_sub_pow_curvedNormal θ n).const_mul c
  have h0 : Integrable (fun _ : ℝ ↦ c₀) P := by
    rw [show P = _ from densityMeasure_curvedNormalDensity_eq_gaussianReal θ]
    exact integrable_const c₀
  have h01 : Integrable (fun x ↦ c₀ + c₁ * (x - θ) ^ 1) P := h0.add (hi 1 c₁)
  have h02 : Integrable (fun x ↦ c₀ + c₁ * (x - θ) ^ 1 + c₂ * (x - θ) ^ 2) P :=
    h01.add (hi 2 c₂)
  have h03 : Integrable (fun x ↦ c₀ + c₁ * (x - θ) ^ 1 + c₂ * (x - θ) ^ 2 +
      c₃ * (x - θ) ^ 3) P := h02.add (hi 3 c₃)
  have h04 : Integrable (fun x ↦ c₀ + c₁ * (x - θ) ^ 1 + c₂ * (x - θ) ^ 2 +
      c₃ * (x - θ) ^ 3 + c₄ * (x - θ) ^ 4) P := h03.add (hi 4 c₄)
  have h05 : Integrable (fun x ↦ c₀ + c₁ * (x - θ) ^ 1 + c₂ * (x - θ) ^ 2 +
      c₃ * (x - θ) ^ 3 + c₄ * (x - θ) ^ 4 + c₅ * (x - θ) ^ 5) P := h04.add (hi 5 c₅)
  have h06 : Integrable (fun x ↦ c₀ + c₁ * (x - θ) ^ 1 + c₂ * (x - θ) ^ 2 +
      c₃ * (x - θ) ^ 3 + c₄ * (x - θ) ^ 4 + c₅ * (x - θ) ^ 5 + c₆ * (x - θ) ^ 6) P :=
    h05.add (hi 6 c₆)
  have h07 : Integrable (fun x ↦ c₀ + c₁ * (x - θ) ^ 1 + c₂ * (x - θ) ^ 2 +
      c₃ * (x - θ) ^ 3 + c₄ * (x - θ) ^ 4 + c₅ * (x - θ) ^ 5 + c₆ * (x - θ) ^ 6 +
      c₇ * (x - θ) ^ 7) P := h06.add (hi 7 c₇)
  have hrew : ∫ x, g x ∂P = ∫ x, (c₀ + c₁ * (x - θ) ^ 1 + c₂ * (x - θ) ^ 2 +
      c₃ * (x - θ) ^ 3 + c₄ * (x - θ) ^ 4 + c₅ * (x - θ) ^ 5 + c₆ * (x - θ) ^ 6 +
      c₇ * (x - θ) ^ 7 + c₈ * (x - θ) ^ 8) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only [pow_one]; exact hg x)
  rw [hrew, integral_add h07 (hi 8 c₈), integral_add h06 (hi 7 c₇),
    integral_add h05 (hi 6 c₆), integral_add h04 (hi 5 c₅),
    integral_add h03 (hi 4 c₄), integral_add h02 (hi 3 c₃),
    integral_add h01 (hi 2 c₂), integral_add h0 (hi 1 c₁)]
  simp only [integral_const_mul]
  rw [show P = _ from densityMeasure_curvedNormalDensity_eq_gaussianReal θ]
  have hm1 := integral_sub_pow_odd_gaussianReal θ (curvedNormalVarNNReal θ) 0
  have hm2 : ∫ x, (x - θ) ^ 2 ∂gaussianReal θ (curvedNormalVarNNReal θ) = 1 + θ ^ 2 := by
    simpa [Nat.doubleFactorial] using
      TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal θ (curvedNormalVarNNReal θ) 1
  have hm3 := integral_sub_pow_odd_gaussianReal θ (curvedNormalVarNNReal θ) 1
  have hm4 : ∫ x, (x - θ) ^ 4 ∂gaussianReal θ (curvedNormalVarNNReal θ) =
      3 * (1 + θ ^ 2) ^ 2 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal θ (curvedNormalVarNNReal θ)
  have hm5 := integral_sub_pow_odd_gaussianReal θ (curvedNormalVarNNReal θ) 2
  have hm6 : ∫ x, (x - θ) ^ 6 ∂gaussianReal θ (curvedNormalVarNNReal θ) =
      15 * (1 + θ ^ 2) ^ 3 := by
    have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal θ
      (curvedNormalVarNNReal θ) 3
    have hdf : (2 * 3 - 1 : ℕ)‼ = 15 := by decide
    simpa only [Nat.reduceMul, hdf, Nat.cast_ofNat, coe_curvedNormalVarNNReal, mul_comm] using h
  have hm7 := integral_sub_pow_odd_gaussianReal θ (curvedNormalVarNNReal θ) 3
  have hm8 : ∫ x, (x - θ) ^ 8 ∂gaussianReal θ (curvedNormalVarNNReal θ) =
      105 * (1 + θ ^ 2) ^ 4 := by
    have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal θ
      (curvedNormalVarNNReal θ) 4
    have hdf : (2 * 4 - 1 : ℕ)‼ = 105 := by decide
    simpa only [Nat.reduceMul, hdf, Nat.cast_ofNat, coe_curvedNormalVarNNReal, mul_comm] using h
  rw [integral_const, probReal_univ, one_smul, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8]
  ring

/-! ### 4. Local Gaussian-envelope domination and regularity instantiation -/

private lemma memLp_two_mul_sqrt_curvedNormal {θ : ℝ} {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg : MemLp g 2 (densityMeasure volume curvedNormalDensity θ)) :
    MemLp (fun x ↦ √(curvedNormalDensity θ x) * g x) 2 volume := by
  have hdens_meas : AEMeasurable (curvedNormalDensity θ) volume := by
    rw [funext (curvedNormalDensity_eq_gaussianPDFReal θ)]
    exact (ProbabilityTheory.measurable_gaussianPDFReal _ _).aemeasurable
  have hg_lt := hg.eLpNorm_lt_top
  rw [densityMeasure_def] at hg_lt
  rw [memLp_iff]
  have h := TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity volume
    (curvedNormalDensity θ) hdens_meas hg_meas
  simpa only [smul_eq_mul] using h.trans_lt hg_lt

private lemma memLp_pointwiseJet_curvedNormal (θ : ℝ) {k : ℕ} (hk : k ≤ 2) :
    MemLp (pointwiseJet curvedNormalDensity k θ) 2 volume := by
  interval_cases k
  · have h0 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (densityMeasure volume curvedNormalDensity θ) := by
      rw [densityMeasure_curvedNormalDensity_eq_gaussianReal]; exact memLp_const 1
    refine (memLp_two_mul_sqrt_curvedNormal (by fun_prop) h0).ae_eq
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [pointwiseJet_zero, sqrtDensity_apply, mul_one]
  · let q : Polynomial ℝ := Polynomial.C (1 / 2) * curvedNormalScoreOnePoly θ
    have hq_lp := memLp_two_of_poly_curvedNormal θ q (fun _ ↦ rfl)
    refine (memLp_two_mul_sqrt_curvedNormal q.continuous.aestronglyMeasurable hq_lp).ae_eq
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [pointwiseJet_curvedNormal_one, sqrtDensity_apply]
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, eval_curvedNormalScoreOnePoly]
  · let q : Polynomial ℝ :=
      Polynomial.C (1 / 4) * curvedNormalScoreOnePoly θ ^ 2 +
        Polynomial.C (1 / 2) * curvedNormalScoreTwoPoly θ
    have hq_lp := memLp_two_of_poly_curvedNormal θ q (fun _ ↦ rfl)
    refine (memLp_two_mul_sqrt_curvedNormal q.continuous.aestronglyMeasurable hq_lp).ae_eq
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [pointwiseJet_curvedNormal_two, sqrtDensity_apply]
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, eval_curvedNormalScoreOnePoly, eval_curvedNormalScoreTwoPoly]

private lemma contDiff_sqrt_curvedNormalDensity (x : ℝ) :
    ContDiff ℝ ⊤ (fun t ↦ √(curvedNormalDensity t x)) := by
  rw [contDiff_iff_contDiffAt]; intro t
  exact (Real.contDiffAt_sqrt (curvedNormalDensity_pos t x).ne').comp t
    (contDiff_curvedNormalDensity x).contDiffAt

private lemma hasDerivAt_pointwiseJet_curvedNormal (k : ℕ) (u x : ℝ) :
    HasDerivAt (fun s ↦ pointwiseJet curvedNormalDensity k s x)
      (pointwiseJet curvedNormalDensity (k + 1) u x) u := by
  have hcd : ContDiff ℝ (k + 1 : ℕ) (fun t ↦ √(curvedNormalDensity t x)) :=
    (contDiff_sqrt_curvedNormalDensity x).of_le le_top
  simpa only [pointwiseJet_apply, iteratedDeriv_succ] using
    ((hcd.differentiable_iteratedDeriv' k) u).hasDerivAt

private lemma sqrtDensity_curvedNormal_le_ball {θ u : ℝ} (hu : u ∈ Metric.ball θ 1) (x : ℝ) :
    sqrtDensity curvedNormalDensity u x ≤
      Real.exp ((|θ| + 1) ^ 2 / 4) * Real.exp (-x ^ 2 / (8 * (1 + (|θ| + 1) ^ 2))) := by
  set R : ℝ := |θ| + 1
  set M : ℝ := 1 + R ^ 2
  have hdist : |u - θ| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
  have hu_abs : |u| ≤ R := by
    have htri := abs_add_le (u - θ) θ; rw [sub_add_cancel] at htri; linarith
  have hu_sq : u ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp hu_abs, abs_nonneg θ]
  have hinv : (√(2 * Real.pi * (1 + u ^ 2)))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    calc
      (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(2 * Real.pi * (1 + u ^ 2)) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi, sq_nonneg u])
  have hexp_arg : -(x - u) ^ 2 / (2 * (1 + u ^ 2)) ≤ R ^ 2 / 2 - x ^ 2 / (4 * M) := by
    have hxu : x ^ 2 / 2 - R ^ 2 ≤ (x - u) ^ 2 := by nlinarith [sq_nonneg (x - 2 * u), hu_sq]
    have hdiv1 : -(x - u) ^ 2 / (2 * (1 + u ^ 2)) ≤
        R ^ 2 / (2 * (1 + u ^ 2)) - x ^ 2 / (4 * (1 + u ^ 2)) := by
      have hstep : (-2 * (x - u) ^ 2) / (4 * (1 + u ^ 2)) ≤
          (2 * R ^ 2 - x ^ 2) / (4 * (1 + u ^ 2)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hB : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
      have hl : -(x - u) ^ 2 / (2 * (1 + u ^ 2)) = (-2 * (x - u) ^ 2) / (4 * (1 + u ^ 2)) := by
        field_simp; ring
      have hr : R ^ 2 / (2 * (1 + u ^ 2)) - x ^ 2 / (4 * (1 + u ^ 2)) =
          (2 * R ^ 2 - x ^ 2) / (4 * (1 + u ^ 2)) := by field_simp; ring
      linarith
    have hR_le : R ^ 2 / (2 * (1 + u ^ 2)) ≤ R ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) (by nlinarith [sq_nonneg u])
    have hx_le : x ^ 2 / (4 * M) ≤ x ^ 2 / (4 * (1 + u ^ 2)) :=
      div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by dsimp [M]; linarith [hu_sq])
    linarith
  rw [sqrtDensity_apply, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hdens : curvedNormalDensity u x ≤ Real.exp (R ^ 2 / 2 - x ^ 2 / (4 * M)) := by
    rw [curvedNormalDensity_apply]
    exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans
      (by rw [one_mul]; exact Real.exp_le_exp.mpr hexp_arg)
  refine hdens.trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; push_cast; dsimp only [R, M]
  have hM : (1 + (|θ| + 1) ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

private lemma abs_div_le_abs_of_one_le {a b : ℝ} (hb : 1 ≤ b) : |a / b| ≤ |a| := by
  rw [abs_div, abs_of_pos (by linarith : 0 < b)]
  exact div_le_self (abs_nonneg a) hb

private lemma abs_rawScore_curvedNormal_le_ball {θ u : ℝ} (hu : u ∈ Metric.ball θ 1) (x : ℝ) :
    |rawScore curvedNormalDensity 1 u x| ≤ 6 * (|θ| + 1) ^ 3 * (1 + x ^ 2) ∧
      |rawScore curvedNormalDensity 2 u x| ≤ 20 * (|θ| + 1) ^ 4 * (1 + x ^ 2) := by
  set R : ℝ := |θ| + 1
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg θ]
  have hdist : |u - θ| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hu
  have hu_abs : |u| ≤ R := by
    have htri := abs_add_le (u - θ) θ; rw [sub_add_cancel] at htri; linarith
  have hu_sq : u ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp hu_abs, abs_nonneg θ]
  have hB1 : 1 ≤ curvedNormalVar u := by rw [curvedNormalVar_def]; linarith [sq_nonneg u]
  have hB2 : 1 ≤ curvedNormalVar u ^ 2 := one_le_pow₀ hB1
  have hB3 : 1 ≤ curvedNormalVar u ^ 3 := one_le_pow₀ hB1
  have hx_abs : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x, abs_nonneg x]
  have hxu_abs : |x - u| ≤ 1 + R + x ^ 2 := by
    linarith [abs_sub_le x 0 u, show |x - 0| = |x| by simp, show |0 - u| = |u| by simp]
  have hxu_sq : (x - u) ^ 2 ≤ 2 * R ^ 2 + 2 * x ^ 2 := by nlinarith [sq_nonneg (x + u), hu_sq]
  constructor
  · rw [rawScore_curvedNormal_one]
    have htri1 := abs_add_le (-u / curvedNormalVar u + (x - u) / curvedNormalVar u)
      (u * (x - u) ^ 2 / curvedNormalVar u ^ 2)
    have htri2 := abs_add_le (-u / curvedNormalVar u) ((x - u) / curvedNormalVar u)
    have hs1 : |-u / curvedNormalVar u| ≤ R :=
      (abs_div_le_abs_of_one_le hB1).trans (by simpa [abs_neg] using hu_abs)
    have hs2 : |(x - u) / curvedNormalVar u| ≤ 1 + R + x ^ 2 :=
      (abs_div_le_abs_of_one_le hB1).trans hxu_abs
    have hs3 : |u * (x - u) ^ 2 / curvedNormalVar u ^ 2| ≤ R * (2 * R ^ 2 + 2 * x ^ 2) := by
      refine (abs_div_le_abs_of_one_le hB2).trans ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg (x - u))]
      exact mul_le_mul hu_abs hxu_sq (sq_nonneg _) (by positivity)
    have hR3 : R ≤ R ^ 3 := by nlinarith [sq_nonneg R]
    nlinarith [sq_nonneg x, sq_nonneg R]
  · rw [rawScore_curvedNormal_two]
    have hrew : -2 / curvedNormalVar u ^ 2 - 4 * u / curvedNormalVar u ^ 2 * (x - u) +
        (1 - 3 * u ^ 2) / curvedNormalVar u ^ 3 * (x - u) ^ 2 =
        (-2 / curvedNormalVar u ^ 2) + (-(4 * u * (x - u)) / curvedNormalVar u ^ 2) +
          ((1 - 3 * u ^ 2) * (x - u) ^ 2 / curvedNormalVar u ^ 3) := by ring
    rw [hrew]
    have htri1 := abs_add_le
      ((-2 / curvedNormalVar u ^ 2) + (-(4 * u * (x - u)) / curvedNormalVar u ^ 2))
      ((1 - 3 * u ^ 2) * (x - u) ^ 2 / curvedNormalVar u ^ 3)
    have htri2 := abs_add_le (-2 / curvedNormalVar u ^ 2)
      (-(4 * u * (x - u)) / curvedNormalVar u ^ 2)
    have ht1 : |-2 / curvedNormalVar u ^ 2| ≤ 2 :=
      (abs_div_le_abs_of_one_le hB2).trans (by norm_num)
    have ht2 : |-(4 * u * (x - u)) / curvedNormalVar u ^ 2| ≤ 4 * R * (1 + R + x ^ 2) := by
      refine (abs_div_le_abs_of_one_le hB2).trans ?_
      rw [abs_neg, abs_mul, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
      exact mul_le_mul (by linarith) hxu_abs (abs_nonneg _) (by positivity)
    have ht3 : |(1 - 3 * u ^ 2) * (x - u) ^ 2 / curvedNormalVar u ^ 3| ≤
        (1 + 3 * R ^ 2) * (2 * R ^ 2 + 2 * x ^ 2) := by
      refine (abs_div_le_abs_of_one_le hB3).trans ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg (x - u))]
      have hcoef : |1 - 3 * u ^ 2| ≤ 1 + 3 * R ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg u, hu_sq]
      exact mul_le_mul hcoef hxu_sq (sq_nonneg _) (by positivity)
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have hR4 : R ^ 2 ≤ R ^ 4 := by nlinarith [sq_nonneg R]
    nlinarith [sq_nonneg x]

private def jetEnvelopePoly (θ : ℝ) : Polynomial ℝ :=
  Polynomial.C (20 * (|θ| + 1) ^ 6 * Real.exp ((|θ| + 1) ^ 2 / 4)) * (1 + Polynomial.X ^ 2) ^ 2

private def jetEnvelopeBound (θ x : ℝ) : ℝ :=
  (jetEnvelopePoly θ).eval x * Real.exp (-x ^ 2 / (8 * (1 + (|θ| + 1) ^ 2)))

private lemma memLp_jetEnvelopeBound (θ : ℝ) : MemLp (jetEnvelopeBound θ) 2 volume := by
  let M : ℝ := 1 + (|θ| + 1) ^ 2
  let w : NNReal := ⟨2 * M, by positivity⟩
  have hw_coe : (w : ℝ) = 2 * M := rfl
  have hw : w ≠ 0 := by
    intro h0; have : (w : ℝ) = 0 := by simp [h0]
    linarith [hw_coe, show (0 : ℝ) < 2 * M by positivity]
  have hmeas : AEStronglyMeasurable (jetEnvelopeBound θ) volume :=
    ((jetEnvelopePoly θ).continuous.mul (by fun_prop)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine (TauCeti.integrable_eval_mul_gaussianEnvelope 0 (jetEnvelopePoly θ ^ 2) hw).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [jetEnvelopeBound]
  rw [hw_coe, sub_zero, Polynomial.eval_pow, mul_pow, ← Real.exp_nat_mul]
  congr 2; push_cast; dsimp only [M]
  have hM : (1 + (|θ| + 1) ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp; ring

private lemma norm_pointwiseJet_curvedNormal_le_jetEnvelopeBound {θ u : ℝ}
    (hu : u ∈ Metric.ball θ 1) {k : ℕ} (hk : k < 2) (x : ℝ) :
    ‖pointwiseJet curvedNormalDensity (k + 1) u x‖ ≤ jetEnvelopeBound θ x := by
  obtain ⟨hY1, hY2⟩ := abs_rawScore_curvedNormal_le_ball hu x
  have hsqrt := sqrtDensity_curvedNormal_le_ball hu x
  have hs_nonneg : 0 ≤ sqrtDensity curvedNormalDensity u x := by
    rw [sqrtDensity_apply]; positivity
  set R : ℝ := |θ| + 1
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg θ]
  have hR36 : R ^ 3 ≤ R ^ 6 := pow_le_pow_right₀ hR1 (by decide)
  have hR46 : R ^ 4 ≤ R ^ 6 := pow_le_pow_right₀ hR1 (by decide)
  have hx1 : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by nlinarith [sq_nonneg x]
  have heval : (jetEnvelopePoly θ).eval x =
      Real.exp (R ^ 2 / 4) * (20 * R ^ 6 * (1 + x ^ 2) ^ 2) := by
    simp only [jetEnvelopePoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, R]
    ring
  have hdom : ∀ A : ℝ, |A| ≤ 20 * R ^ 6 * (1 + x ^ 2) ^ 2 →
      ‖sqrtDensity curvedNormalDensity u x * A‖ ≤ jetEnvelopeBound θ x := by
    intro A hA
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs_nonneg, jetEnvelopeBound, heval]
    calc
      sqrtDensity curvedNormalDensity u x * |A|
        ≤ (Real.exp (R ^ 2 / 4) * Real.exp (-x ^ 2 / (8 * (1 + R ^ 2)))) *
            (20 * R ^ 6 * (1 + x ^ 2) ^ 2) :=
          mul_le_mul hsqrt hA (abs_nonneg A) (by positivity)
      _ = Real.exp (R ^ 2 / 4) * (20 * R ^ 6 * (1 + x ^ 2) ^ 2) *
            Real.exp (-x ^ 2 / (8 * (1 + R ^ 2))) := by ring
  interval_cases k
  · rw [pointwiseJet_curvedNormal_one]
    refine hdom _ ?_
    rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have hmul : R ^ 3 * (1 + x ^ 2) ≤ R ^ 6 * (1 + x ^ 2) ^ 2 :=
      mul_le_mul hR36 hx1 (by positivity) (by positivity)
    nlinarith [sq_nonneg x, hR1]
  · rw [pointwiseJet_curvedNormal_two]
    refine hdom _ ?_
    have htri := abs_add_le ((1 / 4 : ℝ) * rawScore curvedNormalDensity 1 u x ^ 2)
      ((1 / 2 : ℝ) * rawScore curvedNormalDensity 2 u x)
    have hsq1 : rawScore curvedNormalDensity 1 u x ^ 2 ≤ 36 * R ^ 6 * (1 + x ^ 2) ^ 2 := by
      calc
        rawScore curvedNormalDensity 1 u x ^ 2 = |rawScore curvedNormalDensity 1 u x| ^ 2 :=
          (sq_abs _).symm
        _ ≤ (6 * R ^ 3 * (1 + x ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hY1 2
        _ = 36 * R ^ 6 * (1 + x ^ 2) ^ 2 := by ring
    rw [abs_mul, abs_of_nonneg (sq_nonneg (rawScore curvedNormalDensity 1 u x)),
      show |(1 / 4 : ℝ)| = 1 / 4 by norm_num,
      abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at htri
    have hmul : R ^ 4 * (1 + x ^ 2) ≤ R ^ 6 * (1 + x ^ 2) ^ 2 :=
      mul_le_mul hR46 hx1 (by positivity) (by positivity)
    nlinarith [sq_nonneg x, hR1]

/-- The curved normal family $\mathcal{N}(\theta, 1 + \theta^2)$ satisfies all regularity
hypotheses `IsRegularStatisticalModel` up to order $N = 2$ at every parameter $\theta \in
\mathbb{R}$, including ambient $L^2(\mu)$ Fréchet differentiability of $\eta_0$ and $\eta_1$. -/
theorem isRegularStatisticalModel_curvedNormal (θ : ℝ) :
    IsRegularStatisticalModel volume curvedNormalDensity 2 θ where
  ae_pos := Filter.Eventually.of_forall fun x ↦ curvedNormalDensity_pos θ x
  aemeasurable_density := by
    rw [funext (curvedNormalDensity_eq_gaussianPDFReal θ)]
    exact (ProbabilityTheory.measurable_gaussianPDFReal _ _).aemeasurable
  integral_density := by
    simp_rw [curvedNormalDensity_eq_gaussianPDFReal]
    exact ProbabilityTheory.integral_gaussianPDFReal_eq_one θ (curvedNormalVarNNReal_ne_zero θ)
  contDiffAt_density := Filter.Eventually.of_forall fun x ↦
    (contDiff_curvedNormalDensity x).contDiffAt.of_le le_top
  memLp_jet k hk := memLp_pointwiseJet_curvedNormal θ hk
  hasDerivAt_jetLp k hk :=
    eventually_hasDerivAt_jetLp_of_dominated zero_lt_one
      (fun t _ ↦ memLp_pointwiseJet_curvedNormal t (by omega))
      (fun t _ ↦ memLp_pointwiseJet_curvedNormal t (by omega))
      (memLp_jetEnvelopeBound θ)
      (Filter.Eventually.of_forall fun x u hu ↦
        ⟨hasDerivAt_pointwiseJet_curvedNormal k u x,
          norm_pointwiseJet_curvedNormal_le_jetEnvelopeBound hu hk x⟩)
  memLp_rawScore k hk1 hk2 := by
    interval_cases k
    · exact memLp_two_of_poly_curvedNormal θ (curvedNormalScoreOnePoly θ)
        (fun x ↦ (eval_curvedNormalScoreOnePoly θ x).symm)
    · exact memLp_two_of_poly_curvedNormal θ (curvedNormalScoreTwoPoly θ)
        (fun x ↦ (eval_curvedNormalScoreTwoPoly θ x).symm)
  integral_deriv_density_eq_zero _ := by
    have hsmul : ∫ x, deriv (fun t ↦ curvedNormalDensity t x) θ ∂volume =
        ∫ x, rawScore curvedNormalDensity 1 θ x
          ∂(densityMeasure volume curvedNormalDensity θ) := by
      rw [densityMeasure_curvedNormalDensity_eq_gaussianReal,
        ProbabilityTheory.integral_gaussianReal_eq_integral_smul (curvedNormalVarNNReal_ne_zero θ)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [deriv_curvedNormalDensity_eq_mul_rawScore, curvedNormalDensity_eq_gaussianPDFReal,
        smul_eq_mul]
    rw [hsmul, integral_eq_of_centered_poly8 (c₀ := -θ / (1 + θ ^ 2)) (c₁ := 1 / (1 + θ ^ 2))
      (c₂ := θ / (1 + θ ^ 2) ^ 2) (c₃ := 0) (c₄ := 0) (c₅ := 0) (c₆ := 0) (c₇ := 0) (c₈ := 0)
      (fun x ↦ by rw [rawScore_curvedNormal_one, curvedNormalVar_def]; ring)]
    have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp; ring

private lemma integral_curvedNormalEstimator_mul_density (t : ℝ) :
    ∫ x, curvedNormalEstimator x * curvedNormalDensity t x ∂volume = t := by
  have h := ProbabilityTheory.integral_gaussianReal_eq_integral_smul
    (f := id) (μ := t) (curvedNormalVarNNReal_ne_zero t)
  simp only [id_eq, ProbabilityTheory.integral_id_gaussianReal, smul_eq_mul] at h
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans h.symm
  rw [curvedNormalEstimator_apply, curvedNormalDensity_eq_gaussianPDFReal, mul_comm]

/-- The identity estimator $T(x) = x$ satisfies `IsUnbiasedRegularEstimator` for the curved normal
family at every parameter $\theta \in \mathbb{R}$. -/
theorem isUnbiasedRegularEstimator_curvedNormal (θ : ℝ) :
    IsUnbiasedRegularEstimator volume curvedNormalDensity θ curvedNormalEstimator where
  memLp_two := by
    rw [densityMeasure_curvedNormalDensity_eq_gaussianReal, curvedNormalEstimator_def]
    exact ProbabilityTheory.memLp_id_gaussianReal 2
  eventually_unbiased := Filter.Eventually.of_forall integral_curvedNormalEstimator_mul_density
  hasDerivAt_integral := by
    have hderiv_int : ∫ x, curvedNormalEstimator x * deriv (fun t ↦ curvedNormalDensity t x) θ
        ∂volume = 1 := by
      have hsmul : ∫ x, curvedNormalEstimator x * deriv (fun t ↦ curvedNormalDensity t x) θ
          ∂volume = ∫ x, x * rawScore curvedNormalDensity 1 θ x
            ∂(densityMeasure volume curvedNormalDensity θ) := by
        rw [densityMeasure_curvedNormalDensity_eq_gaussianReal,
          ProbabilityTheory.integral_gaussianReal_eq_integral_smul
            (curvedNormalVarNNReal_ne_zero θ)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [curvedNormalEstimator_apply, deriv_curvedNormalDensity_eq_mul_rawScore,
          curvedNormalDensity_eq_gaussianPDFReal, smul_eq_mul]
        ring
      rw [hsmul, integral_eq_of_centered_poly8 (c₀ := -θ ^ 2 / (1 + θ ^ 2))
        (c₁ := 0) (c₂ := (1 + 2 * θ ^ 2) / (1 + θ ^ 2) ^ 2)
        (c₃ := θ / (1 + θ ^ 2) ^ 2) (c₄ := 0) (c₅ := 0) (c₆ := 0) (c₇ := 0) (c₈ := 0)
        (fun x ↦ by
          have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
          rw [rawScore_curvedNormal_one, curvedNormalVar_def]; field_simp; ring)]
      have hB : (1 + θ ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp; ring
    rw [funext integral_curvedNormalEstimator_mul_density, hderiv_int]
    exact hasDerivAt_id θ

/-- Variance of the unbiased estimator $T(x) = x$ under the curved normal law (`CRB.tex:961`):
$\mathrm{Var}_\theta[T] = 1 + \theta^2$. -/
theorem variance_curvedNormalEstimator (θ : ℝ) :
    Var[curvedNormalEstimator; densityMeasure volume curvedNormalDensity θ] = 1 + θ ^ 2 := by
  rw [densityMeasure_curvedNormalDensity_eq_gaussianReal, curvedNormalEstimator_def]
  exact ProbabilityTheory.variance_id_gaussianReal

end Papers.arxiv_2509_17886
