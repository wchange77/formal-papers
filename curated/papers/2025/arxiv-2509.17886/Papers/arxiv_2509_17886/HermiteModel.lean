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

public import Papers.arxiv_2509_17886.AugmentedNormal
public import Papers.arxiv_2509_17886.HermiteBasis

import PaperLib.Analysis.Calculus.FaaDiBrunoExt
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Hermite--Gaussian Tilted Statistical Model, Partition Function, and $L^2$ Jet Regularity

Construction and local regularity analysis of the one-parameter Hermite--Gaussian tilted density
family
$$f_\theta(x) = \frac{s_0(x)^2 \exp\bigl(2 a_1(\theta) H_1(x) + 2 a_2(\theta) H_2(x)\bigr)}
  {Z(\theta)}, \qquad a_1(\theta) = \theta, \quad a_2(\theta) = \theta + \frac{c}{2}\theta^2,$$
with respect to Lebesgue measure `volume` on $\mathbb{R}$, along with the cubic Hermite observable
$T(x) = H_3(x)$, closed-form partition function $Z(\theta)$ for $2 a_2(\theta) < 1 / 2$, base-point
derivatives $Z(0) = 1$, $Z'(0) = 0$, $Z''(0) = 12$, raw scores $Y_1(0)$ and $Y_2(0)$, and
second-order Fréchet-jet regularity (`IsRegularStatisticalModel`) at $\theta = 0$ for every
$c \in \mathbb{R}$, from Section 5, Example 2 of Sunder Ram
Krishnan, *Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective*
(`CRB.tex`, `arXiv:2509.17886`).

## Main declarations

- `Papers.arxiv_2509_17886.hermiteTiltA1`, `Papers.arxiv_2509_17886.hermiteTiltA2`,
  `Papers.arxiv_2509_17886.hermiteTiltUnnorm`, `Papers.arxiv_2509_17886.hermiteTiltPartFun`,
  `Papers.arxiv_2509_17886.hermiteTiltDensity`, `Papers.arxiv_2509_17886.hermiteCubicObs`.
- `Papers.arxiv_2509_17886.integrable_hermiteTiltUnnorm`,
  `Papers.arxiv_2509_17886.hermiteTiltPartFun_eq`,
  `Papers.arxiv_2509_17886.hermiteTiltPartFun_pos`,
  `Papers.arxiv_2509_17886.hermiteTiltPartFun_zero`,
  `Papers.arxiv_2509_17886.deriv_hermiteTiltPartFun_zero`,
  `Papers.arxiv_2509_17886.iteratedDeriv_two_hermiteTiltPartFun_zero`.
- `Papers.arxiv_2509_17886.rawScore_hermiteTilt_one_zero`,
  `Papers.arxiv_2509_17886.rawScore_hermiteTilt_two_zero`,
  `Papers.arxiv_2509_17886.rawScore_hermiteTilt_one_zero_sq`,
  `Papers.arxiv_2509_17886.isRegularStatisticalModel_hermiteTilt_zero`.

## Source correspondence

Source file: `CRB.tex` (`arXiv:2509.17886`):
- Section 5, `\label{ex:scalar-C1C2-gain}` (`CRB.tex:1079–1126`, `CRB.tex:1138`):
  tilted Gaussian density family $f_\theta$, convergence condition $2 a_2(\theta) < 1 / 2$,
  partition function $Z(\theta)$ and its base-point derivatives $Z(0) = 1$, $Z'(0) = 0$,
  $Z''(0) = 12$, score evaluations $Y_1(0) = 2(H_1 + H_2)$ and $Y_2(0) = 2c H_2 - 12$, Hermite
  expansion of $Y_1(0)^2$, cubic observable $T(X) = H_3(X)$, and second-order regularity at
  $\theta = 0$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17886

open MeasureTheory ProbabilityTheory Combinatorics Filter
open scoped InnerProductSpace Matrix Topology ENNReal NNReal Submodule Polynomial

/-! ### 1. Tilted Hermite--Gaussian family and closed-form partition function -/

/-- Linear Hermite tilting coefficient $a_1(\theta) = \theta$. -/
def hermiteTiltA1 (θ : ℝ) : ℝ := θ

theorem hermiteTiltA1_def : hermiteTiltA1 = fun θ ↦ θ := by rfl

@[simp, grind =] theorem hermiteTiltA1_apply (θ : ℝ) : hermiteTiltA1 θ = θ := by rfl

/-- Quadratic Hermite tilting coefficient $a_2(\theta) = \theta + \frac{c}{2}\theta^2$. -/
def hermiteTiltA2 (c θ : ℝ) : ℝ := θ + (c / 2) * θ ^ 2

theorem hermiteTiltA2_def (c : ℝ) : hermiteTiltA2 c = fun θ ↦ θ + (c / 2) * θ ^ 2 := by rfl

@[simp, grind =] theorem hermiteTiltA2_apply (c θ : ℝ) :
    hermiteTiltA2 c θ = θ + (c / 2) * θ ^ 2 := by rfl

/-- Unnormalized Hermite-tilted Gaussian density
$\varphi(x) \exp(2 a_1(\theta) H_1(x) + 2 a_2(\theta) H_2(x))$. -/
def hermiteTiltUnnorm (c θ x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x *
    Real.exp (2 * hermiteTiltA1 θ * hermiteProbPoly 1 x +
      2 * hermiteTiltA2 c θ * hermiteProbPoly 2 x)

theorem hermiteTiltUnnorm_def (c θ : ℝ) :
    hermiteTiltUnnorm c θ = fun x ↦ gaussianPDFReal 0 1 x *
      Real.exp (2 * hermiteTiltA1 θ * hermiteProbPoly 1 x +
        2 * hermiteTiltA2 c θ * hermiteProbPoly 2 x) := by rfl

@[simp, grind =] theorem hermiteTiltUnnorm_apply (c θ x : ℝ) :
    hermiteTiltUnnorm c θ x = gaussianPDFReal 0 1 x *
      Real.exp (2 * hermiteTiltA1 θ * hermiteProbPoly 1 x +
        2 * hermiteTiltA2 c θ * hermiteProbPoly 2 x) := by rfl

/-- Expression of `hermiteTiltUnnorm` via the square-root envelope $s_0(x)^2$. -/
theorem hermiteTiltUnnorm_eq_stdGaussianSqrt_sq (c θ x : ℝ) :
    hermiteTiltUnnorm c θ x = stdGaussianSqrt x ^ 2 *
      Real.exp (2 * hermiteTiltA1 θ * hermiteProbPoly 1 x +
        2 * hermiteTiltA2 c θ * hermiteProbPoly 2 x) := by
  rw [stdGaussianSqrt_sq, hermiteTiltUnnorm_apply]

/-- Partition function $Z(\theta) = \int_{\mathbb{R}} \mathrm{hermiteTiltUnnorm}(c, \theta, x)\,dx$.
-/
def hermiteTiltPartFun (c θ : ℝ) : ℝ := ∫ x, hermiteTiltUnnorm c θ x

theorem hermiteTiltPartFun_def (c θ : ℝ) :
    hermiteTiltPartFun c θ = ∫ x, hermiteTiltUnnorm c θ x := by rfl

/-- Normalized Hermite-tilted Gaussian density family
$f_\theta(x) = \mathrm{hermiteTiltUnnorm}(c, \theta, x) / Z(\theta)$. -/
def hermiteTiltDensity (c θ x : ℝ) : ℝ := hermiteTiltUnnorm c θ x / hermiteTiltPartFun c θ

theorem hermiteTiltDensity_def (c θ : ℝ) :
    hermiteTiltDensity c θ = fun x ↦ hermiteTiltUnnorm c θ x / hermiteTiltPartFun c θ := by rfl

@[simp, grind =] theorem hermiteTiltDensity_apply (c θ x : ℝ) :
    hermiteTiltDensity c θ x = hermiteTiltUnnorm c θ x / hermiteTiltPartFun c θ := by rfl

/-- The cubic Hermite observable $T(x) = H_3(x)$. -/
def hermiteCubicObs (x : ℝ) : ℝ := hermiteProbPoly 3 x

theorem hermiteCubicObs_def : hermiteCubicObs = hermiteProbPoly 3 := by rfl

@[simp, grind =] theorem hermiteCubicObs_apply (x : ℝ) :
    hermiteCubicObs x = hermiteProbPoly 3 x := by rfl

private def hermiteTiltClosedPart (c θ : ℝ) : ℝ :=
  (√(1 - 4 * hermiteTiltA2 c θ))⁻¹ *
    Real.exp (2 * hermiteTiltA1 θ ^ 2 / (1 - 4 * hermiteTiltA2 c θ) - 2 * hermiteTiltA2 c θ)

private theorem hermiteTiltUnnorm_eq_closedPart_mul_gaussianPDFReal {c θ : ℝ}
    (hθ : 2 * hermiteTiltA2 c θ < 1 / 2) (x : ℝ) :
    hermiteTiltUnnorm c θ x = hermiteTiltClosedPart c θ *
      gaussianPDFReal (2 * hermiteTiltA1 θ / (1 - 4 * hermiteTiltA2 c θ))
        ⟨1 / (1 - 4 * hermiteTiltA2 c θ), (div_pos one_pos (by linarith :
          0 < 1 - 4 * hermiteTiltA2 c θ)).le⟩ x := by
  let v : ℝ≥0 := ⟨1 / (1 - 4 * hermiteTiltA2 c θ),
    (div_pos one_pos (by linarith : 0 < 1 - 4 * hermiteTiltA2 c θ)).le⟩
  have hv_coe : (v : ℝ) = 1 / (1 - 4 * hermiteTiltA2 c θ) := rfl
  change hermiteTiltUnnorm c θ x =
    hermiteTiltClosedPart c θ *
      gaussianPDFReal (2 * hermiteTiltA1 θ / (1 - 4 * hermiteTiltA2 c θ)) v x
  dsimp only [hermiteTiltUnnorm, hermiteTiltClosedPart]
  rw [gaussianPDFReal_def, gaussianPDFReal_def, hv_coe]
  simp only [sub_zero, NNReal.coe_one, mul_one, hermiteProbPoly_one, hermiteProbPoly_two]
  set β : ℝ := 1 - 4 * hermiteTiltA2 c θ with hβ_def
  have hβ : 0 < β := by linarith
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsqrt_β : √β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hsqrt_2pi : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi).ne'
  have hpref : (√β)⁻¹ * (√(2 * Real.pi * (1 / β)))⁻¹ = (√(2 * Real.pi))⁻¹ := by
    rw [show 2 * Real.pi * (1 / β) = (2 * Real.pi) / β by ring, Real.sqrt_div h2pi.le]; field_simp
  have hexp : (2 * hermiteTiltA1 θ ^ 2 / β - 2 * hermiteTiltA2 c θ) +
        (-(x - 2 * hermiteTiltA1 θ / β) ^ 2 / (2 * (1 / β))) =
      -x ^ 2 / 2 + (2 * hermiteTiltA1 θ * x + 2 * hermiteTiltA2 c θ * (x ^ 2 - 1)) := by
    have hβ_ne : β ≠ 0 := hβ.ne'
    rw [show hermiteTiltA2 c θ = (1 - β) / 4 by rw [hβ_def]; ring]; field_simp; ring
  calc
    (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
        Real.exp (2 * hermiteTiltA1 θ * x + 2 * hermiteTiltA2 c θ * (x ^ 2 - 1))
      = ((√β)⁻¹ * (√(2 * Real.pi * (1 / β)))⁻¹) *
          Real.exp ((2 * hermiteTiltA1 θ ^ 2 / β - 2 * hermiteTiltA2 c θ) +
            (-(x - 2 * hermiteTiltA1 θ / β) ^ 2 / (2 * (1 / β)))) := by
          rw [mul_assoc, ← Real.exp_add, hpref, hexp]
    _ = (√β)⁻¹ * Real.exp (2 * hermiteTiltA1 θ ^ 2 / β - 2 * hermiteTiltA2 c θ) *
          ((√(2 * Real.pi * (1 / β)))⁻¹ *
            Real.exp (-(x - 2 * hermiteTiltA1 θ / β) ^ 2 / (2 * (1 / β)))) := by
          rw [Real.exp_add]; ring

/-- Whenever $2 a_2(\theta) < 1 / 2$, the unnormalized Hermite-tilted density is Lebesgue
integrable. -/
theorem integrable_hermiteTiltUnnorm {c θ : ℝ} (hθ : 2 * hermiteTiltA2 c θ < 1 / 2) :
    Integrable (hermiteTiltUnnorm c θ) volume := by
  rw [funext (hermiteTiltUnnorm_eq_closedPart_mul_gaussianPDFReal hθ)]
  exact (integrable_gaussianPDFReal _ _).const_mul _

/-- Exact closed form of the partition function $Z(\theta)$ on the convergence domain
$2 a_2(\theta) < 1 / 2$:
$Z(\theta) = (1 - 4 a_2(\theta))^{-1/2} \exp\!\bigl(\frac{2 a_1(\theta)^2}{1 - 4 a_2(\theta)} -
2 a_2(\theta)\bigr)$. -/
theorem hermiteTiltPartFun_eq {c θ : ℝ} (hθ : 2 * hermiteTiltA2 c θ < 1 / 2) :
    hermiteTiltPartFun c θ =
      (√(1 - 4 * hermiteTiltA2 c θ))⁻¹ *
        Real.exp (2 * hermiteTiltA1 θ ^ 2 / (1 - 4 * hermiteTiltA2 c θ) -
          2 * hermiteTiltA2 c θ) := by
  have hβ : 0 < 1 - 4 * hermiteTiltA2 c θ := by linarith
  let v : ℝ≥0 := ⟨1 / (1 - 4 * hermiteTiltA2 c θ), (div_pos one_pos hβ).le⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (div_pos one_pos hβ).ne'
  rw [hermiteTiltPartFun_def, funext (hermiteTiltUnnorm_eq_closedPart_mul_gaussianPDFReal hθ),
    integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one]
  rfl

/-- Strict positivity of the partition function $Z(\theta) > 0$ when $2 a_2(\theta) < 1 / 2$. -/
theorem hermiteTiltPartFun_pos {c θ : ℝ} (hθ : 2 * hermiteTiltA2 c θ < 1 / 2) :
    0 < hermiteTiltPartFun c θ := by
  have hβ : 0 < 1 - 4 * hermiteTiltA2 c θ := by linarith
  rw [hermiteTiltPartFun_eq hθ]; positivity

/-! ### 2. Log-partition derivatives, phase calculus, and raw scores at $\theta = 0$ -/

private def hermiteTiltLogPart (c t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (1 - 4 * hermiteTiltA2 c t) +
    2 * hermiteTiltA1 t ^ 2 / (1 - 4 * hermiteTiltA2 c t) - 2 * hermiteTiltA2 c t

private def hermiteTiltLogPartDeriv (c t : ℝ) : ℝ :=
  2 * (1 + c * t) / (1 - 4 * hermiteTiltA2 c t) +
    (4 * t * (1 - 4 * hermiteTiltA2 c t) + 8 * t ^ 2 * (1 + c * t)) /
      (1 - 4 * hermiteTiltA2 c t) ^ 2 -
    2 * (1 + c * t)

private theorem isOpen_hermiteTiltDomain (c : ℝ) :
    IsOpen {t : ℝ | 2 * hermiteTiltA2 c t < 1 / 2} :=
  isOpen_lt (by rw [hermiteTiltA2_def]; fun_prop) continuous_const

private theorem hermiteTiltDomain_mem_nhds {c t : ℝ} (ht : 2 * hermiteTiltA2 c t < 1 / 2) :
    {u : ℝ | 2 * hermiteTiltA2 c u < 1 / 2} ∈ 𝓝 t :=
  (isOpen_hermiteTiltDomain c).mem_nhds ht

private theorem hermiteTiltDomain_mem_nhds_zero (c : ℝ) :
    {t : ℝ | 2 * hermiteTiltA2 c t < 1 / 2} ∈ 𝓝 (0 : ℝ) :=
  hermiteTiltDomain_mem_nhds (by simp)

private theorem exp_hermiteTiltLogPart_eq {c t : ℝ} (ht : 2 * hermiteTiltA2 c t < 1 / 2) :
    Real.exp (hermiteTiltLogPart c t) = hermiteTiltPartFun c t := by
  have hβ : 0 < 1 - 4 * hermiteTiltA2 c t := by linarith
  rw [hermiteTiltPartFun_eq ht, hermiteTiltLogPart,
    show -(1 / 2 : ℝ) * Real.log (1 - 4 * hermiteTiltA2 c t) +
        2 * hermiteTiltA1 t ^ 2 / (1 - 4 * hermiteTiltA2 c t) - 2 * hermiteTiltA2 c t =
      (-(1 / 2 : ℝ) * Real.log (1 - 4 * hermiteTiltA2 c t)) +
        (2 * hermiteTiltA1 t ^ 2 / (1 - 4 * hermiteTiltA2 c t) - 2 * hermiteTiltA2 c t) by ring,
    Real.exp_add]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hβ, ← Real.exp_neg]; congr 1; ring

private theorem hasDerivAt_hermiteTiltA2 (c t : ℝ) :
    HasDerivAt (hermiteTiltA2 c) (1 + c * t) t := by
  rw [hermiteTiltA2_def]
  convert (hasDerivAt_id' t).fun_add (((hasDerivAt_id' t).fun_pow 2).const_mul (c / 2)) using 1
  ring

private theorem hasDerivAt_hermiteTiltLogPart {c t : ℝ} (ht : 2 * hermiteTiltA2 c t < 1 / 2) :
    HasDerivAt (hermiteTiltLogPart c) (hermiteTiltLogPartDeriv c t) t := by
  have hβ : 0 < 1 - 4 * hermiteTiltA2 c t := by linarith
  have hβ_ne : 1 - 4 * hermiteTiltA2 c t ≠ 0 := hβ.ne'
  have hd_β : HasDerivAt (fun u ↦ 1 - 4 * hermiteTiltA2 c u) (-4 * (1 + c * t)) t := by
    convert ((hasDerivAt_hermiteTiltA2 c t).const_mul 4).const_sub 1 using 1; ring
  have hd_term1 : HasDerivAt (fun u ↦ -(1 / 2 : ℝ) * Real.log (1 - 4 * hermiteTiltA2 c u))
      (2 * (1 + c * t) / (1 - 4 * hermiteTiltA2 c t)) t := by
    convert (hd_β.log hβ_ne).const_mul (-(1 / 2 : ℝ)) using 1; field_simp; ring
  have hd_num : HasDerivAt (fun u ↦ 2 * hermiteTiltA1 u ^ 2) (4 * t) t := by
    simp only [hermiteTiltA1_apply]
    convert ((hasDerivAt_id' t).fun_pow 2).const_mul 2 using 1; ring
  have hd_term2 : HasDerivAt (fun u ↦ 2 * hermiteTiltA1 u ^ 2 / (1 - 4 * hermiteTiltA2 c u))
      ((4 * t * (1 - 4 * hermiteTiltA2 c t) + 8 * t ^ 2 * (1 + c * t)) /
        (1 - 4 * hermiteTiltA2 c t) ^ 2) t := by
    convert hd_num.fun_div hd_β hβ_ne using 1; simp only [hermiteTiltA1_apply]; ring
  unfold hermiteTiltLogPart hermiteTiltLogPartDeriv
  exact (hd_term1.fun_add hd_term2).fun_sub ((hasDerivAt_hermiteTiltA2 c t).const_mul 2)

private theorem hasDerivAt_hermiteTiltLogPartDeriv_zero (c : ℝ) :
    HasDerivAt (hermiteTiltLogPartDeriv c) 12 0 := by
  have hd_β : HasDerivAt (fun u ↦ 1 - 4 * hermiteTiltA2 c u) (-4) 0 := by
    simpa using ((hasDerivAt_hermiteTiltA2 c 0).const_mul 4).const_sub 1
  have hβ0 : 1 - 4 * hermiteTiltA2 c 0 = 1 := by simp
  have hβ0_ne : 1 - 4 * hermiteTiltA2 c 0 ≠ 0 := by rw [hβ0]; exact one_ne_zero
  have hd_1cu : HasDerivAt (fun u ↦ 1 + c * u) c 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul c).const_add 1 using 1; ring
  have hd_lin : HasDerivAt (fun u ↦ 2 * (1 + c * u)) (2 * c) 0 := hd_1cu.const_mul 2
  have hd_t1 : HasDerivAt (fun u ↦ 2 * (1 + c * u) / (1 - 4 * hermiteTiltA2 c u))
      (2 * c + 8) 0 := by convert hd_lin.fun_div hd_β hβ0_ne using 1; rw [hβ0]; ring
  have hp1 : HasDerivAt (fun u ↦ 4 * u * (1 - 4 * hermiteTiltA2 c u)) 4 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul 4).fun_mul hd_β using 1; rw [hβ0]; ring
  have hsq : HasDerivAt (fun u : ℝ ↦ 8 * u ^ 2) 0 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_mul 8 using 1; norm_num
  have hp2 : HasDerivAt (fun u ↦ 8 * u ^ 2 * (1 + c * u)) 0 0 := by
    convert hsq.fun_mul hd_1cu using 1; norm_num
  have hd_num2 : HasDerivAt
      (fun u ↦ 4 * u * (1 - 4 * hermiteTiltA2 c u) + 8 * u ^ 2 * (1 + c * u)) 4 0 := by
    convert hp1.fun_add hp2 using 1; ring
  have hd_den2 : HasDerivAt (fun u ↦ (1 - 4 * hermiteTiltA2 c u) ^ 2) (-8) 0 := by
    convert hd_β.fun_pow 2 using 1; rw [hβ0]; ring
  have hd_t2 : HasDerivAt
      (fun u ↦ (4 * u * (1 - 4 * hermiteTiltA2 c u) + 8 * u ^ 2 * (1 + c * u)) /
        (1 - 4 * hermiteTiltA2 c u) ^ 2) 4 0 := by
    convert hd_num2.fun_div hd_den2 (pow_ne_zero 2 hβ0_ne) using 1; rw [hβ0]; norm_num
  unfold hermiteTiltLogPartDeriv
  convert (hd_t1.fun_add hd_t2).fun_sub hd_lin using 1; ring

private theorem contDiffAt_hermiteTiltLogPart {c t : ℝ} (ht : 2 * hermiteTiltA2 c t < 1 / 2)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (hermiteTiltLogPart c) t := by
  have hβ_ne : 1 - 4 * hermiteTiltA2 c t ≠ 0 := (by linarith : 0 < 1 - 4 * hermiteTiltA2 c t).ne'
  have ha2 : ContDiffAt ℝ n (hermiteTiltA2 c) t := by
    rw [hermiteTiltA2_def]; exact contDiffAt_id.add (contDiffAt_const.mul (contDiffAt_id.pow 2))
  have hβ : ContDiffAt ℝ n (fun u ↦ 1 - 4 * hermiteTiltA2 c u) t :=
    contDiffAt_const.sub (contDiffAt_const.mul ha2)
  unfold hermiteTiltLogPart
  exact ((contDiffAt_const.mul (hβ.log hβ_ne)).add
    ((contDiffAt_const.mul (contDiffAt_id.pow 2)).div hβ hβ_ne)).sub (contDiffAt_const.mul ha2)

private theorem contDiffAt_hermiteTiltLogPartDeriv {c t : ℝ} (ht : 2 * hermiteTiltA2 c t < 1 / 2)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (hermiteTiltLogPartDeriv c) t := by
  have hβ_ne : 1 - 4 * hermiteTiltA2 c t ≠ 0 := (by linarith : 0 < 1 - 4 * hermiteTiltA2 c t).ne'
  have ha2 : ContDiffAt ℝ n (hermiteTiltA2 c) t := by
    rw [hermiteTiltA2_def]; exact contDiffAt_id.add (contDiffAt_const.mul (contDiffAt_id.pow 2))
  have hβ : ContDiffAt ℝ n (fun u ↦ 1 - 4 * hermiteTiltA2 c u) t :=
    contDiffAt_const.sub (contDiffAt_const.mul ha2)
  have hlin : ContDiffAt ℝ n (fun u ↦ 1 + c * u) t :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hnum2 : ContDiffAt ℝ n
      (fun u ↦ 4 * u * (1 - 4 * hermiteTiltA2 c u) + 8 * u ^ 2 * (1 + c * u)) t :=
    ((contDiffAt_const.mul contDiffAt_id).mul hβ).add
      ((contDiffAt_const.mul (contDiffAt_id.pow 2)).mul hlin)
  unfold hermiteTiltLogPartDeriv
  exact (((contDiffAt_const.mul hlin).div hβ hβ_ne).add
    (hnum2.div (hβ.pow 2) (pow_ne_zero 2 hβ_ne))).sub (contDiffAt_const.mul hlin)

/-- First derivative of $a_1$ at $\theta = 0$: $a_1'(0) = 1$. -/
@[simp] theorem deriv_hermiteTiltA1_zero : deriv hermiteTiltA1 0 = 1 := by
  rw [hermiteTiltA1_def]; exact (hasDerivAt_id' (0 : ℝ)).deriv

/-- First derivative of $a_2$ at $\theta = 0$: $a_2'(0) = 1$. -/
@[simp] theorem deriv_hermiteTiltA2_zero (c : ℝ) : deriv (hermiteTiltA2 c) 0 = 1 := by
  simpa using (hasDerivAt_hermiteTiltA2 c 0).deriv

/-- Second derivative of $a_2$ at $\theta = 0$: $a_2''(0) = c$. -/
@[simp] theorem iteratedDeriv_two_hermiteTiltA2_zero (c : ℝ) :
    iteratedDeriv 2 (hermiteTiltA2 c) 0 = c := by
  have hd_eq : deriv (hermiteTiltA2 c) = fun t ↦ 1 + c * t :=
    funext fun t ↦ (hasDerivAt_hermiteTiltA2 c t).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd_eq]
  have hd : HasDerivAt (fun t ↦ 1 + c * t) c 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul c).const_add 1 using 1; ring
  exact hd.deriv

/-- Normalization at the base point $\theta = 0$: $Z(0) = 1$. -/
@[simp, grind =] theorem hermiteTiltPartFun_zero (c : ℝ) : hermiteTiltPartFun c 0 = 1 := by
  rw [← exp_hermiteTiltLogPart_eq (by simp : 2 * hermiteTiltA2 c 0 < 1 / 2), hermiteTiltLogPart]
  simp

/-- Vanishing first derivative of the partition function at $\theta = 0$: $Z'(0) = 0$. -/
theorem deriv_hermiteTiltPartFun_zero (c : ℝ) : deriv (hermiteTiltPartFun c) 0 = 0 := by
  have hev : hermiteTiltPartFun c =ᶠ[𝓝 0] fun t ↦ Real.exp (hermiteTiltLogPart c t) := by
    filter_upwards [hermiteTiltDomain_mem_nhds_zero c] with t ht
    exact (exp_hermiteTiltLogPart_eq ht).symm
  have hd := (hasDerivAt_hermiteTiltLogPart (by simp : 2 * hermiteTiltA2 c 0 < 1 / 2)).exp
  rw [(hd.congr_of_eventuallyEq hev).deriv]
  simp [hermiteTiltLogPart, hermiteTiltLogPartDeriv]

/-- Second derivative of the partition function at $\theta = 0$: $Z''(0) = 12$. -/
theorem iteratedDeriv_two_hermiteTiltPartFun_zero (c : ℝ) :
    iteratedDeriv 2 (hermiteTiltPartFun c) 0 = 12 := by
  have hev_deriv : deriv (hermiteTiltPartFun c) =ᶠ[𝓝 0]
      fun t ↦ Real.exp (hermiteTiltLogPart c t) * hermiteTiltLogPartDeriv c t := by
    filter_upwards [hermiteTiltDomain_mem_nhds_zero c] with t ht
    have hlocal : hermiteTiltPartFun c =ᶠ[𝓝 t] fun u ↦ Real.exp (hermiteTiltLogPart c u) := by
      filter_upwards [hermiteTiltDomain_mem_nhds ht] with u hu
      exact (exp_hermiteTiltLogPart_eq hu).symm
    exact (((hasDerivAt_hermiteTiltLogPart ht).exp).congr_of_eventuallyEq hlocal).deriv
  have hd_prod : HasDerivAt
      (fun t ↦ Real.exp (hermiteTiltLogPart c t) * hermiteTiltLogPartDeriv c t) 12 0 := by
    convert ((hasDerivAt_hermiteTiltLogPart (by simp : 2 * hermiteTiltA2 c 0 < 1 / 2)).exp).fun_mul
      (hasDerivAt_hermiteTiltLogPartDeriv_zero c) using 1
    simp [hermiteTiltLogPart, hermiteTiltLogPartDeriv]
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hd_prod.congr_of_eventuallyEq hev_deriv).deriv]

/-- At $\theta = 0$, the normalized Hermite-tilted density coincides with the standard Gaussian
density $\varphi(x)$. -/
theorem hermiteTiltDensity_zero (c x : ℝ) :
    hermiteTiltDensity c 0 x = gaussianPDFReal 0 1 x := by
  simp [hermiteTiltDensity_apply, hermiteTiltUnnorm_apply]

/-- At $\theta = 0$, `sqrtDensity (hermiteTiltDensity c) 0` equals `stdGaussianSqrt`. -/
theorem sqrtDensity_hermiteTilt_zero (c x : ℝ) :
    sqrtDensity (hermiteTiltDensity c) 0 x = stdGaussianSqrt x := by
  rw [sqrtDensity_apply, hermiteTiltDensity_zero, stdGaussianSqrt_apply]

private def hermiteSqrtPhase (c t x : ℝ) : ℝ :=
  hermiteTiltA1 t * hermiteProbPoly 1 x + hermiteTiltA2 c t * hermiteProbPoly 2 x -
    (1 / 2 : ℝ) * hermiteTiltLogPart c t

private def hermiteSqrtPhaseDeriv1 (c t x : ℝ) : ℝ :=
  hermiteProbPoly 1 x + (1 + c * t) * hermiteProbPoly 2 x -
    (1 / 2 : ℝ) * hermiteTiltLogPartDeriv c t

private def hermiteSqrtPhaseDeriv2 (c t x : ℝ) : ℝ :=
  c * hermiteProbPoly 2 x - (1 / 2 : ℝ) * deriv (hermiteTiltLogPartDeriv c) t

private theorem hermiteTiltDensity_eq_on_domain {c t : ℝ} (ht : 2 * hermiteTiltA2 c t < 1 / 2)
    (x : ℝ) : hermiteTiltDensity c t x =
      gaussianPDFReal 0 1 x * Real.exp (2 * hermiteSqrtPhase c t x) := by
  rw [hermiteTiltDensity_apply, hermiteTiltUnnorm_apply, ← exp_hermiteTiltLogPart_eq ht,
    mul_div_assoc, ← Real.exp_sub]
  congr 2; unfold hermiteSqrtPhase; ring

private theorem hasDerivAt_hermiteSqrtPhase {c u : ℝ} (hu : 2 * hermiteTiltA2 c u < 1 / 2)
    (x : ℝ) : HasDerivAt (fun s ↦ hermiteSqrtPhase c s x) (hermiteSqrtPhaseDeriv1 c u x) u := by
  have hd1 : HasDerivAt (fun s ↦ hermiteTiltA1 s * hermiteProbPoly 1 x)
      (hermiteProbPoly 1 x) u := by
    simp only [hermiteTiltA1_apply]
    convert (hasDerivAt_id' u).mul_const (hermiteProbPoly 1 x) using 1; ring
  unfold hermiteSqrtPhase hermiteSqrtPhaseDeriv1
  exact (hd1.fun_add ((hasDerivAt_hermiteTiltA2 c u).mul_const (hermiteProbPoly 2 x))).fun_sub
    ((hasDerivAt_hermiteTiltLogPart hu).const_mul (1 / 2 : ℝ))

private theorem hasDerivAt_hermiteSqrtPhaseDeriv1 {c u : ℝ} (hu : 2 * hermiteTiltA2 c u < 1 / 2)
    (x : ℝ) :
    HasDerivAt (fun s ↦ hermiteSqrtPhaseDeriv1 c s x) (hermiteSqrtPhaseDeriv2 c u x) u := by
  have hd_lin : HasDerivAt (fun s ↦ 1 + c * s) c u := by
    convert ((hasDerivAt_id' u).const_mul c).const_add 1 using 1; ring
  have hd_log : HasDerivAt (hermiteTiltLogPartDeriv c)
      (deriv (hermiteTiltLogPartDeriv c) u) u :=
    ((contDiffAt_hermiteTiltLogPartDeriv hu (n := (1 : ℕ))).differentiableAt
      (by decide)).hasDerivAt
  unfold hermiteSqrtPhaseDeriv1 hermiteSqrtPhaseDeriv2
  convert ((hasDerivAt_const u (hermiteProbPoly 1 x)).fun_add
    (hd_lin.mul_const (hermiteProbPoly 2 x))).fun_sub (hd_log.const_mul (1 / 2 : ℝ)) using 1
  ring

private theorem log_hermiteTiltDensity_eventuallyEq_zero (c x : ℝ) :
    (fun t ↦ Real.log (hermiteTiltDensity c t x)) =ᶠ[𝓝 0]
      fun t ↦ Real.log (gaussianPDFReal 0 1 x) + 2 * hermiteSqrtPhase c t x := by
  filter_upwards [hermiteTiltDomain_mem_nhds_zero c] with t ht
  have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  rw [hermiteTiltDensity_eq_on_domain ht x, Real.log_mul hφ.ne' (Real.exp_pos _).ne',
    Real.log_exp]

/-- First raw score at $\theta = 0$: $Y_1(0) = 2(H_1(x) + H_2(x))$. -/
theorem rawScore_hermiteTilt_one_zero (c x : ℝ) :
    rawScore (hermiteTiltDensity c) 1 0 x = 2 * (hermiteProbPoly 1 x + hermiteProbPoly 2 x) := by
  have h0 : 2 * hermiteTiltA2 c 0 < 1 / 2 := by simp
  have hd : HasDerivAt (fun t ↦ Real.log (gaussianPDFReal 0 1 x) + 2 * hermiteSqrtPhase c t x)
      (2 * (hermiteProbPoly 1 x + hermiteProbPoly 2 x)) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (Real.log (gaussianPDFReal 0 1 x))).fun_add
      ((hasDerivAt_hermiteSqrtPhase h0 x).const_mul 2) using 1
    simp only [hermiteSqrtPhaseDeriv1, hermiteTiltLogPartDeriv, hermiteTiltA2_apply]; ring
  rw [rawScore_apply, iteratedDeriv_one,
    (hd.congr_of_eventuallyEq (log_hermiteTiltDensity_eventuallyEq_zero c x)).deriv]

/-- Second raw score at $\theta = 0$: $Y_2(0) = 2 c H_2(x) - 12$. -/
theorem rawScore_hermiteTilt_two_zero (c x : ℝ) :
    rawScore (hermiteTiltDensity c) 2 0 x = 2 * c * hermiteProbPoly 2 x - 12 := by
  let g : ℝ → ℝ := fun t ↦ Real.log (gaussianPDFReal 0 1 x) + 2 * hermiteSqrtPhase c t x
  have hev_g : deriv g =ᶠ[𝓝 0] fun t ↦ 2 * hermiteSqrtPhaseDeriv1 c t x := by
    filter_upwards [hermiteTiltDomain_mem_nhds_zero c] with t ht
    have hdg : HasDerivAt g (2 * hermiteSqrtPhaseDeriv1 c t x) t := by
      unfold g
      simpa using (hasDerivAt_const t (Real.log (gaussianPDFReal 0 1 x))).fun_add
        ((hasDerivAt_hermiteSqrtPhase ht x).const_mul 2)
    exact hdg.deriv
  have hd2 : HasDerivAt (fun t ↦ 2 * hermiteSqrtPhaseDeriv1 c t x)
      (2 * c * hermiteProbPoly 2 x - 12) 0 := by
    convert (hasDerivAt_hermiteSqrtPhaseDeriv1 (by simp : 2 * hermiteTiltA2 c 0 < 1 / 2)
      x).const_mul 2 using 1
    simp only [hermiteSqrtPhaseDeriv2, (hasDerivAt_hermiteTiltLogPartDeriv_zero c).deriv]; ring
  rw [rawScore_apply, (log_hermiteTiltDensity_eventuallyEq_zero c x).iteratedDeriv_eq 2,
    iteratedDeriv_succ, iteratedDeriv_one, (hd2.congr_of_eventuallyEq hev_g).deriv]

/-- Hermite polynomial expansion of $Y_1(0)^2$:
$Y_1(0)^2 = 4(H_4(x) + 2 H_3(x) + 5 H_2(x) + 4 H_1(x) + 3 H_0(x))$. -/
theorem rawScore_hermiteTilt_one_zero_sq (c x : ℝ) :
    rawScore (hermiteTiltDensity c) 1 0 x ^ 2 =
      4 * (hermiteProbPoly 4 x + 2 * hermiteProbPoly 3 x + 5 * hermiteProbPoly 2 x +
        4 * hermiteProbPoly 1 x + 3 * hermiteProbPoly 0 x) := by
  rw [rawScore_hermiteTilt_one_zero, mul_pow, hermiteProbPoly_one_add_two_sq]; ring

private theorem contDiffAt_hermiteTiltDensity_zero (c x : ℝ) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun t ↦ hermiteTiltDensity c t x) 0 := by
  have ha1 : ContDiffAt ℝ n (fun t ↦ hermiteTiltA1 t * hermiteProbPoly 1 x) 0 :=
    contDiffAt_id.mul contDiffAt_const
  have ha2 : ContDiffAt ℝ n (fun t ↦ hermiteTiltA2 c t * hermiteProbPoly 2 x) 0 := by
    have h2 : ContDiffAt ℝ n (hermiteTiltA2 c) 0 := by
      rw [hermiteTiltA2_def]; exact contDiffAt_id.add (contDiffAt_const.mul (contDiffAt_id.pow 2))
    exact h2.mul contDiffAt_const
  have hphase : ContDiffAt ℝ n (fun t ↦ 2 * hermiteSqrtPhase c t x) 0 :=
    contDiffAt_const.mul ((ha1.add ha2).sub
      (contDiffAt_const.mul (contDiffAt_hermiteTiltLogPart (by simp))))
  refine ((contDiffAt_const (c := gaussianPDFReal 0 1 x)).mul hphase.exp).congr_of_eventuallyEq ?_
  filter_upwards [hermiteTiltDomain_mem_nhds_zero c] with t ht
  exact hermiteTiltDensity_eq_on_domain ht x

/-! ### 3. Dominated $L^2(\mathrm{volume})$ Fréchet-jet differentiation and regularity -/

private theorem sqrt_hermiteTiltDensity_eq {c t : ℝ} (ht : 2 * hermiteTiltA2 c t < 1 / 2)
    (x : ℝ) : √(hermiteTiltDensity c t x) =
      stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c t x) := by
  have hexp_sq : Real.exp (hermiteSqrtPhase c t x) * Real.exp (hermiteSqrtPhase c t x) =
      Real.exp (2 * hermiteSqrtPhase c t x) := by rw [← Real.exp_add]; congr 1; ring
  rw [hermiteTiltDensity_eq_on_domain ht x, Real.sqrt_mul (gaussianPDFReal_nonneg 0 1 x),
    ← stdGaussianSqrt_apply, ← hexp_sq, Real.sqrt_mul_self (Real.exp_pos _).le]

private theorem hasDerivAt_pointwiseJet_zero_and_eq {c u : ℝ}
    (hu : 2 * hermiteTiltA2 c u < 1 / 2) (x : ℝ) :
    HasDerivAt (fun s ↦ pointwiseJet (hermiteTiltDensity c) 0 s x)
        (stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c u x) *
          hermiteSqrtPhaseDeriv1 c u x) u ∧
      pointwiseJet (hermiteTiltDensity c) 1 u x =
        stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c u x) *
          hermiteSqrtPhaseDeriv1 c u x := by
  have hev : (fun s ↦ √(hermiteTiltDensity c s x)) =ᶠ[𝓝 u]
      fun s ↦ stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c s x) := by
    filter_upwards [hermiteTiltDomain_mem_nhds hu] with s hs
    exact sqrt_hermiteTiltDensity_eq hs x
  have hd_model : HasDerivAt (fun s ↦ stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c s x))
      (stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c u x) *
        hermiteSqrtPhaseDeriv1 c u x) u := by
    convert ((hasDerivAt_hermiteSqrtPhase hu x).exp).const_mul (stdGaussianSqrt x) using 1; ring
  have hd := hd_model.congr_of_eventuallyEq hev
  exact ⟨by simpa only [pointwiseJet_zero, sqrtDensity_apply] using hd,
    by rw [pointwiseJet_apply, iteratedDeriv_one, hd.deriv]⟩

private theorem hasDerivAt_pointwiseJet_one_and_eq {c u : ℝ}
    (hu : 2 * hermiteTiltA2 c u < 1 / 2) (x : ℝ) :
    HasDerivAt (fun s ↦ pointwiseJet (hermiteTiltDensity c) 1 s x)
        (stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c u x) *
          (hermiteSqrtPhaseDeriv1 c u x ^ 2 + hermiteSqrtPhaseDeriv2 c u x)) u ∧
      pointwiseJet (hermiteTiltDensity c) 2 u x =
        stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c u x) *
          (hermiteSqrtPhaseDeriv1 c u x ^ 2 + hermiteSqrtPhaseDeriv2 c u x) := by
  have hev1 : (fun s ↦ pointwiseJet (hermiteTiltDensity c) 1 s x) =ᶠ[𝓝 u]
      fun s ↦ stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c s x) *
        hermiteSqrtPhaseDeriv1 c s x := by
    filter_upwards [hermiteTiltDomain_mem_nhds hu] with s hs
    exact (hasDerivAt_pointwiseJet_zero_and_eq hs x).2
  have hd_env : HasDerivAt (fun s ↦ stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c s x))
      (stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c u x) *
        hermiteSqrtPhaseDeriv1 c u x) u := by
    convert ((hasDerivAt_hermiteSqrtPhase hu x).exp).const_mul (stdGaussianSqrt x) using 1; ring
  have hd_prod : HasDerivAt
      (fun s ↦ stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c s x) *
        hermiteSqrtPhaseDeriv1 c s x)
      (stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c u x) *
        (hermiteSqrtPhaseDeriv1 c u x ^ 2 + hermiteSqrtPhaseDeriv2 c u x)) u := by
    convert hd_env.fun_mul (hasDerivAt_hermiteSqrtPhaseDeriv1 hu x) using 1; ring
  have hd := hd_prod.congr_of_eventuallyEq hev1
  refine ⟨hd, ?_⟩
  have hev_deriv : deriv (fun s ↦ √(hermiteTiltDensity c s x)) =ᶠ[𝓝 u]
      fun s ↦ pointwiseJet (hermiteTiltDensity c) 1 s x := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    dsimp only
    rw [pointwiseJet_apply, iteratedDeriv_one]
  rw [pointwiseJet_apply, iteratedDeriv_succ, iteratedDeriv_one,
    (hd.congr_of_eventuallyEq hev_deriv).deriv]

private def hermiteTiltRadius (c : ℝ) : ℝ := min (1 / 16) (1 / (16 * (|c| + 1)))

private theorem hermiteTiltRadius_pos (c : ℝ) : 0 < hermiteTiltRadius c := by
  unfold hermiteTiltRadius; positivity

private theorem hermiteTiltClosedBall_bounds {c u : ℝ}
    (hu : u ∈ Metric.closedBall (0 : ℝ) (hermiteTiltRadius c)) :
    |hermiteTiltA1 u| ≤ 1 / 16 ∧ |c * u| ≤ 1 / 16 ∧ |hermiteTiltA2 c u| ≤ 1 / 8 ∧
      2 * hermiteTiltA2 c u < 1 / 2 := by
  have habs : |u| ≤ hermiteTiltRadius c := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hu16 : |u| ≤ 1 / 16 := habs.trans (min_le_left _ _)
  have huc_raw : |u| ≤ 1 / (16 * (|c| + 1)) := habs.trans (min_le_right _ _)
  have hcu16 : |c * u| ≤ 1 / 16 := by
    rw [abs_mul]
    have hmul : (|c| + 1) * |u| ≤ (|c| + 1) * (1 / (16 * (|c| + 1))) :=
      mul_le_mul_of_nonneg_left huc_raw (by positivity)
    have hsimp : (|c| + 1) * (1 / (16 * (|c| + 1))) = 1 / 16 := by
      have hne : |c| + 1 ≠ 0 := by positivity
      field_simp
    nlinarith [abs_nonneg u, hmul, hsimp]
  have ha2 : |hermiteTiltA2 c u| ≤ 1 / 8 := by
    rw [hermiteTiltA2_apply, show u + c / 2 * u ^ 2 = u + (1 / 2 : ℝ) * ((c * u) * u) by ring]
    have hquad : |(1 / 2 : ℝ) * ((c * u) * u)| ≤ 1 / 512 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      nlinarith [abs_nonneg (c * u), abs_nonneg u, hcu16, hu16]
    linarith [abs_add_le u ((1 / 2 : ℝ) * ((c * u) * u))]
  refine ⟨by simpa [hermiteTiltA1_apply] using hu16, hcu16, ha2, ?_⟩
  linarith [(abs_le.mp ha2).2]

private theorem memLp_gaussianQuadEnvelope (A : ℝ) :
    MemLp (fun x : ℝ ↦ A * (1 + x ^ 4) * Real.exp (-x ^ 2 / 16)) 2 volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ A * (1 + x ^ 4) * Real.exp (-x ^ 2 / 16)) volume :=
    (by fun_prop : Continuous fun x : ℝ ↦
      A * (1 + x ^ 4) * Real.exp (-x ^ 2 / 16)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  let q : ℝ[X] := Polynomial.C (A ^ 2) * (1 + Polynomial.X ^ 4) ^ 2
  refine (TauCeti.integrable_eval_mul_gaussianEnvelope 0 q (w := 4) (by norm_num)).congr ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  have hexp : Real.exp (-x ^ 2 / 16) ^ 2 =
      Real.exp (-(x - 0) ^ 2 / (2 * ((4 : ℝ≥0) : ℝ))) := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num; ring
  simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
  rw [mul_pow, mul_pow, ← hexp]

private theorem norm_le_and_memLp_of_phase_mul {g p : ℝ → ℝ} {c u M₀ P : ℝ}
    (hB : MemLp (fun x : ℝ ↦ (M₀ * P) * (1 + x ^ 4) * Real.exp (-x ^ 2 / 16)) 2 volume)
    (henv : ∀ x, 0 ≤ stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c u x) ∧
      stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c u x) ≤ M₀ * Real.exp (-x ^ 2 / 16))
    (hM₀ : 0 ≤ M₀) (hp_cont : Continuous p) (hp_le : ∀ x, |p x| ≤ P * (1 + x ^ 4))
    (heq : ∀ x, g x = stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c u x) * p x) :
    (∀ x, ‖g x‖ ≤ (M₀ * P) * (1 + x ^ 4) * Real.exp (-x ^ 2 / 16)) ∧ MemLp g 2 volume := by
  have hpt : ∀ x, ‖g x‖ ≤ (M₀ * P) * (1 + x ^ 4) * Real.exp (-x ^ 2 / 16) := fun x ↦ by
    obtain ⟨hnn, hle⟩ := henv x
    rw [heq x, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    calc
      (stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c u x)) * |p x|
        ≤ (M₀ * Real.exp (-x ^ 2 / 16)) * (P * (1 + x ^ 4)) :=
          mul_le_mul hle (hp_le x) (abs_nonneg _) (mul_nonneg hM₀ (Real.exp_pos _).le)
      _ = (M₀ * P) * (1 + x ^ 4) * Real.exp (-x ^ 2 / 16) := by ring
  have hcont : Continuous g := by
    rw [funext heq]
    exact (by unfold hermiteSqrtPhase; fun_prop :
      Continuous fun x ↦ stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c u x)).mul hp_cont
  exact ⟨hpt, hB.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hpt)⟩

private theorem jet_memLp_and_eventually_hasDerivAt_hermiteTilt (c : ℝ) :
    (∀ m ≤ 2, MemLp (pointwiseJet (hermiteTiltDensity c) m 0) 2 volume) ∧
      ∀ k < 2, ∀ᶠ t in 𝓝 0,
        HasDerivAt (jetLp volume (hermiteTiltDensity c) k)
          (jetLp volume (hermiteTiltDensity c) (k + 1) t) t := by
  let δ := hermiteTiltRadius c
  have hδ : 0 < δ := hermiteTiltRadius_pos c
  let K : Set ℝ := Metric.closedBall 0 δ
  let U : Set ℝ := {t : ℝ | 2 * hermiteTiltA2 c t < 1 / 2}
  have hKU : K ⊆ U := fun u hu ↦ (hermiteTiltClosedBall_bounds hu).2.2.2
  have hK : IsCompact K := isCompact_closedBall 0 δ
  have hcont0 : ContinuousOn (fun u ↦ Real.exp (-(1 / 2 : ℝ) * hermiteTiltLogPart c u)) K :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul fun u hu ↦
      (contDiffAt_hermiteTiltLogPart (hKU hu) (n := (1 : ℕ))).continuousAt.continuousWithinAt)
  have hcont1 : ContinuousOn (hermiteTiltLogPartDeriv c) K :=
    fun u hu ↦ (contDiffAt_hermiteTiltLogPartDeriv (hKU hu) (n := (1 : ℕ))).continuousAt
      |>.continuousWithinAt
  have hcdU : ContDiffOn ℝ (1 : ℕ) (hermiteTiltLogPartDeriv c) U :=
    fun u hu ↦ (contDiffAt_hermiteTiltLogPartDeriv hu (n := (1 : ℕ))).contDiffWithinAt
  have hcont2 : ContinuousOn (deriv (hermiteTiltLogPartDeriv c)) K :=
    (hcdU.continuousOn_deriv_of_isOpen (isOpen_hermiteTiltDomain c) le_rfl).mono hKU
  obtain ⟨C₀_raw, hC₀_raw⟩ := hK.exists_bound_of_continuousOn hcont0
  obtain ⟨C₁_raw, hC₁_raw⟩ := hK.exists_bound_of_continuousOn hcont1
  obtain ⟨C₂_raw, hC₂_raw⟩ := hK.exists_bound_of_continuousOn hcont2
  let C₀ := max C₀_raw 0
  let C₁ := max C₁_raw 0
  let C₂ := max C₂_raw 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
  have hC₂_nn : 0 ≤ C₂ := le_max_right _ _
  let M₀ := C₀ * (2 * Real.pi) ^ (-(1 : ℝ) / 4) * Real.exp 1
  have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀, C₀]; positivity
  let P := 1 + 2 * (3 + C₁) + 4 * (3 + C₁) ^ 2 + (2 * |c| + C₂)
  let B : ℝ → ℝ := fun x ↦ (M₀ * P) * (1 + x ^ 4) * Real.exp (-x ^ 2 / 16)
  have hB_mem : MemLp B 2 volume := memLp_gaussianQuadEnvelope (M₀ * P)
  have henv_le : ∀ u ∈ K, ∀ x : ℝ,
      0 ≤ stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c u x) ∧
        stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c u x) ≤ M₀ * Real.exp (-x ^ 2 / 16) := by
    intro u hu x
    obtain ⟨ha1, _, ha2, _⟩ := hermiteTiltClosedBall_bounds hu
    refine ⟨mul_nonneg (stdGaussianSqrt_nonneg x) (Real.exp_pos _).le, ?_⟩
    have hexp_split : stdGaussianSqrt x * Real.exp (hermiteSqrtPhase c u x) =
        Real.exp (-(1 / 2 : ℝ) * hermiteTiltLogPart c u) * (2 * Real.pi) ^ (-(1 : ℝ) / 4) *
          Real.exp (-x ^ 2 / 4 + hermiteTiltA1 u * x + hermiteTiltA2 c u * (x ^ 2 - 1)) := by
      rw [stdGaussianSqrt_eq]; unfold hermiteSqrtPhase
      simp only [hermiteProbPoly_one, hermiteProbPoly_two]
      rw [mul_assoc ((2 * Real.pi) ^ _), ← Real.exp_add, mul_assoc (Real.exp _),
        mul_left_comm (Real.exp _) ((2 * Real.pi) ^ _), ← Real.exp_add]
      congr 2; ring
    have hax : hermiteTiltA1 u * x ≤ (1 / 16 : ℝ) * |x| :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right ha1 (abs_nonneg x)))
    have hquad_exp : -x ^ 2 / 4 + hermiteTiltA1 u * x + hermiteTiltA2 c u * (x ^ 2 - 1) ≤
        -x ^ 2 / 16 + 1 := by
      nlinarith [sq_nonneg (|x| - 1 / 2), sq_abs x, sq_nonneg x, (abs_le.mp ha2).1,
        (abs_le.mp ha2).2, hax]
    have hC₀_u : Real.exp (-(1 / 2 : ℝ) * hermiteTiltLogPart c u) ≤ C₀ := by
      have hn := (hC₀_raw u hu).trans (le_max_left C₀_raw 0)
      rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at hn
    rw [hexp_split]
    calc
      Real.exp (-(1 / 2 : ℝ) * hermiteTiltLogPart c u) * (2 * Real.pi) ^ (-(1 : ℝ) / 4) *
          Real.exp (-x ^ 2 / 4 + hermiteTiltA1 u * x + hermiteTiltA2 c u * (x ^ 2 - 1))
        ≤ C₀ * (2 * Real.pi) ^ (-(1 : ℝ) / 4) * Real.exp (-x ^ 2 / 16 + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC₀_u (by positivity))
            (Real.exp_le_exp.mpr hquad_exp) (Real.exp_pos _).le (by dsimp only [C₀]; positivity)
      _ = M₀ * Real.exp (-x ^ 2 / 16) := by dsimp only [M₀]; rw [Real.exp_add]; ring
  have hpoly_le : ∀ u ∈ K, ∀ x : ℝ,
      |(1 : ℝ)| ≤ P * (1 + x ^ 4) ∧ |hermiteSqrtPhaseDeriv1 c u x| ≤ P * (1 + x ^ 4) ∧
        |hermiteSqrtPhaseDeriv1 c u x ^ 2 + hermiteSqrtPhaseDeriv2 c u x| ≤ P * (1 + x ^ 4) := by
    intro u hu x
    obtain ⟨_, hcu, _, _⟩ := hermiteTiltClosedBall_bounds hu
    have hx_le : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    have hx2_le : |x ^ 2 - 1| ≤ 1 + x ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    have hx4_1 : 1 + x ^ 2 ≤ 2 * (1 + x ^ 4) := by nlinarith [sq_nonneg (x ^ 2 - 1)]
    have hx4_2 : (1 + x ^ 2) ^ 2 ≤ 4 * (1 + x ^ 4) := by nlinarith [sq_nonneg (x ^ 2 - 1)]
    have h1cu : |1 + c * u| ≤ 2 := by linarith [abs_add_le 1 (c * u), (abs_one (α := ℝ))]
    have hC₁_u : |hermiteTiltLogPartDeriv c u| ≤ C₁ := by
      simpa only [Real.norm_eq_abs] using (hC₁_raw u hu).trans (le_max_left C₁_raw 0)
    have hC₂_u : |deriv (hermiteTiltLogPartDeriv c) u| ≤ C₂ := by
      simpa only [Real.norm_eq_abs] using (hC₂_raw u hu).trans (le_max_left C₂_raw 0)
    have hd1_quad : |hermiteSqrtPhaseDeriv1 c u x| ≤ (3 + C₁) * (1 + x ^ 2) := by
      unfold hermiteSqrtPhaseDeriv1; simp only [hermiteProbPoly_one, hermiteProbPoly_two]
      have ht2 : |(1 + c * u) * (x ^ 2 - 1)| ≤ 2 * (1 + x ^ 2) := by
        rw [abs_mul]; exact mul_le_mul h1cu hx2_le (abs_nonneg _) (by positivity)
      have ht3 : |(1 / 2 : ℝ) * hermiteTiltLogPartDeriv c u| ≤ C₁ := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
      nlinarith [abs_sub (x + (1 + c * u) * (x ^ 2 - 1))
        ((1 / 2 : ℝ) * hermiteTiltLogPartDeriv c u), abs_add_le x ((1 + c * u) * (x ^ 2 - 1)),
        sq_nonneg x]
    have hd1_sq : hermiteSqrtPhaseDeriv1 c u x ^ 2 ≤ 4 * (3 + C₁) ^ 2 * (1 + x ^ 4) := by
      have hsq1 : hermiteSqrtPhaseDeriv1 c u x ^ 2 ≤ ((3 + C₁) * (1 + x ^ 2)) ^ 2 := by
        rw [← sq_abs (hermiteSqrtPhaseDeriv1 c u x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hd1_quad 2
      nlinarith [sq_nonneg (3 + C₁)]
    have hd2_le : |hermiteSqrtPhaseDeriv2 c u x| ≤ (2 * |c| + C₂) * (1 + x ^ 4) := by
      unfold hermiteSqrtPhaseDeriv2; simp only [hermiteProbPoly_two]
      have htc : |c * (x ^ 2 - 1)| ≤ |c| * (1 + x ^ 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx2_le (abs_nonneg c)
      have ht3 : |(1 / 2 : ℝ) * deriv (hermiteTiltLogPartDeriv c) u| ≤ C₂ := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
      nlinarith [abs_sub (c * (x ^ 2 - 1)) ((1 / 2 : ℝ) * deriv (hermiteTiltLogPartDeriv c) u),
        abs_nonneg c, sq_nonneg (x ^ 2)]
    have htri := abs_add_le (hermiteSqrtPhaseDeriv1 c u x ^ 2) (hermiteSqrtPhaseDeriv2 c u x)
    rw [abs_of_nonneg (sq_nonneg (hermiteSqrtPhaseDeriv1 c u x))] at htri
    dsimp only [P]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_one]; nlinarith [sq_nonneg (x ^ 2), sq_nonneg (3 + C₁), hC₁_nn, hC₂_nn, abs_nonneg c]
    · nlinarith [sq_nonneg (x ^ 2), sq_nonneg (3 + C₁), hC₂_nn, abs_nonneg c]
    · nlinarith [sq_nonneg (x ^ 2), hC₁_nn]
  have hjet_bound : ∀ m ≤ 2, ∀ u ∈ Metric.ball (0 : ℝ) δ,
      (∀ x, ‖pointwiseJet (hermiteTiltDensity c) m u x‖ ≤ B x) ∧
        MemLp (pointwiseJet (hermiteTiltDensity c) m u) 2 volume := by
    intro m hm u hu_ball
    have huK : u ∈ K := Metric.ball_subset_closedBall hu_ball
    have huU : 2 * hermiteTiltA2 c u < 1 / 2 := hKU huK
    interval_cases m
    · exact norm_le_and_memLp_of_phase_mul hB_mem (henv_le u huK) hM₀_nn continuous_const
        (fun x ↦ (hpoly_le u huK x).1) fun x ↦ by
          rw [pointwiseJet_zero, sqrtDensity_apply, sqrt_hermiteTiltDensity_eq huU x, mul_one]
    · exact norm_le_and_memLp_of_phase_mul hB_mem (henv_le u huK) hM₀_nn
        (by unfold hermiteSqrtPhaseDeriv1; fun_prop) (fun x ↦ (hpoly_le u huK x).2.1)
        fun x ↦ (hasDerivAt_pointwiseJet_zero_and_eq huU x).2
    · exact norm_le_and_memLp_of_phase_mul hB_mem (henv_le u huK) hM₀_nn
        (by unfold hermiteSqrtPhaseDeriv1 hermiteSqrtPhaseDeriv2; fun_prop)
        (fun x ↦ (hpoly_le u huK x).2.2)
        fun x ↦ (hasDerivAt_pointwiseJet_one_and_eq huU x).2
  refine ⟨fun m hm ↦ (hjet_bound m hm 0 (Metric.mem_ball_self hδ)).2, fun k hk ↦ ?_⟩
  interval_cases k
  · refine eventually_hasDerivAt_jetLp_of_dominated hδ
      (fun t ht ↦ (hjet_bound 0 (by decide) t ht).2)
      (fun t ht ↦ (hjet_bound 1 (by decide) t ht).2) hB_mem ?_
    refine Filter.Eventually.of_forall fun x u hu ↦ ⟨?_, (hjet_bound 1 (by decide) u hu).1 x⟩
    obtain ⟨hd0, heq1⟩ :=
      hasDerivAt_pointwiseJet_zero_and_eq (hKU (Metric.ball_subset_closedBall hu)) x
    rwa [← heq1] at hd0
  · refine eventually_hasDerivAt_jetLp_of_dominated hδ
      (fun t ht ↦ (hjet_bound 1 (by decide) t ht).2)
      (fun t ht ↦ (hjet_bound 2 (by decide) t ht).2) hB_mem ?_
    refine Filter.Eventually.of_forall fun x u hu ↦ ⟨?_, (hjet_bound 2 (by decide) u hu).1 x⟩
    obtain ⟨hd1, heq2⟩ :=
      hasDerivAt_pointwiseJet_one_and_eq (hKU (Metric.ball_subset_closedBall hu)) x
    rwa [← heq2] at hd1

/-- Second-order statistical model regularity of `hermiteTiltDensity c` at $\theta = 0$ for every
$c \in \mathbb{R}$. -/
theorem isRegularStatisticalModel_hermiteTilt_zero (c : ℝ) :
    IsRegularStatisticalModel volume (hermiteTiltDensity c) 2 0 := by
  have hpos_all : ∀ x, 0 < hermiteTiltDensity c 0 x := fun x ↦ by
    rw [hermiteTiltDensity_zero]; exact gaussianPDFReal_pos 0 1 x one_ne_zero
  have haemeas : AEMeasurable (hermiteTiltDensity c 0) volume := by
    rw [funext (hermiteTiltDensity_zero c)]; exact (measurable_gaussianPDFReal 0 1).aemeasurable
  have hint_one : ∫ x, hermiteTiltDensity c 0 x = 1 := by
    simp_rw [hermiteTiltDensity_zero]; exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hcd : ∀ x, ContDiffAt ℝ (2 : ℕ) (fun t ↦ hermiteTiltDensity c t x) 0 :=
    fun x ↦ contDiffAt_hermiteTiltDensity_zero c x
  obtain ⟨hjet, hjet_deriv⟩ := jet_memLp_and_eventually_hasDerivAt_hermiteTilt c
  have hscore_mul : ∀ k, 1 ≤ k → k ≤ 2 →
      MemLp (fun x ↦ rawScore (hermiteTiltDensity c) k 0 x *
        sqrtDensity (hermiteTiltDensity c) 0 x) 2 volume := by
    intro k hk1 hk2
    interval_cases k
    · have heq : (fun x ↦ rawScore (hermiteTiltDensity c) 1 0 x *
          sqrtDensity (hermiteTiltDensity c) 0 x) = hermiteComb5 ![0, 2, 2, 0, 0] := by
        ext x
        rw [rawScore_hermiteTilt_one_zero, sqrtDensity_hermiteTilt_zero, hermiteComb5_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring
      rw [heq]; exact memLp_hermiteComb5 _
    · have heq : (fun x ↦ rawScore (hermiteTiltDensity c) 2 0 x *
          sqrtDensity (hermiteTiltDensity c) 0 x) = hermiteComb5 ![-12, 0, 2 * c, 0, 0] := by
        ext x
        rw [rawScore_hermiteTilt_two_zero, sqrtDensity_hermiteTilt_zero, hermiteComb5_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
          hermiteProbPoly_zero]; ring
      rw [heq]; exact memLp_hermiteComb5 _
  have hraw : ∀ k, 1 ≤ k → k ≤ 2 →
      MemLp (rawScore (hermiteTiltDensity c) k 0) 2
        (densityMeasure volume (hermiteTiltDensity c) 0) := by
    intro k hk1 hk2
    have hsmul := hscore_mul k hk1 hk2
    have hmeas : AEStronglyMeasurable (rawScore (hermiteTiltDensity c) k 0) volume := by
      interval_cases k
      · rw [funext (rawScore_hermiteTilt_one_zero c)]; fun_prop
      · rw [funext (rawScore_hermiteTilt_two_zero c)]; fun_prop
    rw [memLp_iff, densityMeasure_def,
      ← TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity volume (hermiteTiltDensity c 0)
        haemeas hmeas]
    have heq : (fun x ↦ √(hermiteTiltDensity c 0 x) • rawScore (hermiteTiltDensity c) k 0 x) =
        fun x ↦ rawScore (hermiteTiltDensity c) k 0 x *
          sqrtDensity (hermiteTiltDensity c) 0 x := by
      ext x; rw [smul_eq_mul, ← sqrtDensity_apply, mul_comm]
    rw [heq]; exact hsmul.eLpNorm_lt_top
  refine ⟨Filter.Eventually.of_forall hpos_all, haemeas, hint_one, Filter.Eventually.of_forall hcd,
    hjet, hjet_deriv, hraw, fun _ ↦ ?_⟩
  have hderiv_eq : (fun x ↦ deriv (fun t ↦ hermiteTiltDensity c t x) 0) =
      fun x ↦ 2 * (hermiteProbPoly 0 x * hermiteProbPoly 1 x * gaussianPDFReal 0 1 x) +
        2 * (hermiteProbPoly 0 x * hermiteProbPoly 2 x * gaussianPDFReal 0 1 x) := by
    ext x
    have hpos := hpos_all x
    have hlog := deriv.log ((hcd x).differentiableAt (by decide)) hpos.ne'
    have hrw := rawScore_hermiteTilt_one_zero c x
    rw [rawScore_apply, iteratedDeriv_one, hlog] at hrw
    have hd : deriv (fun t ↦ hermiteTiltDensity c t x) 0 =
        hermiteTiltDensity c 0 x * (2 * (hermiteProbPoly 1 x + hermiteProbPoly 2 x)) := by
      calc
        deriv (fun t ↦ hermiteTiltDensity c t x) 0
          = (deriv (fun t ↦ hermiteTiltDensity c t x) 0 / hermiteTiltDensity c 0 x) *
              hermiteTiltDensity c 0 x := (div_mul_cancel₀ _ hpos.ne').symm
        _ = hermiteTiltDensity c 0 x * (2 * (hermiteProbPoly 1 x + hermiteProbPoly 2 x)) := by
              rw [hrw]; ring
    rw [hd, hermiteTiltDensity_zero, hermiteProbPoly_zero]; ring
  rw [hderiv_eq, integral_add
    ((integrable_hermiteProbPoly_mul_gaussianPDFReal 0 1).const_mul 2)
    ((integrable_hermiteProbPoly_mul_gaussianPDFReal 0 2).const_mul 2),
    integral_const_mul, integral_const_mul,
    integral_hermiteProbPoly_mul_gaussianPDFReal 0 1,
    integral_hermiteProbPoly_mul_gaussianPDFReal 0 2]
  norm_num

end Papers.arxiv_2509_17886
