module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Aidan Mason-Mackay, Daniela Calvetti, Erkki Somersalo,
Antti Aarnio, Mikko Kettunen, Ekaterina Paasonen, Olli Gröhn, and Ville
Kolehmainen, "Sparse Dictionary-Based Solution of Dynamic Inverse Problems",
arXiv:2602.18593 (v1, 2026-02-20), https://arxiv.org/abs/2602.18593v1. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Conditionally Gaussian Priors and Gamma Hyperpriors

This module formalizes the hierarchical prior and hyperprior densities for sparsity-promoting
Bayesian dictionary inversion (`arXiv:2602.18593v1`, Section `sec:SPHB` and Section 5.3) in Lean
with standard axioms.

Given a finite dictionary index type `P`, unknown dictionary coefficients `z : P → ℝ` or
`z : P → ℂ` are endowed with zero-mean conditionally Gaussian priors with diagonal variance vector
`θ : P → ℝ`, while the positive variance parameters `θ i` follow independent identically distributed
Gamma hyperpriors with shape `β > 0` and scale `ϑ > 0`.

## Main declarations

* Conditionally Gaussian priors and Gaussian bridges: `iasRealCondGaussianPDF`,
  `iasComplexCondGaussianPDF`, `iasRealCondGaussianPDF_def`, `iasRealCondGaussianPDF_of_pos`,
  `iasRealCondGaussianPDF_of_not_pos`, `iasRealCondGaussianPDF_nonneg`,
  `iasRealCondGaussianPDF_pos`, `iasComplexCondGaussianPDF_def`,
  `iasComplexCondGaussianPDF_of_pos`, `iasComplexCondGaussianPDF_of_not_pos`,
  `iasComplexCondGaussianPDF_nonneg`, `iasComplexCondGaussianPDF_pos`,
  `integrable_realCondGaussianCoord`, `integral_realCondGaussianCoord`,
  `integrable_complexCondGaussianProd`, `integral_complexCondGaussianProd`,
  `integrable_complexCondGaussianCoord`, `integral_complexCondGaussianCoord`,
  `integrable_iasRealCondGaussianPDF`, `integral_iasRealCondGaussianPDF`,
  `integrable_iasComplexCondGaussianPDF`, `integral_iasComplexCondGaussianPDF`,
  `iasRealCondGaussianPDF_eq_exp`, `iasComplexCondGaussianPDF_eq_exp`,
  `sum_norm_sq_div_eq_norm_diagonal_mulVec`, `iasRealCondGaussianPDF_eq_prod_gaussianPDFReal`,
  `iasRealCondGaussianPDF_eq_multivariateGaussianPDFReal`.
* Gamma hyperprior and hyperparameter limits: `iasGammaComponentPDF`, `iasGammaComponentPDF_def`,
  `iasGammaHyperpriorPDF`, `iasGammaHyperpriorPDF_def`, `iasGammaComponentPDF_nonneg`,
  `iasGammaComponentPDF_pos`, `iasGammaComponentPDF_of_neg`, `iasGammaHyperpriorPDF_nonneg`,
  `iasGammaHyperpriorPDF_pos`, `iasGammaComponentPDF_eq`, `iasGammaHyperpriorPDF_eq_exp`,
  `integrable_iasGammaComponentPDF`, `integral_iasGammaComponentPDF`,
  `integrable_iasGammaHyperpriorPDF`, `integral_iasGammaHyperpriorPDF`,
  `integrable_mul_iasGammaComponentPDF`, `integral_mul_iasGammaComponentPDF`,
  `integral_mul_iasGammaComponentPDF_three_halves_add`,
  `tendsto_integral_mul_iasGammaComponentPDF`, `integral_mul_iasGammaComponentPDF_two_add`,
  `tendsto_integral_mul_iasGammaComponentPDF_two_add`.

## Source correspondence

* Section `sec:SPHB`, equation `eq:CondGauss`: `iasRealCondGaussianPDF`,
  `iasComplexCondGaussianPDF`, `iasRealCondGaussianPDF_eq_prod_gaussianPDFReal`,
  `iasRealCondGaussianPDF_eq_multivariateGaussianPDFReal`, `iasRealCondGaussianPDF_eq_exp`,
  `iasComplexCondGaussianPDF_eq_exp`, `sum_norm_sq_div_eq_norm_diagonal_mulVec`.
* Section `sec:SPHB`, equation `eqn:hyperprior` and Section 5.3 (Hyperparameters):
  `iasGammaComponentPDF`, `iasGammaHyperpriorPDF`, `iasGammaComponentPDF_eq`,
  `iasGammaHyperpriorPDF_eq_exp`, `integral_mul_iasGammaComponentPDF`,
  `tendsto_integral_mul_iasGammaComponentPDF`, `tendsto_integral_mul_iasGammaComponentPDF_two_add`.
-/

public section

namespace Papers.arxiv_2602_18593

open MeasureTheory Filter ProbabilityTheory
open scoped Topology Matrix

/-! ### 1. Conditionally Gaussian Priors -/

section CondGaussianCoord

private lemma complex_re_sq_add_im_sq (w : ℂ) : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- The 1D Gaussian coordinate kernel with positive variance `θ₀` is Lebesgue integrable on `ℝ`. -/
theorem integrable_realCondGaussianCoord {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    Integrable
      (fun u : ℝ ↦ (2 * Real.pi * θ₀) ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / (2 * θ₀))) := by
  have hrew : (fun u : ℝ ↦ (2 * Real.pi * θ₀) ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / (2 * θ₀))) =
      fun u : ℝ ↦ (2 * Real.pi * θ₀) ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * θ₀)⁻¹ * u ^ 2) := by
    ext u; congr 2; ring
  rw [hrew]; exact (integrable_exp_neg_mul_sq (inv_pos.mpr (mul_pos two_pos hθ₀))).const_mul _

/-- Coordinatewise Lebesgue normalization on `ℝ` of the 1D zero-mean Gaussian density with variance
`θ₀ > 0`. -/
theorem integral_realCondGaussianCoord {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ∫ u : ℝ, (2 * Real.pi * θ₀) ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / (2 * θ₀)) = 1 := by
  have h2piθ : 0 < 2 * Real.pi * θ₀ := mul_pos (mul_pos two_pos Real.pi_pos) hθ₀
  have hrew : (fun u : ℝ ↦ (2 * Real.pi * θ₀) ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / (2 * θ₀))) =
      fun u : ℝ ↦ (2 * Real.pi * θ₀) ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 * θ₀)⁻¹ * u ^ 2) := by
    ext u; congr 2; ring
  rw [hrew, integral_const_mul, integral_gaussian ((2 * θ₀)⁻¹),
    show Real.pi / (2 * θ₀)⁻¹ = 2 * Real.pi * θ₀ by field_simp [hθ₀.ne'],
    Real.sqrt_eq_rpow, ← Real.rpow_add h2piθ]; norm_num

private lemma prod_gaussian_kernel_eq {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (p : ℝ × ℝ) :
    (2 * Real.pi * θ₀)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * θ₀)) =
      ((2 * Real.pi * θ₀) ^ (-(1 / 2 : ℝ)) * Real.exp (-p.1 ^ 2 / (2 * θ₀))) *
        ((2 * Real.pi * θ₀) ^ (-(1 / 2 : ℝ)) * Real.exp (-p.2 ^ 2 / (2 * θ₀))) := by
  have h2piθ : 0 < 2 * Real.pi * θ₀ := mul_pos (mul_pos two_pos Real.pi_pos) hθ₀
  have hrpow : (2 * Real.pi * θ₀)⁻¹ =
      (2 * Real.pi * θ₀) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi * θ₀) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add h2piθ, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hexp : Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * θ₀)) =
      Real.exp (-p.1 ^ 2 / (2 * θ₀)) * Real.exp (-p.2 ^ 2 / (2 * θ₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hrpow, hexp]; ring

/-- The 2D isotropic Gaussian coordinate kernel with component variance `θ₀ > 0` is Lebesgue
integrable on `ℝ × ℝ`. -/
theorem integrable_complexCondGaussianProd {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    Integrable
      (fun p : ℝ × ℝ ↦ (2 * Real.pi * θ₀)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * θ₀))) := by
  simp_rw [prod_gaussian_kernel_eq hθ₀]
  exact (integrable_realCondGaussianCoord hθ₀).mul_prod (integrable_realCondGaussianCoord hθ₀)

/-- Coordinatewise Lebesgue normalization on `ℝ × ℝ` of the 2D zero-mean Gaussian density with
component variance `θ₀ > 0`. -/
theorem integral_complexCondGaussianProd {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ∫ p : ℝ × ℝ, (2 * Real.pi * θ₀)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * θ₀)) = 1 := by
  let g : ℝ → ℝ := fun u ↦ (2 * Real.pi * θ₀) ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / (2 * θ₀))
  simp_rw [prod_gaussian_kernel_eq hθ₀]
  change ∫ p : ℝ × ℝ, g p.1 * g p.2 ∂(volume.prod volume) = 1
  rw [integral_prod_mul g g, integral_realCondGaussianCoord hθ₀, mul_one]

/-- The circularly symmetric complex Gaussian coordinate density with component variance `θ₀ > 0`
is Lebesgue integrable on `ℂ`. -/
theorem integrable_complexCondGaussianCoord {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    Integrable
      (fun w : ℂ ↦ (2 * Real.pi * θ₀)⁻¹ * Real.exp (-(w.re ^ 2 + w.im ^ 2) / (2 * θ₀))) :=
  (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mpr
    (integrable_complexCondGaussianProd hθ₀)

/-- Coordinatewise Lebesgue normalization on `ℂ` of the circularly symmetric complex Gaussian
density with real/imaginary variance `θ₀ > 0`. -/
theorem integral_complexCondGaussianCoord {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    ∫ w : ℂ, (2 * Real.pi * θ₀)⁻¹ * Real.exp (-(w.re ^ 2 + w.im ^ 2) / (2 * θ₀)) = 1 := by
  have hcomp := Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ ↦ (2 * Real.pi * θ₀)⁻¹ * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * θ₀)))
  simpa only [Complex.measurableEquivRealProd_apply] using
    hcomp.trans (integral_complexCondGaussianProd hθ₀)

end CondGaussianCoord

section CondGaussianJoint

variable {P : Type*} [Fintype P]

/-- Joint density of the real conditionally Gaussian prior on `P → ℝ` with diagonal variance
vector `θ : P → ℝ`, vanishing outside the positive variance orthant `∀ i, 0 < θ i`. -/
@[expose]
noncomputable def iasRealCondGaussianPDF (θ z : P → ℝ) : ℝ :=
  if ∀ i, 0 < θ i then
    ∏ i : P, (2 * Real.pi * θ i) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z i) ^ 2 / (2 * θ i))
  else 0

/-- Unfolding equation for `iasRealCondGaussianPDF`. -/
theorem iasRealCondGaussianPDF_def (θ z : P → ℝ) :
    iasRealCondGaussianPDF θ z =
      if ∀ i, 0 < θ i then
        ∏ i : P, (2 * Real.pi * θ i) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z i) ^ 2 / (2 * θ i))
      else 0 := rfl

@[simp, grind =]
theorem iasRealCondGaussianPDF_of_pos {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) (z : P → ℝ) :
    iasRealCondGaussianPDF θ z =
      ∏ i : P, (2 * Real.pi * θ i) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z i) ^ 2 / (2 * θ i)) :=
  ite_eq_left hθ

theorem iasRealCondGaussianPDF_of_not_pos {θ : P → ℝ} (hθ : ¬∀ i, 0 < θ i) (z : P → ℝ) :
    iasRealCondGaussianPDF θ z = 0 := ite_eq_right hθ

/-- The real conditionally Gaussian prior density is everywhere nonnegative. -/
theorem iasRealCondGaussianPDF_nonneg (θ z : P → ℝ) : 0 ≤ iasRealCondGaussianPDF θ z := by
  rw [iasRealCondGaussianPDF_def]
  split_ifs with hθ
  · exact Finset.prod_nonneg fun i _ ↦ mul_nonneg
      (Real.rpow_nonneg (mul_pos (mul_pos two_pos Real.pi_pos) (hθ i)).le _) (Real.exp_pos _).le
  · exact le_rfl

/-- On `∀ i, 0 < θ i`, the real conditionally Gaussian prior density is strictly positive. -/
theorem iasRealCondGaussianPDF_pos {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) (z : P → ℝ) :
    0 < iasRealCondGaussianPDF θ z := by
  rw [iasRealCondGaussianPDF_of_pos hθ]
  exact Finset.prod_pos fun i _ ↦ mul_pos
    (Real.rpow_pos_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) (hθ i)) _) (Real.exp_pos _)

/-- Joint density of the circularly symmetric complex conditionally Gaussian prior on `P → ℂ`
whose real and imaginary parts share diagonal variance vector `θ : P → ℝ`, vanishing outside the
positive variance orthant `∀ i, 0 < θ i`. -/
@[expose]
noncomputable def iasComplexCondGaussianPDF (θ : P → ℝ) (z : P → ℂ) : ℝ :=
  if ∀ i, 0 < θ i then
    ∏ i : P, (2 * Real.pi * θ i)⁻¹ * Real.exp (-((z i).re ^ 2 + (z i).im ^ 2) / (2 * θ i))
  else 0

/-- Unfolding equation for `iasComplexCondGaussianPDF`. -/
theorem iasComplexCondGaussianPDF_def (θ : P → ℝ) (z : P → ℂ) :
    iasComplexCondGaussianPDF θ z =
      if ∀ i, 0 < θ i then
        ∏ i : P, (2 * Real.pi * θ i)⁻¹ * Real.exp (-((z i).re ^ 2 + (z i).im ^ 2) / (2 * θ i))
      else 0 := rfl

@[simp, grind =]
theorem iasComplexCondGaussianPDF_of_pos {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) (z : P → ℂ) :
    iasComplexCondGaussianPDF θ z =
      ∏ i : P, (2 * Real.pi * θ i)⁻¹ * Real.exp (-((z i).re ^ 2 + (z i).im ^ 2) / (2 * θ i)) :=
  ite_eq_left hθ

theorem iasComplexCondGaussianPDF_of_not_pos {θ : P → ℝ} (hθ : ¬∀ i, 0 < θ i) (z : P → ℂ) :
    iasComplexCondGaussianPDF θ z = 0 := ite_eq_right hθ

/-- The complex conditionally Gaussian prior density is everywhere nonnegative. -/
theorem iasComplexCondGaussianPDF_nonneg (θ : P → ℝ) (z : P → ℂ) :
    0 ≤ iasComplexCondGaussianPDF θ z := by
  rw [iasComplexCondGaussianPDF_def]
  split_ifs with hθ
  · exact Finset.prod_nonneg fun i _ ↦ mul_nonneg
      (inv_nonneg.mpr (mul_pos (mul_pos two_pos Real.pi_pos) (hθ i)).le) (Real.exp_pos _).le
  · exact le_rfl

/-- On `∀ i, 0 < θ i`, the complex conditionally Gaussian prior density is strictly positive. -/
theorem iasComplexCondGaussianPDF_pos {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) (z : P → ℂ) :
    0 < iasComplexCondGaussianPDF θ z := by
  rw [iasComplexCondGaussianPDF_of_pos hθ]
  exact Finset.prod_pos fun i _ ↦ mul_pos
    (inv_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) (hθ i))) (Real.exp_pos _)

/-- Joint Lebesgue integrability of `iasRealCondGaussianPDF θ` on `P → ℝ` for `∀ i, 0 < θ i`. -/
theorem integrable_iasRealCondGaussianPDF {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) :
    Integrable (iasRealCondGaussianPDF θ) := by
  have hrew : iasRealCondGaussianPDF θ = fun z : P → ℝ ↦
      ∏ i : P, (2 * Real.pi * θ i) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z i) ^ 2 / (2 * θ i)) :=
    funext (iasRealCondGaussianPDF_of_pos hθ)
  rw [hrew, MeasureTheory.volume_pi]
  exact MeasureTheory.Integrable.fintype_prod fun i ↦ integrable_realCondGaussianCoord (hθ i)

/-- Joint Lebesgue normalization of `iasRealCondGaussianPDF θ` on `P → ℝ` for `∀ i, 0 < θ i`. -/
theorem integral_iasRealCondGaussianPDF {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) :
    ∫ z : P → ℝ, iasRealCondGaussianPDF θ z = 1 := by
  simp_rw [iasRealCondGaussianPDF_of_pos hθ]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun i (u : ℝ) ↦ (2 * Real.pi * θ i) ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / (2 * θ i)))]
  exact Finset.prod_eq_one fun i _ ↦ integral_realCondGaussianCoord (hθ i)

/-- Joint Lebesgue integrability of `iasComplexCondGaussianPDF θ` on `P → ℂ` for
`∀ i, 0 < θ i`. -/
theorem integrable_iasComplexCondGaussianPDF {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) :
    Integrable (iasComplexCondGaussianPDF θ) := by
  have hrew : iasComplexCondGaussianPDF θ = fun z : P → ℂ ↦
      ∏ i : P, (2 * Real.pi * θ i)⁻¹ * Real.exp (-((z i).re ^ 2 + (z i).im ^ 2) / (2 * θ i)) :=
    funext (iasComplexCondGaussianPDF_of_pos hθ)
  rw [hrew, MeasureTheory.volume_pi]
  exact MeasureTheory.Integrable.fintype_prod fun i ↦ integrable_complexCondGaussianCoord (hθ i)

/-- Joint Lebesgue normalization of `iasComplexCondGaussianPDF θ` on `P → ℂ` for
`∀ i, 0 < θ i`. -/
theorem integral_iasComplexCondGaussianPDF {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) :
    ∫ z : P → ℂ, iasComplexCondGaussianPDF θ z = 1 := by
  simp_rw [iasComplexCondGaussianPDF_of_pos hθ]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun i (w : ℂ) ↦ (2 * Real.pi * θ i)⁻¹ * Real.exp (-(w.re ^ 2 + w.im ^ 2) / (2 * θ i)))]
  exact Finset.prod_eq_one fun i _ ↦ integral_complexCondGaussianCoord (hθ i)

/-- Exponential-log representation of the real conditionally Gaussian prior density on the positive
variance orthant `∀ i, 0 < θ i`. -/
theorem iasRealCondGaussianPDF_eq_exp {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) (zR : P → ℝ) :
    iasRealCondGaussianPDF θ zR =
      (2 * Real.pi) ^ (-(Fintype.card P : ℝ) / 2) *
        Real.exp (-(1 / 2) * (∑ i, (zR i) ^ 2 / θ i) - (1 / 2) * ∑ i, Real.log (θ i)) := by
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  rw [iasRealCondGaussianPDF_of_pos hθ]
  have hterm : ∀ i : P,
      (2 * Real.pi * θ i) ^ (-(1 / 2 : ℝ)) * Real.exp (-(zR i) ^ 2 / (2 * θ i)) =
        (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(1 / 2) * ((zR i) ^ 2 / θ i) - (1 / 2) * Real.log (θ i)) := fun i ↦ by
    rw [Real.mul_rpow h2pi.le (hθ i).le, Real.rpow_def_of_pos (hθ i), mul_assoc, ← Real.exp_add]
    congr 2; ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.rpow_natCast, ← Real.rpow_mul h2pi.le, ← Real.exp_sum]
  congr 2
  · ring
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Exponential-log representation of the circularly symmetric complex conditionally Gaussian prior
density on the positive variance orthant `∀ i, 0 < θ i`. -/
theorem iasComplexCondGaussianPDF_eq_exp {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) (z : P → ℂ) :
    iasComplexCondGaussianPDF θ z =
      (2 * Real.pi) ^ (-(Fintype.card P : ℝ)) *
        Real.exp (-(1 / 2) * (∑ i, ‖z i‖ ^ 2 / θ i) - ∑ i, Real.log (θ i)) := by
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  rw [iasComplexCondGaussianPDF_of_pos hθ]
  have hterm : ∀ i : P,
      (2 * Real.pi * θ i)⁻¹ * Real.exp (-((z i).re ^ 2 + (z i).im ^ 2) / (2 * θ i)) =
        (2 * Real.pi) ^ (-1 : ℝ) * Real.exp (-(1 / 2) * (‖z i‖ ^ 2 / θ i) - Real.log (θ i)) := by
    intro i
    rw [complex_re_sq_add_im_sq, mul_inv, Real.rpow_neg_one,
      show (θ i)⁻¹ = Real.exp (-Real.log (θ i)) by rw [Real.exp_neg, Real.exp_log (hθ i)],
      mul_assoc, ← Real.exp_add]
    congr 2; ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.rpow_natCast, ← Real.rpow_mul h2pi.le, ← Real.exp_sum]
  congr 2
  · ring
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Bridge between the precision-weighted coordinate sum `∑ i, ‖z i‖ ^ 2 / θ i` and the squared
Euclidean `ℓ₂` norm `‖L_θ^{-1/2} z‖₂²` for positive variances `∀ i, 0 < θ i`. -/
theorem sum_norm_sq_div_eq_norm_diagonal_mulVec [DecidableEq P]
    {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) (z : P → ℂ) :
    ∑ i : P, ‖z i‖ ^ 2 / θ i =
      ‖WithLp.toLp 2 (Matrix.diagonal (fun i ↦ ((Real.sqrt (θ i))⁻¹ : ℂ)) *ᵥ z)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsqrt : 0 < Real.sqrt (θ i) := Real.sqrt_pos_of_pos (hθ i)
  change ‖z i‖ ^ 2 / θ i = ‖(Matrix.diagonal (fun j ↦ ((Real.sqrt (θ j))⁻¹ : ℂ)) *ᵥ z) i‖ ^ 2
  rw [Matrix.mulVec_diagonal, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hsqrt.le, mul_pow, inv_pow, Real.sq_sqrt (hθ i).le, div_eq_inv_mul]

/-- Product factorization of the real conditionally Gaussian prior density in terms of Mathlib's
1D Gaussian PDF `ProbabilityTheory.gaussianPDFReal`. -/
theorem iasRealCondGaussianPDF_eq_prod_gaussianPDFReal
    {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) (z : P → ℝ) :
    iasRealCondGaussianPDF θ z =
      ∏ i : P, ProbabilityTheory.gaussianPDFReal 0 ⟨θ i, (hθ i).le⟩ (z i) := by
  rw [iasRealCondGaussianPDF_of_pos hθ]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h2piθ : 0 < 2 * Real.pi * θ i := mul_pos (mul_pos two_pos Real.pi_pos) (hθ i)
  rw [ProbabilityTheory.gaussianPDFReal_def 0 ⟨θ i, (hθ i).le⟩]
  change (2 * Real.pi * θ i) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z i) ^ 2 / (2 * θ i)) =
    (√(2 * Real.pi * θ i))⁻¹ * Real.exp (-(z i - 0) ^ 2 / (2 * θ i))
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2piθ.le]
  congr 2
  · norm_num

/-- Multivariate Gaussian representation of the real conditionally Gaussian prior density in terms
of `TauCeti.Probability.multivariateGaussianPDFReal` with diagonal covariance
`Matrix.diagonal θ`. -/
theorem iasRealCondGaussianPDF_eq_multivariateGaussianPDFReal [DecidableEq P]
    {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) (z : P → ℝ) :
    iasRealCondGaussianPDF θ z =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (Matrix.diagonal θ) (WithLp.toLp 2 z) := by
  rw [iasRealCondGaussianPDF_eq_exp hθ, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only; rw [sub_zero]
  have hdet_pos : 0 < (Matrix.diagonal θ).det := by
    rw [Matrix.det_diagonal]; exact Finset.prod_pos fun i _ ↦ hθ i
  have hdet_rpow : (Matrix.diagonal θ).det ^ (-(1 : ℝ) / 2) =
      Real.exp (-(1 / 2) * ∑ i : P, Real.log (θ i)) := by
    rw [Real.rpow_def_of_pos hdet_pos, Matrix.det_diagonal, Real.log_prod fun i _ ↦ (hθ i).ne']
    congr 1; ring
  have hinv : (Matrix.diagonal θ)⁻¹ = Matrix.diagonal (fun i ↦ (θ i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal,
      show (fun i ↦ θ i * (θ i)⁻¹) = (1 : P → ℝ) from funext fun i ↦ mul_inv_cancel₀ (hθ i).ne']
    exact Matrix.diagonal_one
  have hinner :
      inner ℝ (WithLp.toLp 2 z) ((Matrix.diagonal θ)⁻¹.toEuclideanLin (WithLp.toLp 2 z)) =
        ∑ i : P, (z i) ^ 2 / θ i := by
    rw [hinv, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    change (Matrix.diagonal (fun j ↦ (θ j)⁻¹) *ᵥ z) i * z i = (z i) ^ 2 / θ i
    rw [Matrix.mulVec_diagonal]; ring
  rw [hdet_rpow, hinner, mul_assoc, ← Real.exp_add]
  congr 2; ring

end CondGaussianJoint

/-! ### 2. Gamma Hyperprior and Hyperparameter Mean -/

section GammaHyperprior

/-- Componentwise Gamma hyperprior density with shape `β` and scale `ϑ` (rate `ϑ⁻¹`), defined via
`ProbabilityTheory.gammaPDFReal β ϑ⁻¹`. -/
@[expose]
noncomputable def iasGammaComponentPDF (β ϑ θ₀ : ℝ) : ℝ := gammaPDFReal β ϑ⁻¹ θ₀

/-- Unfolding equation for `iasGammaComponentPDF`. -/
theorem iasGammaComponentPDF_def (β ϑ θ₀ : ℝ) :
    iasGammaComponentPDF β ϑ θ₀ = gammaPDFReal β ϑ⁻¹ θ₀ := rfl

/-- Product Gamma hyperprior density on `P → ℝ` with shape `β` and scale `ϑ`. -/
@[expose]
noncomputable def iasGammaHyperpriorPDF {P : Type*} [Fintype P] (β ϑ : ℝ) (θ : P → ℝ) : ℝ :=
  ∏ i : P, iasGammaComponentPDF β ϑ (θ i)

/-- Unfolding equation for `iasGammaHyperpriorPDF`. -/
theorem iasGammaHyperpriorPDF_def {P : Type*} [Fintype P] (β ϑ : ℝ) (θ : P → ℝ) :
    iasGammaHyperpriorPDF β ϑ θ = ∏ i : P, iasGammaComponentPDF β ϑ (θ i) := rfl

/-- For `0 < β` and `0 < ϑ`, the componentwise Gamma hyperprior density is nonnegative. -/
theorem iasGammaComponentPDF_nonneg {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) (θ₀ : ℝ) :
    0 ≤ iasGammaComponentPDF β ϑ θ₀ := gammaPDFReal_nonneg hβ (inv_pos.mpr hϑ) θ₀

/-- For `0 < β`, `0 < ϑ`, and `0 < θ₀`, the componentwise Gamma hyperprior density is strictly
positive. -/
theorem iasGammaComponentPDF_pos {β ϑ θ₀ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) (hθ₀ : 0 < θ₀) :
    0 < iasGammaComponentPDF β ϑ θ₀ := gammaPDFReal_pos hβ (inv_pos.mpr hϑ) hθ₀

@[simp, grind =]
theorem iasGammaComponentPDF_of_neg {β ϑ θ₀ : ℝ} (hθ₀ : θ₀ < 0) :
    iasGammaComponentPDF β ϑ θ₀ = 0 := by
  rw [iasGammaComponentPDF_def, gammaPDFReal, ite_eq_right (not_le.mpr hθ₀)]

/-- For `0 < β` and `0 < ϑ`, the product Gamma hyperprior density is nonnegative. -/
theorem iasGammaHyperpriorPDF_nonneg {P : Type*} [Fintype P] {β ϑ : ℝ}
    (hβ : 0 < β) (hϑ : 0 < ϑ) (θ : P → ℝ) : 0 ≤ iasGammaHyperpriorPDF β ϑ θ :=
  Finset.prod_nonneg fun i _ ↦ iasGammaComponentPDF_nonneg hβ hϑ (θ i)

/-- On `∀ i, 0 < θ i`, the product Gamma hyperprior density with `0 < β` and `0 < ϑ` is strictly
positive. -/
theorem iasGammaHyperpriorPDF_pos {P : Type*} [Fintype P] {β ϑ : ℝ}
    (hβ : 0 < β) (hϑ : 0 < ϑ) {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) :
    0 < iasGammaHyperpriorPDF β ϑ θ :=
  Finset.prod_pos fun i _ ↦ iasGammaComponentPDF_pos hβ hϑ (hθ i)

/-- Explicit shape-scale formula for the componentwise Gamma hyperprior density on `(0, ∞)`. -/
theorem iasGammaComponentPDF_eq {β ϑ θ₀ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) (hθ₀ : 0 < θ₀) :
    iasGammaComponentPDF β ϑ θ₀ =
      θ₀ ^ (β - 1) / (Real.Gamma β * ϑ ^ β) * Real.exp (-θ₀ / ϑ) := by
  have hGamma : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hpow : ϑ ^ β ≠ 0 := (Real.rpow_pos_of_pos hϑ β).ne'
  rw [iasGammaComponentPDF_def, TauCeti.Probability.gammaPDFReal_of_nonneg hθ₀.le,
    Real.inv_rpow hϑ.le, show -(ϑ⁻¹ * θ₀) = -θ₀ / ϑ by ring]
  field_simp [hGamma, hpow]

/-- Exponential-log product representation of the Gamma hyperprior density on `∀ i, 0 < θ i`. -/
theorem iasGammaHyperpriorPDF_eq_exp {P : Type*} [Fintype P] {β ϑ : ℝ}
    (hβ : 0 < β) (hϑ : 0 < ϑ) {θ : P → ℝ} (hθ : ∀ i, 0 < θ i) :
    iasGammaHyperpriorPDF β ϑ θ =
      (Real.Gamma β * ϑ ^ β) ^ (-(Fintype.card P : ℤ)) *
        Real.exp (-∑ i : P, (θ i / ϑ + (1 - β) * Real.log (θ i))) := by
  rw [iasGammaHyperpriorPDF_def]
  have hterm : ∀ i : P, iasGammaComponentPDF β ϑ (θ i) =
      (Real.Gamma β * ϑ ^ β)⁻¹ * Real.exp (-(θ i / ϑ + (1 - β) * Real.log (θ i))) := fun i ↦ by
    rw [iasGammaComponentPDF_eq hβ hϑ (hθ i), Real.rpow_def_of_pos (hθ i), div_eq_inv_mul,
      mul_assoc, ← Real.exp_add]
    congr 2; ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, inv_pow,
    zpow_neg, zpow_natCast, ← Real.exp_sum, Finset.sum_neg_distrib]

/-- Lebesgue integrability of `iasGammaComponentPDF β ϑ` for `0 < β` and `0 < ϑ`. -/
theorem integrable_iasGammaComponentPDF {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) :
    Integrable (iasGammaComponentPDF β ϑ) :=
  TauCeti.Probability.integrable_gammaPDFReal hβ (inv_pos.mpr hϑ)

/-- Coordinatewise Lebesgue normalization of `iasGammaComponentPDF β ϑ` for `0 < β` and `0 < ϑ`. -/
theorem integral_iasGammaComponentPDF {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) :
    ∫ θ₀ : ℝ, iasGammaComponentPDF β ϑ θ₀ = 1 := by
  have hr : 0 < ϑ⁻¹ := inv_pos.mpr hϑ
  have h0 := TauCeti.Probability.integral_pow_gammaMeasure hβ hr 0
  simp only [pow_zero, CharP.cast_eq_zero, add_zero, mul_one,
    div_self (Real.Gamma_pos_of_pos hβ).ne'] at h0
  have hint := TauCeti.Probability.integral_gammaMeasure_eq hβ hr (fun _ : ℝ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at hint
  simpa only [iasGammaComponentPDF_def] using hint.symm.trans h0

/-- Joint Lebesgue integrability of `iasGammaHyperpriorPDF β ϑ` on `P → ℝ` for `0 < β` and
`0 < ϑ`. -/
theorem integrable_iasGammaHyperpriorPDF {P : Type*} [Fintype P] {β ϑ : ℝ}
    (hβ : 0 < β) (hϑ : 0 < ϑ) : Integrable (iasGammaHyperpriorPDF β ϑ : (P → ℝ) → ℝ) := by
  have hrew : (iasGammaHyperpriorPDF β ϑ : (P → ℝ) → ℝ) =
      fun θ ↦ ∏ i : P, iasGammaComponentPDF β ϑ (θ i) := funext (iasGammaHyperpriorPDF_def β ϑ)
  rw [hrew, MeasureTheory.volume_pi]
  exact MeasureTheory.Integrable.fintype_prod fun _ : P ↦ integrable_iasGammaComponentPDF hβ hϑ

/-- Joint Lebesgue normalization of `iasGammaHyperpriorPDF β ϑ` on `P → ℝ` for `0 < β` and
`0 < ϑ`. -/
theorem integral_iasGammaHyperpriorPDF {P : Type*} [Fintype P] {β ϑ : ℝ}
    (hβ : 0 < β) (hϑ : 0 < ϑ) : ∫ θ : P → ℝ, iasGammaHyperpriorPDF β ϑ θ = 1 := by
  simp_rw [iasGammaHyperpriorPDF_def]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun (_ : P) (θ₀ : ℝ) ↦ iasGammaComponentPDF β ϑ θ₀)]
  exact Finset.prod_eq_one fun _ _ ↦ integral_iasGammaComponentPDF hβ hϑ

/-- Lebesgue integrability of `θ₀ ↦ θ₀ * iasGammaComponentPDF β ϑ θ₀` for `0 < β` and `0 < ϑ`. -/
theorem integrable_mul_iasGammaComponentPDF {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) :
    Integrable (fun θ₀ : ℝ ↦ θ₀ * iasGammaComponentPDF β ϑ θ₀) := by
  have hr : 0 < ϑ⁻¹ := inv_pos.mpr hϑ
  have hid : Integrable (fun x : ℝ ↦ x) (gammaMeasure β ϑ⁻¹) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure hβ hr 1
  rw [TauCeti.Probability.integrable_gammaMeasure_iff hβ hr] at hid
  refine hid.congr (ae_of_all _ fun θ₀ ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm, iasGammaComponentPDF_def]

/-- Exact hyperprior expectation `∫ θ₀, θ₀ * iasGammaComponentPDF β ϑ θ₀ = β * ϑ` for positive
shape `β > 0` and scale `ϑ > 0`. -/
theorem integral_mul_iasGammaComponentPDF {β ϑ : ℝ} (hβ : 0 < β) (hϑ : 0 < ϑ) :
    ∫ θ₀ : ℝ, θ₀ * iasGammaComponentPDF β ϑ θ₀ = β * ϑ := by
  have hr : 0 < ϑ⁻¹ := inv_pos.mpr hϑ
  have hmean := TauCeti.Probability.integral_id_gammaMeasure hβ hr
  rw [TauCeti.Probability.integral_gammaMeasure_eq hβ hr, div_inv_eq_mul] at hmean
  refine (integral_congr_ae (ae_of_all _ fun θ₀ ↦ ?_)).trans hmean
  rw [smul_eq_mul, mul_comm, iasGammaComponentPDF_def]

/-- Hyperprior expectation under `β = 3 / 2 + η` for `0 < ϑ` and `0 < η`. -/
theorem integral_mul_iasGammaComponentPDF_three_halves_add {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) :
    ∫ θ₀ : ℝ, θ₀ * iasGammaComponentPDF (3 / 2 + η) ϑ θ₀ = (3 / 2 + η) * ϑ :=
  integral_mul_iasGammaComponentPDF (by linarith) hϑ

/-- As `η → 0+`, the Gamma hyperprior mean under `β = 3 / 2 + η` converges to `(3 / 2) * ϑ`. -/
theorem tendsto_integral_mul_iasGammaComponentPDF {ϑ : ℝ} (hϑ : 0 < ϑ) :
    Tendsto
      (fun η : ℝ ↦ ∫ θ₀ : ℝ, θ₀ * iasGammaComponentPDF (3 / 2 + η) ϑ θ₀)
      (𝓝[>] 0) (𝓝 ((3 / 2) * ϑ)) := by
  have hcont : Continuous (fun η : ℝ ↦ (3 / 2 + η) * ϑ) := by fun_prop
  have hlim : Tendsto (fun η : ℝ ↦ (3 / 2 + η) * ϑ) (𝓝[>] 0) (𝓝 ((3 / 2) * ϑ)) := by
    simpa only [add_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  exact (integral_mul_iasGammaComponentPDF_three_halves_add hϑ hη).symm

/-- Hyperprior expectation under `β = 2 + η` for `0 < ϑ` and `0 < η`. -/
theorem integral_mul_iasGammaComponentPDF_two_add {ϑ η : ℝ} (hϑ : 0 < ϑ) (hη : 0 < η) :
    ∫ θ₀ : ℝ, θ₀ * iasGammaComponentPDF (2 + η) ϑ θ₀ = (2 + η) * ϑ :=
  integral_mul_iasGammaComponentPDF (by linarith) hϑ

/-- As `η → 0+`, the Gamma hyperprior mean under `β = 2 + η` converges to `2 * ϑ`. -/
theorem tendsto_integral_mul_iasGammaComponentPDF_two_add {ϑ : ℝ} (hϑ : 0 < ϑ) :
    Tendsto
      (fun η : ℝ ↦ ∫ θ₀ : ℝ, θ₀ * iasGammaComponentPDF (2 + η) ϑ θ₀)
      (𝓝[>] 0) (𝓝 (2 * ϑ)) := by
  have hcont : Continuous (fun η : ℝ ↦ (2 + η) * ϑ) := by fun_prop
  have hlim : Tendsto (fun η : ℝ ↦ (2 + η) * ϑ) (𝓝[>] 0) (𝓝 (2 * ϑ)) := by
    simpa only [add_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  exact (integral_mul_iasGammaComponentPDF_two_add hϑ hη).symm

end GammaHyperprior

end Papers.arxiv_2602_18593
