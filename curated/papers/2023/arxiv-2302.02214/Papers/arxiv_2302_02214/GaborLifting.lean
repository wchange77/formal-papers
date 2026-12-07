module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Gruber, Johannes Schwab, Sebastien
   Court, Elke Gizewski, Markus Haltmeier, "Variational multichannel multiclass segmentation
   using unsupervised lifting with CNNs", arXiv:2302.02214 (v1),
   https://arxiv.org/abs/2302.02214. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2302_02214.UnsupervisedLoss
public import Papers.arxiv_2302_02214.VariationalModel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Gabor Filter Lifting and Three-Phase Texture Segmentation

This module formalizes the two-dimensional Gabor filter lifting and three-phase variational
texture segmentation pipeline of Gruber, Schwab, Court, Gizewski, and Haltmeier in Lean with
standard axioms.

## Main declarations

* **Two-dimensional Gabor kernels**: `gaborKernel2D`, `complexGaborKernel2D`,
  `complexGaborKernel2D_re`, `gaborKernel2D_contDiff`, `abs_gaborKernel2D_le`, and
  `integrable_gaborKernel2D`.
* **Gabor convolution and filter banks**: `gaborFilterConv2D`, `gaborFilterBank2D`,
  `gaborFilterConv2D_bound`, `gaborFilterBank2D_memLp_top`, and `gaborFilterBankLp`.
* **Three-channel Gabor filter bank and regularization weights**: `gaborParamsChannel1`,
  `gaborParamsChannel2`, `gaborParamsChannel3`, `paperGaborFilterBank`, `paperGaborLambda`,
  `paperMCVLambda`, filter counts, `List.Nodup` distinctness, and dyadic frequency ordering.
* **Plane-wave convolution and selectivity**: `planeWave2D`, `gaborResonantAmplitude`,
  `gaborPlaneWaveAmplitude`, `gaborFilterConv2D_planeWave2D`, and frequency–orientation
  selectivity theorems on `paperGaborFilterBank`.
* **End-to-end three-phase Gabor segmentation**: `gaborLiftingFun`, `gaborFeatureMaps`,
  `normalizedGaborFeatureMaps`, `gaborSegmentationEnergy`, `paperGabor_channel_dominance`, and
  `exists_endToEnd_threePhase_gabor_segmentation`.

## Source correspondence

Formalizes the Gabor filter bank input lifting, filter parameter configuration, regularization
parameter `\lambda = 0.2`, and three-phase texture segmentation from Section 3.1
(`arXiv:2302.02214v1`).

## References

* N. Gruber, J. Schwab, S. Court, E. Gizewski, M. Haltmeier, *Variational multichannel multiclass
  segmentation using unsupervised lifting with CNNs*, arXiv:2302.02214v1 (2023).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_02214

open MeasureTheory TopologicalSpace Filter Set
open scoped ENNReal NNReal Topology BigOperators Convolution RealInnerProductSpace

/-! ### Two-Dimensional Gabor Filter Kernels -/

/-- Real-valued 2D Gabor filter kernel with orientation `θ`, spatial frequency `ω`, and Gaussian
envelope width `σ` on `EuclideanSpace ℝ (Fin 2)`:
`G_{θ, ω, σ}(x) = exp(-(x₀² + x₁²) / (2 σ²)) * cos(ω * (x₀ cos θ + x₁ sin θ))`. -/
def gaborKernel2D (θ ω σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-((x 0) ^ 2 + (x 1) ^ 2) / (2 * σ ^ 2)) *
    Real.cos (ω * (x 0 * Real.cos θ + x 1 * Real.sin θ))

/-- Unfolding lemma for `gaborKernel2D`. -/
@[simp, grind =]
theorem gaborKernel2D_def (θ ω σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaborKernel2D θ ω σ x = Real.exp (-((x 0) ^ 2 + (x 1) ^ 2) / (2 * σ ^ 2)) *
      Real.cos (ω * (x 0 * Real.cos θ + x 1 * Real.sin θ)) := rfl

/-- Complex-valued 2D Gabor filter kernel whose real part is `gaborKernel2D`. -/
def complexGaborKernel2D (θ ω σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Real.exp (-((x 0) ^ 2 + (x 1) ^ 2) / (2 * σ ^ 2)) *
    Complex.exp (Complex.I * (ω * (x 0 * Real.cos θ + x 1 * Real.sin θ)))

/-- Unfolding lemma for `complexGaborKernel2D`. -/
@[simp, grind =]
theorem complexGaborKernel2D_def (θ ω σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    complexGaborKernel2D θ ω σ x = Real.exp (-((x 0) ^ 2 + (x 1) ^ 2) / (2 * σ ^ 2)) *
      Complex.exp (Complex.I * (ω * (x 0 * Real.cos θ + x 1 * Real.sin θ))) := rfl

/-- The real part of `complexGaborKernel2D θ ω σ x` equals `gaborKernel2D θ ω σ x`. -/
theorem complexGaborKernel2D_re (θ ω σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (complexGaborKernel2D θ ω σ x).re = gaborKernel2D θ ω σ x := by
  rw [complexGaborKernel2D_def, gaborKernel2D_def, Complex.re_ofReal_mul]
  congr 1
  simpa [mul_comm] using
    Complex.exp_ofReal_mul_I_re (ω * (x 0 * Real.cos θ + x 1 * Real.sin θ))

/-- `gaborKernel2D` is an even function on `EuclideanSpace ℝ (Fin 2)`. -/
theorem gaborKernel2D_neg (θ ω σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaborKernel2D θ ω σ (-x) = gaborKernel2D θ ω σ x := by
  simp only [gaborKernel2D_def, PiLp.neg_apply, neg_sq]
  congr 1
  have harg : ω * (-x 0 * Real.cos θ + -x 1 * Real.sin θ) =
      -(ω * (x 0 * Real.cos θ + x 1 * Real.sin θ)) := by ring
  rw [harg, Real.cos_neg]

private lemma contDiff_euclideanSpace_coord (i : Fin 2) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))
  exact L.contDiff

/-- Every 2D Gabor kernel `gaborKernel2D θ ω σ` is smooth (`ContDiff ℝ ⊤`). -/
theorem gaborKernel2D_contDiff (θ ω σ : ℝ) : ContDiff ℝ ⊤ (gaborKernel2D θ ω σ) := by
  unfold gaborKernel2D
  have h0 := contDiff_euclideanSpace_coord 0
  have h1 := contDiff_euclideanSpace_coord 1
  exact (((h0.pow 2).add (h1.pow 2)).neg.div_const (2 * σ ^ 2)).exp.mul
    (contDiff_const.mul ((h0.mul contDiff_const).add (h1.mul contDiff_const))).cos

/-- Every 2D Gabor kernel is continuous. -/
theorem continuous_gaborKernel2D (θ ω σ : ℝ) : Continuous (gaborKernel2D θ ω σ) :=
  (gaborKernel2D_contDiff θ ω σ).continuous

/-- Every 2D Gabor kernel is Borel measurable. -/
theorem measurable_gaborKernel2D (θ ω σ : ℝ) : Measurable (gaborKernel2D θ ω σ) :=
  (continuous_gaborKernel2D θ ω σ).measurable

/-- Pointwise Gaussian envelope bound `|gaborKernel2D θ ω σ x| ≤ exp(-(x₀² + x₁²) / (2 σ²))`. -/
theorem abs_gaborKernel2D_le (θ ω σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    |gaborKernel2D θ ω σ x| ≤ Real.exp (-((x 0) ^ 2 + (x 1) ^ 2) / (2 * σ ^ 2)) := by
  rw [gaborKernel2D_def, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

private lemma euclideanSpace_fin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Radial 2D Gaussian `x ↦ exp(-b * (x₀² + x₁²))` is integrable on `EuclideanSpace ℝ (Fin 2)`
whenever `0 < b`. -/
theorem integrable_gaussian2D {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-b * ((x 0) ^ 2 + (x 1) ^ 2)))
      volume := by
  have hc : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-(b : ℂ) * ‖x‖ ^ 2 + 0 * ⟪(0 : EuclideanSpace ℝ (Fin 2)), x⟫)) volume :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (show 0 < (b : ℂ).re from hb) 0 0
  refine hc.norm.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have h1 : Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2 +
      (0 : ℂ) * ⟪(0 : EuclideanSpace ℝ (Fin 2)), x⟫) =
      ((Real.exp (-b * ((x 0) ^ 2 + (x 1) ^ 2)) : ℝ) : ℂ) := by
    rw [zero_mul, add_zero, Complex.ofReal_exp, ← Complex.ofReal_pow, euclideanSpace_fin2_norm_sq]
    push_cast; ring
  rw [h1, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- For nonzero scale `σ ≠ 0`, `gaborKernel2D θ ω σ` is Lebesgue integrable on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_gaborKernel2D (θ ω : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    MeasureTheory.Integrable (gaborKernel2D θ ω σ) MeasureTheory.volume := by
  have hb : 0 < 1 / (2 * σ ^ 2) := by positivity
  refine (integrable_gaussian2D hb).mono' (measurable_gaborKernel2D θ ω σ).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, show -(1 / (2 * σ ^ 2)) * ((x 0) ^ 2 + (x 1) ^ 2) =
    -((x 0) ^ 2 + (x 1) ^ 2) / (2 * σ ^ 2) by ring]
  exact abs_gaborKernel2D_le θ ω σ x

/-- For nonzero scale `σ ≠ 0`, `x ↦ |gaborKernel2D θ ω σ x|` is Lebesgue integrable. -/
theorem integrable_abs_gaborKernel2D (θ ω : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    MeasureTheory.Integrable (fun x ↦ |gaborKernel2D θ ω σ x|) MeasureTheory.volume :=
  (integrable_gaborKernel2D θ ω hσ).abs

/-! ### Two-Dimensional Gabor Convolution and Filter Banks -/

/-- Two-dimensional Gabor filter convolution `(f ⋆ G_{θ, ω, σ})(x)` against Lebesgue measure on
`EuclideanSpace ℝ (Fin 2)`. -/
def gaborFilterConv2D (θ ω σ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  MeasureTheory.convolution f (gaborKernel2D θ ω σ) (ContinuousLinearMap.mul ℝ ℝ)
    MeasureTheory.volume

/-- Unfolding lemma for `gaborFilterConv2D`. -/
theorem gaborFilterConv2D_def (θ ω σ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    gaborFilterConv2D θ ω σ f = MeasureTheory.convolution f (gaborKernel2D θ ω σ)
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume := rfl

/-- Pointwise integral formula for `gaborFilterConv2D`. -/
@[simp, grind =]
theorem gaborFilterConv2D_apply (θ ω σ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gaborFilterConv2D θ ω σ f x = ∫ t, f t * gaborKernel2D θ ω σ (x - t) := rfl

/-- Sum of 2D Gabor filter convolutions across a finite list of `(θ, ω)` filter parameters. -/
def gaborFilterBank2D (params : List (ℝ × ℝ)) (σ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (params.map fun p ↦ gaborFilterConv2D p.1 p.2 σ f x).sum

/-- Unfolding lemma for `gaborFilterBank2D`. -/
@[simp, grind =]
theorem gaborFilterBank2D_def (params : List (ℝ × ℝ)) (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaborFilterBank2D params σ f x =
      (params.map fun p ↦ gaborFilterConv2D p.1 p.2 σ f x).sum := rfl

/-- Empty parameter list yields zero response for `gaborFilterBank2D`. -/
theorem gaborFilterBank2D_nil (σ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : gaborFilterBank2D [] σ f x = 0 := rfl

/-- Cons decomposition for `gaborFilterBank2D`. -/
theorem gaborFilterBank2D_cons (p : ℝ × ℝ) (params : List (ℝ × ℝ)) (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaborFilterBank2D (p :: params) σ f x =
      gaborFilterConv2D p.1 p.2 σ f x + gaborFilterBank2D params σ f x := rfl

/-- Append decomposition for `gaborFilterBank2D`. -/
theorem gaborFilterBank2D_append (params₁ params₂ : List (ℝ × ℝ)) (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaborFilterBank2D (params₁ ++ params₂) σ f x =
      gaborFilterBank2D params₁ σ f x + gaborFilterBank2D params₂ σ f x := by
  simp [gaborFilterBank2D_def]

/-- Integrability of the Gabor convolution integrand for bounded measurable images when `σ ≠ 0`. -/
theorem gaborFilterConv2D_integrable (θ ω σ : ℝ) (hσ : σ ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hf_bound : ∀ y, |f y| ≤ M) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun t ↦ f t * gaborKernel2D θ ω σ (x - t)) volume := by
  have hk_meas : AEStronglyMeasurable (fun t ↦ gaborKernel2D θ ω σ (x - t)) volume :=
    ((continuous_gaborKernel2D θ ω σ).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hdom : Integrable (fun t ↦ M * |gaborKernel2D θ ω σ (x - t)|) volume :=
    ((integrable_abs_gaborKernel2D θ ω hσ).comp_sub_left x).const_mul M
  refine hdom.mono' (hf_meas.mul hk_meas) (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hf_bound t) (abs_nonneg _)

/-- Pointwise `L^∞`–`L^1` convolution bound for `gaborFilterConv2D`: if `∀ y, |f y| ≤ M` and
`AEStronglyMeasurable f volume` (with `σ ≠ 0`), then
`|gaborFilterConv2D θ ω σ f x| ≤ M * ∫ y, |gaborKernel2D θ ω σ y|`. -/
theorem gaborFilterConv2D_bound (θ ω σ : ℝ) (hσ : σ ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hf_bound : ∀ y, |f y| ≤ M) (x : EuclideanSpace ℝ (Fin 2)) :
    |gaborFilterConv2D θ ω σ f x| ≤ M * ∫ y, |gaborKernel2D θ ω σ y| := by
  rw [gaborFilterConv2D_apply, ← Real.norm_eq_abs]
  have hint := gaborFilterConv2D_integrable θ ω σ hσ hf_meas hf_bound x
  have hdom : Integrable (fun t ↦ M * |gaborKernel2D θ ω σ (x - t)|) volume :=
    ((integrable_abs_gaborKernel2D θ ω hσ).comp_sub_left x).const_mul M
  calc ‖∫ t, f t * gaborKernel2D θ ω σ (x - t)‖
      ≤ ∫ t, ‖f t * gaborKernel2D θ ω σ (x - t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, M * |gaborKernel2D θ ω σ (x - t)| := by
        refine integral_mono hint.norm hdom fun t ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hf_bound t) (abs_nonneg _)
    _ = M * ∫ t, |gaborKernel2D θ ω σ (x - t)| := integral_const_mul _ _
    _ = M * ∫ y, |gaborKernel2D θ ω σ y| := by
        congr 1; exact integral_sub_left_eq_self (fun y ↦ |gaborKernel2D θ ω σ y|) volume x

/-- Pointwise bound on a Gabor filter bank response for bounded measurable images. -/
theorem gaborFilterBank2D_bound (params : List (ℝ × ℝ)) (σ : ℝ) (hσ : σ ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hf_bound : ∀ y, |f y| ≤ M) (x : EuclideanSpace ℝ (Fin 2)) :
    |gaborFilterBank2D params σ f x| ≤
      (params.map fun p ↦ M * ∫ y, |gaborKernel2D p.1 p.2 σ y|).sum := by
  induction params with
  | nil => simp
  | cons p ps ih =>
    rw [gaborFilterBank2D_cons, List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans
      (add_le_add (gaborFilterConv2D_bound p.1 p.2 σ hσ hf_meas hf_bound x) ih)

private lemma coord_sub_sq_le (x x₀ t : EuclideanSpace ℝ (Fin 2))
    (hx : x ∈ Metric.ball x₀ 1) (i : Fin 2) :
    (t i - x₀ i) ^ 2 ≤ 2 * (x i - t i) ^ 2 + 2 := by
  have hi : |x i - x₀ i| ≤ 1 := by
    have h := PiLp.norm_apply_le (x - x₀) i
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h
    exact h.trans (Metric.mem_ball.mp hx).le
  have hbd := abs_le.mp hi
  nlinarith [sq_nonneg ((x i - t i) + (x i - x₀ i))]

/-- Convolution of a bounded measurable image with `gaborKernel2D` (`σ ≠ 0`) is continuous on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_gaborFilterConv2D (θ ω σ : ℝ) (hσ : σ ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hf_bound : ∀ y, |f y| ≤ M) :
    Continuous (gaborFilterConv2D θ ω σ f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bound 0)
  let bound : EuclideanSpace ℝ (Fin 2) → ℝ := fun t ↦ (M * Real.exp (1 / σ ^ 2)) *
    Real.exp (-(1 / (4 * σ ^ 2)) * ((t 0 - x₀ 0) ^ 2 + (t 1 - x₀ 1) ^ 2))
  have hmeas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (fun t ↦ f t * gaborKernel2D θ ω σ (x - t)) volume :=
    Eventually.of_forall fun x ↦ hf_meas.mul
      ((continuous_gaborKernel2D θ ω σ).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hle : ∀ᶠ x in 𝓝 x₀,
      ∀ᵐ t ∂volume, ‖f t * gaborKernel2D θ ω σ (x - t)‖ ≤ bound t := by
    refine eventually_of_mem (Metric.ball_mem_nhds x₀ zero_lt_one) fun x hx ↦
      Eventually.of_forall fun t ↦ ?_
    have hsq0 := coord_sub_sq_le x x₀ t hx 0
    have hsq1 := coord_sub_sq_le x x₀ t hx 1
    have hexp_arg : -((x 0 - t 0) ^ 2 + (x 1 - t 1) ^ 2) / (2 * σ ^ 2) ≤
        1 / σ ^ 2 + -(1 / (4 * σ ^ 2)) * ((t 0 - x₀ 0) ^ 2 + (t 1 - x₀ 1) ^ 2) := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * σ ^ 2)]
      have hmul : (1 / σ ^ 2 + -(1 / (4 * σ ^ 2)) * ((t 0 - x₀ 0) ^ 2 + (t 1 - x₀ 1) ^ 2)) *
          (2 * σ ^ 2) = 2 - ((t 0 - x₀ 0) ^ 2 + (t 1 - x₀ 1) ^ 2) / 2 := by field_simp; ring
      rw [hmul]; linarith
    have hexp : Real.exp (-((x 0 - t 0) ^ 2 + (x 1 - t 1) ^ 2) / (2 * σ ^ 2)) ≤
        Real.exp (1 / σ ^ 2) *
          Real.exp (-(1 / (4 * σ ^ 2)) * ((t 0 - x₀ 0) ^ 2 + (t 1 - x₀ 1) ^ 2)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp_arg
    rw [Real.norm_eq_abs, abs_mul]
    have hk := abs_gaborKernel2D_le θ ω σ (x - t)
    simp only [PiLp.sub_apply] at hk
    calc |f t| * |gaborKernel2D θ ω σ (x - t)|
        ≤ M * Real.exp (-((x 0 - t 0) ^ 2 + (x 1 - t 1) ^ 2) / (2 * σ ^ 2)) :=
          mul_le_mul (hf_bound t) hk (abs_nonneg _) hM0
      _ ≤ M * (Real.exp (1 / σ ^ 2) *
            Real.exp (-(1 / (4 * σ ^ 2)) * ((t 0 - x₀ 0) ^ 2 + (t 1 - x₀ 1) ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp hM0
      _ = bound t := by ring
  have hint_bound : Integrable bound volume := by
    have hb : 0 < 1 / (4 * σ ^ 2) := by positivity
    have hshift : Integrable (fun t : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-(1 / (4 * σ ^ 2)) * ((t 0 - x₀ 0) ^ 2 + (t 1 - x₀ 1) ^ 2))) volume := by
      simpa [PiLp.sub_apply] using (integrable_gaussian2D hb).comp_sub_right x₀
    exact hshift.const_mul (M * Real.exp (1 / σ ^ 2))
  have hcont : ∀ᵐ t ∂volume, ContinuousAt (fun x ↦ f t * gaborKernel2D θ ω σ (x - t)) x₀ :=
    Eventually.of_forall fun t ↦ (continuous_const.mul
      ((continuous_gaborKernel2D θ ω σ).comp (continuous_id.sub continuous_const))).continuousAt
  exact MeasureTheory.continuousAt_of_dominated hmeas hle hint_bound hcont

/-- Any Gabor filter bank response of a bounded measurable image (`σ ≠ 0`) is continuous on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_gaborFilterBank2D (params : List (ℝ × ℝ)) (σ : ℝ) (hσ : σ ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hf_bound : ∀ y, |f y| ≤ M) :
    Continuous (gaborFilterBank2D params σ f) := by
  induction params with
  | nil => change Continuous (fun _ ↦ (0 : ℝ)); exact continuous_const
  | cons p ps ih =>
    change Continuous (fun x ↦ gaborFilterConv2D p.1 p.2 σ f x + gaborFilterBank2D ps σ f x)
    exact (continuous_gaborFilterConv2D p.1 p.2 σ hσ hf_meas hf_bound).add ih

/-- Every Gabor filter bank response of a bounded measurable image (`σ ≠ 0`) lies in
`L^∞(Ω)` (`MemLp ... ⊤ (volume.restrict Ω)`) on any planar open domain `Ω`. -/
theorem gaborFilterBank2D_memLp_top (Ω : ImageDomain2D) (params : List (ℝ × ℝ))
    (σ : ℝ) (hσ : σ ≠ 0) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {M : ℝ} (hf_bound : ∀ y, |f y| ≤ M) :
    MeasureTheory.MemLp (gaborFilterBank2D params σ f) ⊤
      (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  refine MeasureTheory.memLp_top_of_bound
    (continuous_gaborFilterBank2D params σ hσ hf_meas hf_bound).measurable.aestronglyMeasurable
    (params.map fun p ↦ M * ∫ y, |gaborKernel2D p.1 p.2 σ y|).sum
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; exact gaborFilterBank2D_bound params σ hσ hf_meas hf_bound x

/-- Canonical `L^∞(Ω)` element associated with a 2D Gabor filter bank response. -/
noncomputable def gaborFilterBankLp (Ω : ImageDomain2D) (params : List (ℝ × ℝ))
    (σ : ℝ) (hσ : σ ≠ 0) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {M : ℝ} (hf_bound : ∀ y, |f y| ≤ M) :
    MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (gaborFilterBank2D_memLp_top Ω params σ hσ hf_meas hf_bound).toLp (gaborFilterBank2D params σ f)

/-- Almost-everywhere equality between `gaborFilterBankLp` and `gaborFilterBank2D` on `Ω`. -/
theorem gaborFilterBankLp_ae_eq (Ω : ImageDomain2D) (params : List (ℝ × ℝ))
    (σ : ℝ) (hσ : σ ≠ 0) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {M : ℝ} (hf_bound : ∀ y, |f y| ≤ M) :
    (gaborFilterBankLp Ω params σ hσ hf_meas hf_bound : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      gaborFilterBank2D params σ f :=
  (gaborFilterBank2D_memLp_top Ω params σ hσ hf_meas hf_bound).coeFn_toLp

/-! ### Three-Channel Gabor Filter Bank and Regularization Parameters -/

/-- First-channel Gabor filter `(θ, ω)` parameter pairs `{(0, √2/4), (π/4, √2/2)}` for `φ₁`. -/
def gaborParamsChannel1 : List (ℝ × ℝ) :=
  [(0, Real.sqrt 2 / 4), (Real.pi / 4, Real.sqrt 2 / 2)]

/-- Second-channel Gabor filter `(θ, ω)` parameter pair `{(0, √2/8)}` for `φ₂`. -/
def gaborParamsChannel2 : List (ℝ × ℝ) := [(0, Real.sqrt 2 / 8)]

/-- Third-channel Gabor filter `(θ, ω)` parameter pairs
`{(0, √2/32), (0, √2/16), (π/4, √2/64), (π/4, √2/32)}` for `φ₃`. -/
def gaborParamsChannel3 : List (ℝ × ℝ) :=
  [(0, Real.sqrt 2 / 32), (0, Real.sqrt 2 / 16),
    (Real.pi / 4, Real.sqrt 2 / 64), (Real.pi / 4, Real.sqrt 2 / 32)]

/-- Three-channel Gabor filter bank configuration `(φ₁, φ₂, φ₃)` for texture segmentation. -/
def paperGaborFilterBank : Fin 3 → List (ℝ × ℝ) :=
  ![gaborParamsChannel1, gaborParamsChannel2, gaborParamsChannel3]

/-- Combined list of all seven `(θ, ω)` Gabor filter parameters across the three channels. -/
def paperGaborAllParams : List (ℝ × ℝ) :=
  gaborParamsChannel1 ++ gaborParamsChannel2 ++ gaborParamsChannel3

/-- Total variation regularisation parameter `λ = 0.2 = 1 / 5` used with Gabor lifting. -/
def paperGaborLambda : ℝ := 1 / 5

/-- Total variation regularisation parameter `λ = 0.5 = 1 / 2` used for the MCV baseline. -/
def paperMCVLambda : ℝ := 1 / 2

/-- Channel 1 uses exactly 2 Gabor filters. -/
@[simp] theorem gaborParamsChannel1_length : gaborParamsChannel1.length = 2 := rfl

/-- Channel 2 uses exactly 1 Gabor filter. -/
@[simp] theorem gaborParamsChannel2_length : gaborParamsChannel2.length = 1 := rfl

/-- Channel 3 uses exactly 4 Gabor filters. -/
@[simp] theorem gaborParamsChannel3_length : gaborParamsChannel3.length = 4 := rfl

/-- The combined parameter list contains all 7 Gabor filters. -/
@[simp] theorem paperGaborAllParams_length : paperGaborAllParams.length = 7 := rfl

/-- The total number of Gabor filters across all three channels is `2 + 1 + 4 = 7`. -/
@[simp]
theorem paperGaborFilterBank_total_length :
    (∑ k : Fin 3, (paperGaborFilterBank k).length) = 7 := by
  simp [paperGaborFilterBank, Fin.sum_univ_three]

private lemma sqrt2_div_ne {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Real.sqrt 2 / a ≠ Real.sqrt 2 / b := by
  intro heq; rw [div_eq_div_iff ha hb] at heq
  exact hab (mul_left_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos) heq).symm

private lemma pi_div_four_ne_zero : Real.pi / 4 ≠ 0 :=
  div_ne_zero Real.pi_ne_zero (by norm_num)

private lemma pair_ne_of_pi_div_four_left {a b : ℝ} : (0, a) ≠ (Real.pi / 4, b) :=
  fun h ↦ pi_div_four_ne_zero (Prod.mk.inj h).1.symm

private lemma pair_ne_of_pi_div_four_right {a b : ℝ} : (Real.pi / 4, a) ≠ (0, b) :=
  fun h ↦ pi_div_four_ne_zero (Prod.mk.inj h).1

private lemma pair_ne_of_sqrt2_div {θ a b : ℝ} (ha : a ≠ 0 := by norm_num)
    (hb : b ≠ 0 := by norm_num) (hab : a ≠ b := by norm_num) :
    (θ, Real.sqrt 2 / a) ≠ (θ, Real.sqrt 2 / b) :=
  fun h ↦ sqrt2_div_ne ha hb hab (Prod.mk.inj h).2

/-- All 7 `(θ, ω)` parameter pairs in `paperGaborAllParams` are pairwise distinct (`List.Nodup`). -/
theorem paperGaborAllParams_nodup : paperGaborAllParams.Nodup := by
  simp only [paperGaborAllParams, gaborParamsChannel1, gaborParamsChannel2, gaborParamsChannel3,
    List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
  refine ⟨⟨pair_ne_of_pi_div_four_left, pair_ne_of_sqrt2_div, pair_ne_of_sqrt2_div,
      pair_ne_of_sqrt2_div, pair_ne_of_pi_div_four_left, pair_ne_of_pi_div_four_left⟩,
    ⟨pair_ne_of_pi_div_four_right, pair_ne_of_pi_div_four_right, pair_ne_of_pi_div_four_right,
      pair_ne_of_sqrt2_div, pair_ne_of_sqrt2_div⟩,
    ⟨pair_ne_of_sqrt2_div, pair_ne_of_sqrt2_div,
      pair_ne_of_pi_div_four_left, pair_ne_of_pi_div_four_left⟩,
    ⟨pair_ne_of_sqrt2_div, pair_ne_of_pi_div_four_left, pair_ne_of_pi_div_four_left⟩,
    ⟨pair_ne_of_pi_div_four_left, pair_ne_of_pi_div_four_left⟩, pair_ne_of_sqrt2_div⟩

private lemma mem_paperGaborFilterBank_iff (k : Fin 3) (p : ℝ × ℝ) :
    p ∈ paperGaborFilterBank k ↔
      (k = 0 ∧ (p = (0, Real.sqrt 2 / 4) ∨ p = (Real.pi / 4, Real.sqrt 2 / 2))) ∨
      (k = 1 ∧ p = (0, Real.sqrt 2 / 8)) ∨
      (k = 2 ∧ (p = (0, Real.sqrt 2 / 32) ∨ p = (0, Real.sqrt 2 / 16) ∨
        p = (Real.pi / 4, Real.sqrt 2 / 64) ∨ p = (Real.pi / 4, Real.sqrt 2 / 32))) := by
  fin_cases k <;>
    simp [paperGaborFilterBank, gaborParamsChannel1, gaborParamsChannel2, gaborParamsChannel3]

/-- Every filter in `paperGaborAllParams` has strictly positive spatial frequency `0 < ω`. -/
theorem paperGaborAllParams_freq_pos : ∀ p ∈ paperGaborAllParams, 0 < p.2 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  simp only [paperGaborAllParams, gaborParamsChannel1, gaborParamsChannel2, gaborParamsChannel3,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> positivity

/-- Every filter in `paperGaborFilterBank k` has strictly positive spatial frequency `0 < ω`. -/
theorem paperGaborFilterBank_freq_pos (k : Fin 3) : ∀ p ∈ paperGaborFilterBank k, 0 < p.2 := by
  intro p hp
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [mem_paperGaborFilterBank_iff] at hp
  rcases hp with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl | rfl | rfl⟩ <;> positivity

/-- Every filter in `paperGaborFilterBank k` has orientation `θ = 0` or `θ = π / 4`. -/
theorem paperGaborFilterBank_orientation_mem (k : Fin 3) :
    ∀ p ∈ paperGaborFilterBank k, p.1 = 0 ∨ p.1 = Real.pi / 4 := by
  intro p hp; rw [mem_paperGaborFilterBank_iff] at hp
  rcases hp with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl | rfl | rfl⟩ <;> simp

/-- Strict dyadic ordering of the six distinct spatial frequencies across `paperGaborFilterBank`:
`√2 / 64 < √2 / 32 < √2 / 16 < √2 / 8 < √2 / 4 < √2 / 2`. -/
theorem paperGabor_dyadic_freq_order :
    Real.sqrt 2 / 64 < Real.sqrt 2 / 32 ∧ Real.sqrt 2 / 32 < Real.sqrt 2 / 16 ∧
      Real.sqrt 2 / 16 < Real.sqrt 2 / 8 ∧ Real.sqrt 2 / 8 < Real.sqrt 2 / 4 ∧
      Real.sqrt 2 / 4 < Real.sqrt 2 / 2 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact div_lt_div_of_pos_left hs (by norm_num) (by norm_num)

/-- The Gabor segmentation regularisation parameter `paperGaborLambda = 1 / 5` is strictly
positive. -/
theorem paperGaborLambda_pos : 0 < paperGaborLambda := by norm_num [paperGaborLambda]

/-- The Gabor regularisation parameter `paperGaborLambda = 1 / 5` is strictly smaller than the
unfiltered MCV regularisation parameter `paperMCVLambda = 1 / 2`. -/
theorem paperGaborLambda_lt_paperMCVLambda : paperGaborLambda < paperMCVLambda := by
  norm_num [paperGaborLambda, paperMCVLambda]

/-! ### Plane-Wave Convolution and Frequency–Orientation Selectivity -/

/-- Two-dimensional cosine plane wave `cos(ω₀ * (x₀ cos θ₀ + x₁ sin θ₀))` with orientation `θ₀`
and spatial frequency `ω₀`. -/
def planeWave2D (θ₀ ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos (ω₀ * (x 0 * Real.cos θ₀ + x 1 * Real.sin θ₀))

/-- Unfolding lemma for `planeWave2D`. -/
@[simp, grind =]
theorem planeWave2D_def (θ₀ ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeWave2D θ₀ ω₀ x = Real.cos (ω₀ * (x 0 * Real.cos θ₀ + x 1 * Real.sin θ₀)) := rfl

/-- Every plane wave `planeWave2D θ₀ ω₀` is bounded in magnitude by `1`. -/
theorem abs_planeWave2D_le_one (θ₀ ω₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    |planeWave2D θ₀ ω₀ x| ≤ 1 := Real.abs_cos_le_one _

/-- Every plane wave `planeWave2D θ₀ ω₀` is continuous. -/
theorem continuous_planeWave2D (θ₀ ω₀ : ℝ) : Continuous (planeWave2D θ₀ ω₀) := by
  unfold planeWave2D
  have h0 := (contDiff_euclideanSpace_coord 0).continuous
  have h1 := (contDiff_euclideanSpace_coord 1).continuous
  exact Real.continuous_cos.comp
    (continuous_const.mul ((h0.mul continuous_const).add (h1.mul continuous_const)))

/-- Every plane wave `planeWave2D θ₀ ω₀` is `AEStronglyMeasurable` with respect to `volume`. -/
theorem aestronglyMeasurable_planeWave2D (θ₀ ω₀ : ℝ) :
    AEStronglyMeasurable (planeWave2D θ₀ ω₀) volume :=
  (continuous_planeWave2D θ₀ ω₀).measurable.aestronglyMeasurable

/-- Positive-frequency resonant amplitude `π σ² exp(-σ² ‖k₀ - k‖² / 2)` between wavevectors
`k₀ = (ω₀ cos θ₀, ω₀ sin θ₀)` and `k = (ω cos θ, ω sin θ)`. -/
def gaborResonantAmplitude (θ₀ ω₀ θ ω σ : ℝ) : ℝ :=
  Real.pi * σ ^ 2 *
    Real.exp (-σ ^ 2 * ((ω₀ * Real.cos θ₀ - ω * Real.cos θ) ^ 2 +
      (ω₀ * Real.sin θ₀ - ω * Real.sin θ) ^ 2) / 2)

/-- Unfolding lemma for `gaborResonantAmplitude`. -/
@[simp, grind =]
theorem gaborResonantAmplitude_def (θ₀ ω₀ θ ω σ : ℝ) :
    gaborResonantAmplitude θ₀ ω₀ θ ω σ = Real.pi * σ ^ 2 *
      Real.exp (-σ ^ 2 * ((ω₀ * Real.cos θ₀ - ω * Real.cos θ) ^ 2 +
        (ω₀ * Real.sin θ₀ - ω * Real.sin θ) ^ 2) / 2) := rfl

/-- Exact real Gabor filter amplitude response on a cosine plane wave:
`π σ² (exp(-σ² ‖k₀ - k‖² / 2) + exp(-σ² ‖k₀ + k‖² / 2))`. -/
def gaborPlaneWaveAmplitude (θ₀ ω₀ θ ω σ : ℝ) : ℝ :=
  Real.pi * σ ^ 2 *
    (Real.exp (-σ ^ 2 * ((ω₀ * Real.cos θ₀ - ω * Real.cos θ) ^ 2 +
        (ω₀ * Real.sin θ₀ - ω * Real.sin θ) ^ 2) / 2) +
      Real.exp (-σ ^ 2 * ((ω₀ * Real.cos θ₀ + ω * Real.cos θ) ^ 2 +
        (ω₀ * Real.sin θ₀ + ω * Real.sin θ) ^ 2) / 2))

/-- Unfolding lemma for `gaborPlaneWaveAmplitude`. -/
@[simp, grind =]
theorem gaborPlaneWaveAmplitude_def (θ₀ ω₀ θ ω σ : ℝ) :
    gaborPlaneWaveAmplitude θ₀ ω₀ θ ω σ = Real.pi * σ ^ 2 *
      (Real.exp (-σ ^ 2 * ((ω₀ * Real.cos θ₀ - ω * Real.cos θ) ^ 2 +
          (ω₀ * Real.sin θ₀ - ω * Real.sin θ) ^ 2) / 2) +
        Real.exp (-σ ^ 2 * ((ω₀ * Real.cos θ₀ + ω * Real.cos θ) ^ 2 +
          (ω₀ * Real.sin θ₀ + ω * Real.sin θ) ^ 2) / 2)) := rfl

private lemma cos_mul_cos_eq (a b : ℝ) :
    Real.cos a * Real.cos b = (Real.cos (a - b) + Real.cos (a + b)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]; ring

private lemma integral_gaussian2D_mul_cos {b : ℝ} (hb : 0 < b) (w₀ w₁ : ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin 2),
        Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) * Real.cos (w₀ * y 0 + w₁ * y 1)) =
      (Real.pi / b) * Real.exp (-(w₀ ^ 2 + w₁ ^ 2) / (4 * b)) := by
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w₀, w₁]
  have hw_inner : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪w, y⟫ = w₀ * y 0 + w₁ * y 1 := by
    intro y; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [w, mul_comm]
  have hw_norm : ‖w‖ ^ 2 = w₀ ^ 2 + w₁ ^ 2 := by
    rw [euclideanSpace_fin2_norm_sq]; simp [w]
  let F : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun y ↦ Complex.exp (-(b : ℂ) * ‖y‖ ^ 2 + Complex.I * ⟪w, y⟫)
  have hF_int : Integrable F volume :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (show 0 < (b : ℂ).re from hb) Complex.I w
  have hF_eq : ∫ y, F y =
      ((Real.pi : ℂ) / (b : ℂ)) ^ (Fintype.card (Fin 2) / 2 : ℂ) *
        Complex.exp (Complex.I ^ 2 * ‖w‖ ^ 2 / (4 * (b : ℂ))) :=
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (show 0 < (b : ℂ).re from hb) Complex.I w
  have hre_comm : (∫ y, (F y).re) = (∫ y, F y).re := by
    change (∫ y, Complex.reCLM (F y)) = Complex.reCLM (∫ y, F y)
    exact Complex.reCLM.integral_comp_comm hF_int
  have hre_integrand : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (F y).re) =
      fun y ↦ Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) * Real.cos (w₀ * y 0 + w₁ * y 1) := by
    ext y; dsimp [F]; rw [Complex.exp_add, Complex.mul_re]
    have h1 : Complex.exp (-(b : ℂ) * ‖y‖ ^ 2) =
        ((Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.ofReal_pow, euclideanSpace_fin2_norm_sq]; push_cast; ring
    have h2 : (Complex.exp (Complex.I * (⟪w, y⟫ : ℂ))).re = Real.cos (w₀ * y 0 + w₁ * y 1) := by
      rw [hw_inner y, mul_comm Complex.I]; exact Complex.exp_ofReal_mul_I_re _
    have h3 : (Complex.exp (-(b : ℂ) * ‖y‖ ^ 2)).im = 0 := by rw [h1, Complex.ofReal_im]
    have h4 : (Complex.exp (-(b : ℂ) * ‖y‖ ^ 2)).re = Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) := by
      rw [h1, Complex.ofReal_re]
    rw [h3, h4, h2, zero_mul, sub_zero]
  have hrhs : ((((Real.pi : ℂ) / (b : ℂ)) ^ (Fintype.card (Fin 2) / 2 : ℂ) *
      Complex.exp (Complex.I ^ 2 * ‖w‖ ^ 2 / (4 * (b : ℂ))))).re =
      (Real.pi / b) * Real.exp (-(w₀ ^ 2 + w₁ ^ 2) / (4 * b)) := by
    have hcard : (Fintype.card (Fin 2) : ℂ) / 2 = 1 := by norm_num
    rw [hcard, Complex.cpow_one, Complex.I_sq, ← Complex.ofReal_pow, hw_norm]
    have hdiv1 : (Real.pi : ℂ) / (b : ℂ) = ((Real.pi / b : ℝ) : ℂ) :=
      (Complex.ofReal_div Real.pi b).symm
    have hdiv2 : (-1 : ℂ) * ((w₀ ^ 2 + w₁ ^ 2 : ℝ) : ℂ) / (4 * (b : ℂ)) =
        (((-(w₀ ^ 2 + w₁ ^ 2) / (4 * b) : ℝ)) : ℂ) := by push_cast; ring
    rw [hdiv1, hdiv2, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hre_integrand, hre_comm, hF_eq, hrhs]

private lemma integrable_gaussian2D_mul_cos {b : ℝ} (hb : 0 < b) (w₀ w₁ : ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) * Real.cos (w₀ * y 0 + w₁ * y 1)) volume := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) * Real.cos (w₀ * y 0 + w₁ * y 1)) := by
    have h0 := (contDiff_euclideanSpace_coord 0).continuous
    have h1 := (contDiff_euclideanSpace_coord 1).continuous
    exact (Real.continuous_exp.comp ((h0.pow 2).add (h1.pow 2) |>.const_mul (-b))).mul
      (Real.continuous_cos.comp ((h0.const_mul w₀).add (h1.const_mul w₁)))
  refine (integrable_gaussian2D hb).mono' hcont.measurable.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

private lemma integrable_gaussian2D_mul_sin_cos {b : ℝ} (hb : 0 < b) (k00 k01 k10 k11 : ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) *
          Real.sin (k00 * y 0 + k01 * y 1) * Real.cos (k10 * y 0 + k11 * y 1)) volume := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) *
        Real.sin (k00 * y 0 + k01 * y 1) * Real.cos (k10 * y 0 + k11 * y 1)) := by
    have h0 := (contDiff_euclideanSpace_coord 0).continuous
    have h1 := (contDiff_euclideanSpace_coord 1).continuous
    exact ((Real.continuous_exp.comp ((h0.pow 2).add (h1.pow 2) |>.const_mul (-b))).mul
      (Real.continuous_sin.comp ((h0.const_mul k00).add (h1.const_mul k01)))).mul
      (Real.continuous_cos.comp ((h0.const_mul k10).add (h1.const_mul k11)))
  refine (integrable_gaussian2D hb).mono' hcont.measurable.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) *
        |Real.sin (k00 * y 0 + k01 * y 1)| * |Real.cos (k10 * y 0 + k11 * y 1)|
      ≤ Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) * 1 * 1 := by
        gcongr <;> [exact Real.abs_sin_le_one _; exact Real.abs_cos_le_one _]
    _ = Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) := by ring

private lemma integral_gaussian2D_mul_sin_cos_zero (b k00 k01 k10 k11 : ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin 2), Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) *
        Real.sin (k00 * y 0 + k01 * y 1) * Real.cos (k10 * y 0 + k11 * y 1)) = 0 := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) *
    Real.sin (k00 * y 0 + k01 * y 1) * Real.cos (k10 * y 0 + k11 * y 1)
  have h1 : (∫ y : EuclideanSpace ℝ (Fin 2), g (-y)) = ∫ y : EuclideanSpace ℝ (Fin 2), g y :=
    MeasureTheory.integral_neg_eq_self g volume
  have hodd : ∀ y : EuclideanSpace ℝ (Fin 2), g (-y) = -g y := by
    intro y; simp only [g, PiLp.neg_apply, neg_sq]
    have hs : k00 * -y 0 + k01 * -y 1 = -(k00 * y 0 + k01 * y 1) := by ring
    have hc : k10 * -y 0 + k11 * -y 1 = -(k10 * y 0 + k11 * y 1) := by ring
    rw [hs, hc, Real.sin_neg, Real.cos_neg]; ring
  simp_rw [hodd, MeasureTheory.integral_neg] at h1
  linarith

private lemma integral_gaussian2D_mul_cos_sigma {σ : ℝ} (hσ : 0 < σ) (u v : ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin 2), Real.exp (-(1 / (2 * σ ^ 2)) * ((y 0) ^ 2 + (y 1) ^ 2)) *
        Real.cos (u * y 0 + v * y 1)) =
      (Real.pi / (1 / (2 * σ ^ 2))) * Real.exp (-σ ^ 2 * (u ^ 2 + v ^ 2) / 2) := by
  rw [integral_gaussian2D_mul_cos (by positivity : 0 < 1 / (2 * σ ^ 2)) u v]
  congr 2; field_simp; ring

/-- Exact closed-form response of the 2D Gabor filter `gaborKernel2D θ ω σ` convolved with
a cosine plane wave `planeWave2D θ₀ ω₀` for `0 < σ`. -/
theorem gaborFilterConv2D_planeWave2D (θ₀ ω₀ θ ω : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gaborFilterConv2D θ ω σ (planeWave2D θ₀ ω₀) x =
      Real.pi * σ ^ 2 *
        (Real.exp (-σ ^ 2 * ((ω₀ * Real.cos θ₀ - ω * Real.cos θ) ^ 2 +
            (ω₀ * Real.sin θ₀ - ω * Real.sin θ) ^ 2) / 2) +
          Real.exp (-σ ^ 2 * ((ω₀ * Real.cos θ₀ + ω * Real.cos θ) ^ 2 +
            (ω₀ * Real.sin θ₀ + ω * Real.sin θ) ^ 2) / 2)) *
        planeWave2D θ₀ ω₀ x := by
  let b : ℝ := 1 / (2 * σ ^ 2)
  have hb : 0 < b := by positivity
  let k00 : ℝ := ω₀ * Real.cos θ₀; let k01 : ℝ := ω₀ * Real.sin θ₀
  let k10 : ℝ := ω * Real.cos θ; let k11 : ℝ := ω * Real.sin θ
  let α : ℝ := k00 * x 0 + k01 * x 1
  have hpw_x : planeWave2D θ₀ ω₀ x = Real.cos α := by
    simp only [planeWave2D_def, α, k00, k01]; ring_nf
  have hshift : gaborFilterConv2D θ ω σ (planeWave2D θ₀ ω₀) x =
      ∫ y : EuclideanSpace ℝ (Fin 2), planeWave2D θ₀ ω₀ (x - y) * gaborKernel2D θ ω σ y := by
    rw [gaborFilterConv2D_apply, ← integral_sub_left_eq_self
      (fun y ↦ planeWave2D θ₀ ω₀ (x - y) * gaborKernel2D θ ω σ y) volume x]
    simp_rw [sub_sub_cancel]
  have hexpand : ∀ y : EuclideanSpace ℝ (Fin 2),
      planeWave2D θ₀ ω₀ (x - y) * gaborKernel2D θ ω σ y =
        Real.cos α * (Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) *
          Real.cos (k00 * y 0 + k01 * y 1) * Real.cos (k10 * y 0 + k11 * y 1)) +
        Real.sin α * (Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) *
          Real.sin (k00 * y 0 + k01 * y 1) * Real.cos (k10 * y 0 + k11 * y 1)) := by
    intro y
    have harg0 : ω₀ * ((x - y) 0 * Real.cos θ₀ + (x - y) 1 * Real.sin θ₀) =
        α - (k00 * y 0 + k01 * y 1) := by simp only [PiLp.sub_apply, α, k00, k01]; ring
    have harg1 : ω * (y 0 * Real.cos θ + y 1 * Real.sin θ) = k10 * y 0 + k11 * y 1 := by
      simp only [k10, k11]; ring
    have hgauss : -((y 0) ^ 2 + (y 1) ^ 2) / (2 * σ ^ 2) = -b * ((y 0) ^ 2 + (y 1) ^ 2) := by
      simp only [b]; ring
    rw [planeWave2D_def, gaborKernel2D_def, harg0, harg1, hgauss, Real.cos_sub]; ring
  have hprod_cos : ∀ y : EuclideanSpace ℝ (Fin 2),
      Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) *
        Real.cos (k00 * y 0 + k01 * y 1) * Real.cos (k10 * y 0 + k11 * y 1) =
        (Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) *
            Real.cos ((k00 - k10) * y 0 + (k01 - k11) * y 1) +
          Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) *
            Real.cos ((k00 + k10) * y 0 + (k01 + k11) * y 1)) / 2 := by
    intro y
    have hcm := cos_mul_cos_eq (k00 * y 0 + k01 * y 1) (k10 * y 0 + k11 * y 1)
    rw [show (k00 * y 0 + k01 * y 1) + (k10 * y 0 + k11 * y 1) =
        (k00 + k10) * y 0 + (k01 + k11) * y 1 by ring,
      show (k00 * y 0 + k01 * y 1) - (k10 * y 0 + k11 * y 1) =
        (k00 - k10) * y 0 + (k01 - k11) * y 1 by ring] at hcm
    rw [mul_assoc, hcm]; ring
  have hint_sub := integrable_gaussian2D_mul_cos hb (k00 - k10) (k01 - k11)
  have hint_add := integrable_gaussian2D_mul_cos hb (k00 + k10) (k01 + k11)
  have hint_even : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) *
        Real.cos (k00 * y 0 + k01 * y 1) * Real.cos (k10 * y 0 + k11 * y 1)) volume :=
    ((hint_sub.add hint_add).div_const 2).congr (Eventually.of_forall fun y ↦ (hprod_cos y).symm)
  have hint_odd := integrable_gaussian2D_mul_sin_cos hb k00 k01 k10 k11
  have hodd_zero := integral_gaussian2D_mul_sin_cos_zero b k00 k01 k10 k11
  have hI1 := integral_gaussian2D_mul_cos_sigma hσ (k00 - k10) (k01 - k11)
  have hI2 := integral_gaussian2D_mul_cos_sigma hσ (k00 + k10) (k01 + k11)
  have hsplit : (∫ y : EuclideanSpace ℝ (Fin 2),
      (Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) *
          Real.cos ((k00 - k10) * y 0 + (k01 - k11) * y 1) +
        Real.exp (-b * ((y 0) ^ 2 + (y 1) ^ 2)) *
          Real.cos ((k00 + k10) * y 0 + (k01 + k11) * y 1)) / 2) =
      ((Real.pi / b) * Real.exp (-σ ^ 2 * ((ω₀ * Real.cos θ₀ - ω * Real.cos θ) ^ 2 +
          (ω₀ * Real.sin θ₀ - ω * Real.sin θ) ^ 2) / 2) +
        (Real.pi / b) * Real.exp (-σ ^ 2 * ((ω₀ * Real.cos θ₀ + ω * Real.cos θ) ^ 2 +
          (ω₀ * Real.sin θ₀ + ω * Real.sin θ) ^ 2) / 2)) / 2 := by
    rw [integral_div, integral_add hint_sub hint_add, hI1, hI2]
  have hpi_b : Real.pi / b / 2 = Real.pi * σ ^ 2 := by simp only [b]; field_simp
  rw [hshift]; simp_rw [hexpand]
  rw [integral_add (hint_even.const_mul _) (hint_odd.const_mul _),
    integral_const_mul, integral_const_mul, hodd_zero, mul_zero, add_zero]
  simp_rw [hprod_cos]; rw [hsplit, hpw_x]
  set E1 : ℝ := Real.exp (-σ ^ 2 * ((ω₀ * Real.cos θ₀ - ω * Real.cos θ) ^ 2 +
      (ω₀ * Real.sin θ₀ - ω * Real.sin θ) ^ 2) / 2)
  set E2 : ℝ := Real.exp (-σ ^ 2 * ((ω₀ * Real.cos θ₀ + ω * Real.cos θ) ^ 2 +
      (ω₀ * Real.sin θ₀ + ω * Real.sin θ) ^ 2) / 2)
  calc Real.cos α * ((Real.pi / b * E1 + Real.pi / b * E2) / 2)
      = (Real.pi / b / 2) * (E1 + E2) * Real.cos α := by ring
    _ = Real.pi * σ ^ 2 * (E1 + E2) * Real.cos α := by rw [hpi_b]

/-- Amplitude-factor form of `gaborFilterConv2D_planeWave2D`. -/
theorem gaborFilterConv2D_planeWave2D_eq_amplitude (θ₀ ω₀ θ ω : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gaborFilterConv2D θ ω σ (planeWave2D θ₀ ω₀) x =
      gaborPlaneWaveAmplitude θ₀ ω₀ θ ω σ * planeWave2D θ₀ ω₀ x :=
  gaborFilterConv2D_planeWave2D θ₀ ω₀ θ ω hσ x

/-- Exact closed-form response of a Gabor filter bank on a cosine plane wave `planeWave2D θ₀ ω₀`. -/
theorem gaborFilterBank2D_planeWave2D (params : List (ℝ × ℝ)) (θ₀ ω₀ : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaborFilterBank2D params σ (planeWave2D θ₀ ω₀) x =
      (params.map fun p ↦ gaborPlaneWaveAmplitude θ₀ ω₀ p.1 p.2 σ).sum *
        planeWave2D θ₀ ω₀ x := by
  induction params with
  | nil => simp
  | cons p ps ih =>
    rw [gaborFilterBank2D_cons, gaborFilterConv2D_planeWave2D_eq_amplitude θ₀ ω₀ p.1 p.2 hσ x, ih,
      List.map_cons, List.sum_cons]
    ring

/-- The positive-frequency resonant Gabor amplitude is always at most `π σ²`. -/
theorem gaborResonantAmplitude_le (θ₀ ω₀ θ ω σ : ℝ) :
    gaborResonantAmplitude θ₀ ω₀ θ ω σ ≤ Real.pi * σ ^ 2 := by
  rw [gaborResonantAmplitude_def]
  have hnonneg : 0 ≤ Real.pi * σ ^ 2 := by positivity
  have harg : -σ ^ 2 * ((ω₀ * Real.cos θ₀ - ω * Real.cos θ) ^ 2 +
      (ω₀ * Real.sin θ₀ - ω * Real.sin θ) ^ 2) / 2 ≤ 0 := by
    have hsq : 0 ≤ σ ^ 2 * ((ω₀ * Real.cos θ₀ - ω * Real.cos θ) ^ 2 +
        (ω₀ * Real.sin θ₀ - ω * Real.sin θ) ^ 2) := by positivity
    linarith
  exact mul_le_of_le_one_right hnonneg (Real.exp_le_one_iff.mpr harg)

/-- For `0 < σ`, `gaborResonantAmplitude θ₀ ω₀ θ ω σ` attains its global maximum `π σ²` if and
only if `(ω cos θ, ω sin θ) = (ω₀ cos θ₀, ω₀ sin θ₀)`. -/
theorem gaborResonantAmplitude_eq_max_iff (θ₀ ω₀ θ ω : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    gaborResonantAmplitude θ₀ ω₀ θ ω σ = Real.pi * σ ^ 2 ↔
      (ω * Real.cos θ, ω * Real.sin θ) = (ω₀ * Real.cos θ₀, ω₀ * Real.sin θ₀) := by
  have hpos : 0 < Real.pi * σ ^ 2 := by positivity
  rw [gaborResonantAmplitude_def]
  constructor
  · intro heq
    have hexp : Real.exp (-σ ^ 2 * ((ω₀ * Real.cos θ₀ - ω * Real.cos θ) ^ 2 +
        (ω₀ * Real.sin θ₀ - ω * Real.sin θ) ^ 2) / 2) = 1 := by nlinarith
    have harg : -σ ^ 2 * ((ω₀ * Real.cos θ₀ - ω * Real.cos θ) ^ 2 +
        (ω₀ * Real.sin θ₀ - ω * Real.sin θ) ^ 2) / 2 = 0 :=
      Real.exp_injective (hexp.trans Real.exp_zero.symm)
    have hsum : (ω₀ * Real.cos θ₀ - ω * Real.cos θ) ^ 2 +
        (ω₀ * Real.sin θ₀ - ω * Real.sin θ) ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left (pow_ne_zero 2 hσ.ne')
    have h1 : ω₀ * Real.cos θ₀ - ω * Real.cos θ = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (ω₀ * Real.sin θ₀ - ω * Real.sin θ)])
    have h2 : ω₀ * Real.sin θ₀ - ω * Real.sin θ = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (ω₀ * Real.cos θ₀ - ω * Real.cos θ)])
    ext <;> dsimp <;> linarith
  · intro hpair; obtain ⟨h1, h2⟩ := Prod.mk.inj hpair; rw [h1, h2]; simp

/-- For `0 < σ`, `gaborResonantAmplitude θ₀ ω₀ θ ω σ < π σ²` whenever
`(ω cos θ, ω sin θ) ≠ (ω₀ cos θ₀, ω₀ sin θ₀)`. -/
theorem gaborResonantAmplitude_lt_max_iff (θ₀ ω₀ θ ω : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    gaborResonantAmplitude θ₀ ω₀ θ ω σ < Real.pi * σ ^ 2 ↔
      (ω * Real.cos θ, ω * Real.sin θ) ≠ (ω₀ * Real.cos θ₀, ω₀ * Real.sin θ₀) := by
  rw [lt_iff_le_and_ne, and_iff_right (gaborResonantAmplitude_le θ₀ ω₀ θ ω σ),
    not_iff_not, gaborResonantAmplitude_eq_max_iff θ₀ ω₀ θ ω hσ]

/-- At an exact wavevector match `(ω cos θ, ω sin θ) = ±(ω₀ cos θ₀, ω₀ sin θ₀)`, the full real
Gabor plane-wave amplitude equals `π σ² (1 + exp(-2 σ² ω₀²))`. -/
theorem gaborPlaneWaveAmplitude_eq_at_match (θ₀ ω₀ θ ω σ : ℝ)
    (hmatch : (ω * Real.cos θ, ω * Real.sin θ) = (ω₀ * Real.cos θ₀, ω₀ * Real.sin θ₀) ∨
      (ω * Real.cos θ, ω * Real.sin θ) = (-(ω₀ * Real.cos θ₀), -(ω₀ * Real.sin θ₀))) :
    gaborPlaneWaveAmplitude θ₀ ω₀ θ ω σ =
      Real.pi * σ ^ 2 * (1 + Real.exp (-2 * σ ^ 2 * ω₀ ^ 2)) := by
  rw [gaborPlaneWaveAmplitude_def]
  have hid : (ω₀ * Real.cos θ₀) ^ 2 + (ω₀ * Real.sin θ₀) ^ 2 = ω₀ ^ 2 := by
    calc (ω₀ * Real.cos θ₀) ^ 2 + (ω₀ * Real.sin θ₀) ^ 2
        = ω₀ ^ 2 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by ring
      _ = ω₀ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rcases hmatch with h | h <;> obtain ⟨h1, h2⟩ := Prod.mk.inj h <;> rw [h1, h2]
  · have hs1 : (ω₀ * Real.cos θ₀ - ω₀ * Real.cos θ₀) ^ 2 +
        (ω₀ * Real.sin θ₀ - ω₀ * Real.sin θ₀) ^ 2 = 0 := by ring
    have hs2 : (ω₀ * Real.cos θ₀ + ω₀ * Real.cos θ₀) ^ 2 +
        (ω₀ * Real.sin θ₀ + ω₀ * Real.sin θ₀) ^ 2 = 4 * ω₀ ^ 2 := by nlinarith
    rw [hs1, hs2]; simp only [mul_zero, zero_div, Real.exp_zero]; ring_nf
  · have hs1 : (ω₀ * Real.cos θ₀ - -(ω₀ * Real.cos θ₀)) ^ 2 +
        (ω₀ * Real.sin θ₀ - -(ω₀ * Real.sin θ₀)) ^ 2 = 4 * ω₀ ^ 2 := by nlinarith
    have hs2 : (ω₀ * Real.cos θ₀ + -(ω₀ * Real.cos θ₀)) ^ 2 +
        (ω₀ * Real.sin θ₀ + -(ω₀ * Real.sin θ₀)) ^ 2 = 0 := by ring
    rw [hs1, hs2]; simp only [mul_zero, zero_div, Real.exp_zero]; ring_nf

/-- At any matched wavevector `(ω cos θ, ω sin θ) = ±(ω₀ cos θ₀, ω₀ sin θ₀)` with `0 < σ`,
the real Gabor plane-wave amplitude strictly exceeds `π σ²`. -/
theorem pi_mul_sq_lt_gaborPlaneWaveAmplitude_at_match (θ₀ ω₀ θ ω : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hmatch : (ω * Real.cos θ, ω * Real.sin θ) = (ω₀ * Real.cos θ₀, ω₀ * Real.sin θ₀) ∨
      (ω * Real.cos θ, ω * Real.sin θ) = (-(ω₀ * Real.cos θ₀), -(ω₀ * Real.sin θ₀))) :
    Real.pi * σ ^ 2 < gaborPlaneWaveAmplitude θ₀ ω₀ θ ω σ := by
  rw [gaborPlaneWaveAmplitude_eq_at_match θ₀ ω₀ θ ω σ hmatch]
  have hpos : 0 < Real.pi * σ ^ 2 := by positivity
  have hexp : 0 < Real.exp (-2 * σ ^ 2 * ω₀ ^ 2) := Real.exp_pos _
  nlinarith

private lemma exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos 1) (by positivity), one_mul, one_mul]
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

/-- Whenever both wavevector differences `‖k₀ - k‖²` and `‖k₀ + k‖²` satisfy `2 ≤ σ² ‖k₀ ± k‖²`,
the off-resonant real Gabor plane-wave amplitude is strictly bounded above by `π σ²`, and hence
strictly below the matched amplitude `gaborPlaneWaveAmplitude θ₀ ω₀ θ₀ ω₀ σ`. -/
theorem gaborPlaneWaveAmplitude_lt_of_sep (θ₀ ω₀ θ ω : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hsep1 : 2 ≤ σ ^ 2 * ((ω₀ * Real.cos θ₀ - ω * Real.cos θ) ^ 2 +
      (ω₀ * Real.sin θ₀ - ω * Real.sin θ) ^ 2))
    (hsep2 : 2 ≤ σ ^ 2 * ((ω₀ * Real.cos θ₀ + ω * Real.cos θ) ^ 2 +
      (ω₀ * Real.sin θ₀ + ω * Real.sin θ) ^ 2)) :
    gaborPlaneWaveAmplitude θ₀ ω₀ θ ω σ < Real.pi * σ ^ 2 := by
  rw [gaborPlaneWaveAmplitude_def]
  have h1 : Real.exp (-σ ^ 2 * ((ω₀ * Real.cos θ₀ - ω * Real.cos θ) ^ 2 +
      (ω₀ * Real.sin θ₀ - ω * Real.sin θ) ^ 2) / 2) < 1 / 2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans_lt exp_neg_one_lt_half
  have h2 : Real.exp (-σ ^ 2 * ((ω₀ * Real.cos θ₀ + ω * Real.cos θ) ^ 2 +
      (ω₀ * Real.sin θ₀ + ω * Real.sin θ) ^ 2) / 2) < 1 / 2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans_lt exp_neg_one_lt_half
  have hpos : 0 < Real.pi * σ ^ 2 := by positivity
  nlinarith

private lemma waveVec_cos_ge {p : ℝ × ℝ} (hp : p ∈ paperGaborAllParams) :
    (1 : ℝ) / 64 ≤ p.2 * Real.cos p.1 := by
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [paperGaborAllParams, gaborParamsChannel1, gaborParamsChannel2, gaborParamsChannel3,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Real.cos_zero, Real.cos_pi_div_four] <;> nlinarith

/-- Distinct filters in `paperGaborAllParams` have distinct 2D wavevectors
`(ω cos θ, ω sin θ)`, separated in squared Euclidean distance by at least `1 / 2048` (and in
sum-wavevector norm squared by at least `1 / 1024`). -/
theorem paperGaborFilterBank_waveVec_sq_dist_ge {p q : ℝ × ℝ}
    (hp : p ∈ paperGaborAllParams) (hq : q ∈ paperGaborAllParams) (hpq : p ≠ q) :
    (1 : ℝ) / 2048 ≤ (p.2 * Real.cos p.1 - q.2 * Real.cos q.1) ^ 2 +
        (p.2 * Real.sin p.1 - q.2 * Real.sin q.1) ^ 2 ∧
      (1 : ℝ) / 1024 ≤ (p.2 * Real.cos p.1 + q.2 * Real.cos q.1) ^ 2 +
        (p.2 * Real.sin p.1 + q.2 * Real.sin q.1) ^ 2 := by
  have hu1 := waveVec_cos_ge hp; have hu2 := waveVec_cos_ge hq
  refine ⟨?_, by nlinarith [sq_nonneg (p.2 * Real.sin p.1 + q.2 * Real.sin q.1)]⟩
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [paperGaborAllParams, gaborParamsChannel1, gaborParamsChannel2, gaborParamsChannel3,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hpq
    | (simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_four, Real.sin_pi_div_four]
       nlinarith)

/-- Unconditional frequency–orientation selectivity of `paperGaborFilterBank` for every `0 < σ`:
the resonant amplitude `gaborResonantAmplitude` on a plane wave matched to filter `p` strictly
exceeds the resonant amplitude at every other filter `q ≠ p` in `paperGaborAllParams`. -/
theorem paperGaborFilterBank_resonant_selectivity {p q : ℝ × ℝ}
    (hp : p ∈ paperGaborAllParams) (hq : q ∈ paperGaborAllParams) (hpq : p ≠ q)
    {σ : ℝ} (hσ : 0 < σ) :
    gaborResonantAmplitude p.1 p.2 q.1 q.2 σ < gaborResonantAmplitude p.1 p.2 p.1 p.2 σ := by
  have hmatch : gaborResonantAmplitude p.1 p.2 p.1 p.2 σ = Real.pi * σ ^ 2 :=
    (gaborResonantAmplitude_eq_max_iff p.1 p.2 p.1 p.2 hσ).mpr rfl
  rw [hmatch, gaborResonantAmplitude_lt_max_iff p.1 p.2 q.1 q.2 hσ]
  intro heq; obtain ⟨he1, he2⟩ := Prod.mk.inj heq
  have hsep := (paperGaborFilterBank_waveVec_sq_dist_ge hp hq hpq).1
  rw [he1, he2] at hsep; norm_num at hsep

/-- Scale-resolved frequency–orientation selectivity of `paperGaborFilterBank` for `64 ≤ σ`:
the full real cosine Gabor amplitude `gaborPlaneWaveAmplitude` on a plane wave matched to
filter `p` strictly exceeds the amplitude at every other filter `q ≠ p` in `paperGaborAllParams`. -/
theorem paperGaborFilterBank_amplitude_selectivity {p q : ℝ × ℝ}
    (hp : p ∈ paperGaborAllParams) (hq : q ∈ paperGaborAllParams) (hpq : p ≠ q)
    {σ : ℝ} (hσ : 64 ≤ σ) :
    gaborPlaneWaveAmplitude p.1 p.2 q.1 q.2 σ < gaborPlaneWaveAmplitude p.1 p.2 p.1 p.2 σ := by
  have hσpos : 0 < σ := by linarith
  have hσ2 : (4096 : ℝ) ≤ σ ^ 2 := by nlinarith
  obtain ⟨hdiff, hadd⟩ := paperGaborFilterBank_waveVec_sq_dist_ge hp hq hpq
  have hsep1 : 2 ≤ σ ^ 2 * ((p.2 * Real.cos p.1 - q.2 * Real.cos q.1) ^ 2 +
      (p.2 * Real.sin p.1 - q.2 * Real.sin q.1) ^ 2) := by nlinarith
  have hsep2 : 2 ≤ σ ^ 2 * ((p.2 * Real.cos p.1 + q.2 * Real.cos q.1) ^ 2 +
      (p.2 * Real.sin p.1 + q.2 * Real.sin q.1) ^ 2) := by nlinarith
  exact (gaborPlaneWaveAmplitude_lt_of_sep p.1 p.2 q.1 q.2 hσpos hsep1 hsep2).trans
    (pi_mul_sq_lt_gaborPlaneWaveAmplitude_at_match p.1 p.2 p.1 p.2 hσpos (Or.inl rfl))

/-! ### End-to-End Three-Phase Gabor Lifting and Variational Segmentation -/

/-- Three-channel Gabor lifting map `f ↦ (φ₁, φ₂, φ₃)` applying `paperGaborFilterBank` at scale
`σ` to a planar image `f : EuclideanSpace ℝ (Fin 2) → ℝ`. -/
def gaborLiftingFun (σ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun k ↦ gaborFilterBank2D (paperGaborFilterBank k) σ f

/-- Unfolding lemma for `gaborLiftingFun`. -/
@[simp, grind =]
theorem gaborLiftingFun_apply (σ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (k : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gaborLiftingFun σ f k x = gaborFilterBank2D (paperGaborFilterBank k) σ f x := rfl

/-- Lift the three Gabor filter bank channels of a bounded measurable image (`σ ≠ 0`) into
`FeatureMaps (EuclideanSpace ℝ (Fin 2)) Ω 3`. -/
noncomputable def gaborFeatureMaps (Ω : ImageDomain2D) (σ : ℝ) (hσ : σ ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hf_bound : ∀ y, |f y| ≤ M) :
    FeatureMaps (EuclideanSpace ℝ (Fin 2)) Ω 3 :=
  fun k ↦ gaborFilterBankLp Ω (paperGaborFilterBank k) σ hσ hf_meas hf_bound

/-- Min-max normalised three-channel Gabor lifting map rescaling each channel `k` from `[m k, M k]`
into `[0, 1]`. -/
def normalizedGaborLiftingFun (m M : Fin 3 → ℝ) (σ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun k x ↦ normalizeUnitInterval (m k) (M k) (gaborLiftingFun σ f k x)

private lemma continuous_normalizeUnitInterval (m M : ℝ) :
    Continuous (normalizeUnitInterval m M) := by
  change Continuous (fun x ↦ normalizeUnitInterval m M x)
  simp_rw [normalizeUnitInterval_def]; split_ifs
  · exact (continuous_id.sub continuous_const).div_const _
  · exact continuous_const

/-- Each channel of `normalizedGaborLiftingFun` lies in `L^∞(Ω)` when `σ ≠ 0` and `[m k, M k]`
encloses the channel values on `Ω`. -/
theorem normalizedGaborLiftingFun_memLp_top (Ω : ImageDomain2D) (m M : Fin 3 → ℝ)
    (σ : ℝ) (hσ : σ ≠ 0) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {B : ℝ} (hf_bound : ∀ y, |f y| ≤ B)
    (hrange : ∀ k : Fin 3, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      m k ≤ gaborLiftingFun σ f k x ∧ gaborLiftingFun σ f k x ≤ M k) (k : Fin 3) :
    MeasureTheory.MemLp (normalizedGaborLiftingFun m M σ f k) ⊤
      (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hcont : Continuous (normalizedGaborLiftingFun m M σ f k) :=
    (continuous_normalizeUnitInterval (m k) (M k)).comp
      (continuous_gaborFilterBank2D (paperGaborFilterBank k) σ hσ hf_meas hf_bound)
  refine MeasureTheory.memLp_top_of_bound hcont.measurable.aestronglyMeasurable 1
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ ?_)
  have hicc := normalizeUnitInterval_mem_Icc (hrange k x hx).1 (hrange k x hx).2
  rw [normalizedGaborLiftingFun, Real.norm_eq_abs, abs_of_nonneg hicc.1]; exact hicc.2

/-- Lift the `[0, 1]`-normalised three-channel Gabor feature maps into
`FeatureMaps (EuclideanSpace ℝ (Fin 2)) Ω 3`. -/
noncomputable def normalizedGaborFeatureMaps (Ω : ImageDomain2D) (m M : Fin 3 → ℝ)
    (σ : ℝ) (hσ : σ ≠ 0) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {B : ℝ} (hf_bound : ∀ y, |f y| ≤ B)
    (hrange : ∀ k : Fin 3, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      m k ≤ gaborLiftingFun σ f k x ∧ gaborLiftingFun σ f k x ≤ M k) :
    FeatureMaps (EuclideanSpace ℝ (Fin 2)) Ω 3 :=
  fun k ↦ (normalizedGaborLiftingFun_memLp_top Ω m M σ hσ hf_meas hf_bound hrange k).toLp
    (normalizedGaborLiftingFun m M σ f k)

/-- Every channel of `normalizedGaborFeatureMaps` takes values in `[0, 1]` almost everywhere on
`Ω`. -/
theorem normalizedGaborFeatureMaps_ae_mem_Icc (Ω : ImageDomain2D) (m M : Fin 3 → ℝ)
    (σ : ℝ) (hσ : σ ≠ 0) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {B : ℝ} (hf_bound : ∀ y, |f y| ≤ B)
    (hrange : ∀ k : Fin 3, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      m k ≤ gaborLiftingFun σ f k x ∧ gaborLiftingFun σ f k x ≤ M k) (k : Fin 3) :
    ∀ᵐ x ∂MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      normalizedGaborFeatureMaps Ω m M σ hσ hf_meas hf_bound hrange k x ∈ Set.Icc (0 : ℝ) 1 := by
  have hae := (normalizedGaborLiftingFun_memLp_top Ω m M σ hσ hf_meas hf_bound hrange k).coeFn_toLp
  filter_upwards [hae, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxp
  change (normalizedGaborLiftingFun_memLp_top Ω m M σ hσ hf_meas hf_bound hrange k).toLp
    (normalizedGaborLiftingFun m M σ f k) x ∈ Set.Icc (0 : ℝ) 1
  rw [hx]; exact normalizeUnitInterval_mem_Icc (hrange k x hxp).1 (hrange k x hxp).2

/-- Three-phase Gabor variational segmentation energy `R_{φ, λ}(u)` with `λ = paperGaborLambda`
(`1 / 5`) on `BV(Ω)^3`. -/
def gaborSegmentationEnergy (Ω : ImageDomain2D) (φ : FeatureMaps (EuclideanSpace ℝ (Fin 2)) Ω 3)
    (u : Fin 3 → TauCeti.BV volume Ω) : EReal :=
  reducedEnergy Ω φ paperGaborLambda u

/-- Unfolding lemma for `gaborSegmentationEnergy`. -/
@[simp, grind =]
theorem gaborSegmentationEnergy_def (Ω : ImageDomain2D)
    (φ : FeatureMaps (EuclideanSpace ℝ (Fin 2)) Ω 3) (u : Fin 3 → TauCeti.BV volume Ω) :
    gaborSegmentationEnergy Ω φ u = reducedEnergy Ω φ paperGaborLambda u := rfl

/-- For every admissible tuple `u ∈ admissibleSet Ω 3`, `gaborSegmentationEnergy Ω φ u ≥ 0`. -/
theorem gaborSegmentationEnergy_nonneg_of_mem (Ω : ImageDomain2D)
    (φ : FeatureMaps (EuclideanSpace ℝ (Fin 2)) Ω 3)
    {u : Fin 3 → TauCeti.BV volume Ω} (hu : u ∈ admissibleSet Ω 3) :
    0 ≤ gaborSegmentationEnergy Ω φ u :=
  reducedEnergy_nonneg_of_mem φ paperGaborLambda_pos.le hu

/-- `gaborSegmentationEnergy Ω φ u < ⊤` if and only if `u ∈ admissibleSet Ω 3`. -/
theorem gaborSegmentationEnergy_lt_top_iff (Ω : ImageDomain2D)
    (φ : FeatureMaps (EuclideanSpace ℝ (Fin 2)) Ω 3) (u : Fin 3 → TauCeti.BV volume Ω) :
    gaborSegmentationEnergy Ω φ u < ⊤ ↔ u ∈ admissibleSet Ω 3 :=
  reducedEnergy_lt_top_iff φ paperGaborLambda u

/-- On a finite-volume domain `Ω` (`volume Ω ≠ ⊤`), the fidelity infimum in
`gaborSegmentationEnergy Ω φ u` is attained at `canonicalFidelityMinimizer hΩ u φ`. -/
theorem gaborSegmentationEnergy_eq_fidelity_canonical (Ω : ImageDomain2D)
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    (φ : FeatureMaps (EuclideanSpace ℝ (Fin 2)) Ω 3)
    {u : Fin 3 → TauCeti.BV volume Ω} (hu : u ∈ admissibleSet Ω 3) :
    gaborSegmentationEnergy Ω φ u =
      ((paperGaborLambda * tvRegularizerReal Ω u +
        fidelityTerm Ω φ u (canonicalFidelityMinimizer hΩ u φ).1
          (canonicalFidelityMinimizer hΩ u φ).2 : ℝ) : EReal) := by
  rw [gaborSegmentationEnergy_def, reducedEnergy_of_mem Ω φ paperGaborLambda hu,
    fidelityInf_eq_fidelityTerm_canonical hΩ φ hu]

/-- When three binary phase fields `(u₁, u₂, u₃)` satisfy `∑ k, u_k(x) = 1` on `Ω`, the
background region `Σ₀` is empty and `Σ₁, Σ₂, Σ₃` form a pairwise disjoint three-phase
partition covering `Ω`. -/
theorem threePhasePartition_of_binary_sum_eq_one (Ω : ImageDomain2D)
    (u : Fin 3 → TauCeti.BV volume Ω)
    (hbin : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      (∀ k : Fin 3, u k x = 0 ∨ u k x = 1) ∧ ∑ k : Fin 3, u k x = 1) :
    partitionRegion Ω u 0 = ∅ ∧
      (Pairwise fun j k : Fin 3 ↦
        Disjoint (partitionRegion Ω u j.succ) (partitionRegion Ω u k.succ)) ∧
      (partitionRegion Ω u 1 ∪ partitionRegion Ω u 2 ∪ partitionRegion Ω u 3) =
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hcov := iUnion_partitionRegion_eq_of_binary_partition Ω u
    (fun x hx ↦ ⟨(hbin x hx).1, (hbin x hx).2.le⟩)
  have hbg : partitionRegion Ω u 0 = ∅ := by
    ext x; simp only [mem_partitionRegion_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hlt; have h0 := hlt 1 (by decide)
    change u 0 x < 1 - ∑ k : Fin 3, u k x at h0
    rw [(hbin x hx).2, sub_self] at h0
    rcases (hbin x hx).1 0 with hz | ho <;> linarith
  have hdisj : Pairwise fun j k : Fin 3 ↦
      Disjoint (partitionRegion Ω u j.succ) (partitionRegion Ω u k.succ) :=
    fun j k hjk ↦ pairwise_disjoint_partitionRegion Ω u fun h ↦ hjk (Fin.succ_inj.mp h)
  have hunion : (partitionRegion Ω u 1 ∪ partitionRegion Ω u 2 ∪ partitionRegion Ω u 3) =
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hcov]; ext x; simp only [Set.mem_union, Set.mem_iUnion]; constructor
    · rintro ((h | h) | h)
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
    · rintro ⟨k, hk⟩; fin_cases k
      · change x ∈ partitionRegion Ω u 0 at hk; rw [hbg] at hk; exact False.elim hk
      · exact Or.inl (Or.inl hk)
      · exact Or.inl (Or.inr hk)
      · exact Or.inr hk
  exact ⟨hbg, hdisj, hunion⟩

/-- Channel gain of Gabor channel `k : Fin 3` on a plane wave with parameters `(θ₀, ω₀)` at
scale `σ`. -/
def channelPlaneWaveGain (k : Fin 3) (θ₀ ω₀ σ : ℝ) : ℝ :=
  ((paperGaborFilterBank k).map fun p ↦ gaborPlaneWaveAmplitude θ₀ ω₀ p.1 p.2 σ).sum

/-- Exact response of the `k`-th Gabor channel on `planeWave2D θ₀ ω₀`. -/
theorem gaborFilterBank2D_paperChannel_planeWave2D (k : Fin 3) (θ₀ ω₀ : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaborFilterBank2D (paperGaborFilterBank k) σ (planeWave2D θ₀ ω₀) x =
      channelPlaneWaveGain k θ₀ ω₀ σ * planeWave2D θ₀ ω₀ x :=
  gaborFilterBank2D_planeWave2D (paperGaborFilterBank k) θ₀ ω₀ hσ x

/-- Representative `(θ, ω)` texture parameters associated with the three Gabor channels:
`(π/4, √2/2)` for channel 1, `(0, √2/8)` for channel 2, and `(π/4, √2/64)` for channel 3. -/
def paperTextureParams : Fin 3 → ℝ × ℝ :=
  ![(Real.pi / 4, Real.sqrt 2 / 2), (0, Real.sqrt 2 / 8), (Real.pi / 4, Real.sqrt 2 / 64)]

private lemma gaborPlaneWaveAmplitude_nonneg (θ₀ ω₀ θ ω σ : ℝ) :
    0 ≤ gaborPlaneWaveAmplitude θ₀ ω₀ θ ω σ := by
  rw [gaborPlaneWaveAmplitude_def]
  exact mul_nonneg (by positivity) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

private lemma exp_neg_four_lt_eighth : Real.exp (-4) < 1 / 8 := by
  have h1 : Real.exp (-1) < 1 / 2 := exp_neg_one_lt_half
  have h0 : 0 ≤ Real.exp (-1) := (Real.exp_pos (-1)).le
  have h2 : Real.exp (-1) ^ 2 < 1 / 4 := by nlinarith
  have h4 : Real.exp (-4) = Real.exp (-1) ^ 4 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [h4]; nlinarith

private lemma paperTextureParams_apply (m : Fin 3) :
    (m = 0 ∧ paperTextureParams m = (Real.pi / 4, Real.sqrt 2 / 2)) ∨
    (m = 1 ∧ paperTextureParams m = (0, Real.sqrt 2 / 8)) ∨
    (m = 2 ∧ paperTextureParams m = (Real.pi / 4, Real.sqrt 2 / 64)) := by
  fin_cases m <;> simp [paperTextureParams]

private lemma exp_neg_mul_half_lt_eighth {s d : ℝ} (hsd : 8 ≤ s * d) :
    Real.exp (-s * d / 2) < 1 / 8 :=
  (Real.exp_le_exp.mpr (by linarith)).trans_lt exp_neg_four_lt_eighth

private lemma offChannel_amplitude_lt_quarter (m k : Fin 3) (hkm : k ≠ m) {q : ℝ × ℝ}
    (hq : q ∈ paperGaborFilterBank k) {σ : ℝ} (hσ : 64 ≤ σ) :
    gaborPlaneWaveAmplitude (paperTextureParams m).1 (paperTextureParams m).2 q.1 q.2 σ <
      (1 / 4) * (Real.pi * σ ^ 2) := by
  have hσpos : 0 < σ := by linarith
  have hσ2 : (4096 : ℝ) ≤ σ ^ 2 := by nlinarith
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hdiff : (1 : ℝ) / 128 ≤
      ((paperTextureParams m).2 * Real.cos (paperTextureParams m).1 - q.2 * Real.cos q.1) ^ 2 +
      ((paperTextureParams m).2 * Real.sin (paperTextureParams m).1 - q.2 * Real.sin q.1) ^ 2 := by
    rw [mem_paperGaborFilterBank_iff] at hq
    rcases paperTextureParams_apply m with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · rcases hq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩
      · exact absurd rfl hkm
      all_goals rw [hm]; simp only [Real.cos_pi_div_four, Real.sin_pi_div_four,
        Real.cos_zero, Real.sin_zero]; nlinarith
    · rcases hq with ⟨rfl, rfl | rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩
      · rw [hm]; simp only [Real.cos_zero, Real.sin_zero]; nlinarith
      · rw [hm]; simp only [Real.cos_pi_div_four, Real.sin_pi_div_four,
          Real.cos_zero, Real.sin_zero]; nlinarith
      · exact absurd rfl hkm
      · rw [hm]; simp only [Real.cos_zero, Real.sin_zero]; nlinarith
      · rw [hm]; simp only [Real.cos_zero, Real.sin_zero]; nlinarith
      all_goals rw [hm]; simp only [Real.cos_pi_div_four, Real.sin_pi_div_four,
        Real.cos_zero, Real.sin_zero]; nlinarith
    · rcases hq with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · rw [hm]; simp only [Real.cos_pi_div_four, Real.sin_pi_div_four,
          Real.cos_zero, Real.sin_zero]; nlinarith
      · rw [hm]; simp only [Real.cos_pi_div_four, Real.sin_pi_div_four]; nlinarith
      · rw [hm]; simp only [Real.cos_pi_div_four, Real.sin_pi_div_four,
          Real.cos_zero, Real.sin_zero]; nlinarith
      · exact absurd rfl hkm
  have hadd : (1 : ℝ) / 128 ≤
      ((paperTextureParams m).2 * Real.cos (paperTextureParams m).1 + q.2 * Real.cos q.1) ^ 2 +
      ((paperTextureParams m).2 * Real.sin (paperTextureParams m).1 + q.2 * Real.sin q.1) ^ 2 := by
    have hm_nn : 0 ≤ (paperTextureParams m).2 * Real.cos (paperTextureParams m).1 ∧
        0 ≤ (paperTextureParams m).2 * Real.sin (paperTextureParams m).1 := by
      rcases paperTextureParams_apply m with ⟨_, hm⟩ | ⟨_, hm⟩ | ⟨_, hm⟩ <;> rw [hm] <;>
        simp only [Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_zero, Real.sin_zero] <;>
        constructor <;> positivity
    have hq_nn : 0 ≤ q.2 * Real.cos q.1 ∧ 0 ≤ q.2 * Real.sin q.1 := by
      rw [mem_paperGaborFilterBank_iff] at hq
      rcases hq with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl | rfl | rfl⟩ <;>
        simp only [Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_zero, Real.sin_zero] <;>
        constructor <;> positivity
    nlinarith
  have hsep1 : 8 ≤ σ ^ 2 * (((paperTextureParams m).2 * Real.cos (paperTextureParams m).1 -
      q.2 * Real.cos q.1) ^ 2 + ((paperTextureParams m).2 * Real.sin (paperTextureParams m).1 -
      q.2 * Real.sin q.1) ^ 2) := by nlinarith
  have hsep2 : 8 ≤ σ ^ 2 * (((paperTextureParams m).2 * Real.cos (paperTextureParams m).1 +
      q.2 * Real.cos q.1) ^ 2 + ((paperTextureParams m).2 * Real.sin (paperTextureParams m).1 +
      q.2 * Real.sin q.1) ^ 2) := by nlinarith
  rw [gaborPlaneWaveAmplitude_def]
  have hpi : 0 < Real.pi * σ ^ 2 := by positivity
  nlinarith [exp_neg_mul_half_lt_eighth hsep1, exp_neg_mul_half_lt_eighth hsep2]

private lemma list_sum_lt_of_len_le_four {l : List ℝ} (hlen : l.length ≤ 4) {B : ℝ} (hB : 0 < B)
    (hx : ∀ x ∈ l, x < B / 4) : l.sum < B := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | e⟩⟩⟩⟩
  · simpa using hB
  · have := hx a (by simp); simp; linarith
  · have := hx a (by simp); have := hx b (by simp); simp; linarith
  · have := hx a (by simp); have := hx b (by simp); have := hx c (by simp); simp; linarith
  · have := hx a (by simp); have := hx b (by simp); have := hx c (by simp)
    have := hx d (by simp); simp; linarith
  · simp at hlen; omega

/-- Strict three-channel texture dominance at scale `64 ≤ σ`: on each representative texture
plane wave `paperTextureParams m` (`m : Fin 3`), the `m`-th Gabor channel gain strictly exceeds
`π σ²` and strictly exceeds the gain of every other channel `k ≠ m`. -/
theorem paperGabor_channel_dominance {σ : ℝ} (hσ : 64 ≤ σ) (m : Fin 3) :
    Real.pi * σ ^ 2 <
        channelPlaneWaveGain m (paperTextureParams m).1 (paperTextureParams m).2 σ ∧
      ∀ k : Fin 3, k ≠ m →
        channelPlaneWaveGain k (paperTextureParams m).1 (paperTextureParams m).2 σ <
          Real.pi * σ ^ 2 := by
  have hσpos : 0 < σ := by linarith
  have hpi : 0 < Real.pi * σ ^ 2 := by positivity
  constructor
  · fin_cases m
    · change Real.pi * σ ^ 2 <
          gaborPlaneWaveAmplitude (Real.pi / 4) (Real.sqrt 2 / 2) 0 (Real.sqrt 2 / 4) σ +
            (gaborPlaneWaveAmplitude (Real.pi / 4) (Real.sqrt 2 / 2)
              (Real.pi / 4) (Real.sqrt 2 / 2) σ + 0)
      linarith [gaborPlaneWaveAmplitude_nonneg (Real.pi / 4) (Real.sqrt 2 / 2) 0
          (Real.sqrt 2 / 4) σ,
        pi_mul_sq_lt_gaborPlaneWaveAmplitude_at_match (Real.pi / 4) (Real.sqrt 2 / 2)
          (Real.pi / 4) (Real.sqrt 2 / 2) hσpos (Or.inl rfl)]
    · change Real.pi * σ ^ 2 <
          gaborPlaneWaveAmplitude 0 (Real.sqrt 2 / 8) 0 (Real.sqrt 2 / 8) σ + 0
      linarith [pi_mul_sq_lt_gaborPlaneWaveAmplitude_at_match 0 (Real.sqrt 2 / 8)
        0 (Real.sqrt 2 / 8) hσpos (Or.inl rfl)]
    · change Real.pi * σ ^ 2 <
          gaborPlaneWaveAmplitude (Real.pi / 4) (Real.sqrt 2 / 64) 0 (Real.sqrt 2 / 32) σ +
            (gaborPlaneWaveAmplitude (Real.pi / 4) (Real.sqrt 2 / 64) 0 (Real.sqrt 2 / 16) σ +
              (gaborPlaneWaveAmplitude (Real.pi / 4) (Real.sqrt 2 / 64)
                  (Real.pi / 4) (Real.sqrt 2 / 64) σ +
                (gaborPlaneWaveAmplitude (Real.pi / 4) (Real.sqrt 2 / 64)
                  (Real.pi / 4) (Real.sqrt 2 / 32) σ + 0)))
      linarith [gaborPlaneWaveAmplitude_nonneg (Real.pi / 4) (Real.sqrt 2 / 64) 0
          (Real.sqrt 2 / 32) σ,
        gaborPlaneWaveAmplitude_nonneg (Real.pi / 4) (Real.sqrt 2 / 64) 0
          (Real.sqrt 2 / 16) σ,
        pi_mul_sq_lt_gaborPlaneWaveAmplitude_at_match (Real.pi / 4) (Real.sqrt 2 / 64)
          (Real.pi / 4) (Real.sqrt 2 / 64) hσpos (Or.inl rfl),
        gaborPlaneWaveAmplitude_nonneg (Real.pi / 4) (Real.sqrt 2 / 64)
          (Real.pi / 4) (Real.sqrt 2 / 32) σ]
  · intro k hkm
    have hlen : ((paperGaborFilterBank k).map
        fun p ↦ gaborPlaneWaveAmplitude (paperTextureParams m).1
          (paperTextureParams m).2 p.1 p.2 σ).length ≤ 4 := by
      rw [List.length_map]; fin_cases k <;> simp [paperGaborFilterBank]
    refine list_sum_lt_of_len_le_four hlen hpi fun y hy ↦ ?_
    rw [List.mem_map] at hy; obtain ⟨q, hq, rfl⟩ := hy
    linarith [offChannel_amplitude_lt_quarter m k hkm hq hσ]

private def openSquare2D (a b : ℝ) : ImageDomain2D where
  carrier := {x : EuclideanSpace ℝ (Fin 2) | a < x 0 ∧ x 0 < a + 1 ∧ b < x 1 ∧ x 1 < b + 1}
  is_open' := by
    have h0 := (contDiff_euclideanSpace_coord 0).continuous
    have h1 := (contDiff_euclideanSpace_coord 1).continuous
    exact (isOpen_Ioi.preimage h0).inter ((isOpen_Iio.preimage h0).inter
      ((isOpen_Ioi.preimage h1).inter (isOpen_Iio.preimage h1)))

private lemma mem_openSquare2D_iff (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (openSquare2D a b : Set (EuclideanSpace ℝ (Fin 2))) ↔
      a < x 0 ∧ x 0 < a + 1 ∧ b < x 1 ∧ x 1 < b + 1 := Iff.rfl

private lemma volume_openSquare2D_pos (a b : ℝ) :
    0 < volume (openSquare2D a b : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (openSquare2D a b).isOpen.measure_pos volume ⟨WithLp.toLp 2 ![a + 1 / 2, b + 1 / 2], ?_⟩
  rw [mem_openSquare2D_iff]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

private lemma disjoint_openSquare2D_of_add_one_le {a₁ a₂ b : ℝ} (h : a₁ + 1 ≤ a₂) :
    Disjoint (openSquare2D a₁ b) (openSquare2D a₂ b) := by
  rw [← Opens.coe_disjoint, Set.disjoint_left]
  intro x hx1 hx2; rw [mem_openSquare2D_iff] at hx1 hx2; linarith

private lemma indicator_threeDisjoint_memBV (R : Fin 3 → ImageDomain2D)
    (hdisj : Pairwise fun i j : Fin 3 ↦ Disjoint (R i) (R j))
    (hdisj01_2 : Disjoint (R 0 ⊔ R 1) (R 2))
    (hΩ_lt : volume ((R 0 ⊔ R 1 ⊔ R 2 : ImageDomain2D) : Set (EuclideanSpace ℝ (Fin 2))) < ⊤)
    (k : Fin 3) :
    TauCeti.MemBV volume (R 0 ⊔ R 1 ⊔ R 2)
        (Set.indicator (R k : Set (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ (1 : ℝ))) ∧
      TauCeti.totalVariationOn volume (R 0 ⊔ R 1 ⊔ R 2)
        (Set.indicator (R k : Set (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ (1 : ℝ))) = 0 := by
  let Ω : ImageDomain2D := (R 0 ⊔ R 1) ⊔ R 2
  let w : EuclideanSpace ℝ (Fin 2) → ℝ :=
    Set.indicator (R k : Set (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ (1 : ℝ))
  have hint : IntegrableOn w Ω volume := by
    rw [integrableOn_indicator_iff (R k).isOpen.measurableSet.nullMeasurableSet]
    have hfin : IsFiniteMeasure
        (volume.restrict ((R k : Set (EuclideanSpace ℝ (Fin 2))) ∩ Ω)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact (measure_mono Set.inter_subset_right).trans_lt hΩ_lt⟩
    exact integrable_const (1 : ℝ)
  have htv_piece : ∀ j : Fin 3, TauCeti.totalVariationOn volume (R j) w = 0 := by
    intro j
    have hae : w =ᵐ[volume.restrict (R j)] fun _ ↦ if k = j then (1 : ℝ) else 0 := by
      filter_upwards [ae_restrict_mem (R j).isOpen.measurableSet] with x hx
      by_cases hkj : k = j
      · subst hkj; simp [w, hx]
      · have hnot : x ∉ (R k : Set (EuclideanSpace ℝ (Fin 2))) :=
          Set.disjoint_left.mp (Opens.coe_disjoint.mpr (hdisj hkj).symm) hx
        simp [w, hkj, hnot]
    rw [TauCeti.totalVariationOn_congr_ae hae, TauCeti.totalVariationOn_const]
  have htv01 : TauCeti.totalVariationOn volume (R 0 ⊔ R 1) w = 0 := by
    rw [TauCeti.totalVariationOn_sup_of_disjoint (hint.mono_set le_sup_left).locallyIntegrableOn
      (hdisj (by decide : (0 : Fin 3) ≠ 1)), htv_piece 0, htv_piece 1, add_zero]
  have htvΩ : TauCeti.totalVariationOn volume Ω w = 0 := by
    rw [TauCeti.totalVariationOn_sup_of_disjoint hint.locallyIntegrableOn hdisj01_2,
      htv01, htv_piece 2, add_zero]
  exact ⟨TauCeti.memBV_iff.mpr ⟨hint, by rw [htvΩ]; exact ENNReal.zero_lt_top⟩, htvΩ⟩

/-- End-to-end three-phase Gabor texture segmentation theorem: on a bounded open planar domain
`Ω = Ω₀ ⊔ Ω₁ ⊔ Ω₂ ⊆ ℝ²` (`0 < volume Ω < ⊤`) carrying a three-texture image `f` built from the
three texture orientations and frequencies of `paperGaborFilterBank`, lifting `f` via
`gaborFeatureMaps` and `[0, 1]`-normalised `normalizedGaborFeatureMaps` at scale `σ = 64` yields
finite nonnegative `gaborSegmentationEnergy` (`λ = 1 / 5`), strictly dominant Gabor channel gains
on every texture, and a three-phase `BV(Ω)^3` segmentation with positive phase volumes. -/
theorem exists_endToEnd_threePhase_gabor_segmentation :
    ∃ (Ω : ImageDomain2D) (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf_meas : AEStronglyMeasurable f volume)
      (hf_bound : ∀ y, |f y| ≤ 1)
      (m M : Fin 3 → ℝ)
      (hrange : ∀ k : Fin 3, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        m k ≤ gaborLiftingFun 64 f k x ∧ gaborLiftingFun 64 f k x ≤ M k)
      (u : Fin 3 → TauCeti.BV volume Ω),
      0 < volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      u ∈ admissibleSet Ω 3 ∧
      tvRegularizerReal Ω u = 0 ∧
      0 ≤ gaborSegmentationEnergy Ω
        (gaborFeatureMaps Ω 64 (by norm_num) hf_meas hf_bound) u ∧
      gaborSegmentationEnergy Ω
        (gaborFeatureMaps Ω 64 (by norm_num) hf_meas hf_bound) u < ⊤ ∧
      0 ≤ gaborSegmentationEnergy Ω
        (normalizedGaborFeatureMaps Ω m M 64 (by norm_num) hf_meas hf_bound hrange) u ∧
      gaborSegmentationEnergy Ω
        (normalizedGaborFeatureMaps Ω m M 64 (by norm_num) hf_meas hf_bound hrange) u < ⊤ ∧
      (∀ k : Fin 3, 0 < volume (partitionRegion Ω u k.succ)) ∧
      volume (partitionRegion Ω u 0) = 0 ∧
      (∀ m : Fin 3, Real.pi * (64 : ℝ) ^ 2 <
          channelPlaneWaveGain m (paperTextureParams m).1 (paperTextureParams m).2 64 ∧
        ∀ k : Fin 3, k ≠ m →
          channelPlaneWaveGain k (paperTextureParams m).1 (paperTextureParams m).2 64 <
            Real.pi * (64 : ℝ) ^ 2) := by
  let R : Fin 3 → ImageDomain2D := ![openSquare2D 0 0, openSquare2D 2 0, openSquare2D 4 0]
  let Ω : ImageDomain2D := (R 0 ⊔ R 1) ⊔ R 2
  have hdisj01_2 : Disjoint (R 0 ⊔ R 1) (R 2) := by
    rw [← Opens.coe_disjoint, Set.disjoint_left]; intro x hx01 hx2
    change x ∈ (openSquare2D 0 0 : Set _) ∨ x ∈ (openSquare2D 2 0 : Set _) at hx01
    change x ∈ (openSquare2D 4 0 : Set _) at hx2
    rcases hx01 with hx0 | hx1 <;> rw [mem_openSquare2D_iff] at * <;> linarith
  have hdisjR : Pairwise fun i j : Fin 3 ↦ Disjoint (R i) (R j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [R]
    · exact absurd rfl hij
    · exact disjoint_openSquare2D_of_add_one_le (by norm_num)
    · exact disjoint_openSquare2D_of_add_one_le (by norm_num)
    · exact (disjoint_openSquare2D_of_add_one_le (by norm_num)).symm
    · exact absurd rfl hij
    · exact disjoint_openSquare2D_of_add_one_le (by norm_num)
    · exact (disjoint_openSquare2D_of_add_one_le (by norm_num)).symm
    · exact (disjoint_openSquare2D_of_add_one_le (by norm_num)).symm
    · exact absurd rfl hij
  have hΩ_sub : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 6 := by
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right]
    change (x ∈ (openSquare2D 0 0 : Set _) ∨ x ∈ (openSquare2D 2 0 : Set _)) ∨
      x ∈ (openSquare2D 4 0 : Set _) at hx
    have hsq : ‖x‖ ^ 2 ≤ 6 ^ 2 := by
      rw [euclideanSpace_fin2_norm_sq]
      rcases hx with (h | h) | h <;> rw [mem_openSquare2D_iff] at h <;> nlinarith
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  have hΩ_lt_top : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
    (measure_mono hΩ_sub).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 6).measure_lt_top
  have hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := hΩ_lt_top.ne
  have hΩ_pos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    (volume_openSquare2D_pos 0 0).trans_le (measure_mono fun x hx ↦ Or.inl (Or.inl hx))
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    if x 0 < 3 / 2 then planeWave2D (paperTextureParams 0).1 (paperTextureParams 0).2 x
    else if x 0 < 7 / 2 then planeWave2D (paperTextureParams 1).1 (paperTextureParams 1).2 x
    else planeWave2D (paperTextureParams 2).1 (paperTextureParams 2).2 x
  have hf_meas : AEStronglyMeasurable f volume := by
    have h0 := (contDiff_euclideanSpace_coord 0).continuous.measurable
    exact ((continuous_planeWave2D _ _).measurable.ite (measurableSet_Iio.preimage h0)
      ((continuous_planeWave2D _ _).measurable.ite (measurableSet_Iio.preimage h0)
        (continuous_planeWave2D _ _).measurable)).aestronglyMeasurable
  have hf_bound : ∀ y, |f y| ≤ 1 := fun y ↦ by
    dsimp [f]; split_ifs <;> exact abs_planeWave2D_le_one _ _ y
  let M : Fin 3 → ℝ := fun k ↦
    ((paperGaborFilterBank k).map fun p ↦ (1 : ℝ) * ∫ y, |gaborKernel2D p.1 p.2 64 y|).sum
  let m : Fin 3 → ℝ := fun k ↦ -M k
  have hrange : ∀ k : Fin 3, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      m k ≤ gaborLiftingFun 64 f k x ∧ gaborLiftingFun 64 f k x ≤ M k := fun k x _ ↦
    abs_le.mp (gaborFilterBank2D_bound (paperGaborFilterBank k) 64 (by norm_num) hf_meas hf_bound x)
  let indFun : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun k ↦ Set.indicator (R k : Set (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ (1 : ℝ))
  have hind_prop := fun k : Fin 3 ↦ indicator_threeDisjoint_memBV R hdisjR hdisj01_2 hΩ_lt_top k
  let u : Fin 3 → TauCeti.BV volume Ω := fun k ↦ TauCeti.BV.ofFunction (indFun k) (hind_prop k).1
  have hu_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ k : Fin 3, u k x = indFun k x :=
    ae_all_iff.mpr fun k ↦ TauCeti.BV.coeFn_ofFunction (indFun k) (hind_prop k).1
  have hind_sum_eq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), ∑ k : Fin 3, indFun k x = 1 := by
    have hmem : ∀ k : Fin 3, ∀ x ∈ (R k : Set (EuclideanSpace ℝ (Fin 2))),
        ∑ j : Fin 3, indFun j x = 1 := fun k x hxk ↦ by
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ Set.indicator_of_notMem
        (Set.disjoint_left.mp (Opens.coe_disjoint.mpr (hdisjR hjk).symm) hxk) _)
        (fun h ↦ False.elim (h (Finset.mem_univ k)))]
      exact Set.indicator_of_mem hxk _
    rintro x ((h | h) | h) <;> [exact hmem 0 x h; exact hmem 1 x h; exact hmem 2 x h]
  have hu_adm : u ∈ admissibleSet Ω 3 := ⟨fun k ↦ by
    filter_upwards [TauCeti.BV.coeFn_ofFunction (indFun k) (hind_prop k).1] with x hx
    rw [hx]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x,
    by filter_upwards [hu_ae, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hmem
       simp_rw [hx]; exact (hind_sum_eq x hmem).le⟩
  have htv_u : tvRegularizerReal Ω u = 0 := by
    rw [tvRegularizerReal_def, tvRegularizer_def]
    have hzero : ∀ k : Fin 3, TauCeti.totalVariationOn volume Ω (u k) = 0 := fun k ↦
      (TauCeti.BV.totalVariationOn_ofFunction (indFun k) (hind_prop k).1).trans (hind_prop k).2
    simp [hzero]
  have hpart_pos : ∀ k : Fin 3, 0 < volume (partitionRegion Ω u k.succ) := by
    classical
    intro k
    have hRk_sub : (R k : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Ω := by
      fin_cases k
      · exact fun x h ↦ Or.inl (Or.inl h)
      · exact fun x h ↦ Or.inl (Or.inr h)
      · exact fun x h ↦ Or.inr h
    have hae_Rk : ∀ᵐ x ∂volume.restrict (R k : Set (EuclideanSpace ℝ (Fin 2))),
        x ∈ partitionRegion Ω u k.succ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hRk_sub hu_ae,
        ae_restrict_mem (R k).isOpen.measurableSet] with x hux hxR
      have hnn : ∀ j : Fin 3, 0 ≤ u j x := fun j ↦ by
        rw [hux j]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
      have hsum : ∑ j : Fin 3, u j x ≤ 1 := by
        simp_rw [hux]; exact (hind_sum_eq x (hRk_sub hxR)).le
      have hhalf : (1 : ℝ) / 2 < u k x := by
        rw [hux k]; simp only [indFun, Set.indicator_of_mem hxR]; norm_num
      exact mem_partitionRegion_succ_of_half_lt Ω u (hRk_sub hxR) hnn hsum hhalf
    rw [ae_restrict_iff' (R k).isOpen.measurableSet] at hae_Rk
    have hdiff_zero : volume ((R k : Set (EuclideanSpace ℝ (Fin 2))) \
        partitionRegion Ω u k.succ) = 0 := by convert ae_iff.mp hae_Rk using 2; ext x; simp
    have hle : volume (R k : Set (EuclideanSpace ℝ (Fin 2))) ≤
        volume (partitionRegion Ω u k.succ) := by
      calc volume (R k : Set (EuclideanSpace ℝ (Fin 2)))
          ≤ volume (partitionRegion Ω u k.succ ∪
              ((R k : Set (EuclideanSpace ℝ (Fin 2))) \ partitionRegion Ω u k.succ)) :=
            measure_mono fun x hx ↦ if hp : x ∈ partitionRegion Ω u k.succ then Or.inl hp
              else Or.inr ⟨hx, hp⟩
        _ ≤ volume (partitionRegion Ω u k.succ) +
              volume ((R k : Set (EuclideanSpace ℝ (Fin 2))) \ partitionRegion Ω u k.succ) :=
            measure_union_le _ _
        _ = volume (partitionRegion Ω u k.succ) := by rw [hdiff_zero, add_zero]
    have hRk_pos : 0 < volume (R k : Set (EuclideanSpace ℝ (Fin 2))) := by
      fin_cases k
      · exact volume_openSquare2D_pos 0 0
      · exact volume_openSquare2D_pos 2 0
      · exact volume_openSquare2D_pos 4 0
    exact hRk_pos.trans_le hle
  have hpart0 : volume (partitionRegion Ω u 0) = 0 := by
    have hae_not : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        x ∉ partitionRegion Ω u 0 := by
      filter_upwards [hu_ae, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hmem h0
      have hlt := h0.2 1 (by decide)
      change u 0 x < 1 - ∑ k : Fin 3, u k x at hlt
      simp_rw [hx] at hlt; rw [hind_sum_eq x hmem, sub_self] at hlt
      have h0_nn : 0 ≤ indFun 0 x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
      linarith
    rw [ae_restrict_iff' Ω.isOpen.measurableSet] at hae_not
    exact measure_mono_null (fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, not_imp, not_not]; exact ⟨partitionRegion_subset Ω u 0 hx, hx⟩)
      (ae_iff.mp hae_not)
  exact ⟨Ω, hΩ, f, hf_meas, hf_bound, m, M, hrange, u, hΩ_pos, hu_adm, htv_u,
    gaborSegmentationEnergy_nonneg_of_mem Ω _ hu_adm,
    (gaborSegmentationEnergy_lt_top_iff Ω _ u).mpr hu_adm,
    gaborSegmentationEnergy_nonneg_of_mem Ω _ hu_adm,
    (gaborSegmentationEnergy_lt_top_iff Ω _ u).mpr hu_adm,
    hpart_pos, hpart0, fun m' ↦ paperGabor_channel_dominance (by norm_num) m'⟩

end Papers.arxiv_2302_02214
