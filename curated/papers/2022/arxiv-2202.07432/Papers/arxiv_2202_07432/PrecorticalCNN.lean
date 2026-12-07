module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Fioresi and J. Petkovic,
   "A precortical module for robust CNNs to light variations",
   arXiv:2202.07432 (v1), https://arxiv.org/abs/2202.07432. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2202_07432.RetinaTransform

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Precortical CNN Module and Light-Variation Robustness (`arXiv:2202.07432v1`, Section 5)

This module formalizes the discrete precortical convolutional architecture and image
luminosity/contrast transformations, together with mathematical stabilization properties from
Section 5 (`\label{exp-sec}`, lines 660--844) and Figure 2 (`\label{fig:model}`) of R. Fioresi
and J. Petkovic, *"A precortical module for robust CNNs to light variations"*
(`arXiv:2202.07432v1`):

1. **Multichannel 2D images, mean offset, and contrast scaling (lines 701--713)**:
   - Models `C × H × W` images via `Image2D C H W := Fin C → Fin H → Fin W → ℝ` with sample
     mean `imageMean` and variance `imageVariance`.
   - Defines global luminosity shift `meanOffset μ X` (`x_i ← x_i - μ`) and contrast scaling
     `contrastScale σ X` (`x_i ← (x_i - X̄) / σ + X̄`), proving sample-variance invariance under
     `meanOffset`, mean preservation and `σ⁻²` variance scaling under `contrastScale` (`σ ≠ 0`),
     the multiplicative composition law `contrastScale_comp`, and commutativity
     `meanOffset_contrastScale_comm`.
2. **2D convolutions with padding `(kernel_size - 1) / 2`, `tanh` activation, and RetiLeNet**:
   - Defines odd-kernel-size `2r + 1` filters `ConvFilter2D C_out C_in r`, zero-padded
     dimension-preserving convolution `conv2dSame` (with padding `r = (kernel_size - 1) / 2`),
     circular-padded convolution `conv2dCircular`, valid convolution `conv2dValid`, `2 × 2`
     max-pooling `maxPool2x2`, and `tanh`-activated blocks `tanhConv2dBlock`.
   - Constructs the 3-layer precortical module `precorticalModule` (`3 × (conv + tanh)` preserving
     `C × H × W`), the modified LeNet-5 classifier `lenet5Forward` (`32×32 → 28×28 → 14×14 →
     10×10 → 5×5 → 1×1 → 120 → 84 → 10`, Figure 2), and `retiLeNetForward`.
   - Connects discrete `(2r + 1) × (2r + 1)` filters to the continuous center-surround kernel
     `centerSurroundKernel` (`\eqref{gan-rec}`) via lattice sampling
     `discreteCenterSurroundFilter`.
3. **Luminosity-shift stabilization and contrast gain tuning (lines 778--798)**:
   - Proves exact interior-pixel invariance `conv2dSame_meanOffset_zeroSum_interior` and
     `tanhConv2dBlock_meanOffset_zeroSum_interior` under arbitrary luminosity shifts `μ` for
     zero-sum filters (`IsZeroSumFilter`), exact global invariance and zero output spatial mean
     under circular padding (`conv2dCircular_meanOffset_zeroSum`,
     `imageMean_conv2dCircular_zeroSum`), and a uniform `|μ| · ‖W‖₁` boundary-ring stability
     bound (`abs_conv2dSame_meanOffset_sub_le`).
   - Proves `1 / σ` linear response scaling (`conv2dSame_contrastScale_interior`) and bounded
     `(-1, 1)` `tanh` gain-tuning compression (`tanhConv2dBlock_contrastScale_gainTuning`) under
     contrast rescaling `σ ≠ 0`.
   - Proves end-to-end luminosity-shift invariance `retiLeNetCircularFirst_meanOffset` of the
     full RetiLeNet classifier when the first precortical layer has zero-sum filters.

## Main declarations

* `Papers.arxiv_2202_07432.PrecorticalVision.Image2D`,
  `Papers.arxiv_2202_07432.PrecorticalVision.imageMean`,
  `Papers.arxiv_2202_07432.PrecorticalVision.imageVariance`
* `Papers.arxiv_2202_07432.PrecorticalVision.meanOffset`,
  `Papers.arxiv_2202_07432.PrecorticalVision.imageVariance_meanOffset`
* `Papers.arxiv_2202_07432.PrecorticalVision.contrastScale`,
  `Papers.arxiv_2202_07432.PrecorticalVision.imageMean_contrastScale`,
  `Papers.arxiv_2202_07432.PrecorticalVision.imageVariance_contrastScale`,
  `Papers.arxiv_2202_07432.PrecorticalVision.meanOffset_contrastScale_comm`
* `Papers.arxiv_2202_07432.PrecorticalVision.ConvFilter2D`,
  `Papers.arxiv_2202_07432.PrecorticalVision.conv2dSame`,
  `Papers.arxiv_2202_07432.PrecorticalVision.conv2dCircular`,
  `Papers.arxiv_2202_07432.PrecorticalVision.tanhConv2dBlock`,
  `Papers.arxiv_2202_07432.PrecorticalVision.precorticalModule`,
  `Papers.arxiv_2202_07432.PrecorticalVision.LeNet5Backbone`,
  `Papers.arxiv_2202_07432.PrecorticalVision.lenet5Forward`,
  `Papers.arxiv_2202_07432.PrecorticalVision.retiLeNetForward`
* `Papers.arxiv_2202_07432.PrecorticalVision.discreteCenterSurroundFilter`,
  `Papers.arxiv_2202_07432.PrecorticalVision.isZeroSumFilter_discreteCenterSurroundFilter_iff`
* `Papers.arxiv_2202_07432.PrecorticalVision.conv2dSame_meanOffset_zeroSum_interior`,
  `Papers.arxiv_2202_07432.PrecorticalVision.tanhConv2dBlock_meanOffset_zeroSum_interior`,
  `Papers.arxiv_2202_07432.PrecorticalVision.conv2dCircular_meanOffset_zeroSum`,
  `Papers.arxiv_2202_07432.PrecorticalVision.imageMean_conv2dCircular_zeroSum`,
  `Papers.arxiv_2202_07432.PrecorticalVision.abs_conv2dSame_meanOffset_sub_le`,
  `Papers.arxiv_2202_07432.PrecorticalVision.conv2dSame_contrastScale_interior`,
  `Papers.arxiv_2202_07432.PrecorticalVision.tanhConv2dBlock_contrastScale_gainTuning`,
  `Papers.arxiv_2202_07432.PrecorticalVision.retiLeNetCircularFirst_meanOffset`

## Source correspondence

* Section 5 (lines 702--706):
  `Papers.arxiv_2202_07432.PrecorticalVision.meanOffset`,
  `Papers.arxiv_2202_07432.PrecorticalVision.imageMean_meanOffset`,
  `Papers.arxiv_2202_07432.PrecorticalVision.imageVariance_meanOffset`.
* Section 5 (lines 707--713):
  `Papers.arxiv_2202_07432.PrecorticalVision.contrastScale`,
  `Papers.arxiv_2202_07432.PrecorticalVision.imageMean_contrastScale`,
  `Papers.arxiv_2202_07432.PrecorticalVision.imageVariance_contrastScale`,
  `Papers.arxiv_2202_07432.PrecorticalVision.meanOffset_contrastScale_comm`.
* Section 5 (lines 680--682):
  `Papers.arxiv_2202_07432.PrecorticalVision.discreteCenterSurroundFilter`.
* Section 5 (lines 685--700) & Figure 4:
  `Papers.arxiv_2202_07432.PrecorticalVision.ConvFilter2D`,
  `Papers.arxiv_2202_07432.PrecorticalVision.conv2dSame`,
  `Papers.arxiv_2202_07432.PrecorticalVision.tanhConv2dBlock`,
  `Papers.arxiv_2202_07432.PrecorticalVision.precorticalModule`,
  `Papers.arxiv_2202_07432.PrecorticalVision.LeNet5Backbone`,
  `Papers.arxiv_2202_07432.PrecorticalVision.lenet5Forward`,
  `Papers.arxiv_2202_07432.PrecorticalVision.retiLeNetForward`.
* Section 5 (lines 778--798):
  `Papers.arxiv_2202_07432.PrecorticalVision.conv2dSame_meanOffset_zeroSum_interior`,
  `Papers.arxiv_2202_07432.PrecorticalVision.conv2dCircular_meanOffset_zeroSum`,
  `Papers.arxiv_2202_07432.PrecorticalVision.imageMean_conv2dCircular_zeroSum`,
  `Papers.arxiv_2202_07432.PrecorticalVision.abs_conv2dSame_meanOffset_sub_le`,
  `Papers.arxiv_2202_07432.PrecorticalVision.conv2dSame_contrastScale_interior`,
  `Papers.arxiv_2202_07432.PrecorticalVision.tanhConv2dBlock_contrastScale_gainTuning`,
  `Papers.arxiv_2202_07432.PrecorticalVision.retiLeNetCircularFirst_meanOffset`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2202_07432.PrecorticalVision

/-! ### Multichannel 2D Images and Sample Statistics -/

/-- A multichannel 2D image with `C` channels, height `H`, and width `W`. -/
abbrev Image2D (C H W : ℕ) : Type :=
  Fin C → Fin H → Fin W → ℝ

/-- Total number of scalar pixel entries `C * H * W` in an `Image2D C H W`. -/
def pixelCount (C H W : ℕ) : ℕ :=
  C * H * W

theorem pixelCount_def (C H W : ℕ) : pixelCount C H W = C * H * W := rfl

theorem pixelCount_pos {C H W : ℕ} (hC : 0 < C) (hH : 0 < H) (hW : 0 < W) :
    0 < pixelCount C H W :=
  Nat.mul_pos (Nat.mul_pos hC hH) hW

/-- Sum of all pixel values across channels and spatial coordinates. -/
def imageSum {C H W : ℕ} (X : Image2D C H W) : ℝ :=
  ∑ c : Fin C, ∑ i : Fin H, ∑ j : Fin W, X c i j

theorem imageSum_def {C H W : ℕ} (X : Image2D C H W) :
    imageSum X = ∑ c : Fin C, ∑ i : Fin H, ∑ j : Fin W, X c i j :=
  rfl

/-- Mean pixel value `X̄` of an image (`\label{exp-sec}`, line 712). -/
noncomputable def imageMean {C H W : ℕ} (X : Image2D C H W) : ℝ :=
  imageSum X / (pixelCount C H W : ℝ)

theorem imageMean_def {C H W : ℕ} (X : Image2D C H W) :
    imageMean X = imageSum X / (pixelCount C H W : ℝ) :=
  rfl

/-- Sample pixel variance `(1 / (CHW)) ∑ (X_{c,i,j} - X̄)²` of an image. -/
noncomputable def imageVariance {C H W : ℕ} (X : Image2D C H W) : ℝ :=
  (∑ c : Fin C, ∑ i : Fin H, ∑ j : Fin W, (X c i j - imageMean X) ^ 2) /
    (pixelCount C H W : ℝ)

theorem imageVariance_def {C H W : ℕ} (X : Image2D C H W) :
    imageVariance X =
      (∑ c : Fin C, ∑ i : Fin H, ∑ j : Fin W, (X c i j - imageMean X) ^ 2) /
        (pixelCount C H W : ℝ) :=
  rfl

private lemma sum_const_image {C H W : ℕ} (a : ℝ) :
    (∑ _c : Fin C, ∑ _i : Fin H, ∑ _j : Fin W, a) = (pixelCount C H W : ℝ) * a := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pixelCount]
  push_cast
  ring

/-! ### Mean Offset (Luminosity Change) and Distribution Scaling (Contrast Change) -/

/-- Global luminosity shift (mean offset) `x_i ← x_i - μ` (`\label{exp-sec}`, lines 703--706). -/
def meanOffset {C H W : ℕ} (μ : ℝ) (X : Image2D C H W) : Image2D C H W :=
  fun c i j ↦ X c i j - μ

theorem meanOffset_def {C H W : ℕ} (μ : ℝ) (X : Image2D C H W) :
    meanOffset μ X = fun c i j ↦ X c i j - μ :=
  rfl

@[simp]
theorem meanOffset_apply {C H W : ℕ} (μ : ℝ) (X : Image2D C H W)
    (c : Fin C) (i : Fin H) (j : Fin W) :
    meanOffset μ X c i j = X c i j - μ :=
  rfl

@[simp]
theorem meanOffset_zero {C H W : ℕ} (X : Image2D C H W) :
    meanOffset 0 X = X := by
  ext c i j
  simp [meanOffset]

theorem meanOffset_add {C H W : ℕ} (μ₁ μ₂ : ℝ) (X : Image2D C H W) :
    meanOffset μ₁ (meanOffset μ₂ X) = meanOffset (μ₁ + μ₂) X := by
  ext c i j
  simp only [meanOffset_apply]
  ring

/-- Mean offset shifts the sample image mean `X̄` by `-μ`. -/
theorem imageMean_meanOffset {C H W : ℕ} (hC : 0 < C) (hH : 0 < H) (hW : 0 < W)
    (μ : ℝ) (X : Image2D C H W) :
    imageMean (meanOffset μ X) = imageMean X - μ := by
  have hN : (pixelCount C H W : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pixelCount_pos hC hH hW).ne'
  unfold imageMean imageSum
  have hsum :
      (∑ c : Fin C, ∑ i : Fin H, ∑ j : Fin W, meanOffset μ X c i j) =
        (∑ c : Fin C, ∑ i : Fin H, ∑ j : Fin W, X c i j) - (pixelCount C H W : ℝ) * μ := by
    simp only [meanOffset_apply, Finset.sum_sub_distrib, sum_const_image]
  rw [hsum, sub_div, mul_div_cancel_left₀ _ hN]

/-- Mean offset preserves the sample pixel variance identically. -/
theorem imageVariance_meanOffset {C H W : ℕ} (hC : 0 < C) (hH : 0 < H) (hW : 0 < W)
    (μ : ℝ) (X : Image2D C H W) :
    imageVariance (meanOffset μ X) = imageVariance X := by
  unfold imageVariance
  rw [imageMean_meanOffset hC hH hW μ X]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [meanOffset_apply]
  ring

/-- Contrast scaling (distribution scaling) `x_i ← (x_i - X̄) / σ + X̄`
(`\label{exp-sec}`, lines 707--713). -/
noncomputable def contrastScale {C H W : ℕ} (σ : ℝ) (X : Image2D C H W) : Image2D C H W :=
  fun c i j ↦ (X c i j - imageMean X) / σ + imageMean X

theorem contrastScale_def {C H W : ℕ} (σ : ℝ) (X : Image2D C H W) :
    contrastScale σ X = fun c i j ↦ (X c i j - imageMean X) / σ + imageMean X :=
  rfl

@[simp]
theorem contrastScale_apply {C H W : ℕ} (σ : ℝ) (X : Image2D C H W)
    (c : Fin C) (i : Fin H) (j : Fin W) :
    contrastScale σ X c i j = (X c i j - imageMean X) / σ + imageMean X :=
  rfl

@[simp]
theorem contrastScale_one {C H W : ℕ} (X : Image2D C H W) :
    contrastScale 1 X = X := by
  ext c i j
  simp [contrastScale]

/-- Contrast scaling preserves the mean pixel value `X̄` for any nonzero `σ : ℝ`. -/
theorem imageMean_contrastScale {C H W : ℕ} (hC : 0 < C) (hH : 0 < H) (hW : 0 < W)
    {σ : ℝ} (hσ : σ ≠ 0) (X : Image2D C H W) :
    imageMean (contrastScale σ X) = imageMean X := by
  have hN : (pixelCount C H W : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pixelCount_pos hC hH hW).ne'
  have hdev_zero :
      (∑ c : Fin C, ∑ i : Fin H, ∑ j : Fin W, (X c i j - imageMean X)) = 0 := by
    simp only [Finset.sum_sub_distrib, sum_const_image]
    have hmean : (pixelCount C H W : ℝ) * imageMean X = imageSum X := by
      rw [imageMean_def]
      exact mul_div_cancel₀ _ hN
    rw [hmean, imageSum_def]
    ring
  apply mul_right_cancel₀ hσ
  have hsum :
      (∑ c : Fin C, ∑ i : Fin H, ∑ j : Fin W, contrastScale σ X c i j) * σ =
        ((pixelCount C H W : ℝ) * imageMean X) * σ := by
    simp only [contrastScale_apply, Finset.sum_add_distrib, ← Finset.sum_div,
      sum_const_image, add_mul, div_mul_cancel₀ _ hσ, hdev_zero, zero_add]
  calc imageMean (contrastScale σ X) * σ
      = ((∑ c : Fin C, ∑ i : Fin H, ∑ j : Fin W, contrastScale σ X c i j) /
          (pixelCount C H W : ℝ)) * σ := rfl
    _ = ((∑ c : Fin C, ∑ i : Fin H, ∑ j : Fin W, contrastScale σ X c i j) * σ) /
          (pixelCount C H W : ℝ) := div_mul_eq_mul_div _ _ _
    _ = (((pixelCount C H W : ℝ) * imageMean X) * σ) / (pixelCount C H W : ℝ) := by rw [hsum]
    _ = imageMean X * σ := by rw [mul_assoc, mul_div_cancel_left₀ _ hN]

/-- Contrast scaling scales the sample pixel variance by `σ⁻²` for any nonzero `σ : ℝ`. -/
theorem imageVariance_contrastScale {C H W : ℕ} (hC : 0 < C) (hH : 0 < H) (hW : 0 < W)
    {σ : ℝ} (hσ : σ ≠ 0) (X : Image2D C H W) :
    imageVariance (contrastScale σ X) = imageVariance X / σ ^ 2 := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [imageVariance_def, imageVariance_def, imageMean_contrastScale hC hH hW hσ X]
  apply mul_right_cancel₀ hσ2
  rw [div_mul_cancel₀ _ hσ2, div_mul_eq_mul_div]
  congr 1
  simp only [contrastScale_apply, add_sub_cancel_right, div_pow, ← Finset.sum_div,
    div_mul_cancel₀ _ hσ2]

/-- Multiplicative composition law for contrast scaling (`σ₁ ≠ 0`, `σ₂ ≠ 0`). -/
theorem contrastScale_comp {C H W : ℕ} (hC : 0 < C) (hH : 0 < H) (hW : 0 < W)
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0) (X : Image2D C H W) :
    contrastScale σ₁ (contrastScale σ₂ X) = contrastScale (σ₁ * σ₂) X := by
  ext c i j
  apply mul_right_cancel₀ (mul_ne_zero hσ₁ hσ₂)
  simp only [contrastScale_apply, imageMean_contrastScale hC hH hW hσ₂ X,
    add_sub_cancel_right, div_div, mul_comm σ₂ σ₁]

/-- Luminosity shift `meanOffset μ` and contrast scaling `contrastScale σ` commute. -/
theorem meanOffset_contrastScale_comm {C H W : ℕ} (hC : 0 < C) (hH : 0 < H) (hW : 0 < W)
    (μ σ : ℝ) (X : Image2D C H W) :
    meanOffset μ (contrastScale σ X) = contrastScale σ (meanOffset μ X) := by
  ext c i j
  simp only [meanOffset_apply, contrastScale_apply, imageMean_meanOffset hC hH hW μ X]
  ring

/-! ### 2D Convolutions, `tanh` Activation, and RetiLeNet Architecture -/

/-- A 2D convolutional filter bank with `C_out` output channels, `C_in` input channels, and
odd spatial kernel size `(2 * r + 1) × (2 * r + 1)`. -/
@[ext]
structure ConvFilter2D (C_out C_in r : ℕ) : Type where
  /-- Filter weights indexed by `(output channel, input channel, kernel row, kernel col)`. -/
  weight : Fin C_out → Fin C_in → Fin (2 * r + 1) → Fin (2 * r + 1) → ℝ
  /-- Per-output-channel bias. -/
  bias : Fin C_out → ℝ

/-- Zero-padded pixel lookup at integer spatial coordinates `(row, col)`. -/
def paddedPixel {C H W : ℕ} (X : Image2D C H W) (c : Fin C) (row col : ℤ) : ℝ :=
  if h : 0 ≤ row ∧ row < (H : ℤ) ∧ 0 ≤ col ∧ col < (W : ℤ) then
    X c ⟨row.toNat, by omega⟩ ⟨col.toNat, by omega⟩
  else
    0

theorem paddedPixel_def {C H W : ℕ} (X : Image2D C H W) (c : Fin C) (row col : ℤ) :
    paddedPixel X c row col =
      if h : 0 ≤ row ∧ row < (H : ℤ) ∧ 0 ≤ col ∧ col < (W : ℤ) then
        X c ⟨row.toNat, by omega⟩ ⟨col.toNat, by omega⟩
      else
        0 :=
  rfl

/-- Same-dimension 2D convolution with odd kernel size `2 * r + 1` and padding
`r = (kernel_size - 1) / 2` (`\label{exp-sec}`, lines 691--692). -/
def conv2dSame {C_out C_in H W r : ℕ} (F : ConvFilter2D C_out C_in r)
    (X : Image2D C_in H W) : Image2D C_out H W :=
  fun c_out i j ↦
    F.bias c_out +
      ∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
        F.weight c_out c_in u v *
          paddedPixel X c_in ((i : ℤ) + (u : ℤ) - (r : ℤ)) ((j : ℤ) + (v : ℤ) - (r : ℤ))

theorem conv2dSame_def {C_out C_in H W r : ℕ} (F : ConvFilter2D C_out C_in r)
    (X : Image2D C_in H W) :
    conv2dSame F X = fun c_out (i : Fin H) (j : Fin W) ↦
      F.bias c_out +
        ∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
          F.weight c_out c_in u v *
            paddedPixel X c_in ((i : ℤ) + (u : ℤ) - (r : ℤ))
              ((j : ℤ) + (v : ℤ) - (r : ℤ)) :=
  rfl

@[simp]
theorem conv2dSame_apply {C_out C_in H W r : ℕ} (F : ConvFilter2D C_out C_in r)
    (X : Image2D C_in H W) (c_out : Fin C_out) (i : Fin H) (j : Fin W) :
    conv2dSame F X c_out i j =
      F.bias c_out +
        ∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
          F.weight c_out c_in u v *
            paddedPixel X c_in ((i : ℤ) + (u : ℤ) - (r : ℤ))
              ((j : ℤ) + (v : ℤ) - (r : ℤ)) :=
  rfl

/-- Wrap an integer spatial coordinate modulo `n > 0` into `Fin n`. -/
def wrapIndex (n : ℕ) (hn : 0 < n) (k : ℤ) : Fin n :=
  ⟨(k.emod n).toNat, by
    have h1 : 0 ≤ k.emod n := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hn.ne')
    have h2 : k.emod n < n := Int.emod_lt_of_pos k (Nat.cast_pos.mpr hn)
    omega⟩

theorem wrapIndex_def (n : ℕ) (hn : 0 < n) (k : ℤ) :
    (wrapIndex n hn k : ℕ) = (k.emod n).toNat :=
  rfl

/-- Circularly padded (periodic boundary) 2D convolution of kernel size `2 * r + 1`. -/
def conv2dCircular {C_out C_in H W r : ℕ} (hH : 0 < H) (hW : 0 < W)
    (F : ConvFilter2D C_out C_in r) (X : Image2D C_in H W) : Image2D C_out H W :=
  fun c_out i j ↦
    F.bias c_out +
      ∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
        F.weight c_out c_in u v *
          X c_in
            (wrapIndex H hH ((i : ℤ) + (u : ℤ) - (r : ℤ)))
            (wrapIndex W hW ((j : ℤ) + (v : ℤ) - (r : ℤ)))

theorem conv2dCircular_def {C_out C_in H W r : ℕ} (hH : 0 < H) (hW : 0 < W)
    (F : ConvFilter2D C_out C_in r) (X : Image2D C_in H W) :
    conv2dCircular hH hW F X = fun c_out (i : Fin H) (j : Fin W) ↦
      F.bias c_out +
        ∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
          F.weight c_out c_in u v *
            X c_in
              (wrapIndex H hH ((i : ℤ) + (u : ℤ) - (r : ℤ)))
              (wrapIndex W hW ((j : ℤ) + (v : ℤ) - (r : ℤ))) :=
  rfl

@[simp]
theorem conv2dCircular_apply {C_out C_in H W r : ℕ} (hH : 0 < H) (hW : 0 < W)
    (F : ConvFilter2D C_out C_in r) (X : Image2D C_in H W)
    (c_out : Fin C_out) (i : Fin H) (j : Fin W) :
    conv2dCircular hH hW F X c_out i j =
      F.bias c_out +
        ∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
          F.weight c_out c_in u v *
            X c_in
              (wrapIndex H hH ((i : ℤ) + (u : ℤ) - (r : ℤ)))
              (wrapIndex W hW ((j : ℤ) + (v : ℤ) - (r : ℤ))) :=
  rfl

/-- Valid (unpadded) 2D convolution mapping `(H + 2 * r) × (W + 2 * r)` to `H × W`. -/
def conv2dValid {C_out C_in H W r : ℕ} (F : ConvFilter2D C_out C_in r)
    (X : Image2D C_in (H + 2 * r) (W + 2 * r)) : Image2D C_out H W :=
  fun c_out i j ↦
    F.bias c_out +
      ∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
        F.weight c_out c_in u v *
          X c_in ⟨(i : ℕ) + (u : ℕ), by omega⟩ ⟨(j : ℕ) + (v : ℕ), by omega⟩

theorem conv2dValid_def {C_out C_in H W r : ℕ} (F : ConvFilter2D C_out C_in r)
    (X : Image2D C_in (H + 2 * r) (W + 2 * r)) :
    conv2dValid F X = fun c_out (i : Fin H) (j : Fin W) ↦
      F.bias c_out +
        ∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
          F.weight c_out c_in u v *
            X c_in ⟨(i : ℕ) + (u : ℕ), by omega⟩ ⟨(j : ℕ) + (v : ℕ), by omega⟩ :=
  rfl

@[simp]
theorem conv2dValid_apply {C_out C_in H W r : ℕ} (F : ConvFilter2D C_out C_in r)
    (X : Image2D C_in (H + 2 * r) (W + 2 * r))
    (c_out : Fin C_out) (i : Fin H) (j : Fin W) :
    conv2dValid F X c_out i j =
      F.bias c_out +
        ∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
          F.weight c_out c_in u v *
            X c_in ⟨(i : ℕ) + (u : ℕ), by omega⟩ ⟨(j : ℕ) + (v : ℕ), by omega⟩ :=
  rfl

/-- `2 × 2` spatial max-pooling downsampling `(2 * H) × (2 * W)` to `H × W` (Figure 2). -/
noncomputable def maxPool2x2 {C H W : ℕ} (X : Image2D C (2 * H) (2 * W)) : Image2D C H W :=
  fun c i j ↦
    max
      (max (X c ⟨2 * i, by omega⟩ ⟨2 * j, by omega⟩)
        (X c ⟨2 * i, by omega⟩ ⟨2 * j + 1, by omega⟩))
      (max (X c ⟨2 * i + 1, by omega⟩ ⟨2 * j, by omega⟩)
        (X c ⟨2 * i + 1, by omega⟩ ⟨2 * j + 1, by omega⟩))

theorem maxPool2x2_def {C H W : ℕ} (X : Image2D C (2 * H) (2 * W)) :
    maxPool2x2 X = fun c (i : Fin H) (j : Fin W) ↦
      max
        (max (X c ⟨2 * i, by omega⟩ ⟨2 * j, by omega⟩)
          (X c ⟨2 * i, by omega⟩ ⟨2 * j + 1, by omega⟩))
        (max (X c ⟨2 * i + 1, by omega⟩ ⟨2 * j, by omega⟩)
          (X c ⟨2 * i + 1, by omega⟩ ⟨2 * j + 1, by omega⟩)) :=
  rfl

@[simp]
theorem maxPool2x2_apply {C H W : ℕ} (X : Image2D C (2 * H) (2 * W))
    (c : Fin C) (i : Fin H) (j : Fin W) :
    maxPool2x2 X c i j =
      max
        (max (X c ⟨2 * i, by omega⟩ ⟨2 * j, by omega⟩)
          (X c ⟨2 * i, by omega⟩ ⟨2 * j + 1, by omega⟩))
        (max (X c ⟨2 * i + 1, by omega⟩ ⟨2 * j, by omega⟩)
          (X c ⟨2 * i + 1, by omega⟩ ⟨2 * j + 1, by omega⟩)) :=
  rfl

/-- Hyperbolic tangent `Real.tanh` is strictly bounded in `(-1, 1)`. -/
theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_lt_one (Real.cosh_pos x)]
  have hsq : Real.sinh x ^ 2 < Real.cosh x ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq x]
  have habs : |Real.sinh x| < |Real.cosh x| := sq_lt_sq.mp hsq
  rwa [abs_of_pos (Real.cosh_pos x)] at habs

private lemma hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x ^ 2)⁻¹) x := by
  have heq : Real.tanh = fun y : ℝ ↦ Real.sinh y / Real.cosh y :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert hd using 1
  have hid := Real.cosh_sq_sub_sinh_sq x
  field_simp [(Real.cosh_pos x).ne']
  linarith

/-- Hyperbolic tangent `Real.tanh` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hasDerivAt_tanh x).differentiableAt) fun x ↦ ?_
  rw [(hasDerivAt_tanh x).deriv, Real.nnNorm_of_nonneg (by positivity)]
  have hcosh : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hsq : 1 ≤ Real.cosh x ^ 2 := by nlinarith
  have hinv : (Real.cosh x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq
  exact_mod_cast hinv

private lemma abs_tanh_sub_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  simpa [Real.dist_eq] using lipschitzWith_tanh.dist_le_mul x y

/-- Elementwise `Real.tanh` activation on a multichannel 2D image. -/
noncomputable def imageTanh {C H W : ℕ} (X : Image2D C H W) : Image2D C H W :=
  fun c i j ↦ Real.tanh (X c i j)

theorem imageTanh_def {C H W : ℕ} (X : Image2D C H W) :
    imageTanh X = fun c i j ↦ Real.tanh (X c i j) :=
  rfl

@[simp]
theorem imageTanh_apply {C H W : ℕ} (X : Image2D C H W)
    (c : Fin C) (i : Fin H) (j : Fin W) :
    imageTanh X c i j = Real.tanh (X c i j) :=
  rfl

/-- A single precortical convolutional block: same-dimension 2D convolution with padding
`(kernel_size - 1) / 2` followed by `Real.tanh` activation (`\label{exp-sec}`, lines 686--692). -/
noncomputable def tanhConv2dBlock {C H W r : ℕ} (F : ConvFilter2D C C r)
    (X : Image2D C H W) : Image2D C H W :=
  imageTanh (conv2dSame F X)

theorem tanhConv2dBlock_def {C H W r : ℕ} (F : ConvFilter2D C C r)
    (X : Image2D C H W) :
    tanhConv2dBlock F X = imageTanh (conv2dSame F X) :=
  rfl

@[simp]
theorem tanhConv2dBlock_apply {C H W r : ℕ} (F : ConvFilter2D C C r)
    (X : Image2D C H W) (c : Fin C) (i : Fin H) (j : Fin W) :
    tanhConv2dBlock F X c i j = Real.tanh (conv2dSame F X c i j) :=
  rfl

/-- Every activation output of `tanhConv2dBlock` lies strictly in `(-1, 1)`. -/
theorem abs_tanhConv2dBlock_lt_one {C H W r : ℕ} (F : ConvFilter2D C C r)
    (X : Image2D C H W) (c : Fin C) (i : Fin H) (j : Fin W) :
    |tanhConv2dBlock F X c i j| < 1 :=
  abs_tanh_lt_one _

/-- The 3-layer precortical module (`bipolar -> ganglion -> LGN`), stacking three `C`-channel
`tanh` convolutional blocks (`\label{exp-sec}`, lines 685--692 & Figure 2). -/
noncomputable def precorticalModule {C H W r : ℕ}
    (F₁ F₂ F₃ : ConvFilter2D C C r) (X : Image2D C H W) : Image2D C H W :=
  tanhConv2dBlock F₃ (tanhConv2dBlock F₂ (tanhConv2dBlock F₁ X))

theorem precorticalModule_def {C H W r : ℕ}
    (F₁ F₂ F₃ : ConvFilter2D C C r) (X : Image2D C H W) :
    precorticalModule F₁ F₂ F₃ X =
      tanhConv2dBlock F₃ (tanhConv2dBlock F₂ (tanhConv2dBlock F₁ X)) :=
  rfl

@[simp]
theorem precorticalModule_apply {C H W r : ℕ}
    (F₁ F₂ F₃ : ConvFilter2D C C r) (X : Image2D C H W)
    (c : Fin C) (i : Fin H) (j : Fin W) :
    precorticalModule F₁ F₂ F₃ X c i j =
      tanhConv2dBlock F₃ (tanhConv2dBlock F₂ (tanhConv2dBlock F₁ X)) c i j :=
  rfl

/-- Parameter collection for the modified LeNet-5 backbone (`\label{fig:model}`, Figure 2). -/
@[ext]
structure LeNet5Backbone (C : ℕ) : Type where
  /-- First `5 × 5` convolutional layer (`C → 6` channels). -/
  conv1 : ConvFilter2D 6 C 2
  /-- Second `5 × 5` convolutional layer (`6 → 16` channels). -/
  conv2 : ConvFilter2D 16 6 2
  /-- Third `5 × 5` convolutional layer (`16 → 120` channels). -/
  conv3 : ConvFilter2D 120 16 2
  /-- First fully connected layer (`120 → 84`). -/
  fc1 : NeuralNetwork.AffineLayer 120 84
  /-- Output classification layer (`84 → 10`). -/
  fc2 : NeuralNetwork.AffineLayer 84 10

/-- Forward pass of the modified LeNet-5 backbone on `32 × 32` inputs
(`32×32 → 28×28 → 14×14 → 10×10 → 5×5 → 1×1 → 120 → 84 → 10`, Figure 2). -/
noncomputable def lenet5Forward {C : ℕ} (net : LeNet5Backbone C)
    (X : Image2D C 32 32) : Fin 10 → ℝ :=
  let h1 : Image2D 6 14 14 := maxPool2x2 (imageTanh (conv2dValid net.conv1 X))
  let h2 : Image2D 16 5 5 := maxPool2x2 (imageTanh (conv2dValid net.conv2 h1))
  let h3 : Image2D 120 1 1 := imageTanh (conv2dValid net.conv3 h2)
  let flat : Fin 120 → ℝ := fun k ↦ h3 k 0 0
  let h4 : Fin 84 → ℝ := fun i ↦ Real.tanh (net.fc1.eval flat i)
  net.fc2.eval h4

theorem lenet5Forward_def {C : ℕ} (net : LeNet5Backbone C)
    (X : Image2D C 32 32) :
    lenet5Forward net X =
      let h1 : Image2D 6 14 14 := maxPool2x2 (imageTanh (conv2dValid net.conv1 X))
      let h2 : Image2D 16 5 5 := maxPool2x2 (imageTanh (conv2dValid net.conv2 h1))
      let h3 : Image2D 120 1 1 := imageTanh (conv2dValid net.conv3 h2)
      let flat : Fin 120 → ℝ := fun k ↦ h3 k 0 0
      let h4 : Fin 84 → ℝ := fun i ↦ Real.tanh (net.fc1.eval flat i)
      net.fc2.eval h4 :=
  rfl

/-- Forward pass of `RetiLeNet` (`\label{fig:model}`, Figure 2): 3-layer precortical module
followed by the modified LeNet-5 classifier. -/
noncomputable def retiLeNetForward {C r : ℕ}
    (F₁ F₂ F₃ : ConvFilter2D C C r) (net : LeNet5Backbone C)
    (X : Image2D C 32 32) : Fin 10 → ℝ :=
  lenet5Forward net (precorticalModule F₁ F₂ F₃ X)

theorem retiLeNetForward_def {C r : ℕ}
    (F₁ F₂ F₃ : ConvFilter2D C C r) (net : LeNet5Backbone C)
    (X : Image2D C 32 32) :
    retiLeNetForward F₁ F₂ F₃ net X =
      lenet5Forward net (precorticalModule F₁ F₂ F₃ X) :=
  rfl

@[simp]
theorem retiLeNetForward_eq {C r : ℕ}
    (F₁ F₂ F₃ : ConvFilter2D C C r) (net : LeNet5Backbone C)
    (X : Image2D C 32 32) :
    retiLeNetForward F₁ F₂ F₃ net X =
      lenet5Forward net (precorticalModule F₁ F₂ F₃ X) :=
  rfl

/-- `RetiLeNet` variant using circular boundary padding on the first precortical layer. -/
noncomputable def retiLeNetCircularFirst {C r : ℕ}
    (F₁ F₂ F₃ : ConvFilter2D C C r) (net : LeNet5Backbone C)
    (X : Image2D C 32 32) : Fin 10 → ℝ :=
  let h1 : Image2D C 32 32 := imageTanh (conv2dCircular (by omega) (by omega) F₁ X)
  lenet5Forward net (tanhConv2dBlock F₃ (tanhConv2dBlock F₂ h1))

theorem retiLeNetCircularFirst_def {C r : ℕ}
    (F₁ F₂ F₃ : ConvFilter2D C C r) (net : LeNet5Backbone C)
    (X : Image2D C 32 32) :
    retiLeNetCircularFirst F₁ F₂ F₃ net X =
      let h1 : Image2D C 32 32 := imageTanh (conv2dCircular (by omega) (by omega) F₁ X)
      lenet5Forward net (tanhConv2dBlock F₃ (tanhConv2dBlock F₂ h1)) :=
  rfl

/-! ### Discretization of the Continuous Center-Surround Kernel `K` -/

/-- Planar lattice offset `((u - r) h, (v - r) h)` for a `(2 * r + 1) × (2 * r + 1)` filter. -/
noncomputable def kernelGridPoint (r : ℕ) (h : ℝ) (u v : Fin (2 * r + 1)) : Euc2 :=
  euclideanVec (((u : ℝ) - (r : ℝ)) * h) (((v : ℝ) - (r : ℝ)) * h)

theorem kernelGridPoint_def (r : ℕ) (h : ℝ) (u v : Fin (2 * r + 1)) :
    kernelGridPoint r h u v =
      euclideanVec (((u : ℝ) - (r : ℝ)) * h) (((v : ℝ) - (r : ℝ)) * h) :=
  rfl

/-- Discrete `(2 * r + 1) × (2 * r + 1)` center-surround filter obtained by sampling the
continuous kernel `centerSurroundKernel ρ ε onCenter 0` (`\eqref{gan-rec}`) on the lattice
`kernelGridPoint r h` with quadrature weight `h²` (`\label{exp-sec}`, lines 680--682). -/
noncomputable def discreteCenterSurroundFilter (C r : ℕ) (h ρ ε : ℝ) (onCenter : Bool) :
    ConvFilter2D C C r where
  weight c_out c_in u v :=
    if c_out = c_in then
      h ^ 2 * centerSurroundKernel ρ ε onCenter 0 (kernelGridPoint r h u v)
    else
      0
  bias _ := 0

theorem discreteCenterSurroundFilter_def (C r : ℕ) (h ρ ε : ℝ) (onCenter : Bool) :
    discreteCenterSurroundFilter C r h ρ ε onCenter =
      { weight := fun c_out c_in u v ↦
          if c_out = c_in then
            h ^ 2 * centerSurroundKernel ρ ε onCenter 0 (kernelGridPoint r h u v)
          else
            0
        bias := fun _ ↦ 0 } :=
  rfl

@[simp]
theorem discreteCenterSurroundFilter_weight (C r : ℕ) (h ρ ε : ℝ) (onCenter : Bool)
    (c_out c_in : Fin C) (u v : Fin (2 * r + 1)) :
    (discreteCenterSurroundFilter C r h ρ ε onCenter).weight c_out c_in u v =
      if c_out = c_in then
        h ^ 2 * centerSurroundKernel ρ ε onCenter 0 (kernelGridPoint r h u v)
      else
        0 :=
  rfl

@[simp]
theorem discreteCenterSurroundFilter_bias (C r : ℕ) (h ρ ε : ℝ) (onCenter : Bool)
    (c_out : Fin C) :
    (discreteCenterSurroundFilter C r h ρ ε onCenter).bias c_out = 0 :=
  rfl

/-- On the inner disc `((u - r)² + (v - r)²) h² ≤ (ρ - ε)²`, diagonal weights of
`discreteCenterSurroundFilter` equal `± h²`. -/
theorem discreteCenterSurroundFilter_of_inner {C r : ℕ} {h ρ ε : ℝ} (hερ : ε ≤ ρ)
    (onCenter : Bool) (c : Fin C) (u v : Fin (2 * r + 1))
    (hin : (((u : ℝ) - (r : ℝ)) * h) ^ 2 + (((v : ℝ) - (r : ℝ)) * h) ^ 2 ≤ (ρ - ε) ^ 2) :
    (discreteCenterSurroundFilter C r h ρ ε onCenter).weight c c u v =
      h ^ 2 * centerSurroundSign onCenter := by
  simp only [discreteCenterSurroundFilter, ite_true]
  congr 1
  apply centerSurroundKernel_of_inner hερ
  have h0 : (0 : Euc2) = euclideanVec 0 0 := by
    ext i; fin_cases i <;> simp
  rw [h0, kernelGridPoint, coordX_euclideanVec, coordY_euclideanVec,
    coordX_euclideanVec, coordY_euclideanVec, sub_zero, sub_zero]
  exact hin

/-- On the inhibitory surround `(ρ - ε)² < ((u - r)² + (v - r)²) h² ≤ ρ²`, diagonal weights of
`discreteCenterSurroundFilter` equal `∓ h²`. -/
theorem discreteCenterSurroundFilter_of_annulus {C r : ℕ} {h ρ ε : ℝ} (hε : 0 ≤ ε)
    (hερ : ε ≤ ρ) (onCenter : Bool) (c : Fin C) (u v : Fin (2 * r + 1))
    (hgt : (ρ - ε) ^ 2 < (((u : ℝ) - (r : ℝ)) * h) ^ 2 + (((v : ℝ) - (r : ℝ)) * h) ^ 2)
    (hle : (((u : ℝ) - (r : ℝ)) * h) ^ 2 + (((v : ℝ) - (r : ℝ)) * h) ^ 2 ≤ ρ ^ 2) :
    (discreteCenterSurroundFilter C r h ρ ε onCenter).weight c c u v =
      -(h ^ 2 * centerSurroundSign onCenter) := by
  simp only [discreteCenterSurroundFilter, ite_true]
  have h0 : (0 : Euc2) = euclideanVec 0 0 := by
    ext i; fin_cases i <;> simp
  rw [centerSurroundKernel_of_annulus hε hερ]
  · ring
  · rwa [h0, kernelGridPoint, coordX_euclideanVec, coordY_euclideanVec,
      coordX_euclideanVec, coordY_euclideanVec, sub_zero, sub_zero]
  · rwa [h0, kernelGridPoint, coordX_euclideanVec, coordY_euclideanVec,
      coordX_euclideanVec, coordY_euclideanVec, sub_zero, sub_zero]

/-! ### Zero-Sum Filters, Luminosity-Shift Invariance, and Gain-Tuning Compression -/

/-- A convolutional filter has zero spatial-channel weight sum (`∑_{c',u,v} W_{c,c',u,v} = 0`),
modeling balanced lateral center-surround inhibition. -/
def IsZeroSumFilter {C_out C_in r : ℕ} (F : ConvFilter2D C_out C_in r) : Prop :=
  ∀ c_out : Fin C_out,
    (∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
      F.weight c_out c_in u v) = 0

theorem isZeroSumFilter_def {C_out C_in r : ℕ} (F : ConvFilter2D C_out C_in r) :
    IsZeroSumFilter F ↔
      ∀ c_out : Fin C_out,
        (∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
          F.weight c_out c_in u v) = 0 :=
  Iff.rfl

/-- Total `ℓ¹` weight norm `∑_{c',u,v} |W_{c,c',u,v}|` of output channel `c_out`. -/
def filterL1Norm {C_out C_in r : ℕ} (F : ConvFilter2D C_out C_in r) (c_out : Fin C_out) : ℝ :=
  ∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1), |F.weight c_out c_in u v|

theorem filterL1Norm_def {C_out C_in r : ℕ} (F : ConvFilter2D C_out C_in r) (c_out : Fin C_out) :
    filterL1Norm F c_out =
      ∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
        |F.weight c_out c_in u v| :=
  rfl

theorem filterL1Norm_nonneg {C_out C_in r : ℕ} (F : ConvFilter2D C_out C_in r)
    (c_out : Fin C_out) :
    0 ≤ filterL1Norm F c_out := by
  unfold filterL1Norm
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Interior pixel predicate: `(i, j)` lies at distance at least `r` from all four borders of
an `H × W` grid so the `(2 * r + 1) × (2 * r + 1)` filter window lies wholly inside the image. -/
def IsInteriorPixel (H W r : ℕ) (i : Fin H) (j : Fin W) : Prop :=
  r ≤ (i : ℕ) ∧ (i : ℕ) + r < H ∧ r ≤ (j : ℕ) ∧ (j : ℕ) + r < W

theorem isInteriorPixel_def (H W r : ℕ) (i : Fin H) (j : Fin W) :
    IsInteriorPixel H W r i j ↔
      r ≤ (i : ℕ) ∧ (i : ℕ) + r < H ∧ r ≤ (j : ℕ) ∧ (j : ℕ) + r < W :=
  Iff.rfl

@[simp]
theorem isInteriorPixel_iff (H W r : ℕ) (i : Fin H) (j : Fin W) :
    IsInteriorPixel H W r i j ↔
      r ≤ (i : ℕ) ∧ (i : ℕ) + r < H ∧ r ≤ (j : ℕ) ∧ (j : ℕ) + r < W :=
  Iff.rfl

/-- Decidability of `IsInteriorPixel H W r i j`. -/
instance decidableIsInteriorPixel (H W r : ℕ) (i : Fin H) (j : Fin W) :
    Decidable (IsInteriorPixel H W r i j) :=
  inferInstanceAs (Decidable (r ≤ (i : ℕ) ∧ (i : ℕ) + r < H ∧ r ≤ (j : ℕ) ∧ (j : ℕ) + r < W))

/-- Zero-sum balance condition for `discreteCenterSurroundFilter` (`0 < C` and `h ≠ 0`): the
discrete filter has zero sum iff the sampled center-surround kernel sums to zero on the
`(2r + 1)²` grid. -/
theorem isZeroSumFilter_discreteCenterSurroundFilter_iff {C r : ℕ} (hC : 0 < C) {h ρ ε : ℝ}
    (hh : h ≠ 0) (onCenter : Bool) :
    IsZeroSumFilter (discreteCenterSurroundFilter C r h ρ ε onCenter) ↔
      (∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
        centerSurroundKernel ρ ε onCenter 0 (kernelGridPoint r h u v)) = 0 := by
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  unfold IsZeroSumFilter discreteCenterSurroundFilter
  dsimp only
  have hchan : ∀ c_out : Fin C,
      (∑ c_in : Fin C, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
        if c_out = c_in then
          h ^ 2 * centerSurroundKernel ρ ε onCenter 0 (kernelGridPoint r h u v)
        else 0) =
      h ^ 2 * (∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
        centerSurroundKernel ρ ε onCenter 0 (kernelGridPoint r h u v)) := by
    intro c_out
    have hsplit : ∀ c_in : Fin C,
        (∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
          if c_out = c_in then
            h ^ 2 * centerSurroundKernel ρ ε onCenter 0 (kernelGridPoint r h u v)
          else 0) =
        if c_out = c_in then
          ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
            h ^ 2 * centerSurroundKernel ρ ε onCenter 0 (kernelGridPoint r h u v)
        else 0 := by
      intro c_in
      split_ifs <;> simp
    simp only [hsplit, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  constructor
  · intro hzero
    have h0 := hzero ⟨0, hC⟩
    rw [hchan ⟨0, hC⟩, mul_eq_zero] at h0
    exact h0.resolve_left hh2
  · intro hsum c_out
    rw [hchan c_out, hsum, mul_zero]

private lemma paddedPixel_of_interior {C H W r : ℕ} (X : Image2D C H W) (c : Fin C)
    {i : Fin H} {j : Fin W} (hint : IsInteriorPixel H W r i j)
    (u v : Fin (2 * r + 1)) :
    paddedPixel X c ((i : ℤ) + (u : ℤ) - (r : ℤ)) ((j : ℤ) + (v : ℤ) - (r : ℤ)) =
      X c ⟨(i : ℕ) + (u : ℕ) - r, by obtain ⟨_, h2, _, _⟩ := hint; omega⟩
        ⟨(j : ℕ) + (v : ℕ) - r, by obtain ⟨_, _, _, h4⟩ := hint; omega⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := hint
  have hcond : 0 ≤ (i : ℤ) + (u : ℤ) - (r : ℤ) ∧
      (i : ℤ) + (u : ℤ) - (r : ℤ) < (H : ℤ) ∧
      0 ≤ (j : ℤ) + (v : ℤ) - (r : ℤ) ∧
      (j : ℤ) + (v : ℤ) - (r : ℤ) < (W : ℤ) := by
    omega
  unfold paddedPixel
  rw [dite_eq_left hcond]
  congr 1 <;> ext <;> simp <;> omega

/-- Exact formula for `conv2dSame` under global luminosity shift `meanOffset μ` at any
interior pixel. -/
theorem conv2dSame_meanOffset_interior {C_out C_in H W r : ℕ}
    (F : ConvFilter2D C_out C_in r) (μ : ℝ) (X : Image2D C_in H W)
    (c_out : Fin C_out) {i : Fin H} {j : Fin W} (hint : IsInteriorPixel H W r i j) :
    conv2dSame F (meanOffset μ X) c_out i j =
      conv2dSame F X c_out i j -
        μ * (∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
          F.weight c_out c_in u v) := by
  unfold conv2dSame
  have hsum :
      (∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
          F.weight c_out c_in u v *
            paddedPixel (meanOffset μ X) c_in
              ((i : ℤ) + (u : ℤ) - (r : ℤ)) ((j : ℤ) + (v : ℤ) - (r : ℤ))) =
        (∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
            F.weight c_out c_in u v *
              paddedPixel X c_in
                ((i : ℤ) + (u : ℤ) - (r : ℤ)) ((j : ℤ) + (v : ℤ) - (r : ℤ))) -
          μ * (∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
            F.weight c_out c_in u v) := by
    have hterm : ∀ (c_in : Fin C_in) (u v : Fin (2 * r + 1)),
        F.weight c_out c_in u v *
            paddedPixel (meanOffset μ X) c_in
              ((i : ℤ) + (u : ℤ) - (r : ℤ)) ((j : ℤ) + (v : ℤ) - (r : ℤ)) =
          F.weight c_out c_in u v *
              paddedPixel X c_in
                ((i : ℤ) + (u : ℤ) - (r : ℤ)) ((j : ℤ) + (v : ℤ) - (r : ℤ)) -
            μ * F.weight c_out c_in u v := by
      intro c_in u v
      rw [paddedPixel_of_interior (meanOffset μ X) c_in hint u v,
        paddedPixel_of_interior X c_in hint u v, meanOffset_apply]
      ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsum]
  ring

/-- Exact interior luminosity-shift invariance: for any zero-sum filter `F`, `conv2dSame F` is
completely invariant under `meanOffset μ` at every interior pixel. -/
theorem conv2dSame_meanOffset_zeroSum_interior {C_out C_in H W r : ℕ}
    {F : ConvFilter2D C_out C_in r} (hzero : IsZeroSumFilter F)
    (μ : ℝ) (X : Image2D C_in H W) (c_out : Fin C_out)
    {i : Fin H} {j : Fin W} (hint : IsInteriorPixel H W r i j) :
    conv2dSame F (meanOffset μ X) c_out i j = conv2dSame F X c_out i j := by
  rw [conv2dSame_meanOffset_interior F μ X c_out hint, hzero c_out, mul_zero, sub_zero]

/-- Exact interior luminosity-shift invariance of the `tanh` precortical block for zero-sum
filters. -/
theorem tanhConv2dBlock_meanOffset_zeroSum_interior {C H W r : ℕ}
    {F : ConvFilter2D C C r} (hzero : IsZeroSumFilter F)
    (μ : ℝ) (X : Image2D C H W) (c : Fin C)
    {i : Fin H} {j : Fin W} (hint : IsInteriorPixel H W r i j) :
    tanhConv2dBlock F (meanOffset μ X) c i j = tanhConv2dBlock F X c i j := by
  unfold tanhConv2dBlock imageTanh
  rw [conv2dSame_meanOffset_zeroSum_interior hzero μ X c hint]

/-- Exact global luminosity-shift invariance under circular padding for zero-sum filters. -/
theorem conv2dCircular_meanOffset_zeroSum {C_out C_in H W r : ℕ} (hH : 0 < H) (hW : 0 < W)
    {F : ConvFilter2D C_out C_in r} (hzero : IsZeroSumFilter F)
    (μ : ℝ) (X : Image2D C_in H W) :
    conv2dCircular hH hW F (meanOffset μ X) = conv2dCircular hH hW F X := by
  ext c_out i j
  unfold conv2dCircular
  have hsum :
      (∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
          F.weight c_out c_in u v *
            meanOffset μ X c_in
              (wrapIndex H hH ((i : ℤ) + (u : ℤ) - (r : ℤ)))
              (wrapIndex W hW ((j : ℤ) + (v : ℤ) - (r : ℤ)))) =
        (∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
            F.weight c_out c_in u v *
              X c_in
                (wrapIndex H hH ((i : ℤ) + (u : ℤ) - (r : ℤ)))
                (wrapIndex W hW ((j : ℤ) + (v : ℤ) - (r : ℤ)))) -
          μ * (∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
            F.weight c_out c_in u v) := by
    simp only [meanOffset_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c_in _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hsum, hzero c_out, mul_zero, sub_zero]

/-- Channel-wise zero-sum filter predicate (`∑_{u,v} W_{c_out, c_in, u, v} = 0` for every channel
pair `(c_out, c_in)`). -/
def IsChannelZeroSumFilter {C_out C_in r : ℕ} (F : ConvFilter2D C_out C_in r) : Prop :=
  ∀ (c_out : Fin C_out) (c_in : Fin C_in),
    (∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1), F.weight c_out c_in u v) = 0

theorem isChannelZeroSumFilter_def {C_out C_in r : ℕ} (F : ConvFilter2D C_out C_in r) :
    IsChannelZeroSumFilter F ↔
      ∀ (c_out : Fin C_out) (c_in : Fin C_in),
        (∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1), F.weight c_out c_in u v) = 0 :=
  Iff.rfl

theorem IsChannelZeroSumFilter.isZeroSumFilter {C_out C_in r : ℕ}
    {F : ConvFilter2D C_out C_in r} (h : IsChannelZeroSumFilter F) :
    IsZeroSumFilter F :=
  fun c_out ↦ Finset.sum_eq_zero fun c_in _ ↦ h c_out c_in

theorem isZeroSumFilter_iff_isChannelZeroSumFilter_of_one {C_out r : ℕ}
    (F : ConvFilter2D C_out 1 r) :
    IsZeroSumFilter F ↔ IsChannelZeroSumFilter F := by
  constructor
  · intro h c_out c_in
    fin_cases c_in
    simpa [IsZeroSumFilter] using h c_out
  · exact IsChannelZeroSumFilter.isZeroSumFilter

private lemma wrapIndex_add_sub_cancel {n : ℕ} (hn : 0 < n) (i : Fin n) (d : ℤ) :
    wrapIndex n hn (((wrapIndex n hn ((i : ℤ) + d) : ℕ) : ℤ) - d) = i := by
  ext
  simp only [wrapIndex]
  have hn_ne : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : 0 ≤ ((i : ℤ) + d).emod n := Int.emod_nonneg _ hn_ne
  have h2 : 0 ≤ ((((i : ℤ) + d).emod n).toNat - d).emod n := Int.emod_nonneg _ hn_ne
  rw [← Int.ofNat_inj, Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h1]
  change (((i : ℤ) + d) % (n : ℤ) - d) % (n : ℤ) = (i : ℤ)
  have hdiv : ((i : ℤ) + d) % (n : ℤ) - d = (i : ℤ) + (n : ℤ) * (-(((i : ℤ) + d) / (n : ℤ))) := by
    linarith [Int.emod_add_mul_ediv ((i : ℤ) + d) (n : ℤ)]
  rw [hdiv, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i.2)]

private lemma wrapIndex_sub_add_cancel {n : ℕ} (hn : 0 < n) (i : Fin n) (d : ℤ) :
    wrapIndex n hn (((wrapIndex n hn ((i : ℤ) - d) : ℕ) : ℤ) + d) = i := by
  simpa [sub_eq_add_neg] using wrapIndex_add_sub_cancel hn i (-d)

private def wrapEquiv {n : ℕ} (hn : 0 < n) (d : ℤ) : Fin n ≃ Fin n where
  toFun i := wrapIndex n hn ((i : ℤ) + d)
  invFun i := wrapIndex n hn ((i : ℤ) - d)
  left_inv i := wrapIndex_add_sub_cancel hn i d
  right_inv i := wrapIndex_sub_add_cancel hn i d

/-- Zero-mean hidden-layer stabilization (`\label{exp-sec}`, lines 784--785 & Figs. 7--9):
under circular padding, the output image mean of any channel-wise zero-sum unbiased filter
(including every zero-sum filter on single-channel inputs `C_in = 1`) is identically `0`. -/
theorem imageMean_conv2dCircular_zeroSum {C_out C_in H W r : ℕ}
    (hH : 0 < H) (hW : 0 < W)
    {F : ConvFilter2D C_out C_in r} (hzero : IsChannelZeroSumFilter F) (hbias : F.bias = 0)
    (X : Image2D C_in H W) :
    imageMean (conv2dCircular hH hW F X) = 0 := by
  unfold imageMean imageSum
  suffices hsum :
      (∑ c_out : Fin C_out, ∑ i : Fin H, ∑ j : Fin W, conv2dCircular hH hW F X c_out i j) = 0 by
    rw [hsum, zero_div]
  refine Finset.sum_eq_zero fun c_out _ ↦ ?_
  unfold conv2dCircular
  simp only [hbias, Pi.zero_apply, zero_add]
  have hshift_sum : ∀ (c_in : Fin C_in) (u v : Fin (2 * r + 1)),
      (∑ i : Fin H, ∑ j : Fin W,
        X c_in
          (wrapIndex H hH ((i : ℤ) + (u : ℤ) - (r : ℤ)))
          (wrapIndex W hW ((j : ℤ) + (v : ℤ) - (r : ℤ)))) =
      ∑ i : Fin H, ∑ j : Fin W, X c_in i j := by
    intro c_in u v
    let eH := wrapEquiv hH ((u : ℤ) - (r : ℤ))
    let eW := wrapEquiv hW ((v : ℤ) - (r : ℤ))
    have hidx : ∀ (i : Fin H) (j : Fin W),
        X c_in
          (wrapIndex H hH ((i : ℤ) + (u : ℤ) - (r : ℤ)))
          (wrapIndex W hW ((j : ℤ) + (v : ℤ) - (r : ℤ))) =
        X c_in (eH i) (eW j) := by
      intro i j
      simp only [eH, eW, wrapEquiv, Equiv.coe_fn_mk, add_sub_assoc]
    simp_rw [hidx]
    calc ∑ i : Fin H, ∑ j : Fin W, X c_in (eH i) (eW j)
        = ∑ i : Fin H, ∑ j : Fin W, X c_in (eH i) j :=
          Finset.sum_congr rfl fun i _ ↦ eW.sum_comp (fun j ↦ X c_in (eH i) j)
      _ = ∑ i : Fin H, ∑ j : Fin W, X c_in i j :=
          eH.sum_comp (fun i ↦ ∑ j : Fin W, X c_in i j)
  calc (∑ i : Fin H, ∑ j : Fin W,
          ∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
            F.weight c_out c_in u v *
              X c_in
                (wrapIndex H hH ((i : ℤ) + (u : ℤ) - (r : ℤ)))
                (wrapIndex W hW ((j : ℤ) + (v : ℤ) - (r : ℤ))))
      = ∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
          F.weight c_out c_in u v *
            (∑ i : Fin H, ∑ j : Fin W,
              X c_in
                (wrapIndex H hH ((i : ℤ) + (u : ℤ) - (r : ℤ)))
                (wrapIndex W hW ((j : ℤ) + (v : ℤ) - (r : ℤ)))) := by
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin W)))
            (t := (Finset.univ : Finset (Fin C_in)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin W)))
            (t := (Finset.univ : Finset (Fin (2 * r + 1))))]
          rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin H)))
            (t := (Finset.univ : Finset (Fin C_in)))]
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin H)))
            (t := (Finset.univ : Finset (Fin (2 * r + 1))))]
          simp_rw [← Finset.mul_sum]
    _ = ∑ c_in : Fin C_in,
          (∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1), F.weight c_out c_in u v) *
            (∑ i : Fin H, ∑ j : Fin W, X c_in i j) := by
          refine Finset.sum_congr rfl fun c_in _ ↦ ?_
          simp_rw [hshift_sum c_in, ← Finset.sum_mul]
    _ = 0 := by
          refine Finset.sum_eq_zero fun c_in _ ↦ ?_
          rw [hzero c_out c_in, zero_mul]

/-- Uniform boundary-ring stability bound for zero-padded `conv2dSame`: at every pixel `(i, j)`
(including boundary pixels), the perturbation under `meanOffset μ` is bounded by `|μ| · ‖W‖₁`. -/
theorem abs_conv2dSame_meanOffset_sub_le {C_out C_in H W r : ℕ}
    (F : ConvFilter2D C_out C_in r) (μ : ℝ) (X : Image2D C_in H W)
    (c_out : Fin C_out) (i : Fin H) (j : Fin W) :
    |conv2dSame F (meanOffset μ X) c_out i j - conv2dSame F X c_out i j| ≤
      |μ| * filterL1Norm F c_out := by
  unfold conv2dSame filterL1Norm
  have hdiff :
      (F.bias c_out +
          ∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
            F.weight c_out c_in u v *
              paddedPixel (meanOffset μ X) c_in
                ((i : ℤ) + (u : ℤ) - (r : ℤ)) ((j : ℤ) + (v : ℤ) - (r : ℤ))) -
        (F.bias c_out +
          ∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
            F.weight c_out c_in u v *
              paddedPixel X c_in
                ((i : ℤ) + (u : ℤ) - (r : ℤ)) ((j : ℤ) + (v : ℤ) - (r : ℤ))) =
      ∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
        F.weight c_out c_in u v *
          (paddedPixel (meanOffset μ X) c_in
              ((i : ℤ) + (u : ℤ) - (r : ℤ)) ((j : ℤ) + (v : ℤ) - (r : ℤ)) -
            paddedPixel X c_in
              ((i : ℤ) + (u : ℤ) - (r : ℤ)) ((j : ℤ) + (v : ℤ) - (r : ℤ))) := by
    simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, mul_sub]
  rw [hdiff, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c_in _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
  rw [abs_mul, mul_comm |μ|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  unfold paddedPixel
  split_ifs with hcond
  · simp [meanOffset_apply]
  · simp

/-- Number of non-interior (boundary-ring) pixels in an `H × W` image is at most
`2 * r * (H + W)`. -/
theorem boundaryPixelCount_le (H W r : ℕ)
    [DecidablePred (fun p : Fin H × Fin W ↦ ¬ IsInteriorPixel H W r p.1 p.2)] :
    (Finset.univ.filter (fun p : Fin H × Fin W ↦ ¬ IsInteriorPixel H W r p.1 p.2)).card ≤
      2 * r * (H + W) := by
  let topStrip : Finset (Fin H × Fin W) := Finset.univ.filter (fun p ↦ (p.1 : ℕ) < r)
  let botStrip : Finset (Fin H × Fin W) := Finset.univ.filter (fun p ↦ H ≤ (p.1 : ℕ) + r)
  let leftStrip : Finset (Fin H × Fin W) := Finset.univ.filter (fun p ↦ (p.2 : ℕ) < r)
  let rightStrip : Finset (Fin H × Fin W) := Finset.univ.filter (fun p ↦ W ≤ (p.2 : ℕ) + r)
  have hsub :
      Finset.univ.filter (fun p : Fin H × Fin W ↦ ¬ IsInteriorPixel H W r p.1 p.2) ⊆
        topStrip ∪ botStrip ∪ leftStrip ∪ rightStrip := by
    intro p hp
    have hp' : ¬ IsInteriorPixel H W r p.1 p.2 := (Finset.mem_filter.mp hp).2
    rw [IsInteriorPixel] at hp'
    simp only [Finset.mem_union, topStrip, botStrip, leftStrip, rightStrip,
      Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have htop : topStrip.card ≤ r * W := by
    calc topStrip.card
        ≤ (Finset.range r ×ˢ (Finset.univ : Finset (Fin W))).card := by
          refine Finset.card_le_card_of_injOn (fun p ↦ ((p.1 : ℕ), p.2)) ?_ ?_
          · intro p hp
            simp only [topStrip, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and] at hp
            simp [hp]
          · intro p _ q _ h
            simp only [Prod.mk.injEq] at h
            exact Prod.ext (Fin.ext h.1) h.2
      _ = r * W := by simp
  have hbot : botStrip.card ≤ r * W := by
    calc botStrip.card
        ≤ (Finset.range r ×ˢ (Finset.univ : Finset (Fin W))).card := by
          refine Finset.card_le_card_of_injOn (fun p ↦ (H - 1 - (p.1 : ℕ), p.2)) ?_ ?_
          · intro p hp
            simp only [botStrip, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and] at hp
            have hpH := p.1.2
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
              and_true]
            omega
          · intro p _ q _ h
            simp only [Prod.mk.injEq] at h
            have hpH := p.1.2
            have hqH := q.1.2
            exact Prod.ext (Fin.ext (by omega)) h.2
      _ = r * W := by simp
  have hleft : leftStrip.card ≤ H * r := by
    calc leftStrip.card
        ≤ ((Finset.univ : Finset (Fin H)) ×ˢ Finset.range r).card := by
          refine Finset.card_le_card_of_injOn (fun p ↦ (p.1, (p.2 : ℕ))) ?_ ?_
          · intro p hp
            simp only [leftStrip, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and] at hp
            simp [hp]
          · intro p _ q _ h
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.1 (Fin.ext h.2)
      _ = H * r := by simp
  have hright : rightStrip.card ≤ H * r := by
    calc rightStrip.card
        ≤ ((Finset.univ : Finset (Fin H)) ×ˢ Finset.range r).card := by
          refine Finset.card_le_card_of_injOn (fun p ↦ (p.1, W - 1 - (p.2 : ℕ))) ?_ ?_
          · intro p hp
            simp only [rightStrip, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and] at hp
            have hpW := p.2.2
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
              true_and]
            omega
          · intro p _ q _ h
            simp only [Prod.mk.injEq] at h
            have hpW := p.2.2
            have hqW := q.2.2
            exact Prod.ext h.1 (Fin.ext (by omega))
      _ = H * r := by simp
  calc (Finset.univ.filter (fun p : Fin H × Fin W ↦ ¬ IsInteriorPixel H W r p.1 p.2)).card
      ≤ (topStrip ∪ botStrip ∪ leftStrip ∪ rightStrip).card := Finset.card_le_card hsub
    _ ≤ (topStrip ∪ botStrip ∪ leftStrip).card + rightStrip.card := Finset.card_union_le _ _
    _ ≤ (topStrip ∪ botStrip).card + leftStrip.card + rightStrip.card := by
        linarith [Finset.card_union_le (topStrip ∪ botStrip) leftStrip]
    _ ≤ topStrip.card + botStrip.card + leftStrip.card + rightStrip.card := by
        linarith [Finset.card_union_le topStrip botStrip]
    _ ≤ r * W + r * W + H * r + H * r := by linarith
    _ = 2 * r * (H + W) := by ring

/-- Interior contrast-scaling linearity: for any unbiased zero-sum filter `F` and nonzero
contrast factor `σ : ℝ`, `conv2dSame F (contrastScale σ X)` scales the interior linear response
by `σ⁻¹`. -/
theorem conv2dSame_contrastScale_interior {C_out C_in H W r : ℕ}
    {F : ConvFilter2D C_out C_in r} (hzero : IsZeroSumFilter F) (hbias : F.bias = 0)
    {σ : ℝ} (hσ : σ ≠ 0) (X : Image2D C_in H W) (c_out : Fin C_out)
    {i : Fin H} {j : Fin W} (hint : IsInteriorPixel H W r i j) :
    conv2dSame F (contrastScale σ X) c_out i j = conv2dSame F X c_out i j / σ := by
  apply mul_right_cancel₀ hσ
  rw [div_mul_cancel₀ _ hσ, conv2dSame_def, conv2dSame_def]
  simp only [hbias, Pi.zero_apply, zero_add]
  have hsum :
      (∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
          F.weight c_out c_in u v *
            paddedPixel (contrastScale σ X) c_in
              ((i : ℤ) + (u : ℤ) - (r : ℤ)) ((j : ℤ) + (v : ℤ) - (r : ℤ))) * σ =
        (∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
            F.weight c_out c_in u v *
              paddedPixel X c_in
                ((i : ℤ) + (u : ℤ) - (r : ℤ)) ((j : ℤ) + (v : ℤ) - (r : ℤ))) +
          imageMean X * (σ - 1) *
            (∑ c_in : Fin C_in, ∑ u : Fin (2 * r + 1), ∑ v : Fin (2 * r + 1),
              F.weight c_out c_in u v) := by
    have hterm : ∀ (c_in : Fin C_in) (u v : Fin (2 * r + 1)),
        (F.weight c_out c_in u v *
            paddedPixel (contrastScale σ X) c_in
              ((i : ℤ) + (u : ℤ) - (r : ℤ)) ((j : ℤ) + (v : ℤ) - (r : ℤ))) * σ =
          (F.weight c_out c_in u v *
              paddedPixel X c_in
                ((i : ℤ) + (u : ℤ) - (r : ℤ)) ((j : ℤ) + (v : ℤ) - (r : ℤ))) +
            imageMean X * (σ - 1) * F.weight c_out c_in u v := by
      intro c_in u v
      rw [paddedPixel_of_interior (contrastScale σ X) c_in hint u v,
        paddedPixel_of_interior X c_in hint u v, contrastScale_apply]
      calc (F.weight c_out c_in u v *
              ((X c_in _ _ - imageMean X) / σ + imageMean X)) * σ
          = F.weight c_out c_in u v * ((X c_in _ _ - imageMean X) / σ * σ) +
              F.weight c_out c_in u v * imageMean X * σ := by ring
        _ = F.weight c_out c_in u v * (X c_in _ _) +
              imageMean X * (σ - 1) * F.weight c_out c_in u v := by
            rw [div_mul_cancel₀ _ hσ]
            ring
    simp only [Finset.sum_mul, hterm, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum, hzero c_out, mul_zero, add_zero]

/-- Gain-tuning compression of the `tanh` precortical block under contrast scaling: for any
unbiased zero-sum filter `F` and nonzero contrast scale `σ`, the interior activation remains
strictly bounded in `(-1, 1)` and satisfies the Lipschitz sensitivity bound
`|tanhConv2dBlock F (contrastScale σ X) c i j - tanhConv2dBlock F X c i j| ≤
  |1 / σ - 1| · |conv2dSame F X c i j|`. -/
theorem tanhConv2dBlock_contrastScale_gainTuning {C H W r : ℕ}
    {F : ConvFilter2D C C r} (hzero : IsZeroSumFilter F) (hbias : F.bias = 0)
    {σ : ℝ} (hσ : σ ≠ 0) (X : Image2D C H W) (c : Fin C)
    {i : Fin H} {j : Fin W} (hint : IsInteriorPixel H W r i j) :
    |tanhConv2dBlock F (contrastScale σ X) c i j| < 1 ∧
      |tanhConv2dBlock F (contrastScale σ X) c i j - tanhConv2dBlock F X c i j| ≤
        |1 / σ - 1| * |conv2dSame F X c i j| := by
  refine ⟨abs_tanhConv2dBlock_lt_one F (contrastScale σ X) c i j, ?_⟩
  rw [tanhConv2dBlock_apply, tanhConv2dBlock_apply,
    conv2dSame_contrastScale_interior hzero hbias hσ X c hint]
  refine (abs_tanh_sub_le _ _).trans_eq ?_
  have halg : conv2dSame F X c i j / σ - conv2dSame F X c i j =
      (1 / σ - 1) * conv2dSame F X c i j := by ring
  rw [halg, abs_mul]

/-- End-to-end RetiLeNet luminosity-shift invariance: when the first precortical convolutional
layer has zero-sum filters (`IsZeroSumFilter F₁`), `retiLeNetCircularFirst` produces identical
`10`-class logits on `meanOffset μ X` and `X` for every luminosity shift `μ ∈ ℝ`. -/
theorem retiLeNetCircularFirst_meanOffset {C r : ℕ}
    {F₁ : ConvFilter2D C C r} (hzero : IsZeroSumFilter F₁)
    (F₂ F₃ : ConvFilter2D C C r) (net : LeNet5Backbone C)
    (μ : ℝ) (X : Image2D C 32 32) :
    retiLeNetCircularFirst F₁ F₂ F₃ net (meanOffset μ X) =
      retiLeNetCircularFirst F₁ F₂ F₃ net X := by
  unfold retiLeNetCircularFirst
  rw [conv2dCircular_meanOffset_zeroSum (by omega) (by omega) hzero μ X]

end Papers.arxiv_2202_07432.PrecorticalVision
