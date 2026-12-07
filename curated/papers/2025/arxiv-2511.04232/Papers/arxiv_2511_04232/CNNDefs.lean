module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jindi Zhong, Ziyuan Guo, Hongxia Wang,
   Huanshui Zhang, "An Efficient Algorithm for Learning-Based Visual Localization",
   arXiv:2511.04232, https://arxiv.org/abs/2511.04232v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.ConvolutionalNetwork.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.ConvolutionalNetwork.ResidualStability
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.Recurrent
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# CNN Architecture Definitions and Localization Objective

Defines the 4-stage convolutional neural network and empirical mean-squared localization loss
from Section 3 of `arXiv:2511.04232v1`, built on canonical `PaperLib.NumericalAnalysis`
carriers inside `Papers.arxiv_2511_04232`.
-/

@[expose] public section

namespace Papers.arxiv_2511_04232

open MeasureTheory NeuralNetwork PaperLib.NeuralNetwork

/-- Two-dimensional `2 × 2` stride-`2` max pooling on HWC feature maps
`Fin inH → Fin inW → Fin c → ℝ` (`\eqref{eq3}`). -/
def maxPool2x2 {c inH inW hPool wPool : ℕ} (hH : 2 * hPool ≤ inH) (hW : 2 * wPool ≤ inW)
    (R : Fin inH → Fin inW → Fin c → ℝ) (r : Fin hPool) (s : Fin wPool) (ch : Fin c) : ℝ :=
  max (max (R ⟨2 * r.1, by omega⟩ ⟨2 * s.1, by omega⟩ ch)
        (R ⟨2 * r.1, by omega⟩ ⟨2 * s.1 + 1, by omega⟩ ch))
    (max (R ⟨2 * r.1 + 1, by omega⟩ ⟨2 * s.1, by omega⟩ ch)
      (R ⟨2 * r.1 + 1, by omega⟩ ⟨2 * s.1 + 1, by omega⟩ ch))

/-- Bernoulli keep-mask distribution `(1 - p) δ_true + p δ_false` on `Bool` (`\eqref{eq6}`). -/
noncomputable def dropoutMaskMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - p) • Measure.dirac true + ENNReal.ofReal p • Measure.dirac false

/-- Single convolutional-regularization stage (`conv2d → ReLU → maxPool2x2 → batchNorm → dropout`)
using `NeuralNetwork.Conv2DLayer`, `NeuralNetwork.relu`, `NeuralNetwork.batchChannelMean2D`,
`NeuralNetwork.batchChannelVar2D`, `NeuralNetwork.featureBatchNorm2D`, and
`NeuralNetwork.dropoutMaskEval` (`\eqref{eq1}`–`\eqref{eq6}`). -/
noncomputable def convRegBlock {batch cIn cOut inH inW hPool wPool : ℕ}
    (hH : 2 * hPool ≤ validOutDim inH 3) (hW : 2 * wPool ≤ validOutDim inW 3)
    (conv : Conv2DLayer cIn cOut 3 3) (scale shift : Fin cOut → ℝ) (ε p : ℝ)
    (mask : Fin batch → Fin hPool → Fin wPool → Fin cOut → Bool)
    (X : Fin batch → Fin inH → Fin inW → Fin cIn → ℝ) :
    Fin batch → Fin hPool → Fin wPool → Fin cOut → ℝ :=
  let P : Fin batch → Fin hPool → Fin wPool → Fin cOut → ℝ :=
    fun n ↦ maxPool2x2 hH hW (conv.evalAct relu (X n))
  let bn : BatchNorm2DParams cOut :=
    { mean := batchChannelMean2D P, var := batchChannelVar2D P,
      scale := scale, shift := shift, eps := ε }
  fun n r s c ↦ dropoutMaskEval p (mask n r s) (featureBatchNorm2D bn (P n) r s) c

/-- Binary dropout keep masks across the four regularization stages of the localization CNN. -/
@[ext]
structure VisualLocalizationMask (batch : ℕ) where
  /-- Stage 1 dropout keep mask on `63 × 63 × 8` pooled activations. -/
  mask1 : Fin batch → Fin 63 → Fin 63 → Fin 8 → Bool
  /-- Stage 2 dropout keep mask on `30 × 30 × 16` pooled activations. -/
  mask2 : Fin batch → Fin 30 → Fin 30 → Fin 16 → Bool
  /-- Stage 3 dropout keep mask on `14 × 14 × 32` pooled activations. -/
  mask3 : Fin batch → Fin 14 → Fin 14 → Fin 32 → Bool
  /-- Stage 4 dropout keep mask on `6 × 6 × 32` pooled activations. -/
  mask4 : Fin batch → Fin 6 → Fin 6 → Fin 32 → Bool

/-- Deterministic evaluation mask keeping all activations (`true`). -/
def VisualLocalizationMask.keepAll (batch : ℕ) : VisualLocalizationMask batch :=
  ⟨fun _ _ _ _ ↦ true, fun _ _ _ _ ↦ true, fun _ _ _ _ ↦ true, fun _ _ _ _ ↦ true⟩

instance {batch : ℕ} : Inhabited (VisualLocalizationMask batch) := ⟨.keepAll batch⟩

/-- Learnable parameters of the 4-stage CNN (`3 → 8 → 16 → 32 → 32`) and 2-layer MLP head
(`1152 → 64 → 2`) on canonical `Conv2DLayer` and `AffineLayer` carriers (`Table 1`). -/
@[ext]
structure VisualLocalizationCNN where
  /-- Stage 1 `3 × 3` valid convolution (`3 → 8` channels). -/
  conv1 : Conv2DLayer 3 8 3 3
  /-- Stage 1 batch-normalization scale parameters (`\gamma^{(1)}`). -/
  bn1Scale : Fin 8 → ℝ
  /-- Stage 1 batch-normalization shift parameters (`\xi^{(1)}`). -/
  bn1Shift : Fin 8 → ℝ
  /-- Stage 2 `3 × 3` valid convolution (`8 → 16` channels). -/
  conv2 : Conv2DLayer 8 16 3 3
  /-- Stage 2 batch-normalization scale parameters (`\gamma^{(2)}`). -/
  bn2Scale : Fin 16 → ℝ
  /-- Stage 2 batch-normalization shift parameters (`\xi^{(2)}`). -/
  bn2Shift : Fin 16 → ℝ
  /-- Stage 3 `3 × 3` valid convolution (`16 → 32` channels). -/
  conv3 : Conv2DLayer 16 32 3 3
  /-- Stage 3 batch-normalization scale parameters (`\gamma^{(3)}`). -/
  bn3Scale : Fin 32 → ℝ
  /-- Stage 3 batch-normalization shift parameters (`\xi^{(3)}`). -/
  bn3Shift : Fin 32 → ℝ
  /-- Stage 4 `3 × 3` valid convolution (`32 → 32` channels). -/
  conv4 : Conv2DLayer 32 32 3 3
  /-- Stage 4 batch-normalization scale parameters (`\gamma^{(4)}`). -/
  bn4Scale : Fin 32 → ℝ
  /-- Stage 4 batch-normalization shift parameters (`\xi^{(4)}`). -/
  bn4Shift : Fin 32 → ℝ
  /-- First fully connected regression layer (`1152 → 64`). -/
  fc1 : AffineLayer 1152 64
  /-- Second fully connected regression output layer (`64 → 2`). -/
  fc2 : AffineLayer 64 2

/-- Total learnable scalar parameter count (`89,378`) computed from layer dimensions. -/
def VisualLocalizationCNN.paramCount (net : VisualLocalizationCNN) : ℕ :=
  net.conv1.paramCount + 16 + net.conv2.paramCount + 32 +
    net.conv3.paramCount + 64 + net.conv4.paramCount + 64 +
    net.fc1.paramCount + net.fc2.paramCount

/-- Canonical index bijection `(Fin 6 × Fin 6 × Fin 32) ≃ Fin 1152` flattening `6 × 6 × 32`. -/
def flattenIdx6x6x32 : (Fin 6 × Fin 6 × Fin 32) ≃ Fin 1152 :=
  (Equiv.prodCongrRight fun _ ↦ (finProdFinEquiv : Fin 6 × Fin 32 ≃ Fin 192)).trans
    (finProdFinEquiv : Fin 6 × Fin 192 ≃ Fin 1152)

/-- Linear equivalence flattening a `6 × 6 × 32` feature map via `featureMapEuclidEquiv`. -/
noncomputable def flattenFeatureMap6x6x32 : (Fin 6 → Fin 6 → Fin 32 → ℝ) ≃ₗ[ℝ] (Fin 1152 → ℝ) where
  toFun D k := featureMapEuclidEquiv 6 6 32 D (flattenIdx6x6x32.symm k)
  invFun v := (featureMapEuclidEquiv 6 6 32).symm (WithLp.toLp 2 (v ∘ flattenIdx6x6x32))
  left_inv D := by ext r s c; simp
  right_inv v := by ext k; simp
  map_add' x y := by ext k; simp
  map_smul' a x := by ext k; simp

/-- Two-layer ReLU MLP regression head `1152 → 64 → 2` realized via `NeuralNetwork.ANNChain`
(`\eqref{eq7}`–`\eqref{eq9}`). -/
def VisualLocalizationCNN.fcChain (net : VisualLocalizationCNN) : ANNChain 1152 2 :=
  ANNChain.cons net.fc1 (ANNChain.single net.fc2)

/-- Four-stage convolutional feature extractor mapping `batch × 128 × 128 × 3` RGB images to
`6 × 6 × 32` (`Table 1`). -/
noncomputable def VisualLocalizationCNN.convFeatures {batch : ℕ} (net : VisualLocalizationCNN)
    (ε p : ℝ) (masks : VisualLocalizationMask batch)
    (inputs : Fin batch → Fin 128 → Fin 128 → Fin 3 → ℝ) :
    Fin batch → Fin 6 → Fin 6 → Fin 32 → ℝ :=
  let d1 := convRegBlock (by decide) (by decide)
    net.conv1 net.bn1Scale net.bn1Shift ε p masks.mask1 inputs
  let d2 := convRegBlock (by decide) (by decide)
    net.conv2 net.bn2Scale net.bn2Shift ε p masks.mask2 d1
  let d3 := convRegBlock (by decide) (by decide)
    net.conv3 net.bn3Scale net.bn3Shift ε p masks.mask3 d2
  convRegBlock (by decide) (by decide) net.conv4 net.bn4Scale net.bn4Shift ε p masks.mask4 d3

/-- Full forward pass `VisualLocalizationCNN.forward` producing `batch × 2` coordinates. -/
noncomputable def VisualLocalizationCNN.forward {batch : ℕ} (net : VisualLocalizationCNN)
    (ε p : ℝ) (masks : VisualLocalizationMask batch)
    (inputs : Fin batch → Fin 128 → Fin 128 → Fin 3 → ℝ) : Fin batch → Fin 2 → ℝ :=
  let d4 := net.convFeatures ε p masks inputs
  fun n ↦ net.fcChain.realize relu (flattenFeatureMap6x6x32 (d4 n))

/-- Empirical mean-squared localization loss
`(1 / N) ∑_{n=1}^N ∑_{j=1}^2 (\hat{y}_{n,j} - y_{n,j})^2` (`\eqref{eq10}`). -/
noncomputable def regressionMseLoss {batch : ℕ} (yHat yTrue : Fin batch → Fin 2 → ℝ) : ℝ :=
  (batch : ℝ)⁻¹ * ∑ n : Fin batch, ∑ j : Fin 2, (yHat n j - yTrue n j) ^ 2

end Papers.arxiv_2511_04232
