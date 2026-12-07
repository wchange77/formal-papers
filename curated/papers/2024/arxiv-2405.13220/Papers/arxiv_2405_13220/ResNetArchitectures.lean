module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Chung, Emma Hart, Julianne Chung,
   Bas Peters, Eldad Haber, "Paired Autoencoders for Likelihood-free Estimation in Inverse
   Problems", arXiv:2405.13220 (v1), https://arxiv.org/abs/2405.13220v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13220.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.ConvolutionalNetwork.ResidualStability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Convolutional ResNet Architectures for Seismic Data and Velocity Autoencoders

This module formalizes the convolutional residual-network (ResNet) encoder and decoder
architectures from Appendix 7.3 (`\label{sub:seismicdetails}`, Equations (19)–(21) and Tables 2–3)
of Matthias Chung, Emma Hart, Julianne Chung, Bas Peters, and Eldad Haber, *Paired Autoencoders
for Likelihood-free Estimation in Inverse Problems* (`arXiv:2405.13220v1`), under standard Lean
axioms, reusing `NeuralNetwork.*` convolutions, batch normalization, SiLU (`NeuralNetwork.swish`),
average pooling, nearest-neighbor upsampling, and ResNet stability theorems.

## Main declarations

- **ResNet block (Equation (19))**: `SeismicResNetBlock`,
  `SeismicResNetBlock.toConvResNetBlock2D`, `SeismicResNetBlock.eval`,
  `SeismicResNetBlock.lipConst`, `SeismicResNetBlock.eval_zero_stepSize`,
  `SeismicResNetBlock.contDiff_eval`, `SeismicResNetBlock.norm_eval_sub_euclid_le`, and
  `evalResNetSeq3`.
- **Multi-level stages (Equations (20)–(21))**: `ResNetEncoderStage` and `ResNetDecoderStage`
  with `.eval`, `.lipConst`, `.contDiff_eval`, and `.norm_eval_sub_euclid_le`.
- **Flatten/reshape isometries and affine projections**: `featureMapIndexEquiv`,
  `flattenFeatureMap`, `norm_toLp_flattenFeatureMap`, `matrixFrobNormSq`, `matrixMulVecCLM`,
  `AffineProjectionHead`, and `AffineReshapeTail` with `ContDiff` smoothness and global Euclidean
  Lipschitz bounds.
- **Four-level paired architecture (Tables 2–3)**: `PairedResNetEncoderSpec`,
  `PairedResNetDecoderSpec`, `SeismicDataEncoderSpec`, `SeismicDataDecoderSpec`,
  `VelocityModelEncoderSpec`, `VelocityModelDecoderSpec`, `FeatureMapSpace`,
  `pairedAutoencoderOfResNetSpecs`, smoothness and global Lipschitz theorems, and
  `exists_resnetPairedAutoencoder_witness`.

## Source correspondence

- `\label{eq:resnet_block}` (Appendix 7.3, Eq. (19)): `SeismicResNetBlock`,
  `SeismicResNetBlock.eval`, `SeismicResNetBlock.eval_zero_stepSize`,
  `SeismicResNetBlock.contDiff_eval`, `SeismicResNetBlock.norm_eval_sub_euclid_le`.
- `\label{eq:resnet_block_full}` (Appendix 7.3, Eq. (20)): `ResNetEncoderStage`,
  `ResNetEncoderStage.eval`, `ResNetEncoderStage.contDiff_eval`,
  `ResNetEncoderStage.norm_eval_sub_euclid_le`.
- `\label{eq:resnet_block_full2}` (Appendix 7.3, Eq. (21)): `ResNetDecoderStage`,
  `ResNetDecoderStage.eval`, `ResNetDecoderStage.contDiff_eval`,
  `ResNetDecoderStage.norm_eval_sub_euclid_le`.
- `\label{tab:seismic_data_encoder}` and `\label{tab:seismic_data_decoder}` (Appendix 7.3,
  Tables 2–3; Table 3 caption refers to the seismic data decoder $D_b$): `PairedResNetEncoderSpec`,
  `PairedResNetDecoderSpec`, `SeismicDataEncoderSpec`, `SeismicDataDecoderSpec`,
  `VelocityModelEncoderSpec`, `VelocityModelDecoderSpec`, `pairedAutoencoderOfResNetSpecs`,
  `exists_resnetPairedAutoencoder_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_13220

open PaperLib
open scoped BigOperators Matrix NNReal

/-! ### 1. ResNet Block (Appendix 7.3, Eq. (19)) -/

section ResNetBlock

/-- Convolutional ResNet block from Eq. (19):
$\mathsf{X}_{i+1} = \mathsf{X}_i - h\,\mathsf{K}_1 \sigma(N(\mathsf{K}_2 \mathsf{X}_i))$
with $3 \times 3$ same-padding convolutions, 2D batch normalization, and SiLU activation. -/
@[ext]
structure SeismicResNetBlock (C : ℕ) where
  /-- Residual step size `h`. -/
  stepSize : ℝ
  /-- Outer $3 \times 3$ same-padding convolution $\mathsf{K}_1$. -/
  conv1 : NeuralNetwork.Conv2DLayer C C 3 3
  /-- Inner $3 \times 3$ same-padding convolution $\mathsf{K}_2$. -/
  conv2 : NeuralNetwork.Conv2DLayer C C 3 3
  /-- Channelwise 2D batch normalization parameters $N$. -/
  norm : NeuralNetwork.BatchNorm2DParams C

namespace SeismicResNetBlock

/-- Embed `SeismicResNetBlock C` into `NeuralNetwork.ConvResNetBlock2D C 3 3` with `swish`. -/
noncomputable def toConvResNetBlock2D {C : ℕ} (blk : SeismicResNetBlock C) :
    NeuralNetwork.ConvResNetBlock2D C 3 3 where
  stepSize := blk.stepSize
  conv1 := blk.conv1
  conv2 := blk.conv2
  norm := blk.norm
  act := NeuralNetwork.swish

theorem toConvResNetBlock2D_def {C : ℕ} (blk : SeismicResNetBlock C) :
    blk.toConvResNetBlock2D =
      { stepSize := blk.stepSize, conv1 := blk.conv1, conv2 := blk.conv2,
        norm := blk.norm, act := NeuralNetwork.swish } := by
  rw [toConvResNetBlock2D]

@[simp, grind =] theorem toConvResNetBlock2D_stepSize {C : ℕ} (blk : SeismicResNetBlock C) :
    blk.toConvResNetBlock2D.stepSize = blk.stepSize := by rw [toConvResNetBlock2D]

@[simp, grind =] theorem toConvResNetBlock2D_conv1 {C : ℕ} (blk : SeismicResNetBlock C) :
    blk.toConvResNetBlock2D.conv1 = blk.conv1 := by rw [toConvResNetBlock2D]

@[simp, grind =] theorem toConvResNetBlock2D_conv2 {C : ℕ} (blk : SeismicResNetBlock C) :
    blk.toConvResNetBlock2D.conv2 = blk.conv2 := by rw [toConvResNetBlock2D]

@[simp, grind =] theorem toConvResNetBlock2D_norm {C : ℕ} (blk : SeismicResNetBlock C) :
    blk.toConvResNetBlock2D.norm = blk.norm := by rw [toConvResNetBlock2D]

@[simp, grind =] theorem toConvResNetBlock2D_act {C : ℕ} (blk : SeismicResNetBlock C) :
    blk.toConvResNetBlock2D.act = NeuralNetwork.swish := by rw [toConvResNetBlock2D]

/-- Evaluate a `SeismicResNetBlock C` on an `H × W × C` feature map. -/
noncomputable def eval {C H W : ℕ} (blk : SeismicResNetBlock C)
    (x : Fin H → Fin W → Fin C → ℝ) : Fin H → Fin W → Fin C → ℝ :=
  blk.toConvResNetBlock2D.eval (by decide) (by decide) x

theorem eval_def {C H W : ℕ} (blk : SeismicResNetBlock C) (x : Fin H → Fin W → Fin C → ℝ) :
    blk.eval x = blk.toConvResNetBlock2D.eval (by decide) (by decide) x := by rw [eval]

/-- Explicit residual formula for `SeismicResNetBlock.eval`. -/
theorem eval_eq_sub {C H W : ℕ} (blk : SeismicResNetBlock C)
    (x : Fin H → Fin W → Fin C → ℝ) :
    blk.eval x = x - blk.stepSize • blk.conv1.sameEvalSquare (by decide) (by decide)
      (fun r s c ↦ NeuralNetwork.swish (NeuralNetwork.featureBatchNorm2D blk.norm
        (blk.conv2.sameEvalSquare (by decide) (by decide) x) r s c)) := by
  rw [eval_def, NeuralNetwork.ConvResNetBlock2D.eval_def]
  simp only [toConvResNetBlock2D_stepSize, toConvResNetBlock2D_conv1, toConvResNetBlock2D_conv2,
    toConvResNetBlock2D_norm, toConvResNetBlock2D_act]

/-- Global Euclidean Lipschitz bound for `SeismicResNetBlock.eval` using `K_act = 6 / 5`. -/
noncomputable def lipConst {C : ℕ} (blk : SeismicResNetBlock C) : ℝ :=
  1 + |blk.stepSize| * Real.sqrt (9 * NeuralNetwork.conv2DKernelFrobNormSq blk.conv1) *
    (6 / 5 : ℝ) * (NeuralNetwork.batchNorm2DLipBound blk.norm : ℝ) *
    Real.sqrt (9 * NeuralNetwork.conv2DKernelFrobNormSq blk.conv2)

theorem lipConst_def {C : ℕ} (blk : SeismicResNetBlock C) :
    blk.lipConst = 1 + |blk.stepSize| *
      Real.sqrt (9 * NeuralNetwork.conv2DKernelFrobNormSq blk.conv1) * (6 / 5 : ℝ) *
      (NeuralNetwork.batchNorm2DLipBound blk.norm : ℝ) *
      Real.sqrt (9 * NeuralNetwork.conv2DKernelFrobNormSq blk.conv2) := by rw [lipConst]

theorem one_le_lipConst {C : ℕ} (blk : SeismicResNetBlock C) : 1 ≤ blk.lipConst := by
  rw [lipConst_def]
  have h : 0 ≤ |blk.stepSize| * Real.sqrt (9 * NeuralNetwork.conv2DKernelFrobNormSq blk.conv1) *
      (6 / 5 : ℝ) * (NeuralNetwork.batchNorm2DLipBound blk.norm : ℝ) *
      Real.sqrt (9 * NeuralNetwork.conv2DKernelFrobNormSq blk.conv2) := by positivity
  linarith

theorem lipConst_nonneg {C : ℕ} (blk : SeismicResNetBlock C) : 0 ≤ blk.lipConst :=
  le_trans zero_le_one blk.one_le_lipConst

/-- When `blk.stepSize = 0`, the ResNet block reduces to the identity map. -/
theorem eval_zero_stepSize {C H W : ℕ} (blk : SeismicResNetBlock C) (hz : blk.stepSize = 0)
    (x : Fin H → Fin W → Fin C → ℝ) : blk.eval x = x := by
  rw [eval_def]
  exact blk.toConvResNetBlock2D.eval_zero_stepSize
    (by simpa [toConvResNetBlock2D_stepSize] using hz) (by decide) (by decide) x

/-- Every `SeismicResNetBlock` defines a `ContDiff ℝ n` map on feature-map space. -/
theorem contDiff_eval {C H W : ℕ} (blk : SeismicResNetBlock C) {n : WithTop ℕ∞} :
    ContDiff ℝ n (blk.eval (H := H) (W := W)) := by
  have hfun : blk.eval (H := H) (W := W) =
      blk.toConvResNetBlock2D.eval (H := H) (W := W) (by decide) (by decide) :=
    funext fun x ↦ blk.eval_def x
  rw [hfun]
  exact blk.toConvResNetBlock2D.contDiff_eval (by decide) (by decide)
    (by simpa [toConvResNetBlock2D_act] using NeuralNetwork.contDiff_swish)

/-- Global Euclidean Lipschitz stability bound for `SeismicResNetBlock.eval`. -/
theorem norm_eval_sub_euclid_le {C H W : ℕ} (blk : SeismicResNetBlock C)
    (x y : Fin H → Fin W → Fin C → ℝ) :
    ‖NeuralNetwork.featureMapEuclidEquiv H W C (blk.eval x - blk.eval y)‖ ≤
      blk.lipConst * ‖NeuralNetwork.featureMapEuclidEquiv H W C (x - y)‖ := by
  rw [eval_def, eval_def, lipConst_def]
  have h := blk.toConvResNetBlock2D.norm_eval_sub_euclid_le (H := H) (W := W)
    (by decide) (by decide) (by simpa [toConvResNetBlock2D_act] using
      NeuralNetwork.lipschitzWith_swish) x y
  simpa [toConvResNetBlock2D_stepSize, toConvResNetBlock2D_conv1, toConvResNetBlock2D_conv2,
    toConvResNetBlock2D_norm, Nat.cast_ofNat] using h

end SeismicResNetBlock

/-- Sequential composition of three `SeismicResNetBlock C` layers. -/
noncomputable def evalResNetSeq3 {C H W : ℕ} (blocks : Fin 3 → SeismicResNetBlock C)
    (x : Fin H → Fin W → Fin C → ℝ) : Fin H → Fin W → Fin C → ℝ :=
  (blocks 2).eval ((blocks 1).eval ((blocks 0).eval x))

theorem evalResNetSeq3_def {C H W : ℕ} (blocks : Fin 3 → SeismicResNetBlock C)
    (x : Fin H → Fin W → Fin C → ℝ) :
    evalResNetSeq3 blocks x = (blocks 2).eval ((blocks 1).eval ((blocks 0).eval x)) := by
  rw [evalResNetSeq3]

/-- Product Lipschitz constant for three sequential `SeismicResNetBlock` layers. -/
noncomputable def resNetSeq3LipConst {C : ℕ} (blocks : Fin 3 → SeismicResNetBlock C) : ℝ :=
  (blocks 2).lipConst * (blocks 1).lipConst * (blocks 0).lipConst

theorem resNetSeq3LipConst_def {C : ℕ} (blocks : Fin 3 → SeismicResNetBlock C) :
    resNetSeq3LipConst blocks = (blocks 2).lipConst * (blocks 1).lipConst * (blocks 0).lipConst :=
  by rw [resNetSeq3LipConst]

theorem resNetSeq3LipConst_nonneg {C : ℕ} (blocks : Fin 3 → SeismicResNetBlock C) :
    0 ≤ resNetSeq3LipConst blocks := by
  rw [resNetSeq3LipConst_def]
  exact mul_nonneg (mul_nonneg (blocks 2).lipConst_nonneg (blocks 1).lipConst_nonneg)
    (blocks 0).lipConst_nonneg

theorem contDiff_evalResNetSeq3 {C H W : ℕ} (blocks : Fin 3 → SeismicResNetBlock C)
    {n : WithTop ℕ∞} : ContDiff ℝ n (evalResNetSeq3 (H := H) (W := W) blocks) := by
  have hfun : evalResNetSeq3 (H := H) (W := W) blocks =
      fun x ↦ (blocks 2).eval ((blocks 1).eval ((blocks 0).eval x)) :=
    funext fun x ↦ evalResNetSeq3_def blocks x
  rw [hfun]
  exact (blocks 2).contDiff_eval.comp ((blocks 1).contDiff_eval.comp (blocks 0).contDiff_eval)

theorem norm_evalResNetSeq3_sub_euclid_le {C H W : ℕ}
    (blocks : Fin 3 → SeismicResNetBlock C) (x y : Fin H → Fin W → Fin C → ℝ) :
    ‖NeuralNetwork.featureMapEuclidEquiv H W C
        (evalResNetSeq3 blocks x - evalResNetSeq3 blocks y)‖ ≤
      resNetSeq3LipConst blocks * ‖NeuralNetwork.featureMapEuclidEquiv H W C (x - y)‖ := by
  rw [evalResNetSeq3_def, evalResNetSeq3_def, resNetSeq3LipConst_def]
  have h0 := (blocks 0).norm_eval_sub_euclid_le x y
  have h1 := (blocks 1).norm_eval_sub_euclid_le ((blocks 0).eval x) ((blocks 0).eval y)
  have h2 := (blocks 2).norm_eval_sub_euclid_le
    ((blocks 1).eval ((blocks 0).eval x)) ((blocks 1).eval ((blocks 0).eval y))
  have hl1 := (blocks 1).lipConst_nonneg
  have hl2 := (blocks 2).lipConst_nonneg
  calc _ ≤ (blocks 2).lipConst * _ := h2
    _ ≤ (blocks 2).lipConst * ((blocks 1).lipConst * _) := by gcongr
    _ ≤ (blocks 2).lipConst * ((blocks 1).lipConst * ((blocks 0).lipConst * _)) := by gcongr
    _ = _ := by ring

end ResNetBlock

/-! ### 2. Multi-Level Encoder and Decoder Stages (Appendix 7.3, Eqs. (20)–(21)) -/

section EncoderDecoderStages

/-- Multi-level ResNet encoder stage from Eq. (20):
channel-changing convolution $\mathsf{K}_{cc}$, three ResNet blocks, and $2 \times 2$
average pooling $P$. -/
@[ext]
structure ResNetEncoderStage (inCh outCh kH kW : ℕ) where
  /-- Channel-changing convolution $\mathsf{K}_{cc}$. -/
  kcc : NeuralNetwork.Conv2DLayer inCh outCh kH kW
  hkH : 1 ≤ kH
  hkW : 1 ≤ kW
  /-- Three sequential `SeismicResNetBlock` layers at `outCh` channels. -/
  blocks : Fin 3 → SeismicResNetBlock outCh

namespace ResNetEncoderStage

/-- Evaluate an encoder stage mapping `(2 * H) × (2 * W) × inCh` to `H × W × outCh`. -/
noncomputable def eval {inCh outCh kH kW H W : ℕ} (st : ResNetEncoderStage inCh outCh kH kW)
    (x : Fin (2 * H) → Fin (2 * W) → Fin inCh → ℝ) : Fin H → Fin W → Fin outCh → ℝ :=
  NeuralNetwork.avgPool2x2 (evalResNetSeq3 st.blocks (st.kcc.sameEvalSquare st.hkH st.hkW x))

theorem eval_def {inCh outCh kH kW H W : ℕ} (st : ResNetEncoderStage inCh outCh kH kW)
    (x : Fin (2 * H) → Fin (2 * W) → Fin inCh → ℝ) :
    st.eval x = NeuralNetwork.avgPool2x2
      (evalResNetSeq3 st.blocks (st.kcc.sameEvalSquare st.hkH st.hkW x)) := by rw [eval]

/-- Global Euclidean Lipschitz constant for `ResNetEncoderStage.eval`. -/
noncomputable def lipConst {inCh outCh kH kW : ℕ}
    (st : ResNetEncoderStage inCh outCh kH kW) : ℝ :=
  (1 / 2 : ℝ) * resNetSeq3LipConst st.blocks *
    Real.sqrt (((kH * kW : ℕ) : ℝ) * NeuralNetwork.conv2DKernelFrobNormSq st.kcc)

theorem lipConst_def {inCh outCh kH kW : ℕ} (st : ResNetEncoderStage inCh outCh kH kW) :
    st.lipConst = (1 / 2 : ℝ) * resNetSeq3LipConst st.blocks *
      Real.sqrt (((kH * kW : ℕ) : ℝ) * NeuralNetwork.conv2DKernelFrobNormSq st.kcc) := by
  rw [lipConst]

theorem lipConst_nonneg {inCh outCh kH kW : ℕ} (st : ResNetEncoderStage inCh outCh kH kW) :
    0 ≤ st.lipConst := by
  rw [lipConst_def]
  exact mul_nonneg (mul_nonneg (by norm_num) (resNetSeq3LipConst_nonneg st.blocks))
    (Real.sqrt_nonneg _)

/-- Every `ResNetEncoderStage.eval` is `ContDiff ℝ n`. -/
theorem contDiff_eval {inCh outCh kH kW H W : ℕ} (st : ResNetEncoderStage inCh outCh kH kW)
    {n : WithTop ℕ∞} : ContDiff ℝ n (st.eval (H := H) (W := W)) := by
  have hfun : st.eval (H := H) (W := W) = fun x ↦ NeuralNetwork.avgPool2x2
      (evalResNetSeq3 st.blocks (st.kcc.sameEvalSquare st.hkH st.hkW x)) :=
    funext fun x ↦ st.eval_def x
  rw [hfun]
  exact NeuralNetwork.contDiff_avgPool2x2.comp
    ((contDiff_evalResNetSeq3 st.blocks).comp (st.kcc.contDiff_sameEvalSquare st.hkH st.hkW))

/-- Global Euclidean Lipschitz bound for `ResNetEncoderStage.eval`. -/
theorem norm_eval_sub_euclid_le {inCh outCh kH kW H W : ℕ}
    (st : ResNetEncoderStage inCh outCh kH kW)
    (x y : Fin (2 * H) → Fin (2 * W) → Fin inCh → ℝ) :
    ‖NeuralNetwork.featureMapEuclidEquiv H W outCh (st.eval x - st.eval y)‖ ≤
      st.lipConst * ‖NeuralNetwork.featureMapEuclidEquiv (2 * H) (2 * W) inCh (x - y)‖ := by
  rw [eval_def, eval_def, lipConst_def]
  have hp := NeuralNetwork.norm_avgPool2x2_sub_euclid_le
    (evalResNetSeq3 st.blocks (st.kcc.sameEvalSquare st.hkH st.hkW x))
    (evalResNetSeq3 st.blocks (st.kcc.sameEvalSquare st.hkH st.hkW y))
  have hs := norm_evalResNetSeq3_sub_euclid_le st.blocks
    (st.kcc.sameEvalSquare st.hkH st.hkW x) (st.kcc.sameEvalSquare st.hkH st.hkW y)
  have hc := st.kcc.norm_sameEvalSquare_sub_euclid_le st.hkH st.hkW x y
  have hb := resNetSeq3LipConst_nonneg st.blocks
  calc _ ≤ (1 / 2 : ℝ) * _ := hp
    _ ≤ (1 / 2 : ℝ) * (resNetSeq3LipConst st.blocks * _) := by gcongr
    _ ≤ (1 / 2 : ℝ) * (resNetSeq3LipConst st.blocks * (_ * _)) := by gcongr
    _ = _ := by ring

end ResNetEncoderStage

/-- Multi-level ResNet decoder stage from Eq. (21):
$2 \times$ upsampling $U$, channel-changing convolution $\mathsf{K}_{cc}$, and three ResNet
blocks. -/
@[ext]
structure ResNetDecoderStage (inCh outCh kH kW : ℕ) where
  /-- Channel-changing convolution $\mathsf{K}_{cc}$ applied after upsampling. -/
  kcc : NeuralNetwork.Conv2DLayer inCh outCh kH kW
  hkH : 1 ≤ kH
  hkW : 1 ≤ kW
  /-- Three sequential `SeismicResNetBlock` layers at `outCh` channels. -/
  blocks : Fin 3 → SeismicResNetBlock outCh

namespace ResNetDecoderStage

/-- Evaluate a decoder stage mapping `H × W × inCh` to `(2 * H) × (2 * W) × outCh`. -/
noncomputable def eval {inCh outCh kH kW H W : ℕ} (st : ResNetDecoderStage inCh outCh kH kW)
    (x : Fin H → Fin W → Fin inCh → ℝ) : Fin (2 * H) → Fin (2 * W) → Fin outCh → ℝ :=
  evalResNetSeq3 st.blocks (st.kcc.sameEvalSquare st.hkH st.hkW (NeuralNetwork.upsample2x2 x))

theorem eval_def {inCh outCh kH kW H W : ℕ} (st : ResNetDecoderStage inCh outCh kH kW)
    (x : Fin H → Fin W → Fin inCh → ℝ) :
    st.eval x = evalResNetSeq3 st.blocks
      (st.kcc.sameEvalSquare st.hkH st.hkW (NeuralNetwork.upsample2x2 x)) := by rw [eval]

/-- Global Euclidean Lipschitz constant for `ResNetDecoderStage.eval`. -/
noncomputable def lipConst {inCh outCh kH kW : ℕ}
    (st : ResNetDecoderStage inCh outCh kH kW) : ℝ :=
  resNetSeq3LipConst st.blocks *
    Real.sqrt (((kH * kW : ℕ) : ℝ) * NeuralNetwork.conv2DKernelFrobNormSq st.kcc) * (2 : ℝ)

theorem lipConst_def {inCh outCh kH kW : ℕ} (st : ResNetDecoderStage inCh outCh kH kW) :
    st.lipConst = resNetSeq3LipConst st.blocks *
      Real.sqrt (((kH * kW : ℕ) : ℝ) * NeuralNetwork.conv2DKernelFrobNormSq st.kcc) *
      (2 : ℝ) := by rw [lipConst]

theorem lipConst_nonneg {inCh outCh kH kW : ℕ} (st : ResNetDecoderStage inCh outCh kH kW) :
    0 ≤ st.lipConst := by
  rw [lipConst_def]
  exact mul_nonneg (mul_nonneg (resNetSeq3LipConst_nonneg st.blocks) (Real.sqrt_nonneg _))
    (by norm_num)

/-- Every `ResNetDecoderStage.eval` is `ContDiff ℝ n`. -/
theorem contDiff_eval {inCh outCh kH kW H W : ℕ} (st : ResNetDecoderStage inCh outCh kH kW)
    {n : WithTop ℕ∞} : ContDiff ℝ n (st.eval (H := H) (W := W)) := by
  have hfun : st.eval (H := H) (W := W) = fun x ↦ evalResNetSeq3 st.blocks
      (st.kcc.sameEvalSquare st.hkH st.hkW (NeuralNetwork.upsample2x2 x)) :=
    funext fun x ↦ st.eval_def x
  rw [hfun]
  exact (contDiff_evalResNetSeq3 st.blocks).comp
    ((st.kcc.contDiff_sameEvalSquare st.hkH st.hkW).comp NeuralNetwork.contDiff_upsample2x2)

/-- Global Euclidean Lipschitz bound for `ResNetDecoderStage.eval`. -/
theorem norm_eval_sub_euclid_le {inCh outCh kH kW H W : ℕ}
    (st : ResNetDecoderStage inCh outCh kH kW) (x y : Fin H → Fin W → Fin inCh → ℝ) :
    ‖NeuralNetwork.featureMapEuclidEquiv (2 * H) (2 * W) outCh (st.eval x - st.eval y)‖ ≤
      st.lipConst * ‖NeuralNetwork.featureMapEuclidEquiv H W inCh (x - y)‖ := by
  rw [eval_def, eval_def, lipConst_def]
  have hs := norm_evalResNetSeq3_sub_euclid_le st.blocks
    (st.kcc.sameEvalSquare st.hkH st.hkW (NeuralNetwork.upsample2x2 x))
    (st.kcc.sameEvalSquare st.hkH st.hkW (NeuralNetwork.upsample2x2 y))
  have hc := st.kcc.norm_sameEvalSquare_sub_euclid_le st.hkH st.hkW
    (NeuralNetwork.upsample2x2 x) (NeuralNetwork.upsample2x2 y)
  have hb := resNetSeq3LipConst_nonneg st.blocks
  calc _ ≤ resNetSeq3LipConst st.blocks * _ := hs
    _ ≤ resNetSeq3LipConst st.blocks * (_ * _) := by gcongr
    _ = resNetSeq3LipConst st.blocks * (_ * (2 * _)) := by
      rw [NeuralNetwork.norm_upsample2x2_sub_euclid]
    _ = _ := by ring

end ResNetDecoderStage

end EncoderDecoderStages

/-! ### 3. Flatten / Reshape Isometries and Affine BatchNorm Head / Tail -/

section FlattenAndAffine

/-- Canonical index bijection `Fin H × Fin W × Fin C ≃ Fin (H * W * C)` via `finProdFinEquiv`. -/
def featureMapIndexEquiv (H W C : ℕ) : Fin H × Fin W × Fin C ≃ Fin (H * W * C) :=
  ((Equiv.prodAssoc (Fin H) (Fin W) (Fin C)).symm.trans
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin C)))).trans finProdFinEquiv

theorem featureMapIndexEquiv_def (H W C : ℕ) :
    featureMapIndexEquiv H W C = ((Equiv.prodAssoc (Fin H) (Fin W) (Fin C)).symm.trans
      (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin C)))).trans finProdFinEquiv := by
  rw [featureMapIndexEquiv]

@[simp, grind =] theorem featureMapIndexEquiv_zero {H W C : ℕ}
    (hH : 0 < H) (hW : 0 < W) (hC : 0 < C) :
    featureMapIndexEquiv H W C (⟨0, hH⟩, ⟨0, hW⟩, ⟨0, hC⟩) =
      ⟨0, Nat.mul_pos (Nat.mul_pos hH hW) hC⟩ := by
  ext; simp [featureMapIndexEquiv_def, finProdFinEquiv]

@[simp, grind =] theorem featureMapIndexEquiv_symm_zero {H W C : ℕ}
    (hH : 0 < H) (hW : 0 < W) (hC : 0 < C) :
    (featureMapIndexEquiv H W C).symm ⟨0, Nat.mul_pos (Nat.mul_pos hH hW) hC⟩ =
      (⟨0, hH⟩, ⟨0, hW⟩, ⟨0, hC⟩) := by
  rw [Equiv.symm_apply_eq]; exact (featureMapIndexEquiv_zero hH hW hC).symm

/-- Linear vectorization `(Fin H → Fin W → Fin C → ℝ) ≃ₗ[ℝ] (Fin (H * W * C) → ℝ)`. -/
def flattenFeatureMap (H W C : ℕ) :
    (Fin H → Fin W → Fin C → ℝ) ≃ₗ[ℝ] (Fin (H * W * C) → ℝ) where
  toFun x idx := let p := (featureMapIndexEquiv H W C).symm idx; x p.1 p.2.1 p.2.2
  invFun v r s c := v (featureMapIndexEquiv H W C (r, s, c))
  left_inv x := by ext r s c; simp
  right_inv v := by ext idx; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem flattenFeatureMap_apply (H W C : ℕ)
    (x : Fin H → Fin W → Fin C → ℝ) (idx : Fin (H * W * C)) :
    flattenFeatureMap H W C x idx =
      let p := (featureMapIndexEquiv H W C).symm idx
      x p.1 p.2.1 p.2.2 := by rw [flattenFeatureMap]; rfl

@[simp, grind =] theorem flattenFeatureMap_symm_apply (H W C : ℕ)
    (v : Fin (H * W * C) → ℝ) (r : Fin H) (s : Fin W) (c : Fin C) :
    (flattenFeatureMap H W C).symm v r s c = v (featureMapIndexEquiv H W C (r, s, c)) := by
  rw [flattenFeatureMap]; rfl

/-- Exact Euclidean $\ell^2$ norm preservation under `flattenFeatureMap`. -/
theorem norm_toLp_flattenFeatureMap (H W C : ℕ) (x : Fin H → Fin W → Fin C → ℝ) :
    ‖WithLp.toLp 2 (flattenFeatureMap H W C x)‖ =
      ‖NeuralNetwork.featureMapEuclidEquiv H W C x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, NeuralNetwork.norm_featureMapEuclidEquiv_sq]
  rw [Fintype.sum_equiv (featureMapIndexEquiv H W C).symm
    (fun idx ↦ (WithLp.toLp 2 (flattenFeatureMap H W C x) idx) ^ 2)
    (fun p : Fin H × Fin W × Fin C ↦ (x p.1 p.2.1 p.2.2) ^ 2)
    (fun _ ↦ by simp [flattenFeatureMap_apply])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_prod_type]

/-- Exact Euclidean $\ell^2$ norm preservation under `(flattenFeatureMap H W C).symm`. -/
theorem norm_featureMapEuclidEquiv_symm_flattenFeatureMap (H W C : ℕ)
    (v : Fin (H * W * C) → ℝ) :
    ‖NeuralNetwork.featureMapEuclidEquiv H W C ((flattenFeatureMap H W C).symm v)‖ =
      ‖WithLp.toLp 2 v‖ := by
  have h := norm_toLp_flattenFeatureMap H W C ((flattenFeatureMap H W C).symm v)
  rw [(flattenFeatureMap H W C).apply_symm_apply v] at h
  exact h.symm

/-- Squared Frobenius norm $\sum_{i, j} A_{ij}^2$ of a real matrix `A`. -/
def matrixFrobNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2

theorem matrixFrobNormSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobNormSq A = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by rw [matrixFrobNormSq]

theorem matrixFrobNormSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixFrobNormSq A := by
  rw [matrixFrobNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Euclidean $\ell^2$ operator bound for matrix-vector multiplication by the Frobenius norm. -/
theorem norm_toLp_mulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ Real.sqrt (matrixFrobNormSq A) * ‖WithLp.toLp 2 v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (matrixFrobNormSq_nonneg A), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, matrixFrobNormSq_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [Matrix.mulVec, dotProduct] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) v)

/-- Continuous linear map `EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)` realized by
`Matrix.toEuclideanLin A`. -/
noncomputable def matrixMulVecCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin A).mkContinuous (Real.sqrt (matrixFrobNormSq A)) fun x ↦ by
    simpa only [Matrix.toEuclideanLin, LinearEquiv.coe_mk, Matrix.toLpLin_apply] using
      norm_toLp_mulVec_le A x.ofLp

theorem matrixMulVecCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matrixMulVecCLM A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
  rw [matrixMulVecCLM, LinearMap.mkContinuous_apply]
  exact Matrix.toLpLin_apply 2 2 A x

/-- Affine BatchNorm projection head from Table 2 Row 14: $N(A\,\mathrm{vec}(\mathsf{X}_i))$. -/
@[ext]
structure AffineProjectionHead (H W C latentDim : ℕ) where
  /-- Linear projection matrix `A : latentDim × (H * W * C)`. -/
  A : Matrix (Fin latentDim) (Fin (H * W * C)) ℝ
  /-- Additive bias vector in `ℝ^latentDim`. -/
  bias : Fin latentDim → ℝ
  /-- 1D batch normalization parameters applied in latent space. -/
  bn : NeuralNetwork.BatchNorm1DParams latentDim

namespace AffineProjectionHead

/-- Evaluate an `AffineProjectionHead` on an `H × W × C` feature map. -/
noncomputable def eval {H W C latentDim : ℕ} (head : AffineProjectionHead H W C latentDim)
    (x : Fin H → Fin W → Fin C → ℝ) : EuclideanSpace ℝ (Fin latentDim) :=
  NeuralNetwork.vecBatchNorm head.bn
    (WithLp.toLp 2 (head.A *ᵥ flattenFeatureMap H W C x + head.bias))

theorem eval_def {H W C latentDim : ℕ} (head : AffineProjectionHead H W C latentDim)
    (x : Fin H → Fin W → Fin C → ℝ) :
    head.eval x = NeuralNetwork.vecBatchNorm head.bn
      (WithLp.toLp 2 (head.A *ᵥ flattenFeatureMap H W C x + head.bias)) := by rw [eval]

/-- Global Euclidean Lipschitz constant for `AffineProjectionHead.eval`. -/
noncomputable def lipConst {H W C latentDim : ℕ}
    (head : AffineProjectionHead H W C latentDim) : ℝ :=
  (NeuralNetwork.batchNorm1DLipBound head.bn : ℝ) * Real.sqrt (matrixFrobNormSq head.A)

theorem lipConst_def {H W C latentDim : ℕ} (head : AffineProjectionHead H W C latentDim) :
    head.lipConst =
      (NeuralNetwork.batchNorm1DLipBound head.bn : ℝ) * Real.sqrt (matrixFrobNormSq head.A) := by
  rw [lipConst]

theorem lipConst_nonneg {H W C latentDim : ℕ} (head : AffineProjectionHead H W C latentDim) :
    0 ≤ head.lipConst := by
  rw [lipConst_def]
  exact mul_nonneg (NeuralNetwork.batchNorm1DLipBound head.bn).coe_nonneg (Real.sqrt_nonneg _)

/-- Every `AffineProjectionHead.eval` is `ContDiff ℝ n`. -/
theorem contDiff_eval {H W C latentDim : ℕ} (head : AffineProjectionHead H W C latentDim)
    {n : WithTop ℕ∞} : ContDiff ℝ n head.eval := by
  have hflat : ContDiff ℝ n
      (fun x : Fin H → Fin W → Fin C → ℝ ↦ WithLp.toLp 2 (flattenFeatureMap H W C x)) := by
    refine contDiff_piLp' 2 fun idx ↦ ?_
    simp only [flattenFeatureMap_apply]
    let p := (featureMapIndexEquiv H W C).symm idx
    exact (contDiff_apply ℝ (fun _ : Fin C ↦ ℝ) p.2.2).comp
      ((contDiff_apply ℝ (fun _ : Fin W ↦ Fin C → ℝ) p.2.1).comp
        (contDiff_apply ℝ (fun _ : Fin H ↦ Fin W → Fin C → ℝ) p.1))
  have haff : ContDiff ℝ n (fun x : Fin H → Fin W → Fin C → ℝ ↦
      WithLp.toLp 2 (head.A *ᵥ flattenFeatureMap H W C x + head.bias)) := by
    have hfun : (fun x : Fin H → Fin W → Fin C → ℝ ↦
        WithLp.toLp 2 (head.A *ᵥ flattenFeatureMap H W C x + head.bias)) =
        fun x ↦ matrixMulVecCLM head.A (WithLp.toLp 2 (flattenFeatureMap H W C x)) +
          WithLp.toLp 2 head.bias := by
      ext x i; rw [PiLp.add_apply, matrixMulVecCLM_apply]; rfl
    rw [hfun]
    exact ((matrixMulVecCLM head.A).contDiff.comp hflat).add contDiff_const
  have hev : head.eval = fun x ↦ NeuralNetwork.vecBatchNorm head.bn
      (WithLp.toLp 2 (head.A *ᵥ flattenFeatureMap H W C x + head.bias)) :=
    funext fun x ↦ head.eval_def x
  rw [hev]
  exact (NeuralNetwork.contDiff_vecBatchNorm head.bn).comp haff

/-- Global Euclidean Lipschitz bound for `AffineProjectionHead.eval`. -/
theorem norm_eval_sub_le {H W C latentDim : ℕ} (head : AffineProjectionHead H W C latentDim)
    (x y : Fin H → Fin W → Fin C → ℝ) :
    ‖head.eval x - head.eval y‖ ≤
      head.lipConst * ‖NeuralNetwork.featureMapEuclidEquiv H W C (x - y)‖ := by
  rw [eval_def, eval_def, lipConst_def]
  have hbn := (NeuralNetwork.lipschitzWith_vecBatchNorm head.bn).norm_sub_le
    (WithLp.toLp 2 (head.A *ᵥ flattenFeatureMap H W C x + head.bias))
    (WithLp.toLp 2 (head.A *ᵥ flattenFeatureMap H W C y + head.bias))
  have hsub : WithLp.toLp 2 (head.A *ᵥ flattenFeatureMap H W C x + head.bias) -
      WithLp.toLp 2 (head.A *ᵥ flattenFeatureMap H W C y + head.bias) =
      WithLp.toLp 2 (head.A *ᵥ flattenFeatureMap H W C (x - y)) := by
    ext i; simp only [PiLp.sub_apply, Matrix.mulVec_sub, map_sub, Pi.sub_apply, Pi.add_apply]; ring
  rw [hsub] at hbn
  calc _ ≤ (NeuralNetwork.batchNorm1DLipBound head.bn : ℝ) *
      ‖WithLp.toLp 2 (head.A *ᵥ flattenFeatureMap H W C (x - y))‖ := hbn
    _ ≤ (NeuralNetwork.batchNorm1DLipBound head.bn : ℝ) *
        (Real.sqrt (matrixFrobNormSq head.A) *
          ‖WithLp.toLp 2 (flattenFeatureMap H W C (x - y))‖) :=
      mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le head.A _)
        (NeuralNetwork.batchNorm1DLipBound head.bn).coe_nonneg
    _ = _ := by rw [norm_toLp_flattenFeatureMap]; ring

end AffineProjectionHead

/-- Affine reshape tail from Table 3 Row 1: $A\,\mathrm{vec}(\mathsf{X}_i) \to \mathrm{reshape}$. -/
@[ext]
structure AffineReshapeTail (H W C latentDim : ℕ) where
  /-- Linear lifting matrix `A : (H * W * C) × latentDim`. -/
  A : Matrix (Fin (H * W * C)) (Fin latentDim) ℝ
  /-- Output bias vector in `ℝ^(H * W * C)`. -/
  bias : Fin (H * W * C) → ℝ

namespace AffineReshapeTail

/-- Evaluate an `AffineReshapeTail` mapping `EuclideanSpace ℝ (Fin latentDim)` to `H × W × C`. -/
def eval {H W C latentDim : ℕ} (tail : AffineReshapeTail H W C latentDim)
    (z : EuclideanSpace ℝ (Fin latentDim)) : Fin H → Fin W → Fin C → ℝ :=
  (flattenFeatureMap H W C).symm (tail.A *ᵥ z.ofLp + tail.bias)

theorem eval_def {H W C latentDim : ℕ} (tail : AffineReshapeTail H W C latentDim)
    (z : EuclideanSpace ℝ (Fin latentDim)) :
    tail.eval z = (flattenFeatureMap H W C).symm (tail.A *ᵥ z.ofLp + tail.bias) := by rw [eval]

/-- Global Euclidean Lipschitz constant for `AffineReshapeTail.eval`. -/
noncomputable def lipConst {H W C latentDim : ℕ} (tail : AffineReshapeTail H W C latentDim) : ℝ :=
  Real.sqrt (matrixFrobNormSq tail.A)

theorem lipConst_def {H W C latentDim : ℕ} (tail : AffineReshapeTail H W C latentDim) :
    tail.lipConst = Real.sqrt (matrixFrobNormSq tail.A) := by rw [lipConst]

theorem lipConst_nonneg {H W C latentDim : ℕ} (tail : AffineReshapeTail H W C latentDim) :
    0 ≤ tail.lipConst := by rw [lipConst_def]; exact Real.sqrt_nonneg _

/-- Every `AffineReshapeTail.eval` is `ContDiff ℝ n`. -/
theorem contDiff_eval {H W C latentDim : ℕ} (tail : AffineReshapeTail H W C latentDim)
    {n : WithTop ℕ∞} : ContDiff ℝ n tail.eval := by
  refine contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun s ↦ contDiff_pi.mpr fun c ↦ ?_
  have hfun : (fun z : EuclideanSpace ℝ (Fin latentDim) ↦ tail.eval z r s c) =
      fun z ↦ (∑ j : Fin latentDim, tail.A (featureMapIndexEquiv H W C (r, s, c)) j * z j) +
        tail.bias (featureMapIndexEquiv H W C (r, s, c)) := by
    ext z; rw [eval_def, flattenFeatureMap_symm_apply]; rfl
  rw [hfun]
  exact (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_piLp_apply 2 (i := j))).add
    contDiff_const

/-- Global Euclidean Lipschitz bound for `AffineReshapeTail.eval`. -/
theorem norm_eval_sub_le {H W C latentDim : ℕ} (tail : AffineReshapeTail H W C latentDim)
    (z₁ z₂ : EuclideanSpace ℝ (Fin latentDim)) :
    ‖NeuralNetwork.featureMapEuclidEquiv H W C (tail.eval z₁ - tail.eval z₂)‖ ≤
      tail.lipConst * ‖z₁ - z₂‖ := by
  rw [eval_def, eval_def, lipConst_def]
  have hsub : (flattenFeatureMap H W C).symm (tail.A *ᵥ z₁.ofLp + tail.bias) -
      (flattenFeatureMap H W C).symm (tail.A *ᵥ z₂.ofLp + tail.bias) =
      (flattenFeatureMap H W C).symm (tail.A *ᵥ (z₁ - z₂).ofLp) := by
    rw [← map_sub]; congr 1; ext idx
    simp only [Pi.sub_apply, Pi.add_apply, WithLp.ofLp_sub, Matrix.mulVec_sub]; ring
  rw [hsub, norm_featureMapEuclidEquiv_symm_flattenFeatureMap]
  simpa using norm_toLp_mulVec_le tail.A (z₁ - z₂).ofLp

end AffineReshapeTail

end FlattenAndAffine

/-! ### 4. Four-Level Paired Architecture (Tables 2–3 and Velocity Models) -/

section PairedArchitecture

/-- Reindex a 2D feature map along spatial dimension equalities `H₁ = H₂` and `W₁ = W₂`. -/
def castFeatureMap {H₁ W₁ H₂ W₂ C : ℕ} (hH : H₁ = H₂) (hW : W₁ = W₂)
    (x : Fin H₂ → Fin W₂ → Fin C → ℝ) : Fin H₁ → Fin W₁ → Fin C → ℝ :=
  fun r s c ↦ x (r.cast hH) (s.cast hW) c

theorem castFeatureMap_def {H₁ W₁ H₂ W₂ C : ℕ} (hH : H₁ = H₂) (hW : W₁ = W₂)
    (x : Fin H₂ → Fin W₂ → Fin C → ℝ) :
    castFeatureMap hH hW x = fun r s c ↦ x (r.cast hH) (s.cast hW) c := by
  ext r s c; rw [castFeatureMap]

@[simp, grind =] theorem castFeatureMap_apply {H₁ W₁ H₂ W₂ C : ℕ} (hH : H₁ = H₂) (hW : W₁ = W₂)
    (x : Fin H₂ → Fin W₂ → Fin C → ℝ) (r : Fin H₁) (s : Fin W₁) (c : Fin C) :
    castFeatureMap hH hW x r s c = x (r.cast hH) (s.cast hW) c := by
  rw [castFeatureMap_def]

@[simp, grind =] theorem castFeatureMap_sub {H₁ W₁ H₂ W₂ C : ℕ} (hH : H₁ = H₂) (hW : W₁ = W₂)
    (x y : Fin H₂ → Fin W₂ → Fin C → ℝ) :
    castFeatureMap hH hW (x - y) = castFeatureMap hH hW x - castFeatureMap hH hW y := by
  ext r s c; simp

theorem contDiff_castFeatureMap {H₁ W₁ H₂ W₂ C : ℕ} (hH : H₁ = H₂) (hW : W₁ = W₂)
    {n : WithTop ℕ∞} : ContDiff ℝ n (castFeatureMap (C := C) hH hW) := by
  refine contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun s ↦ contDiff_pi.mpr fun c ↦ ?_
  have hfun : (fun x : Fin H₂ → Fin W₂ → Fin C → ℝ ↦ castFeatureMap hH hW x r s c) =
      fun x ↦ x (r.cast hH) (s.cast hW) c := funext fun x ↦ castFeatureMap_apply hH hW x r s c
  rw [hfun]
  exact (contDiff_apply ℝ (fun _ : Fin C ↦ ℝ) c).comp
    ((contDiff_apply ℝ (fun _ : Fin W₂ ↦ Fin C → ℝ) (s.cast hW)).comp
      (contDiff_apply ℝ (fun _ : Fin H₂ ↦ Fin W₂ → Fin C → ℝ) (r.cast hH)))

theorem norm_featureMapEuclidEquiv_castFeatureMap {H₁ W₁ H₂ W₂ C : ℕ}
    (hH : H₁ = H₂) (hW : W₁ = W₂) (x : Fin H₂ → Fin W₂ → Fin C → ℝ) :
    ‖NeuralNetwork.featureMapEuclidEquiv H₁ W₁ C (castFeatureMap hH hW x)‖ =
      ‖NeuralNetwork.featureMapEuclidEquiv H₂ W₂ C x‖ := by
  subst hH; subst hW
  have h : castFeatureMap rfl rfl x = x := by ext r s c; simp [castFeatureMap_apply]
  rw [h]

/-- Four-level convolutional ResNet encoder specification matching Table 2. -/
structure PairedResNetEncoderSpec (inCh hBase wBase latentDim : ℕ) where
  /-- Kernel height for encoder stage 1 (`Layers 1–3`). -/
  kH1 : ℕ
  /-- Kernel width for encoder stage 1 (`Layers 1–3`). -/
  kW1 : ℕ
  /-- Layers 1–3 encoder stage (`inCh → 32`, `2×2` average pooling). -/
  stage1 : ResNetEncoderStage inCh 32 kH1 kW1
  /-- Kernel height for encoder stage 2 (`Layers 4–6`). -/
  kH2 : ℕ
  /-- Kernel width for encoder stage 2 (`Layers 4–6`). -/
  kW2 : ℕ
  /-- Layers 4–6 encoder stage (`32 → 32`, `2×2` average pooling). -/
  stage2 : ResNetEncoderStage 32 32 kH2 kW2
  /-- Kernel height for encoder stage 3 (`Layers 7–9`). -/
  kH3 : ℕ
  /-- Kernel width for encoder stage 3 (`Layers 7–9`). -/
  kW3 : ℕ
  /-- Layers 7–9 encoder stage (`32 → 64`, `2×2` average pooling). -/
  stage3 : ResNetEncoderStage 32 64 kH3 kW3
  /-- Layers 10–12 three residual blocks at `64 × hBase × wBase`. -/
  tailBlocks : Fin 3 → SeismicResNetBlock 64
  /-- Kernel height for Layer 13 channel-lifting convolution. -/
  kH4 : ℕ
  /-- Kernel width for Layer 13 channel-lifting convolution. -/
  kW4 : ℕ
  /-- Layer 13 channel-lifting convolution (`64 → 128`). -/
  convOut : NeuralNetwork.Conv2DLayer 64 128 kH4 kW4
  hkH4 : 1 ≤ kH4
  hkW4 : 1 ≤ kW4
  /-- Layer 14 affine BatchNorm latent projection (`128 × hBase × wBase → latentDim`). -/
  head : AffineProjectionHead hBase wBase 128 latentDim

namespace PairedResNetEncoderSpec

/-- Evaluate the four-level convolutional ResNet encoder on `(8 * hBase) × (8 * wBase) × inCh`. -/
noncomputable def eval {inCh hBase wBase latentDim : ℕ}
    (spec : PairedResNetEncoderSpec inCh hBase wBase latentDim)
    (x : Fin (8 * hBase) → Fin (8 * wBase) → Fin inCh → ℝ) :
    EuclideanSpace ℝ (Fin latentDim) :=
  let x0 : Fin (2 * (4 * hBase)) → Fin (2 * (4 * wBase)) → Fin inCh → ℝ :=
    castFeatureMap (by omega) (by omega) x
  let x1 : Fin (4 * hBase) → Fin (4 * wBase) → Fin 32 → ℝ := spec.stage1.eval x0
  let x1' : Fin (2 * (2 * hBase)) → Fin (2 * (2 * wBase)) → Fin 32 → ℝ :=
    castFeatureMap (by omega) (by omega) x1
  let x2 : Fin (2 * hBase) → Fin (2 * wBase) → Fin 32 → ℝ := spec.stage2.eval x1'
  let x3 : Fin hBase → Fin wBase → Fin 64 → ℝ := spec.stage3.eval x2
  let x4 : Fin hBase → Fin wBase → Fin 64 → ℝ := evalResNetSeq3 spec.tailBlocks x3
  spec.head.eval (spec.convOut.sameEvalSquare spec.hkH4 spec.hkW4 x4)

theorem eval_def {inCh hBase wBase latentDim : ℕ}
    (spec : PairedResNetEncoderSpec inCh hBase wBase latentDim)
    (x : Fin (8 * hBase) → Fin (8 * wBase) → Fin inCh → ℝ) :
    spec.eval x = spec.head.eval (spec.convOut.sameEvalSquare spec.hkH4 spec.hkW4
      (evalResNetSeq3 spec.tailBlocks (spec.stage3.eval (spec.stage2.eval
        (castFeatureMap (H₁ := 2 * (2 * hBase)) (W₁ := 2 * (2 * wBase)) (by omega) (by omega)
          (spec.stage1.eval (castFeatureMap (H₁ := 2 * (4 * hBase)) (W₁ := 2 * (4 * wBase))
            (by omega) (by omega) x))))))) := by rw [eval]

/-- Global Euclidean Lipschitz constant of `PairedResNetEncoderSpec.eval`. -/
noncomputable def lipConst {inCh hBase wBase latentDim : ℕ}
    (spec : PairedResNetEncoderSpec inCh hBase wBase latentDim) : ℝ :=
  spec.head.lipConst * Real.sqrt (((spec.kH4 * spec.kW4 : ℕ) : ℝ) *
      NeuralNetwork.conv2DKernelFrobNormSq spec.convOut) *
    resNetSeq3LipConst spec.tailBlocks *
    spec.stage3.lipConst * spec.stage2.lipConst * spec.stage1.lipConst

theorem lipConst_def {inCh hBase wBase latentDim : ℕ}
    (spec : PairedResNetEncoderSpec inCh hBase wBase latentDim) :
    spec.lipConst = spec.head.lipConst * Real.sqrt (((spec.kH4 * spec.kW4 : ℕ) : ℝ) *
        NeuralNetwork.conv2DKernelFrobNormSq spec.convOut) *
      resNetSeq3LipConst spec.tailBlocks *
      spec.stage3.lipConst * spec.stage2.lipConst * spec.stage1.lipConst := by rw [lipConst]

theorem lipConst_nonneg {inCh hBase wBase latentDim : ℕ}
    (spec : PairedResNetEncoderSpec inCh hBase wBase latentDim) : 0 ≤ spec.lipConst := by
  rw [lipConst_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    spec.head.lipConst_nonneg (Real.sqrt_nonneg _))
    (resNetSeq3LipConst_nonneg spec.tailBlocks))
    spec.stage3.lipConst_nonneg) spec.stage2.lipConst_nonneg) spec.stage1.lipConst_nonneg

/-- Every `PairedResNetEncoderSpec.eval` is `ContDiff ℝ n`. -/
theorem contDiff_eval {inCh hBase wBase latentDim : ℕ}
    (spec : PairedResNetEncoderSpec inCh hBase wBase latentDim) {n : WithTop ℕ∞} :
    ContDiff ℝ n spec.eval := by
  have hfun : spec.eval = fun x ↦ spec.head.eval (spec.convOut.sameEvalSquare spec.hkH4 spec.hkW4
      (evalResNetSeq3 spec.tailBlocks (spec.stage3.eval (spec.stage2.eval
        (castFeatureMap (H₁ := 2 * (2 * hBase)) (W₁ := 2 * (2 * wBase)) (by omega) (by omega)
          (spec.stage1.eval (castFeatureMap (H₁ := 2 * (4 * hBase)) (W₁ := 2 * (4 * wBase))
            (by omega) (by omega) x))))))) := funext fun x ↦ spec.eval_def x
  rw [hfun]
  exact spec.head.contDiff_eval.comp
    ((spec.convOut.contDiff_sameEvalSquare spec.hkH4 spec.hkW4).comp
      ((contDiff_evalResNetSeq3 spec.tailBlocks).comp (spec.stage3.contDiff_eval.comp
        (spec.stage2.contDiff_eval.comp ((contDiff_castFeatureMap _ _).comp
          (spec.stage1.contDiff_eval.comp (contDiff_castFeatureMap _ _)))))))

/-- Global Euclidean Lipschitz stability bound for `PairedResNetEncoderSpec.eval`. -/
theorem norm_eval_sub_le {inCh hBase wBase latentDim : ℕ}
    (spec : PairedResNetEncoderSpec inCh hBase wBase latentDim)
    (x y : Fin (8 * hBase) → Fin (8 * wBase) → Fin inCh → ℝ) :
    ‖spec.eval x - spec.eval y‖ ≤
      spec.lipConst *
        ‖NeuralNetwork.featureMapEuclidEquiv (8 * hBase) (8 * wBase) inCh (x - y)‖ := by
  rw [eval_def, eval_def, lipConst_def]
  let c₁ := spec.stage1.eval
    (castFeatureMap (H₁ := 2 * (4 * hBase)) (W₁ := 2 * (4 * wBase)) (by omega) (by omega) x)
  let d₁ := spec.stage1.eval
    (castFeatureMap (H₁ := 2 * (4 * hBase)) (W₁ := 2 * (4 * wBase)) (by omega) (by omega) y)
  let c₂ := spec.stage2.eval
    (castFeatureMap (H₁ := 2 * (2 * hBase)) (W₁ := 2 * (2 * wBase)) (by omega) (by omega) c₁)
  let d₂ := spec.stage2.eval
    (castFeatureMap (H₁ := 2 * (2 * hBase)) (W₁ := 2 * (2 * wBase)) (by omega) (by omega) d₁)
  let c₃ := spec.stage3.eval c₂
  let d₃ := spec.stage3.eval d₂
  let c₄ := evalResNetSeq3 spec.tailBlocks c₃
  let d₄ := evalResNetSeq3 spec.tailBlocks d₃
  have h1 : ‖NeuralNetwork.featureMapEuclidEquiv (4 * hBase) (4 * wBase) 32 (c₁ - d₁)‖ ≤
      spec.stage1.lipConst *
        ‖NeuralNetwork.featureMapEuclidEquiv (8 * hBase) (8 * wBase) inCh (x - y)‖ := by
    calc _ ≤ spec.stage1.lipConst * _ := spec.stage1.norm_eval_sub_euclid_le _ _
      _ = _ := by rw [← castFeatureMap_sub, norm_featureMapEuclidEquiv_castFeatureMap]
  have h2 : ‖NeuralNetwork.featureMapEuclidEquiv (2 * hBase) (2 * wBase) 32 (c₂ - d₂)‖ ≤
      spec.stage2.lipConst *
        ‖NeuralNetwork.featureMapEuclidEquiv (4 * hBase) (4 * wBase) 32 (c₁ - d₁)‖ := by
    calc _ ≤ spec.stage2.lipConst * _ := spec.stage2.norm_eval_sub_euclid_le _ _
      _ = _ := by rw [← castFeatureMap_sub, norm_featureMapEuclidEquiv_castFeatureMap]
  have hh := spec.head.norm_eval_sub_le (spec.convOut.sameEvalSquare spec.hkH4 spec.hkW4 c₄)
    (spec.convOut.sameEvalSquare spec.hkH4 spec.hkW4 d₄)
  have hc4 := spec.convOut.norm_sameEvalSquare_sub_euclid_le spec.hkH4 spec.hkW4 c₄ d₄
  have ht4 := norm_evalResNetSeq3_sub_euclid_le spec.tailBlocks c₃ d₃
  have h3 := spec.stage3.norm_eval_sub_euclid_le c₂ d₂
  have hhn := spec.head.lipConst_nonneg
  have hk4 := Real.sqrt_nonneg (((spec.kH4 * spec.kW4 : ℕ) : ℝ) *
    NeuralNetwork.conv2DKernelFrobNormSq spec.convOut)
  have hb4 := resNetSeq3LipConst_nonneg spec.tailBlocks
  have hs3 := spec.stage3.lipConst_nonneg
  have hs2 := spec.stage2.lipConst_nonneg
  calc _ ≤ spec.head.lipConst * _ := hh
    _ ≤ spec.head.lipConst * (_ * _) := by gcongr
    _ ≤ spec.head.lipConst * (_ * (resNetSeq3LipConst spec.tailBlocks * _)) := by gcongr
    _ ≤ spec.head.lipConst * (_ * (resNetSeq3LipConst spec.tailBlocks *
        (spec.stage3.lipConst * _))) := by gcongr
    _ ≤ spec.head.lipConst * (_ * (resNetSeq3LipConst spec.tailBlocks *
        (spec.stage3.lipConst * (spec.stage2.lipConst * _)))) := by gcongr
    _ ≤ spec.head.lipConst * (_ * (resNetSeq3LipConst spec.tailBlocks *
        (spec.stage3.lipConst * (spec.stage2.lipConst * (spec.stage1.lipConst * _))))) := by
      gcongr
    _ = _ := by ring

end PairedResNetEncoderSpec

/-- Four-level convolutional ResNet decoder specification matching Table 3. -/
structure PairedResNetDecoderSpec (outCh hBase wBase latentDim : ℕ) where
  /-- Layer 1 affine reshape projection from latent vector to `128 × hBase × wBase`. -/
  tail : AffineReshapeTail hBase wBase 128 latentDim
  /-- Kernel height for Layer 2 convolution. -/
  kH0 : ℕ
  /-- Kernel width for Layer 2 convolution. -/
  kW0 : ℕ
  /-- Layer 2 channel-changing convolution (`128 → 64`). -/
  convIn : NeuralNetwork.Conv2DLayer 128 64 kH0 kW0
  hkH0 : 1 ≤ kH0
  hkW0 : 1 ≤ kW0
  /-- Layers 3–5 three residual blocks at `64 × hBase × wBase`. -/
  headBlocks : Fin 3 → SeismicResNetBlock 64
  /-- Kernel height for decoder stage 1 (`Layers 6–8`). -/
  kH1 : ℕ
  /-- Kernel width for decoder stage 1 (`Layers 6–8`). -/
  kW1 : ℕ
  /-- Layers 6–8 decoder stage (`64 → 32`, `2×` upsampling). -/
  stage1 : ResNetDecoderStage 64 32 kH1 kW1
  /-- Kernel height for decoder stage 2 (`Layers 9–11`). -/
  kH2 : ℕ
  /-- Kernel width for decoder stage 2 (`Layers 9–11`). -/
  kW2 : ℕ
  /-- Layers 9–11 decoder stage (`32 → 16`, `2×` upsampling). -/
  stage2 : ResNetDecoderStage 32 16 kH2 kW2
  /-- Kernel height for decoder stage 3 (`Layers 12–14`). -/
  kH3 : ℕ
  /-- Kernel width for decoder stage 3 (`Layers 12–14`). -/
  kW3 : ℕ
  /-- Layers 12–14 decoder stage (`16 → 16`, `2×` upsampling). -/
  stage3 : ResNetDecoderStage 16 16 kH3 kW3
  /-- Kernel height for Layer 15 output convolution. -/
  kH4 : ℕ
  /-- Kernel width for Layer 15 output convolution. -/
  kW4 : ℕ
  /-- Layer 15 output channel-changing convolution (`16 → outCh`). -/
  convOut : NeuralNetwork.Conv2DLayer 16 outCh kH4 kW4
  hkH4 : 1 ≤ kH4
  hkW4 : 1 ≤ kW4

namespace PairedResNetDecoderSpec

/-- Evaluate the four-level convolutional ResNet decoder from `EuclideanSpace ℝ (Fin latentDim)`
to `(8 * hBase) × (8 * wBase) × outCh`. -/
noncomputable def eval {outCh hBase wBase latentDim : ℕ}
    (spec : PairedResNetDecoderSpec outCh hBase wBase latentDim)
    (z : EuclideanSpace ℝ (Fin latentDim)) : Fin (8 * hBase) → Fin (8 * wBase) → Fin outCh → ℝ :=
  let x1 := spec.tail.eval z
  let x2 := spec.convIn.sameEvalSquare spec.hkH0 spec.hkW0 x1
  let x3 := evalResNetSeq3 spec.headBlocks x2
  let x4 := spec.stage1.eval x3
  let x5 : Fin (4 * hBase) → Fin (4 * wBase) → Fin 16 → ℝ :=
    castFeatureMap (by omega) (by omega) (spec.stage2.eval x4)
  let x6 : Fin (8 * hBase) → Fin (8 * wBase) → Fin 16 → ℝ :=
    castFeatureMap (by omega) (by omega) (spec.stage3.eval x5)
  spec.convOut.sameEvalSquare spec.hkH4 spec.hkW4 x6

theorem eval_def {outCh hBase wBase latentDim : ℕ}
    (spec : PairedResNetDecoderSpec outCh hBase wBase latentDim)
    (z : EuclideanSpace ℝ (Fin latentDim)) :
    spec.eval z = spec.convOut.sameEvalSquare spec.hkH4 spec.hkW4
      (castFeatureMap (H₁ := 8 * hBase) (W₁ := 8 * wBase) (by omega) (by omega)
        (spec.stage3.eval (castFeatureMap (H₁ := 4 * hBase) (W₁ := 4 * wBase) (by omega)
          (by omega) (spec.stage2.eval (spec.stage1.eval (evalResNetSeq3 spec.headBlocks
            (spec.convIn.sameEvalSquare spec.hkH0 spec.hkW0 (spec.tail.eval z)))))))) := by
  rw [eval]

/-- Global Euclidean Lipschitz constant of `PairedResNetDecoderSpec.eval`. -/
noncomputable def lipConst {outCh hBase wBase latentDim : ℕ}
    (spec : PairedResNetDecoderSpec outCh hBase wBase latentDim) : ℝ :=
  Real.sqrt (((spec.kH4 * spec.kW4 : ℕ) : ℝ) *
      NeuralNetwork.conv2DKernelFrobNormSq spec.convOut) *
    spec.stage3.lipConst * spec.stage2.lipConst * spec.stage1.lipConst *
    resNetSeq3LipConst spec.headBlocks *
    Real.sqrt (((spec.kH0 * spec.kW0 : ℕ) : ℝ) *
      NeuralNetwork.conv2DKernelFrobNormSq spec.convIn) * spec.tail.lipConst

theorem lipConst_def {outCh hBase wBase latentDim : ℕ}
    (spec : PairedResNetDecoderSpec outCh hBase wBase latentDim) :
    spec.lipConst = Real.sqrt (((spec.kH4 * spec.kW4 : ℕ) : ℝ) *
        NeuralNetwork.conv2DKernelFrobNormSq spec.convOut) *
      spec.stage3.lipConst * spec.stage2.lipConst * spec.stage1.lipConst *
      resNetSeq3LipConst spec.headBlocks *
      Real.sqrt (((spec.kH0 * spec.kW0 : ℕ) : ℝ) *
        NeuralNetwork.conv2DKernelFrobNormSq spec.convIn) * spec.tail.lipConst := by rw [lipConst]

theorem lipConst_nonneg {outCh hBase wBase latentDim : ℕ}
    (spec : PairedResNetDecoderSpec outCh hBase wBase latentDim) : 0 ≤ spec.lipConst := by
  rw [lipConst_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (Real.sqrt_nonneg _) spec.stage3.lipConst_nonneg) spec.stage2.lipConst_nonneg)
    spec.stage1.lipConst_nonneg) (resNetSeq3LipConst_nonneg spec.headBlocks))
    (Real.sqrt_nonneg _)) spec.tail.lipConst_nonneg

/-- Every `PairedResNetDecoderSpec.eval` is `ContDiff ℝ n`. -/
theorem contDiff_eval {outCh hBase wBase latentDim : ℕ}
    (spec : PairedResNetDecoderSpec outCh hBase wBase latentDim) {n : WithTop ℕ∞} :
    ContDiff ℝ n spec.eval := by
  have hfun : spec.eval = fun z ↦ spec.convOut.sameEvalSquare spec.hkH4 spec.hkW4
      (castFeatureMap (H₁ := 8 * hBase) (W₁ := 8 * wBase) (by omega) (by omega)
        (spec.stage3.eval (castFeatureMap (H₁ := 4 * hBase) (W₁ := 4 * wBase) (by omega)
          (by omega) (spec.stage2.eval (spec.stage1.eval (evalResNetSeq3 spec.headBlocks
            (spec.convIn.sameEvalSquare spec.hkH0 spec.hkW0 (spec.tail.eval z)))))))) :=
    funext fun z ↦ spec.eval_def z
  rw [hfun]
  exact (spec.convOut.contDiff_sameEvalSquare spec.hkH4 spec.hkW4).comp
    ((contDiff_castFeatureMap _ _).comp (spec.stage3.contDiff_eval.comp
      ((contDiff_castFeatureMap _ _).comp (spec.stage2.contDiff_eval.comp
        (spec.stage1.contDiff_eval.comp ((contDiff_evalResNetSeq3 spec.headBlocks).comp
          ((spec.convIn.contDiff_sameEvalSquare spec.hkH0 spec.hkW0).comp
            spec.tail.contDiff_eval)))))))

/-- Global Euclidean Lipschitz stability bound for `PairedResNetDecoderSpec.eval`. -/
theorem norm_eval_sub_le {outCh hBase wBase latentDim : ℕ}
    (spec : PairedResNetDecoderSpec outCh hBase wBase latentDim)
    (z₁ z₂ : EuclideanSpace ℝ (Fin latentDim)) :
    ‖NeuralNetwork.featureMapEuclidEquiv (8 * hBase) (8 * wBase) outCh
        (spec.eval z₁ - spec.eval z₂)‖ ≤ spec.lipConst * ‖z₁ - z₂‖ := by
  rw [eval_def, eval_def, lipConst_def]
  let a₁ := spec.tail.eval z₁; let b₁ := spec.tail.eval z₂
  let a₂ := spec.convIn.sameEvalSquare spec.hkH0 spec.hkW0 a₁
  let b₂ := spec.convIn.sameEvalSquare spec.hkH0 spec.hkW0 b₁
  let a₃ := evalResNetSeq3 spec.headBlocks a₂; let b₃ := evalResNetSeq3 spec.headBlocks b₂
  let a₄ := spec.stage1.eval a₃; let b₄ := spec.stage1.eval b₃
  let a₅ : Fin (4 * hBase) → Fin (4 * wBase) → Fin 16 → ℝ :=
    castFeatureMap (by omega) (by omega) (spec.stage2.eval a₄)
  let b₅ : Fin (4 * hBase) → Fin (4 * wBase) → Fin 16 → ℝ :=
    castFeatureMap (by omega) (by omega) (spec.stage2.eval b₄)
  let a₆ : Fin (8 * hBase) → Fin (8 * wBase) → Fin 16 → ℝ :=
    castFeatureMap (by omega) (by omega) (spec.stage3.eval a₅)
  let b₆ : Fin (8 * hBase) → Fin (8 * wBase) → Fin 16 → ℝ :=
    castFeatureMap (by omega) (by omega) (spec.stage3.eval b₅)
  have h5 : ‖NeuralNetwork.featureMapEuclidEquiv (4 * hBase) (4 * wBase) 16 (a₅ - b₅)‖ ≤
      spec.stage2.lipConst *
        ‖NeuralNetwork.featureMapEuclidEquiv (2 * hBase) (2 * wBase) 32 (a₄ - b₄)‖ := by
    rw [← castFeatureMap_sub, norm_featureMapEuclidEquiv_castFeatureMap]
    exact spec.stage2.norm_eval_sub_euclid_le a₄ b₄
  have h6 : ‖NeuralNetwork.featureMapEuclidEquiv (8 * hBase) (8 * wBase) 16 (a₆ - b₆)‖ ≤
      spec.stage3.lipConst *
        ‖NeuralNetwork.featureMapEuclidEquiv (4 * hBase) (4 * wBase) 16 (a₅ - b₅)‖ := by
    rw [← castFeatureMap_sub, norm_featureMapEuclidEquiv_castFeatureMap]
    exact spec.stage3.norm_eval_sub_euclid_le a₅ b₅
  have hc4 := spec.convOut.norm_sameEvalSquare_sub_euclid_le spec.hkH4 spec.hkW4 a₆ b₆
  have h1 := spec.stage1.norm_eval_sub_euclid_le a₃ b₃
  have hb := norm_evalResNetSeq3_sub_euclid_le spec.headBlocks a₂ b₂
  have hc0 := spec.convIn.norm_sameEvalSquare_sub_euclid_le spec.hkH0 spec.hkW0 a₁ b₁
  have ht := spec.tail.norm_eval_sub_le z₁ z₂
  have hk4 := Real.sqrt_nonneg (((spec.kH4 * spec.kW4 : ℕ) : ℝ) *
    NeuralNetwork.conv2DKernelFrobNormSq spec.convOut)
  have hs3 := spec.stage3.lipConst_nonneg
  have hs2 := spec.stage2.lipConst_nonneg
  have hs1 := spec.stage1.lipConst_nonneg
  have hb3 := resNetSeq3LipConst_nonneg spec.headBlocks
  have hk0 := Real.sqrt_nonneg (((spec.kH0 * spec.kW0 : ℕ) : ℝ) *
    NeuralNetwork.conv2DKernelFrobNormSq spec.convIn)
  calc _ ≤ _ * _ := hc4
    _ ≤ _ * (spec.stage3.lipConst * _) := by gcongr
    _ ≤ _ * (spec.stage3.lipConst * (spec.stage2.lipConst * _)) := by gcongr
    _ ≤ _ * (spec.stage3.lipConst * (spec.stage2.lipConst * (spec.stage1.lipConst * _))) := by
      gcongr
    _ ≤ _ * (spec.stage3.lipConst * (spec.stage2.lipConst * (spec.stage1.lipConst *
        (resNetSeq3LipConst spec.headBlocks * _)))) := by gcongr
    _ ≤ _ * (spec.stage3.lipConst * (spec.stage2.lipConst * (spec.stage1.lipConst *
        (resNetSeq3LipConst spec.headBlocks * (_ * _))))) := by gcongr
    _ ≤ _ * (spec.stage3.lipConst * (spec.stage2.lipConst * (spec.stage1.lipConst *
        (resNetSeq3LipConst spec.headBlocks * (_ * (spec.tail.lipConst * ‖z₁ - z₂‖)))))) := by
      gcongr
    _ = _ := by ring

end PairedResNetDecoderSpec

/-- Table 2 seismic data encoder $E_b : 30 \times 72 \times 144 \to \mathbb{R}^{512}$. -/
abbrev SeismicDataEncoderSpec : Type := PairedResNetEncoderSpec 30 9 18 512

/-- Table 3 seismic data decoder $D_b : \mathbb{R}^{512} \to 30 \times 72 \times 144$. -/
abbrev SeismicDataDecoderSpec : Type := PairedResNetDecoderSpec 30 9 18 512

/-- Velocity model encoder $E_q : 1 \times (8 h_{\mathrm{base}}) \times (8 w_{\mathrm{base}})
\to \mathbb{R}^{512}$. -/
abbrev VelocityModelEncoderSpec (hBase wBase : ℕ) : Type :=
  PairedResNetEncoderSpec 1 hBase wBase 512

/-- Velocity model decoder $D_q : \mathbb{R}^{512} \to 1 \times (8 h_{\mathrm{base}}) \times
(8 w_{\mathrm{base}})$. -/
abbrev VelocityModelDecoderSpec (hBase wBase : ℕ) : Type :=
  PairedResNetDecoderSpec 1 hBase wBase 512

/-- Euclidean $\ell^2$ feature-map space `EuclideanSpace ℝ (Fin H × Fin W × Fin C)`. -/
abbrev FeatureMapSpace (H W C : ℕ) : Type := EuclideanSpace ℝ (Fin H × Fin W × Fin C)

/-- Assemble a shared-latent `PairedAutoencoder` ($\mathbf{M} = \mathbf{M}^\dagger = \mathbf{I}$)
from four-level ResNet specs over Euclidean $\ell^2$ feature-map spaces. -/
noncomputable def pairedAutoencoderOfResNetSpecs
    {inChQ hq wq inChB hb wb latentDim : ℕ}
    (encQ : PairedResNetEncoderSpec inChQ hq wq latentDim)
    (decQ : PairedResNetDecoderSpec inChQ hq wq latentDim)
    (encB : PairedResNetEncoderSpec inChB hb wb latentDim)
    (decB : PairedResNetDecoderSpec inChB hb wb latentDim) :
    PairedAutoencoder (FeatureMapSpace (8 * hq) (8 * wq) inChQ)
      (FeatureMapSpace (8 * hb) (8 * wb) inChB)
      (EuclideanSpace ℝ (Fin latentDim)) (EuclideanSpace ℝ (Fin latentDim)) :=
  PairedAutoencoder.ofSharedLatent
    (fun q ↦ encQ.eval ((NeuralNetwork.featureMapEuclidEquiv (8 * hq) (8 * wq) inChQ).symm q))
    (fun z ↦ NeuralNetwork.featureMapEuclidEquiv (8 * hq) (8 * wq) inChQ (decQ.eval z))
    (fun b ↦ encB.eval ((NeuralNetwork.featureMapEuclidEquiv (8 * hb) (8 * wb) inChB).symm b))
    (fun z ↦ NeuralNetwork.featureMapEuclidEquiv (8 * hb) (8 * wb) inChB (decB.eval z))

section PairedAutoencoderProps
variable {inChQ hq wq inChB hb wb latentDim : ℕ}
  (encQ : PairedResNetEncoderSpec inChQ hq wq latentDim)
  (decQ : PairedResNetDecoderSpec inChQ hq wq latentDim)
  (encB : PairedResNetEncoderSpec inChB hb wb latentDim)
  (decB : PairedResNetDecoderSpec inChB hb wb latentDim)

theorem pairedAutoencoderOfResNetSpecs_E_q (q : FeatureMapSpace (8 * hq) (8 * wq) inChQ) :
    (pairedAutoencoderOfResNetSpecs encQ decQ encB decB).E_q q =
      encQ.eval ((NeuralNetwork.featureMapEuclidEquiv (8 * hq) (8 * wq) inChQ).symm q) := by
  rw [pairedAutoencoderOfResNetSpecs, PairedAutoencoder.ofSharedLatent_E_q]

theorem pairedAutoencoderOfResNetSpecs_D_q (z : EuclideanSpace ℝ (Fin latentDim)) :
    (pairedAutoencoderOfResNetSpecs encQ decQ encB decB).D_q z =
      NeuralNetwork.featureMapEuclidEquiv (8 * hq) (8 * wq) inChQ (decQ.eval z) := by
  rw [pairedAutoencoderOfResNetSpecs, PairedAutoencoder.ofSharedLatent_D_q]

theorem pairedAutoencoderOfResNetSpecs_E_b (b : FeatureMapSpace (8 * hb) (8 * wb) inChB) :
    (pairedAutoencoderOfResNetSpecs encQ decQ encB decB).E_b b =
      encB.eval ((NeuralNetwork.featureMapEuclidEquiv (8 * hb) (8 * wb) inChB).symm b) := by
  rw [pairedAutoencoderOfResNetSpecs, PairedAutoencoder.ofSharedLatent_E_b]

theorem pairedAutoencoderOfResNetSpecs_D_b (z : EuclideanSpace ℝ (Fin latentDim)) :
    (pairedAutoencoderOfResNetSpecs encQ decQ encB decB).D_b z =
      NeuralNetwork.featureMapEuclidEquiv (8 * hb) (8 * wb) inChB (decB.eval z) := by
  rw [pairedAutoencoderOfResNetSpecs, PairedAutoencoder.ofSharedLatent_D_b]

theorem pairedAutoencoderOfResNetSpecs_M :
    (pairedAutoencoderOfResNetSpecs encQ decQ encB decB).M =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin latentDim)) := by
  rw [pairedAutoencoderOfResNetSpecs, PairedAutoencoder.ofSharedLatent_M]

theorem pairedAutoencoderOfResNetSpecs_M_dag :
    (pairedAutoencoderOfResNetSpecs encQ decQ encB decB).M_dag =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin latentDim)) := by
  rw [pairedAutoencoderOfResNetSpecs, PairedAutoencoder.ofSharedLatent_M_dag]

/-- Global Euclidean Lipschitz bound for `E_q` in `pairedAutoencoderOfResNetSpecs`. -/
theorem pairedAutoencoderOfResNetSpecs_norm_E_q_sub_le
    (q₁ q₂ : FeatureMapSpace (8 * hq) (8 * wq) inChQ) :
    ‖(pairedAutoencoderOfResNetSpecs encQ decQ encB decB).E_q q₁ -
        (pairedAutoencoderOfResNetSpecs encQ decQ encB decB).E_q q₂‖ ≤
      encQ.lipConst * ‖q₁ - q₂‖ := by
  rw [pairedAutoencoderOfResNetSpecs_E_q, pairedAutoencoderOfResNetSpecs_E_q]
  have h := encQ.norm_eval_sub_le
    ((NeuralNetwork.featureMapEuclidEquiv (8 * hq) (8 * wq) inChQ).symm q₁)
    ((NeuralNetwork.featureMapEuclidEquiv (8 * hq) (8 * wq) inChQ).symm q₂)
  simpa only [← map_sub, ContinuousLinearEquiv.apply_symm_apply] using h

/-- Global Euclidean Lipschitz bound for `D_q` in `pairedAutoencoderOfResNetSpecs`. -/
theorem pairedAutoencoderOfResNetSpecs_norm_D_q_sub_le (z₁ z₂ : EuclideanSpace ℝ (Fin latentDim)) :
    ‖(pairedAutoencoderOfResNetSpecs encQ decQ encB decB).D_q z₁ -
        (pairedAutoencoderOfResNetSpecs encQ decQ encB decB).D_q z₂‖ ≤
      decQ.lipConst * ‖z₁ - z₂‖ := by
  rw [pairedAutoencoderOfResNetSpecs_D_q, pairedAutoencoderOfResNetSpecs_D_q, ← map_sub]
  exact decQ.norm_eval_sub_le z₁ z₂

/-- Global Euclidean Lipschitz bound for `E_b` in `pairedAutoencoderOfResNetSpecs`. -/
theorem pairedAutoencoderOfResNetSpecs_norm_E_b_sub_le
    (b₁ b₂ : FeatureMapSpace (8 * hb) (8 * wb) inChB) :
    ‖(pairedAutoencoderOfResNetSpecs encQ decQ encB decB).E_b b₁ -
        (pairedAutoencoderOfResNetSpecs encQ decQ encB decB).E_b b₂‖ ≤
      encB.lipConst * ‖b₁ - b₂‖ := by
  rw [pairedAutoencoderOfResNetSpecs_E_b, pairedAutoencoderOfResNetSpecs_E_b]
  have h := encB.norm_eval_sub_le
    ((NeuralNetwork.featureMapEuclidEquiv (8 * hb) (8 * wb) inChB).symm b₁)
    ((NeuralNetwork.featureMapEuclidEquiv (8 * hb) (8 * wb) inChB).symm b₂)
  simpa only [← map_sub, ContinuousLinearEquiv.apply_symm_apply] using h

/-- Global Euclidean Lipschitz bound for `D_b` in `pairedAutoencoderOfResNetSpecs`. -/
theorem pairedAutoencoderOfResNetSpecs_norm_D_b_sub_le (z₁ z₂ : EuclideanSpace ℝ (Fin latentDim)) :
    ‖(pairedAutoencoderOfResNetSpecs encQ decQ encB decB).D_b z₁ -
        (pairedAutoencoderOfResNetSpecs encQ decQ encB decB).D_b z₂‖ ≤
      decB.lipConst * ‖z₁ - z₂‖ := by
  rw [pairedAutoencoderOfResNetSpecs_D_b, pairedAutoencoderOfResNetSpecs_D_b, ← map_sub]
  exact decB.norm_eval_sub_le z₁ z₂

/-- All four maps `E_q, D_q, E_b, D_b` in `pairedAutoencoderOfResNetSpecs` are `ContDiff ℝ n`. -/
theorem pairedAutoencoderOfResNetSpecs_contDiff {n : WithTop ℕ∞} :
    ContDiff ℝ n (pairedAutoencoderOfResNetSpecs encQ decQ encB decB).E_q ∧
      ContDiff ℝ n (pairedAutoencoderOfResNetSpecs encQ decQ encB decB).D_q ∧
      ContDiff ℝ n (pairedAutoencoderOfResNetSpecs encQ decQ encB decB).E_b ∧
      ContDiff ℝ n (pairedAutoencoderOfResNetSpecs encQ decQ encB decB).D_b := by
  have heq : (pairedAutoencoderOfResNetSpecs encQ decQ encB decB).E_q = fun q ↦
      encQ.eval ((NeuralNetwork.featureMapEuclidEquiv (8 * hq) (8 * wq) inChQ).symm q) :=
    funext fun q ↦ pairedAutoencoderOfResNetSpecs_E_q encQ decQ encB decB q
  have hdq : (pairedAutoencoderOfResNetSpecs encQ decQ encB decB).D_q = fun z ↦
      NeuralNetwork.featureMapEuclidEquiv (8 * hq) (8 * wq) inChQ (decQ.eval z) :=
    funext fun z ↦ pairedAutoencoderOfResNetSpecs_D_q encQ decQ encB decB z
  have heb : (pairedAutoencoderOfResNetSpecs encQ decQ encB decB).E_b = fun b ↦
      encB.eval ((NeuralNetwork.featureMapEuclidEquiv (8 * hb) (8 * wb) inChB).symm b) :=
    funext fun b ↦ pairedAutoencoderOfResNetSpecs_E_b encQ decQ encB decB b
  have hdb : (pairedAutoencoderOfResNetSpecs encQ decQ encB decB).D_b = fun z ↦
      NeuralNetwork.featureMapEuclidEquiv (8 * hb) (8 * wb) inChB (decB.eval z) :=
    funext fun z ↦ pairedAutoencoderOfResNetSpecs_D_b encQ decQ encB decB z
  rw [heq, hdq, heb, hdb]
  refine ⟨encQ.contDiff_eval.comp (NeuralNetwork.featureMapEuclidEquiv _ _ _).symm.contDiff,
    (NeuralNetwork.featureMapEuclidEquiv _ _ _).contDiff.comp decQ.contDiff_eval,
    encB.contDiff_eval.comp (NeuralNetwork.featureMapEuclidEquiv _ _ _).symm.contDiff,
    (NeuralNetwork.featureMapEuclidEquiv _ _ _).contDiff.comp decB.contDiff_eval⟩

end PairedAutoencoderProps

end PairedArchitecture

/-! ### 5. Non-Vacuity Witness for the Seismic Paired ResNet Architecture -/

section NonVacuityWitness

private def constCh0 {H W C : ℕ} (val : ℝ) : Fin H → Fin W → Fin C → ℝ :=
  fun _ _ c ↦ if c.1 = 0 then val else 0

private def center3x3Conv (inCh outCh : ℕ) : NeuralNetwork.Conv2DLayer inCh outCh 3 3 where
  kernel := fun c kh kw i ↦ if c.1 = 0 ∧ kh.1 = 1 ∧ kw.1 = 1 ∧ i.1 = 0 then 1 else 0
  bias := fun _ ↦ 0

private def unitBN2D (C : ℕ) : NeuralNetwork.BatchNorm2DParams C where
  mean := fun _ ↦ 0; var := fun _ ↦ 0; scale := fun _ ↦ 1; shift := fun _ ↦ 0; eps := 1

private def unitBN1D (d : ℕ) : NeuralNetwork.BatchNorm1DParams d where
  mean := fun _ ↦ 0; var := fun _ ↦ 0; scale := fun _ ↦ 1; shift := fun _ ↦ 0; eps := 1

private noncomputable def witnessBlk (C : ℕ) : SeismicResNetBlock C :=
  { stepSize := 1 / 2, conv1 := center3x3Conv C C, conv2 := center3x3Conv C C, norm := unitBN2D C }

private noncomputable def witnessEncSt (inCh outCh : ℕ) : ResNetEncoderStage inCh outCh 3 3 :=
  { kcc := center3x3Conv inCh outCh, hkH := by decide, hkW := by decide,
    blocks := fun _ ↦ witnessBlk outCh }

private noncomputable def witnessDecSt (inCh outCh : ℕ) : ResNetDecoderStage inCh outCh 3 3 :=
  { kcc := center3x3Conv inCh outCh, hkH := by decide, hkW := by decide,
    blocks := fun _ ↦ witnessBlk outCh }

private def witnessHead (H W C latentDim : ℕ) : AffineProjectionHead H W C latentDim where
  A := Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0
  bias := fun _ ↦ 0; bn := unitBN1D latentDim

private def witnessTail (H W C latentDim : ℕ) : AffineReshapeTail H W C latentDim where
  A := Matrix.of fun idx j ↦
    if ((featureMapIndexEquiv H W C).symm idx).2.2.1 = 0 ∧ j.1 = 0 then 1 else 0
  bias := fun _ ↦ 0

private noncomputable def witnessEncoderSpec (inCh hBase wBase latentDim : ℕ) :
    PairedResNetEncoderSpec inCh hBase wBase latentDim :=
  { kH1 := 3, kW1 := 3, stage1 := witnessEncSt inCh 32,
    kH2 := 3, kW2 := 3, stage2 := witnessEncSt 32 32,
    kH3 := 3, kW3 := 3, stage3 := witnessEncSt 32 64,
    tailBlocks := fun _ ↦ witnessBlk 64,
    kH4 := 3, kW4 := 3, convOut := center3x3Conv 64 128, hkH4 := by decide, hkW4 := by decide,
    head := witnessHead hBase wBase 128 latentDim }

private noncomputable def witnessDecoderSpec (outCh hBase wBase latentDim : ℕ) :
    PairedResNetDecoderSpec outCh hBase wBase latentDim :=
  { tail := witnessTail hBase wBase 128 latentDim,
    kH0 := 3, kW0 := 3, convIn := center3x3Conv 128 64, hkH0 := by decide, hkW0 := by decide,
    headBlocks := fun _ ↦ witnessBlk 64,
    kH1 := 3, kW1 := 3, stage1 := witnessDecSt 64 32,
    kH2 := 3, kW2 := 3, stage2 := witnessDecSt 32 16,
    kH3 := 3, kW3 := 3, stage3 := witnessDecSt 16 16,
    kH4 := 3, kW4 := 3, convOut := center3x3Conv 16 outCh, hkH4 := by decide, hkW4 := by decide }

private lemma center3x3Conv_constCh0 {inCh outCh H W : ℕ} (hin : 0 < inCh) (val : ℝ) :
    (center3x3Conv inCh outCh).sameEvalSquare (by decide) (by decide)
      (constCh0 (H := H) (W := W) val) = constCh0 val := by
  ext r s c
  rw [NeuralNetwork.Conv2DLayer.sameEvalSquare_apply, NeuralNetwork.Conv2DLayer.sameEval_apply,
    NeuralNetwork.Conv2DLayer.validEval_apply]
  have hbias : (center3x3Conv inCh outCh).bias c = 0 := rfl
  rw [hbias, add_zero]
  rw [Finset.sum_eq_single (⟨1, by decide⟩ : Fin 3)]
  · rw [Finset.sum_eq_single (⟨1, by decide⟩ : Fin 3)]
    · rw [Finset.sum_eq_single (⟨0, hin⟩ : Fin inCh)]
      · have hpb : NeuralNetwork.samePadBefore 3 = 1 := by rw [NeuralNetwork.samePadBefore_def]
        have hpt : NeuralNetwork.samePadTotal 3 = 2 := by rw [NeuralNetwork.samePadTotal_def]
        have hint := congrFun (NeuralNetwork.zeroPad2D_interior
          (padTop := NeuralNetwork.samePadBefore 3) (padLeft := NeuralNetwork.samePadBefore 3)
          (outH := H + NeuralNetwork.samePadTotal 3) (outW := W + NeuralNetwork.samePadTotal 3)
          (by rw [hpb, hpt]; omega) (by rw [hpb, hpt]; omega)
          (constCh0 (H := H) (W := W) val) r s) ⟨0, hin⟩
        have hVH : NeuralNetwork.validOutDim (H + NeuralNetwork.samePadTotal 3) 3 = H :=
          NeuralNetwork.validOutDim_samePad (inDim := H) (by decide)
        have hVW : NeuralNetwork.validOutDim (W + NeuralNetwork.samePadTotal 3) 3 = W :=
          NeuralNetwork.validOutDim_samePad (inDim := W) (by decide)
        have hr0 : (r.cast hVH.symm).1 = r.1 := Fin.val_cast hVH.symm r
        have hs0 : (s.cast hVW.symm).1 = s.1 := Fin.val_cast hVW.symm s
        have hr1 : (⟨(r.cast hVH.symm).1 + 1,
              by rw [hr0, hpt]; have hr := r.2; omega⟩ : Fin (H + NeuralNetwork.samePadTotal 3)) =
            ⟨NeuralNetwork.samePadBefore 3 + r.1, by rw [hpb, hpt]; omega⟩ := by
          ext; simp [hpb]; omega
        have hs1 : (⟨(s.cast hVW.symm).1 + 1,
              by rw [hs0, hpt]; have hs := s.2; omega⟩ : Fin (W + NeuralNetwork.samePadTotal 3)) =
            ⟨NeuralNetwork.samePadBefore 3 + s.1, by rw [hpb, hpt]; omega⟩ := by
          ext; simp [hpb]; omega
        rw [hr1, hs1, hint]
        by_cases hc : c.1 = 0 <;> simp [center3x3Conv, constCh0, hc]
      · intro i _ hne; simp [center3x3Conv, Fin.ext_iff.not.mp hne]
      · simp
    · intro kw _ hne; refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [center3x3Conv, Fin.ext_iff.not.mp hne]
    · simp
  · intro kh _ hne; refine Finset.sum_eq_zero fun kw _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    simp [center3x3Conv, Fin.ext_iff.not.mp hne]
  · simp

private lemma half_pos_step_pos {v : ℝ} (hv : 0 < v) :
    0 < v - (1 / 2 : ℝ) * NeuralNetwork.swish v := by
  rw [NeuralNetwork.swish_eq_div]
  have hexp : 0 < Real.exp (-v) := Real.exp_pos (-v)
  have hle : v / (1 + Real.exp (-v)) ≤ v := div_le_self hv.le (by linarith)
  linarith

private lemma witnessBlk_constCh0 {C H W : ℕ} (hC : 0 < C) (val : ℝ) :
    (witnessBlk C).eval (constCh0 (H := H) (W := W) val) =
      constCh0 (val - (1 / 2 : ℝ) * NeuralNetwork.swish val) := by
  rw [SeismicResNetBlock.eval_eq_sub]
  have hconv2 : (witnessBlk C).conv2.sameEvalSquare (by decide) (by decide)
      (constCh0 (H := H) (W := W) val) = constCh0 val := center3x3Conv_constCh0 hC val
  have hbn : NeuralNetwork.featureBatchNorm2D (witnessBlk C).norm
      (constCh0 (H := H) (W := W) val) = constCh0 val := by
    ext r s c; by_cases hc : c.1 = 0 <;>
      simp [NeuralNetwork.featureBatchNorm2D_apply, witnessBlk, unitBN2D, constCh0, hc]
  have hsw0 : NeuralNetwork.swish 0 = 0 := by rw [NeuralNetwork.swish_eq_div]; norm_num
  have hact : (fun r s c ↦ NeuralNetwork.swish (constCh0 (H := H) (W := W) (C := C) val r s c)) =
      constCh0 (H := H) (W := W) (C := C) (NeuralNetwork.swish val) := by
    ext r s c; by_cases hc : c.1 = 0 <;> simp [constCh0, hc, hsw0]
  rw [hconv2, hbn, hact, show (witnessBlk C).conv1 = center3x3Conv C C from rfl,
    center3x3Conv_constCh0 hC]
  ext r s c; by_cases hc : c.1 = 0 <;> simp [witnessBlk, constCh0, hc]

private lemma witnessSeq3_pos {C H W : ℕ} (hC : 0 < C) {val : ℝ} (hv : 0 < val) :
    ∃ v' : ℝ, 0 < v' ∧
      evalResNetSeq3 (fun _ ↦ witnessBlk C) (constCh0 (H := H) (W := W) val) = constCh0 v' := by
  rw [evalResNetSeq3_def, witnessBlk_constCh0 hC, witnessBlk_constCh0 hC, witnessBlk_constCh0 hC]
  exact ⟨_, half_pos_step_pos (half_pos_step_pos (half_pos_step_pos hv)), rfl⟩

private lemma witnessEncSt_pos {inCh outCh H W : ℕ} (hin : 0 < inCh) (hout : 0 < outCh)
    {val : ℝ} (hv : 0 < val) :
    ∃ v' : ℝ, 0 < v' ∧
      (witnessEncSt inCh outCh).eval (constCh0 (H := 2 * H) (W := 2 * W) val) =
        constCh0 v' := by
  rw [ResNetEncoderStage.eval_def,
    show (witnessEncSt inCh outCh).kcc = center3x3Conv inCh outCh from rfl,
    center3x3Conv_constCh0 hin val]
  obtain ⟨v', hv', hseq⟩ := witnessSeq3_pos (H := 2 * H) (W := 2 * W) hout hv
  refine ⟨v', hv', ?_⟩
  change NeuralNetwork.avgPool2x2
    (evalResNetSeq3 (fun _ ↦ witnessBlk outCh) (constCh0 val)) = constCh0 v'
  rw [hseq]; ext r s c
  by_cases hc : c.1 = 0
  · simp [NeuralNetwork.avgPool2x2_apply, constCh0, hc]; ring
  · simp [NeuralNetwork.avgPool2x2_apply, constCh0, hc]

private lemma witnessDecSt_pos {inCh outCh H W : ℕ} (hin : 0 < inCh) (hout : 0 < outCh)
    {val : ℝ} (hv : 0 < val) :
    ∃ v' : ℝ, 0 < v' ∧
      (witnessDecSt inCh outCh).eval (constCh0 (H := H) (W := W) val) = constCh0 v' := by
  rw [ResNetDecoderStage.eval_def]
  have hup : NeuralNetwork.upsample2x2 (constCh0 (H := H) (W := W) (C := inCh) val) =
      constCh0 val := by
    ext r s c; by_cases hc : c.1 = 0 <;> simp [NeuralNetwork.upsample2x2_apply, constCh0, hc]
  rw [hup, show (witnessDecSt inCh outCh).kcc = center3x3Conv inCh outCh from rfl,
    center3x3Conv_constCh0 hin val]
  exact witnessSeq3_pos (H := 2 * H) (W := 2 * W) hout hv

private lemma witnessHead_pos {H W C latentDim : ℕ} (hH : 0 < H) (hW : 0 < W)
    (hC : 0 < C) (hL : 0 < latentDim) {val : ℝ} (hv : 0 < val) :
    ((witnessHead H W C latentDim).eval (constCh0 val)) ⟨0, hL⟩ = val ∧ 0 < val := by
  have hmul : (((witnessHead H W C latentDim).A *ᵥ
      flattenFeatureMap H W C (constCh0 val)) ⟨0, hL⟩) = val := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, Nat.mul_pos (Nat.mul_pos hH hW) hC⟩]
    · simp [witnessHead, featureMapIndexEquiv_symm_zero hH hW hC, constCh0]
    · intro j _ hne; simp [witnessHead, Fin.ext_iff.not.mp hne]
    · simp
  refine ⟨?_, hv⟩
  rw [AffineProjectionHead.eval_def, NeuralNetwork.vecBatchNorm_apply]
  have hadd : (WithLp.toLp 2 ((witnessHead H W C latentDim).A *ᵥ
      flattenFeatureMap H W C (constCh0 val) +
      (witnessHead H W C latentDim).bias)) ⟨0, hL⟩ = val := by
    have hbias : (witnessHead H W C latentDim).bias ⟨0, hL⟩ = 0 := rfl
    change _ + _ = val
    rw [hmul, hbias, add_zero]
  rw [hadd]
  simp [witnessHead, unitBN1D]

private lemma witnessTail_eval {H W C latentDim : ℕ} (hL : 0 < latentDim)
    (z : EuclideanSpace ℝ (Fin latentDim)) :
    (witnessTail H W C latentDim).eval z = constCh0 (z ⟨0, hL⟩) := by
  ext r s c
  rw [AffineReshapeTail.eval_def, flattenFeatureMap_symm_apply]
  change ((witnessTail H W C latentDim).A *ᵥ z.ofLp) (featureMapIndexEquiv H W C (r, s, c)) +
      0 = constCh0 (z ⟨0, hL⟩) r s c
  rw [add_zero, Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, hL⟩]
  · by_cases hc : c.1 = 0 <;> simp [witnessTail, constCh0, hc]
  · intro j _ hne; simp [witnessTail, Fin.ext_iff.not.mp hne]
  · simp

private lemma castFeatureMap_constCh0 {H₁ W₁ H₂ W₂ C : ℕ} (hH : H₁ = H₂) (hW : W₁ = W₂)
    (val : ℝ) :
    castFeatureMap hH hW (constCh0 (H := H₂) (W := W₂) (C := C) val) = constCh0 val := by
  ext r s c; by_cases hc : c.1 = 0 <;> simp [constCh0, hc]

/-- Concrete non-vacuity witness for the seismic paired ResNet autoencoder (`30 × 72 × 144 ↔ 512`
and `1 × 72 × 144 ↔ 512`): exhibits nonzero `stepSize = 1 / 2`, nonzero $3 \times 3$ convolution
kernels, $\mathbf{M} = \mathbf{M}^\dagger = \mathbf{I}$, `E_b b₀ ≠ 0`,
`surrogateInverse b₀ ≠ 0`, and global Euclidean Lipschitz bounds for all four maps. -/
theorem exists_resnetPairedAutoencoder_witness :
    ∃ (encQ : VelocityModelEncoderSpec 9 18) (decQ : VelocityModelDecoderSpec 9 18)
      (encB : SeismicDataEncoderSpec) (decB : SeismicDataDecoderSpec)
      (b₀ : FeatureMapSpace (8 * 9) (8 * 18) 30),
      let P := pairedAutoencoderOfResNetSpecs encQ decQ encB decB
      (encB.stage1.blocks 0).stepSize = 1 / 2 ∧
      encB.stage1.kcc.kernel ≠ 0 ∧ decQ.convOut.kernel ≠ 0 ∧
      P.M = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 512)) ∧
      P.M_dag = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 512)) ∧
      P.E_b b₀ ≠ 0 ∧ P.surrogateInverse b₀ ≠ 0 ∧
      (∀ q₁ q₂, ‖P.E_q q₁ - P.E_q q₂‖ ≤ encQ.lipConst * ‖q₁ - q₂‖) ∧
      (∀ z₁ z₂, ‖P.D_q z₁ - P.D_q z₂‖ ≤ decQ.lipConst * ‖z₁ - z₂‖) ∧
      (∀ b₁ b₂, ‖P.E_b b₁ - P.E_b b₂‖ ≤ encB.lipConst * ‖b₁ - b₂‖) ∧
      (∀ z₁ z₂, ‖P.D_b z₁ - P.D_b z₂‖ ≤ decB.lipConst * ‖z₁ - z₂‖) := by
  let encQ : VelocityModelEncoderSpec 9 18 := witnessEncoderSpec 1 9 18 512
  let decQ : VelocityModelDecoderSpec 9 18 := witnessDecoderSpec 1 9 18 512
  let encB : SeismicDataEncoderSpec := witnessEncoderSpec 30 9 18 512
  let decB : SeismicDataDecoderSpec := witnessDecoderSpec 30 9 18 512
  let b₀ : FeatureMapSpace (8 * 9) (8 * 18) 30 :=
    NeuralNetwork.featureMapEuclidEquiv (8 * 9) (8 * 18) 30 (constCh0 1)
  let P := pairedAutoencoderOfResNetSpecs encQ decQ encB decB
  have hb0 : (NeuralNetwork.featureMapEuclidEquiv (8 * 9) (8 * 18) 30).symm b₀ =
      constCh0 (H := 8 * 9) (W := 8 * 18) (C := 30) 1 := by simp [b₀]
  obtain ⟨v₁, hv₁, hs1⟩ := witnessEncSt_pos (inCh := 30) (outCh := 32) (H := 4 * 9)
    (W := 4 * 18) (by decide) (by decide) zero_lt_one
  obtain ⟨v₂, hv₂, hs2⟩ := witnessEncSt_pos (inCh := 32) (outCh := 32) (H := 2 * 9)
    (W := 2 * 18) (by decide) (by decide) hv₁
  obtain ⟨v₃, hv₃, hs3⟩ := witnessEncSt_pos (inCh := 32) (outCh := 64) (H := 9)
    (W := 18) (by decide) (by decide) hv₂
  obtain ⟨v₄, hv₄, hs4⟩ := witnessSeq3_pos (C := 64) (H := 9) (W := 18) (by decide) hv₃
  have heval : encB.eval (constCh0 (H := 8 * 9) (W := 8 * 18) (C := 30) 1) =
      (witnessHead 9 18 128 512).eval (constCh0 v₄) := by
    rw [PairedResNetEncoderSpec.eval_def]
    dsimp only [encB, witnessEncoderSpec]
    rw [castFeatureMap_constCh0, hs1, castFeatureMap_constCh0, hs2, hs3, hs4,
      center3x3Conv_constCh0 (by decide) v₄]
  have hlat0 : (P.E_b b₀) ⟨0, by decide⟩ = v₄ := by
    rw [pairedAutoencoderOfResNetSpecs_E_b, hb0, heval]
    exact (witnessHead_pos (H := 9) (W := 18) (C := 128) (latentDim := 512)
      (by decide) (by decide) (by decide) (by decide) hv₄).1
  have hEb : P.E_b b₀ ≠ 0 := by
    intro hz; have hc : (P.E_b b₀) ⟨0, by decide⟩ = 0 := by rw [hz]; rfl
    linarith
  obtain ⟨v₅, hv₅, hd5⟩ := witnessSeq3_pos (C := 64) (H := 9) (W := 18) (by decide) hv₄
  obtain ⟨v₆, hv₆, hd6⟩ := witnessDecSt_pos (inCh := 64) (outCh := 32) (H := 9)
    (W := 18) (by decide) (by decide) hv₅
  obtain ⟨v₇, hv₇, hd7⟩ := witnessDecSt_pos (inCh := 32) (outCh := 16) (H := 2 * 9)
    (W := 2 * 18) (by decide) (by decide) hv₆
  obtain ⟨v₈, hv₈, hd8⟩ := witnessDecSt_pos (inCh := 16) (outCh := 16) (H := 4 * 9)
    (W := 4 * 18) (by decide) (by decide) hv₇
  have hsurj : P.surrogateInverse b₀ =
      NeuralNetwork.featureMapEuclidEquiv (8 * 9) (8 * 18) 1 (constCh0 v₈) := by
    rw [PairedAutoencoder.surrogateInverse_apply, pairedAutoencoderOfResNetSpecs_M_dag,
      ContinuousLinearMap.id_apply, pairedAutoencoderOfResNetSpecs_D_q]
    have hdec : decQ.eval (P.E_b b₀) = constCh0 (H := 8 * 9) (W := 8 * 18) (C := 1) v₈ := by
      rw [PairedResNetDecoderSpec.eval_def]
      dsimp only [decQ, witnessDecoderSpec]
      rw [witnessTail_eval (by decide), hlat0, center3x3Conv_constCh0 (by decide) v₄,
        hd5, hd6, hd7, castFeatureMap_constCh0, hd8, castFeatureMap_constCh0,
        center3x3Conv_constCh0 (by decide) v₈]
    rw [hdec]
  have hSI : P.surrogateInverse b₀ ≠ 0 := by
    intro hz
    have hc : (P.surrogateInverse b₀) (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩) = 0 := by
      rw [hz]; rfl
    rw [hsurj, NeuralNetwork.featureMapEuclidEquiv_apply] at hc
    simp only [constCh0, ↓reduceIte] at hc; linarith
  have hkEnc : encB.stage1.kcc.kernel ≠ 0 := by
    intro h
    have h1 := congrFun (congrFun (congrFun (congrFun h 0) ⟨1, by decide⟩) ⟨1, by decide⟩) 0
    simp [encB, witnessEncoderSpec, witnessEncSt, center3x3Conv] at h1
  have hkDec : decQ.convOut.kernel ≠ 0 := by
    intro h
    have h1 := congrFun (congrFun (congrFun (congrFun h 0) ⟨1, by decide⟩) ⟨1, by decide⟩) 0
    simp [decQ, witnessDecoderSpec, center3x3Conv] at h1
  exact ⟨encQ, decQ, encB, decB, b₀, rfl, hkEnc, hkDec,
    pairedAutoencoderOfResNetSpecs_M encQ decQ encB decB,
    pairedAutoencoderOfResNetSpecs_M_dag encQ decQ encB decB, hEb, hSI,
    pairedAutoencoderOfResNetSpecs_norm_E_q_sub_le encQ decQ encB decB,
    pairedAutoencoderOfResNetSpecs_norm_D_q_sub_le encQ decQ encB decB,
    pairedAutoencoderOfResNetSpecs_norm_E_b_sub_le encQ decQ encB decB,
    pairedAutoencoderOfResNetSpecs_norm_D_b_sub_le encQ decQ encB decB⟩

end NonVacuityWitness

end Papers.arxiv_2405_13220
