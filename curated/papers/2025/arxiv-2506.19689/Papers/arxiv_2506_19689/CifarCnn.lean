module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Balinsky, A. D. Balinsky, "When Can
   We Reuse a Calibration Set for Multiple Conformal Predictions?", arXiv:2506.19689 (v1),
   https://arxiv.org/abs/2506.19689v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Notation

import Mathlib.Tactic.Ext

/-!
# CIFAR-10 Dataset Splits and Sequential CNN Architecture

Formalization under standard Lean axioms of the CIFAR-10 dataset partition and the 23-layer
sequential deep convolutional neural network architecture from Section 3 and Section 3.1
(`images/pic1.png`) of A. A. Balinsky and A. D. Balinsky, *"When Can We Reuse a Calibration Set
for Multiple Conformal Predictions?"* (`arXiv:2506.19689v1`):

1. **CIFAR-10 Dataset Partition Constants and Identities**:
   - `cifar10NumClasses`, `cifar10TrainPerClass`, `cifar10TestPerClass`, `cifar10TotalTrain`,
     `cifar10TotalTest`, `cifar10CalibSize`, `cifar10PredTestSize`, `cifar10ImageHeight`,
     `cifar10ImageWidth`, `cifar10ImageChannels`, and `_def` unfolding lemmas.
   - `cifar10_total_images_eq`, `cifar10_test_split_eq`, `cifar10_partition_counts_eq`.
2. **Sequential CNN Layer Primitives and Parameter Counts**:
   - `conv2dParams`, `batchNormTrainableParams`, `batchNormNonTrainableParams`, `denseParams`.
   - `KerasLayer`, `CnnTensorShape`, `layerTrainableParams`, `layerNonTrainableParams`,
     `layerOutputShape`, `LayerCompatible`, `SequentialCompatible`, `sequentialOutputShape`,
     `sequentialTrainableParams`, `sequentialNonTrainableParams`, `sequentialTotalParams`.
   - `cifar10CnnLayers`, `cifar10CnnTrainableParams`, `cifar10CnnNonTrainableParams`,
     `cifar10CnnTotalParams`, `cifar10Cnn_numLayers_eq`, `cifar10Cnn_wellTyped`,
     `cifar10Cnn_trainableParams_eq` (`551,722`), `cifar10Cnn_nonTrainableParams_eq` (`1,152`), and
     `cifar10Cnn_totalParams_eq` (`552,874`).

## Main declarations

- `Papers.arxiv_2506_19689.cifar10NumClasses`,
  `Papers.arxiv_2506_19689.cifar10TrainPerClass`,
  `Papers.arxiv_2506_19689.cifar10TestPerClass`,
  `Papers.arxiv_2506_19689.cifar10TotalTrain`,
  `Papers.arxiv_2506_19689.cifar10TotalTest`,
  `Papers.arxiv_2506_19689.cifar10CalibSize`,
  `Papers.arxiv_2506_19689.cifar10PredTestSize`,
  `Papers.arxiv_2506_19689.cifar10ImageHeight`,
  `Papers.arxiv_2506_19689.cifar10ImageWidth`,
  `Papers.arxiv_2506_19689.cifar10ImageChannels`,
  `Papers.arxiv_2506_19689.cifar10_total_images_eq`,
  `Papers.arxiv_2506_19689.cifar10_test_split_eq`,
  `Papers.arxiv_2506_19689.cifar10_partition_counts_eq`.
- `Papers.arxiv_2506_19689.conv2dParams`,
  `Papers.arxiv_2506_19689.batchNormTrainableParams`,
  `Papers.arxiv_2506_19689.batchNormNonTrainableParams`,
  `Papers.arxiv_2506_19689.denseParams`,
  `Papers.arxiv_2506_19689.KerasLayer`,
  `Papers.arxiv_2506_19689.CnnTensorShape`,
  `Papers.arxiv_2506_19689.cifar10CnnLayers`,
  `Papers.arxiv_2506_19689.cifar10Cnn_numLayers_eq`,
  `Papers.arxiv_2506_19689.cifar10Cnn_wellTyped`,
  `Papers.arxiv_2506_19689.cifar10Cnn_trainableParams_eq`,
  `Papers.arxiv_2506_19689.cifar10Cnn_nonTrainableParams_eq`,
  `Papers.arxiv_2506_19689.cifar10Cnn_totalParams_eq`.

## Source correspondence

From `main.tex` (`arXiv:2506.19689v1`):
- Section 3 (`Experiments and Results: A Case Study on CIFAR-10`) and Figure 1
  (`images/examples_CIFAR10.png`): `cifar10NumClasses`, `cifar10TrainPerClass`,
  `cifar10TestPerClass`, `cifar10TotalTrain`, `cifar10TotalTest`, `cifar10ImageHeight`,
  `cifar10ImageWidth`, `cifar10ImageChannels`, `cifar10_total_images_eq`,
  `cifar10_partition_counts_eq`.
- Section 3.1 (`Simple Deep Neural Network model`) and Figure 2 (`images/pic1.png`):
  `conv2dParams`, `batchNormTrainableParams`, `batchNormNonTrainableParams`, `denseParams`,
  `KerasLayer`, `CnnTensorShape`, `cifar10CnnLayers`, `cifar10Cnn_numLayers_eq`,
  `cifar10Cnn_wellTyped`, `cifar10Cnn_trainableParams_eq`, `cifar10Cnn_nonTrainableParams_eq`,
  `cifar10Cnn_totalParams_eq`.
- Section 3.2 (`Inductive Conformal Prediction with e-test statistics`): `cifar10CalibSize`,
  `cifar10PredTestSize`, `cifar10_test_split_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_19689

/-! ### CIFAR-10 dataset constants and partition identities -/

section DatasetConstants

/-- Number of mutually exclusive image classes in CIFAR-10. -/
def cifar10NumClasses : ℕ := 10

/-- Number of training images per class in CIFAR-10. -/
def cifar10TrainPerClass : ℕ := 5000

/-- Number of test images per class in CIFAR-10. -/
def cifar10TestPerClass : ℕ := 1000

/-- Total number of training images in CIFAR-10. -/
def cifar10TotalTrain : ℕ := 50000

/-- Total number of test images in CIFAR-10. -/
def cifar10TotalTest : ℕ := 10000

/-- Number of test images allocated to the calibration split. -/
def cifar10CalibSize : ℕ := 5000

/-- Number of test images allocated to the conformal prediction test split. -/
def cifar10PredTestSize : ℕ := 5000

/-- Image height in pixels for CIFAR-10. -/
def cifar10ImageHeight : ℕ := 32

/-- Image width in pixels for CIFAR-10. -/
def cifar10ImageWidth : ℕ := 32

/-- Number of RGB color channels per CIFAR-10 image. -/
def cifar10ImageChannels : ℕ := 3

/-- Definitional unfolding of `cifar10NumClasses`. -/
lemma cifar10NumClasses_def : cifar10NumClasses = 10 := rfl

/-- Definitional unfolding of `cifar10TrainPerClass`. -/
lemma cifar10TrainPerClass_def : cifar10TrainPerClass = 5000 := rfl

/-- Definitional unfolding of `cifar10TestPerClass`. -/
lemma cifar10TestPerClass_def : cifar10TestPerClass = 1000 := rfl

/-- Definitional unfolding of `cifar10TotalTrain`. -/
lemma cifar10TotalTrain_def : cifar10TotalTrain = 50000 := rfl

/-- Definitional unfolding of `cifar10TotalTest`. -/
lemma cifar10TotalTest_def : cifar10TotalTest = 10000 := rfl

/-- Definitional unfolding of `cifar10CalibSize`. -/
lemma cifar10CalibSize_def : cifar10CalibSize = 5000 := rfl

/-- Definitional unfolding of `cifar10PredTestSize`. -/
lemma cifar10PredTestSize_def : cifar10PredTestSize = 5000 := rfl

/-- Definitional unfolding of `cifar10ImageHeight`. -/
lemma cifar10ImageHeight_def : cifar10ImageHeight = 32 := rfl

/-- Definitional unfolding of `cifar10ImageWidth`. -/
lemma cifar10ImageWidth_def : cifar10ImageWidth = 32 := rfl

/-- Definitional unfolding of `cifar10ImageChannels`. -/
lemma cifar10ImageChannels_def : cifar10ImageChannels = 3 := rfl

/-- Total image count across all 10 classes in CIFAR-10 (`50,000` train + `10,000` test). -/
theorem cifar10_total_images_eq : cifar10TotalTrain + cifar10TotalTest = 60000 := by
  rw [cifar10TotalTrain_def, cifar10TotalTest_def]

/-- Balanced split of the `10,000` CIFAR-10 test images into `5,000` calibration and `5,000`
conformal prediction test images. -/
theorem cifar10_test_split_eq : cifar10CalibSize + cifar10PredTestSize = cifar10TotalTest := by
  rw [cifar10CalibSize_def, cifar10PredTestSize_def, cifar10TotalTest_def]

/-- Consistency of the named CIFAR-10 class, training, calibration, and test partition counts. -/
theorem cifar10_partition_counts_eq :
    cifar10NumClasses * cifar10TrainPerClass = cifar10TotalTrain ∧
      cifar10NumClasses * cifar10TestPerClass = cifar10TotalTest ∧
      cifar10CalibSize + cifar10PredTestSize = cifar10TotalTest := by
  rw [cifar10NumClasses_def, cifar10TrainPerClass_def, cifar10TestPerClass_def,
    cifar10TotalTrain_def, cifar10TotalTest_def, cifar10CalibSize_def, cifar10PredTestSize_def]
  decide

end DatasetConstants

/-! ### Sequential CNN architecture and parameter counts -/

section SequentialCnn

/-- Number of trainable parameters `(kH * kW * cIn + 1) * cOut` in a 2D convolutional layer with
kernel `(kH, kW)`, `cIn` input channels, `cOut` output filters, and bias terms. -/
def conv2dParams (kH kW cIn cOut : ℕ) : ℕ :=
  (kH * kW * cIn + 1) * cOut

/-- Definitional unfolding of `conv2dParams`. -/
lemma conv2dParams_def (kH kW cIn cOut : ℕ) :
    conv2dParams kH kW cIn cOut = (kH * kW * cIn + 1) * cOut :=
  rfl

/-- Number of trainable parameters `2 * c` (`gamma` and `beta`) in a batch-normalization layer
with `c` feature channels. -/
def batchNormTrainableParams (c : ℕ) : ℕ :=
  2 * c

/-- Definitional unfolding of `batchNormTrainableParams`. -/
lemma batchNormTrainableParams_def (c : ℕ) :
    batchNormTrainableParams c = 2 * c :=
  rfl

/-- Number of non-trainable parameters `2 * c` (`moving_mean` and `moving_variance`) in a
batch-normalization layer with `c` feature channels. -/
def batchNormNonTrainableParams (c : ℕ) : ℕ :=
  2 * c

/-- Definitional unfolding of `batchNormNonTrainableParams`. -/
lemma batchNormNonTrainableParams_def (c : ℕ) :
    batchNormNonTrainableParams c = 2 * c :=
  rfl

/-- Number of trainable parameters `(dIn + 1) * dOut` in a fully connected dense layer with `dIn`
inputs, `dOut` outputs, and bias terms. -/
def denseParams (dIn dOut : ℕ) : ℕ :=
  (dIn + 1) * dOut

/-- Definitional unfolding of `denseParams`. -/
lemma denseParams_def (dIn dOut : ℕ) :
    denseParams dIn dOut = (dIn + 1) * dOut :=
  rfl

/-- Sequential neural network layer primitives occurring in the CIFAR-10 classifier. -/
inductive KerasLayer where
  | conv2d (kH kW cIn cOut : ℕ)
  | batchNorm (c : ℕ)
  | maxPool2d (pH pW : ℕ)
  | dropout (rateNum rateDen : ℕ)
  | flatten
  | dense (dIn dOut : ℕ)
  deriving DecidableEq, Repr

/-- Tensor shape `(height, width, channels)` propagated through a sequential CNN. -/
@[ext]
structure CnnTensorShape where
  /-- Spatial height of the feature tensor in pixels. -/
  height : ℕ
  /-- Spatial width of the feature tensor in pixels. -/
  width : ℕ
  /-- Number of feature channels in the tensor. -/
  channels : ℕ
  deriving DecidableEq, Repr

/-- Trainable parameter count of a single `KerasLayer`. -/
def layerTrainableParams : KerasLayer → ℕ
  | .conv2d kH kW cIn cOut => conv2dParams kH kW cIn cOut
  | .batchNorm c => batchNormTrainableParams c
  | .maxPool2d _ _ => 0
  | .dropout _ _ => 0
  | .flatten => 0
  | .dense dIn dOut => denseParams dIn dOut

/-- Non-trainable parameter count of a single `KerasLayer`. -/
def layerNonTrainableParams : KerasLayer → ℕ
  | .batchNorm c => batchNormNonTrainableParams c
  | _ => 0

/-- Output tensor shape produced by a single `KerasLayer` (with `same` padding on `conv2d`). -/
def layerOutputShape (s : CnnTensorShape) : KerasLayer → CnnTensorShape
  | .conv2d _ _ _ cOut => ⟨s.height, s.width, cOut⟩
  | .batchNorm _ => s
  | .maxPool2d pH pW => ⟨s.height / pH, s.width / pW, s.channels⟩
  | .dropout _ _ => s
  | .flatten => ⟨1, 1, s.height * s.width * s.channels⟩
  | .dense _ dOut => ⟨1, 1, dOut⟩

/-- Local dimension compatibility between an incoming `CnnTensorShape` and a `KerasLayer`. -/
def LayerCompatible (s : CnnTensorShape) : KerasLayer → Prop
  | .conv2d _ _ cIn _ => s.channels = cIn
  | .batchNorm c => s.channels = c
  | .maxPool2d pH pW => 0 < pH ∧ 0 < pW
  | .dropout _ rateDen => 0 < rateDen
  | .flatten => True
  | .dense dIn _ => s.height * s.width * s.channels = dIn

/-- Decidability of single-layer tensor shape compatibility `LayerCompatible s l`. -/
instance instDecidableLayerCompatible (s : CnnTensorShape) :
    (l : KerasLayer) → Decidable (LayerCompatible s l)
  | .conv2d _ _ cIn _ => inferInstanceAs (Decidable (s.channels = cIn))
  | .batchNorm c => inferInstanceAs (Decidable (s.channels = c))
  | .maxPool2d pH pW => inferInstanceAs (Decidable (0 < pH ∧ 0 < pW))
  | .dropout _ rateDen => inferInstanceAs (Decidable (0 < rateDen))
  | .flatten => inferInstanceAs (Decidable True)
  | .dense dIn _ => inferInstanceAs (Decidable (s.height * s.width * s.channels = dIn))

/-- Sequential dimension compatibility along a list of `KerasLayer`s starting from `s`. -/
def SequentialCompatible : CnnTensorShape → List KerasLayer → Prop
  | _, [] => True
  | s, l :: ls => LayerCompatible s l ∧ SequentialCompatible (layerOutputShape s l) ls

/-- Decidability of sequential tensor shape compatibility `SequentialCompatible s ls`. -/
instance instDecidableSequentialCompatible (s : CnnTensorShape) :
    (ls : List KerasLayer) → Decidable (SequentialCompatible s ls)
  | [] => isTrue trivial
  | l :: ls =>
      let _ := instDecidableSequentialCompatible (layerOutputShape s l) ls
      inferInstanceAs
        (Decidable (LayerCompatible s l ∧ SequentialCompatible (layerOutputShape s l) ls))

/-- Output tensor shape after applying a sequence of `KerasLayer`s starting from `s`. -/
def sequentialOutputShape (s : CnnTensorShape) (ls : List KerasLayer) : CnnTensorShape :=
  ls.foldl layerOutputShape s

/-- Total trainable parameters of a sequence of `KerasLayer`s. -/
def sequentialTrainableParams (ls : List KerasLayer) : ℕ :=
  (ls.map layerTrainableParams).sum

/-- Total non-trainable parameters of a sequence of `KerasLayer`s. -/
def sequentialNonTrainableParams (ls : List KerasLayer) : ℕ :=
  (ls.map layerNonTrainableParams).sum

/-- Total parameters (trainable plus non-trainable) of a sequence of `KerasLayer`s. -/
def sequentialTotalParams (ls : List KerasLayer) : ℕ :=
  sequentialTrainableParams ls + sequentialNonTrainableParams ls

/-- Exact 23-layer sequential CNN architecture trained on CIFAR-10: three `Conv2D-BN-Conv2D-BN-
MaxPool2D-Dropout` blocks (`32`, `64`, `128` channels) followed by `Flatten`, `Dense(128)`,
`BatchNormalization`, `Dropout(0.5)`, and `Dense(10)`. -/
def cifar10CnnLayers : List KerasLayer :=
  [ .conv2d 3 3 3 32, .batchNorm 32, .conv2d 3 3 32 32, .batchNorm 32,
    .maxPool2d 2 2, .dropout 1 4,
    .conv2d 3 3 32 64, .batchNorm 64, .conv2d 3 3 64 64, .batchNorm 64,
    .maxPool2d 2 2, .dropout 1 4,
    .conv2d 3 3 64 128, .batchNorm 128, .conv2d 3 3 128 128, .batchNorm 128,
    .maxPool2d 2 2, .dropout 1 4,
    .flatten, .dense 2048 128, .batchNorm 128, .dropout 1 2, .dense 128 10 ]

/-- Total trainable parameter count of `cifar10CnnLayers`. -/
def cifar10CnnTrainableParams : ℕ :=
  sequentialTrainableParams cifar10CnnLayers

/-- Total non-trainable parameter count of `cifar10CnnLayers`. -/
def cifar10CnnNonTrainableParams : ℕ :=
  sequentialNonTrainableParams cifar10CnnLayers

/-- Total parameter count of `cifar10CnnLayers`. -/
def cifar10CnnTotalParams : ℕ :=
  sequentialTotalParams cifar10CnnLayers

/-- Definitional unfolding of `cifar10CnnTrainableParams`. -/
lemma cifar10CnnTrainableParams_def :
    cifar10CnnTrainableParams = sequentialTrainableParams cifar10CnnLayers :=
  rfl

/-- Definitional unfolding of `cifar10CnnNonTrainableParams`. -/
lemma cifar10CnnNonTrainableParams_def :
    cifar10CnnNonTrainableParams = sequentialNonTrainableParams cifar10CnnLayers :=
  rfl

/-- Definitional unfolding of `cifar10CnnTotalParams`. -/
lemma cifar10CnnTotalParams_def :
    cifar10CnnTotalParams = sequentialTotalParams cifar10CnnLayers :=
  rfl

/-- The CIFAR-10 sequential CNN has 23 layers. -/
theorem cifar10Cnn_numLayers_eq : cifar10CnnLayers.length = 23 := by
  decide

/-- All 23 layers of `cifar10CnnLayers` have compatible tensor shapes starting from `32 × 32 × 3`
RGB input images, ending at `1 × 1 × 10` class logits. -/
theorem cifar10Cnn_wellTyped :
    SequentialCompatible
        ⟨cifar10ImageHeight, cifar10ImageWidth, cifar10ImageChannels⟩ cifar10CnnLayers ∧
      sequentialOutputShape
          ⟨cifar10ImageHeight, cifar10ImageWidth, cifar10ImageChannels⟩ cifar10CnnLayers =
        ⟨1, 1, cifar10NumClasses⟩ := by
  rw [cifar10ImageHeight_def, cifar10ImageWidth_def, cifar10ImageChannels_def,
    cifar10NumClasses_def]
  decide

/-- The CIFAR-10 sequential CNN has exactly `551,722` trainable parameters. -/
theorem cifar10Cnn_trainableParams_eq : cifar10CnnTrainableParams = 551722 := by
  rw [cifar10CnnTrainableParams_def]
  decide

/-- The CIFAR-10 sequential CNN has exactly `1,152` non-trainable parameters. -/
theorem cifar10Cnn_nonTrainableParams_eq : cifar10CnnNonTrainableParams = 1152 := by
  rw [cifar10CnnNonTrainableParams_def]
  decide

/-- The CIFAR-10 sequential CNN has exactly `552,874` total parameters. -/
theorem cifar10Cnn_totalParams_eq : cifar10CnnTotalParams = 552874 := by
  rw [cifar10CnnTotalParams_def]
  decide

end SequentialCnn

end Papers.arxiv_2506_19689
