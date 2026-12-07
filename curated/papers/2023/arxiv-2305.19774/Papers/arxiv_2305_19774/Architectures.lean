module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Evangelista, Elena Morotti, Elena
   Loli Piccolomini, James Nagy, "Ambiguity in solving imaging inverse problems with deep
   learning based operators", arXiv:2305.19774 (v1), https://arxiv.org/abs/2305.19774. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Conv2D
public import Papers.arxiv_2305_19774.Stabilizers

/-!
# Convolutional Deblurring Architectures and 2D Periodic Gaussian Filter

This module formalizes the neural network deblurring architectures and the `11 × 11` Gaussian
blur kernel and 2D periodic FiNN filter analysis of `arXiv:2305.19774v1`:

1. **Convolutional architectures (`reconstructors.tex`, Section 3.1, Figure 2)**:
   UNet residual convolutional blocks (`unetResidualBlock`, `unetResidualBlock2D`), NAFNet
   non-linear `SimpleGate` and Simplified Channel Attention (`simpleGate`, `scaGate`,
   `simpleGate2D`, `globalAvgPool2D`, `scaGate2D`), and 3L-SSNet (`threeLayerSSNet`,
   `threeLayerSSNet2D`, `threeLayerSSNetWidths`, `threeLayerSSNetKernelSizes`) built directly on
   `NeuralNetwork.relu`, `NeuralNetwork.ChannelTensor2D`, `NeuralNetwork.FilterTensor2D`,
   `NeuralNetwork.conv2DMultiSame`, `NeuralNetwork.addChannelBias`, and
   `NeuralNetwork.actChannelTensor`, together with continuity proofs.
2. **GoPro setting and `11 × 11` Gaussian blur kernel (`reconstructors.tex`, Section 3.2,
   `\eqref{eq:gaussian_kernel}`)**:
   `defaultImageSide = 256`, `defaultTrainSize = 2503`, `defaultTestSize = 1111`,
   `defaultGaussianBlurSigma = 1.3`, and `gaussianBlurKernel` with nonnegativity, positivity, and
   strict radial decay (`gaussianBlurKernel_lt_of_sq_lt`).
3. **2D periodic Gaussian filter FiNN non-stabilizer theorem (`stabilizers.tex`, Section 4.2)**:
   `normalizedGaussianKernelMatrix`, `conv2DFilterOp`, and `gaussianFilter2DOp` on
   `EuclideanSpace ℝ (Fin (p * p))` (`[NeZero p]`), proving `‖conv2DFilterOp G u‖ ≤ ‖u‖` for
   every nonnegative unit-sum kernel `G` (`norm_conv2DFilterOp_le_of_nonneg_sum_eq_one`), hence
   `stabilizerStabilityConstant X K δ (gaussianFilter2DOp p σ_G) = 1` and
   `¬ IsDeltaStabilizer X K δ (gaussianFilter2DOp p σ_G)`.

## Main declarations

* `Papers.arxiv_2305_19774.unetResidualBlock`,
  `Papers.arxiv_2305_19774.unetResidualBlock2D`,
  `Papers.arxiv_2305_19774.continuous_unetResidualBlock2D`,
  `Papers.arxiv_2305_19774.simpleGate`, `Papers.arxiv_2305_19774.simpleGate2D`,
  `Papers.arxiv_2305_19774.globalAvgPool2D`, `Papers.arxiv_2305_19774.scaGate`,
  `Papers.arxiv_2305_19774.scaGate2D`, `Papers.arxiv_2305_19774.threeLayerSSNet`,
  `Papers.arxiv_2305_19774.threeLayerSSNet2D`,
  `Papers.arxiv_2305_19774.continuous_threeLayerSSNet2D`.
* `Papers.arxiv_2305_19774.gaussianBlurKernel`,
  `Papers.arxiv_2305_19774.gaussianBlurKernel_lt_of_sq_lt`,
  `Papers.arxiv_2305_19774.normalizedGaussianKernelMatrix`,
  `Papers.arxiv_2305_19774.conv2DFilterOp`,
  `Papers.arxiv_2305_19774.norm_conv2DFilterOp_le_of_nonneg_sum_eq_one`,
  `Papers.arxiv_2305_19774.gaussianFilter2DOp`,
  `Papers.arxiv_2305_19774.stabilizerStabilityConstant_gaussianFilter2DOp`.

## Source correspondence

* `reconstructors.tex`: Section 3.1–3.2, Figure 2, and
  `\eqref{eq:gaussian_kernel}`.
* `stabilizers.tex`: Section 4.2 (FiNN Gaussian low-pass filter).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2305_19774

/-! ### Section 3.1: UNet, NAFNet, and 3L-SSNet convolutional architectures -/

section Architectures

variable {n : ℕ}

/-- A UNet residual convolutional block `z ↦ z + B(\mathrm{ReLU}(W z + b))` built on
`NeuralNetwork.relu`. -/
def unetResidualBlock {m : ℕ}
    (W B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (b z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  z + B (coordActivation NeuralNetwork.relu (W z + b))

theorem unetResidualBlock_def {m : ℕ}
    (W B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (b z : EuclideanSpace ℝ (Fin m)) :
    unetResidualBlock W B b z = z + B (coordActivation NeuralNetwork.relu (W z + b)) := (rfl)

theorem continuous_unetResidualBlock {m : ℕ}
    (W B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    Continuous (unetResidualBlock W B b) := by
  have hfn : unetResidualBlock W B b =
      fun z ↦ z + B (coordActivation NeuralNetwork.relu (W z + b)) :=
    funext (unetResidualBlock_def W B b)
  rw [hfn]
  exact continuous_id.add
    (B.continuous_of_finiteDimensional.comp
      ((continuous_coordActivation NeuralNetwork.continuous_relu).comp
        (W.continuous_of_finiteDimensional.add continuous_const)))

/-- Channel-wise 2D UNet residual block on `ChannelTensor2D C p ℝ` via periodic 2D convolution
(`Conv2D.conv2DMultiSame`), channel bias, and `NeuralNetwork.relu`. -/
def unetResidualBlock2D {C p r : ℕ} [NeZero p]
    (K₁ K₂ : NeuralNetwork.FilterTensor2D C C (2 * r + 1) ℝ) (b₁ b₂ : Fin C → ℝ)
    (z : NeuralNetwork.ChannelTensor2D C p ℝ) : NeuralNetwork.ChannelTensor2D C p ℝ :=
  z + NeuralNetwork.addChannelBias
    (NeuralNetwork.conv2DMultiSame K₂
      (NeuralNetwork.actChannelTensor NeuralNetwork.relu
        (NeuralNetwork.addChannelBias (NeuralNetwork.conv2DMultiSame K₁ z) b₁))) b₂

/-- NAFNet nonlinear `SimpleGate` operator `(z₁, z₂) ↦ z₁ ⊙ z₂` multiplying two feature maps
coordinatewise in place of pointwise nonlinear activations. -/
def simpleGate {m : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ z₁ i * z₂ i)

theorem simpleGate_def {m : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin m)) :
    simpleGate z₁ z₂ = WithLp.toLp 2 (fun i ↦ z₁ i * z₂ i) := (rfl)

@[simp, grind =]
theorem simpleGate_apply {m : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    simpleGate z₁ z₂ i = z₁ i * z₂ i := (rfl)

theorem simpleGate_comm {m : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin m)) :
    simpleGate z₁ z₂ = simpleGate z₂ z₁ := by
  ext i
  exact mul_comm (z₁ i) (z₂ i)

private lemma continuous_unetResidualBlock2D_aux {C p r : ℕ} [NeZero p]
    (K₁ K₂ : NeuralNetwork.FilterTensor2D C C (2 * r + 1) ℝ) (b₁ b₂ : Fin C → ℝ) :
    Continuous (unetResidualBlock2D (p := p) K₁ K₂ b₁ b₂) := by
  have h1 : Continuous fun z : NeuralNetwork.ChannelTensor2D C p ℝ ↦
      NeuralNetwork.actChannelTensor NeuralNetwork.relu
        (NeuralNetwork.addChannelBias (NeuralNetwork.conv2DMultiSame K₁ z) b₁) := by
    refine continuous_pi fun c ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hconv : Continuous fun z : NeuralNetwork.ChannelTensor2D C p ℝ ↦
        NeuralNetwork.conv2DMultiSame (p := p) K₁ z c i j :=
      (continuous_apply j).comp ((continuous_apply i).comp
        ((continuous_apply c).comp (NeuralNetwork.continuous_conv2DMultiSame K₁)))
    exact NeuralNetwork.continuous_relu.comp (hconv.add continuous_const)
  have h2 : Continuous fun z : NeuralNetwork.ChannelTensor2D C p ℝ ↦
      NeuralNetwork.addChannelBias (NeuralNetwork.conv2DMultiSame (p := p) K₂ (
        NeuralNetwork.actChannelTensor NeuralNetwork.relu
          (NeuralNetwork.addChannelBias (NeuralNetwork.conv2DMultiSame K₁ z) b₁))) b₂ := by
    refine continuous_pi fun c ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hconv2 : Continuous fun z : NeuralNetwork.ChannelTensor2D C p ℝ ↦
        NeuralNetwork.conv2DMultiSame (p := p) K₂
          (NeuralNetwork.actChannelTensor NeuralNetwork.relu
            (NeuralNetwork.addChannelBias (NeuralNetwork.conv2DMultiSame K₁ z) b₁)) c i j :=
      (continuous_apply j).comp ((continuous_apply i).comp
        ((continuous_apply c).comp ((NeuralNetwork.continuous_conv2DMultiSame K₂).comp h1)))
    exact hconv2.add continuous_const
  exact continuous_id.add h2

/-- `unetResidualBlock2D` is continuous on `ChannelTensor2D C p ℝ`. -/
theorem continuous_unetResidualBlock2D {C p r : ℕ} [NeZero p]
    (K₁ K₂ : NeuralNetwork.FilterTensor2D C C (2 * r + 1) ℝ) (b₁ b₂ : Fin C → ℝ) :
    Continuous (unetResidualBlock2D (p := p) K₁ K₂ b₁ b₂) :=
  continuous_unetResidualBlock2D_aux K₁ K₂ b₁ b₂

/-- Channel-splitting 2D NAFNet `SimpleGate` on `ChannelTensor2D (C + C) p ℝ`. -/
def simpleGate2D {C p : ℕ} (z : NeuralNetwork.ChannelTensor2D (C + C) p ℝ) :
    NeuralNetwork.ChannelTensor2D C p ℝ :=
  fun c ↦ Matrix.of fun i j ↦ z (Fin.castAdd C c) i j * z (Fin.natAdd C c) i j

/-- `simpleGate2D` is continuous on `ChannelTensor2D (C + C) p ℝ`. -/
theorem continuous_simpleGate2D {C p : ℕ} :
    Continuous (simpleGate2D (C := C) (p := p)) := by
  refine continuous_pi fun c ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hL : Continuous fun z : NeuralNetwork.ChannelTensor2D (C + C) p ℝ ↦
      z (Fin.castAdd C c) i j :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply (Fin.castAdd C c)))
  have hR : Continuous fun z : NeuralNetwork.ChannelTensor2D (C + C) p ℝ ↦
      z (Fin.natAdd C c) i j :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply (Fin.natAdd C c)))
  exact hL.mul hR

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have hfn : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [hfn]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Spatial global average pooling used inside NAFNet Simplified Channel Attention (SCA). -/
def globalAvgPool2D {C p : ℕ} (z : NeuralNetwork.ChannelTensor2D C p ℝ) : Fin C → ℝ :=
  fun c ↦ (∑ i : Fin p, ∑ j : Fin p, z c i j) / ((p : ℝ) ^ 2)

@[simp, grind =]
theorem globalAvgPool2D_apply {C p : ℕ}
    (z : NeuralNetwork.ChannelTensor2D C p ℝ) (c : Fin C) :
    globalAvgPool2D z c = (∑ i : Fin p, ∑ j : Fin p, z c i j) / ((p : ℝ) ^ 2) := (rfl)

/-- `globalAvgPool2D` preserves channelwise constant images on nonempty `p × p` spatial grids
(`[NeZero p]`). -/
theorem globalAvgPool2D_const {C p : ℕ} [NeZero p] (v : Fin C → ℝ) (c : Fin C) :
    globalAvgPool2D (fun c' ↦ Matrix.of fun (_ _ : Fin p) ↦ v c') c = v c := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [globalAvgPool2D_apply]
  simp only [Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ← sq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hp)]

/-- `globalAvgPool2D` is continuous on `ChannelTensor2D C p ℝ`. -/
theorem continuous_globalAvgPool2D {C p : ℕ} :
    Continuous (globalAvgPool2D (C := C) (p := p)) := by
  refine continuous_pi fun c ↦ Continuous.div_const ?_ ((p : ℝ) ^ 2)
  refine continuous_finset_sum_real Finset.univ fun i _ ↦ ?_
  refine continuous_finset_sum_real Finset.univ fun j _ ↦ ?_
  exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply c))

/-- NAFNet Simplified Channel Attention (SCA) gating `(w, z) ↦ w ⊙ z`. -/
def scaGate {m : ℕ} (w z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  simpleGate w z

theorem scaGate_def {m : ℕ} (w z : EuclideanSpace ℝ (Fin m)) :
    scaGate w z = simpleGate w z := (rfl)

/-- 2D NAFNet Simplified Channel Attention block multiplying each channel by
`W_ca * avgPool(z) + b_ca`. -/
def scaGate2D {C p : ℕ} (W_ca : Matrix (Fin C) (Fin C) ℝ) (b_ca : Fin C → ℝ)
    (z : NeuralNetwork.ChannelTensor2D C p ℝ) : NeuralNetwork.ChannelTensor2D C p ℝ :=
  fun c ↦ Matrix.of fun i j ↦ (W_ca.mulVec (globalAvgPool2D z) + b_ca) c * z c i j

/-- Evaluating `scaGate2D` on a channelwise constant image over a nonempty `p × p` grid. -/
theorem scaGate2D_const {C p : ℕ} [NeZero p] (W_ca : Matrix (Fin C) (Fin C) ℝ)
    (b_ca v : Fin C → ℝ) (c : Fin C) (i j : Fin p) :
    scaGate2D W_ca b_ca (fun c' ↦ Matrix.of fun (_ _ : Fin p) ↦ v c') c i j =
      (W_ca.mulVec v + b_ca) c * v c := by
  have hpool : globalAvgPool2D (fun c' ↦ Matrix.of fun (_ _ : Fin p) ↦ v c') = v :=
    funext (globalAvgPool2D_const v)
  change (W_ca.mulVec (globalAvgPool2D (fun c' ↦ Matrix.of fun (_ _ : Fin p) ↦ v c')) + b_ca) c *
      v c = _
  rw [hpool]

/-- `scaGate2D` is continuous on `ChannelTensor2D C p ℝ`. -/
theorem continuous_scaGate2D {C p : ℕ}
    (W_ca : Matrix (Fin C) (Fin C) ℝ) (b_ca : Fin C → ℝ) :
    Continuous (scaGate2D (p := p) W_ca b_ca) := by
  refine continuous_pi fun c ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hpool : Continuous fun z : NeuralNetwork.ChannelTensor2D C p ℝ ↦
      (W_ca.mulVec (globalAvgPool2D z) + b_ca) c := by
    change Continuous fun z : NeuralNetwork.ChannelTensor2D C p ℝ ↦
      (∑ k : Fin C, W_ca c k * globalAvgPool2D z k) + b_ca c
    refine (continuous_finset_sum_real Finset.univ fun k _ ↦ ?_).add continuous_const
    exact continuous_const.mul ((continuous_apply k).comp continuous_globalAvgPool2D)
  have hz : Continuous fun z : NeuralNetwork.ChannelTensor2D C p ℝ ↦ z c i j :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply c))
  exact hpool.mul hz

/-- One single-scale convolutional layer `z ↦ B(\mathrm{ReLU}(W z + b))` of 3L-SSNet. -/
def ssnetLayer {m₁ m₂ : ℕ}
    (W : EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₂))
    (b : EuclideanSpace ℝ (Fin m₂))
    (B : EuclideanSpace ℝ (Fin m₂) → EuclideanSpace ℝ (Fin m₂))
    (z : EuclideanSpace ℝ (Fin m₁)) : EuclideanSpace ℝ (Fin m₂) :=
  B (coordActivation NeuralNetwork.relu (W z + b))

/-- The 3-layer Single-Scale Network (3L-SSNet) operator composed of three sequential
single-scale convolutional layers. -/
def threeLayerSSNet {m₁ m₂ : ℕ}
    (W₁ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₁))
    (b₁ : EuclideanSpace ℝ (Fin m₁))
    (B₁ : EuclideanSpace ℝ (Fin m₁) → EuclideanSpace ℝ (Fin m₁))
    (W₂ : EuclideanSpace ℝ (Fin m₁) →ₗ[ℝ] EuclideanSpace ℝ (Fin m₂))
    (b₂ : EuclideanSpace ℝ (Fin m₂))
    (B₂ : EuclideanSpace ℝ (Fin m₂) → EuclideanSpace ℝ (Fin m₂))
    (W₃ : EuclideanSpace ℝ (Fin m₂) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (b₃ : EuclideanSpace ℝ (Fin n))
    (B₃ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y_delta : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ssnetLayer W₃ b₃ B₃ (ssnetLayer W₂ b₂ B₂ (ssnetLayer W₁ b₁ B₁ y_delta))

/-- Channel widths `[128, 128, 128]` of 3L-SSNet. -/
def threeLayerSSNetWidths : Fin 3 → ℕ :=
  ![128, 128, 128]

/-- Spatial kernel sizes `[9 × 9, 5 × 5, 3 × 3]` of 3L-SSNet. -/
def threeLayerSSNetKernelSizes : Fin 3 → ℕ × ℕ :=
  ![(9, 9), (5, 5), (3, 3)]

/-- 2D single-scale convolutional layer on `ChannelTensor2D` with periodic convolution of radius
`r`, channel bias, `NeuralNetwork.relu`, and affine BatchNorm scale/shift. -/
def ssnetLayer2D {Ci Co p r : ℕ} [NeZero p]
    (K : NeuralNetwork.FilterTensor2D Co Ci (2 * r + 1) ℝ) (b scale shift : Fin Co → ℝ)
    (z : NeuralNetwork.ChannelTensor2D Ci p ℝ) : NeuralNetwork.ChannelTensor2D Co p ℝ :=
  fun co ↦ Matrix.of fun i j ↦
    scale co *
        NeuralNetwork.actChannelTensor NeuralNetwork.relu
          (NeuralNetwork.addChannelBias (NeuralNetwork.conv2DMultiSame K z) b) co i j +
      shift co

/-- The literal 2D 3L-SSNet (`[128, 128, 128]` channels and `[9 × 9, 5 × 5, 3 × 3]` kernels, i.e.,
radii `4, 2, 1`) acting on single-channel `p × p` grayscale images `ChannelTensor2D 1 p ℝ`. -/
def threeLayerSSNet2D {p : ℕ} [NeZero p]
    (K₁ : NeuralNetwork.FilterTensor2D 128 1 (2 * 4 + 1) ℝ) (b₁ scale₁ shift₁ : Fin 128 → ℝ)
    (K₂ : NeuralNetwork.FilterTensor2D 128 128 (2 * 2 + 1) ℝ) (b₂ scale₂ shift₂ : Fin 128 → ℝ)
    (K₃ : NeuralNetwork.FilterTensor2D 1 128 (2 * 1 + 1) ℝ) (b₃ scale₃ shift₃ : Fin 1 → ℝ)
    (y_delta : NeuralNetwork.ChannelTensor2D 1 p ℝ) : NeuralNetwork.ChannelTensor2D 1 p ℝ :=
  ssnetLayer2D K₃ b₃ scale₃ shift₃
    (ssnetLayer2D K₂ b₂ scale₂ shift₂ (ssnetLayer2D K₁ b₁ scale₁ shift₁ y_delta))

private lemma continuous_ssnetLayer2D {Ci Co p r : ℕ} [NeZero p]
    (K : NeuralNetwork.FilterTensor2D Co Ci (2 * r + 1) ℝ) (b scale shift : Fin Co → ℝ) :
    Continuous (ssnetLayer2D (p := p) K b scale shift) := by
  refine continuous_pi fun co ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous fun z : NeuralNetwork.ChannelTensor2D Ci p ℝ ↦
    scale co * NeuralNetwork.relu (NeuralNetwork.conv2DMultiSame K z co i j + b co) + shift co
  have hconv : Continuous fun z : NeuralNetwork.ChannelTensor2D Ci p ℝ ↦
      NeuralNetwork.conv2DMultiSame (p := p) K z co i j :=
    (continuous_apply j).comp ((continuous_apply i).comp
      ((continuous_apply co).comp (NeuralNetwork.continuous_conv2DMultiSame K)))
  exact (continuous_const.mul (NeuralNetwork.continuous_relu.comp
    (hconv.add continuous_const))).add continuous_const

/-- `threeLayerSSNet2D` is continuous on `ChannelTensor2D 1 p ℝ`
(`256 × 256` or any `[NeZero p]`). -/
theorem continuous_threeLayerSSNet2D {p : ℕ} [NeZero p]
    (K₁ : NeuralNetwork.FilterTensor2D 128 1 (2 * 4 + 1) ℝ) (b₁ scale₁ shift₁ : Fin 128 → ℝ)
    (K₂ : NeuralNetwork.FilterTensor2D 128 128 (2 * 2 + 1) ℝ) (b₂ scale₂ shift₂ : Fin 128 → ℝ)
    (K₃ : NeuralNetwork.FilterTensor2D 1 128 (2 * 1 + 1) ℝ) (b₃ scale₃ shift₃ : Fin 1 → ℝ) :
    Continuous (threeLayerSSNet2D (p := p) K₁ b₁ scale₁ shift₁ K₂ b₂ scale₂ shift₂
      K₃ b₃ scale₃ shift₃) :=
  (continuous_ssnetLayer2D K₃ b₃ scale₃ shift₃).comp
    ((continuous_ssnetLayer2D K₂ b₂ scale₂ shift₂).comp
      (continuous_ssnetLayer2D K₁ b₁ scale₁ shift₁))

end Architectures

/-! ### Section 3.2 & Section 4.2: Gaussian blur kernel and 2D periodic FiNN filter -/

section GaussianBlurAndFiNN

/-- Default GoPro cropped grayscale patch side length `256`. -/
def defaultImageSide : ℕ := 256

/-- Default GoPro training split size `N_D = 2503`. -/
def defaultTrainSize : ℕ := 2503

/-- Default GoPro test split size `N_T = 1111`. -/
def defaultTestSize : ℕ := 1111

/-- Default variance parameter `σ_G = 1.3`. -/
def defaultGaussianBlurSigma : ℝ := 1.3

/-- The `11 × 11` truncated Gaussian blur kernel `G_{i, j}` equal to
`\exp(-\frac{1}{2} \frac{i^2 + j^2}{σ_G^2})` for `(i, j) ∈ {-5, ..., 5}^2` and `0` otherwise. -/
def gaussianBlurKernel (σ_G : ℝ) (i j : ℤ) : ℝ :=
  if (-5 ≤ i ∧ i ≤ 5) ∧ (-5 ≤ j ∧ j ≤ 5) then
    Real.exp (-((1 / 2 : ℝ) * (((i : ℝ) ^ 2 + (j : ℝ) ^ 2) / (σ_G ^ 2))))
  else
    0

theorem gaussianBlurKernel_def (σ_G : ℝ) (i j : ℤ) :
    gaussianBlurKernel σ_G i j =
      if (-5 ≤ i ∧ i ≤ 5) ∧ (-5 ≤ j ∧ j ≤ 5) then
        Real.exp (-((1 / 2 : ℝ) * (((i : ℝ) ^ 2 + (j : ℝ) ^ 2) / (σ_G ^ 2))))
      else
        0 := (rfl)

theorem gaussianBlurKernel_of_mem (σ_G : ℝ) {i j : ℤ}
    (hi : -5 ≤ i ∧ i ≤ 5) (hj : -5 ≤ j ∧ j ≤ 5) :
    gaussianBlurKernel σ_G i j =
      Real.exp (-((1 / 2 : ℝ) * (((i : ℝ) ^ 2 + (j : ℝ) ^ 2) / (σ_G ^ 2)))) := by
  rw [gaussianBlurKernel_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hi, hj⟩)

@[simp, grind =]
theorem gaussianBlurKernel_zero_zero (σ_G : ℝ) :
    gaussianBlurKernel σ_G 0 0 = 1 := by
  simp [gaussianBlurKernel]

theorem gaussianBlurKernel_nonneg (σ_G : ℝ) (i j : ℤ) :
    0 ≤ gaussianBlurKernel σ_G i j := by
  rw [gaussianBlurKernel_def]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem gaussianBlurKernel_pos_of_mem (σ_G : ℝ) {i j : ℤ}
    (hi : -5 ≤ i ∧ i ≤ 5) (hj : -5 ≤ j ∧ j ≤ 5) :
    0 < gaussianBlurKernel σ_G i j := by
  rw [gaussianBlurKernel_of_mem σ_G hi hj]
  exact Real.exp_pos _

theorem gaussianBlurKernel_le_one (σ_G : ℝ) (i j : ℤ) :
    gaussianBlurKernel σ_G i j ≤ 1 := by
  rw [gaussianBlurKernel_def]
  split_ifs
  · refine Real.exp_le_one_iff.mpr ?_
    have hnum : 0 ≤ (i : ℝ) ^ 2 + (j : ℝ) ^ 2 := by positivity
    have hden : 0 ≤ σ_G ^ 2 := sq_nonneg σ_G
    have hprod : 0 ≤ (1 / 2 : ℝ) * (((i : ℝ) ^ 2 + (j : ℝ) ^ 2) / (σ_G ^ 2)) := by positivity
    linarith
  · exact zero_le_one

/-- Strict radial decay of `gaussianBlurKernel σ_G` for `σ_G ≠ 0` inside `{-5, ..., 5}^2`. -/
theorem gaussianBlurKernel_lt_of_sq_lt {σ_G : ℝ} (hσ : σ_G ≠ 0) {i₁ j₁ i₂ j₂ : ℤ}
    (hi₁ : -5 ≤ i₁ ∧ i₁ ≤ 5) (hj₁ : -5 ≤ j₁ ∧ j₁ ≤ 5)
    (hi₂ : -5 ≤ i₂ ∧ i₂ ≤ 5) (hj₂ : -5 ≤ j₂ ∧ j₂ ≤ 5)
    (hlt : i₁ ^ 2 + j₁ ^ 2 < i₂ ^ 2 + j₂ ^ 2) :
    gaussianBlurKernel σ_G i₂ j₂ < gaussianBlurKernel σ_G i₁ j₁ := by
  rw [gaussianBlurKernel_of_mem σ_G hi₂ hj₂, gaussianBlurKernel_of_mem σ_G hi₁ hj₁,
    Real.exp_lt_exp]
  have hσ2 : 0 < σ_G ^ 2 := sq_pos_of_ne_zero hσ
  have hreal : ((i₁ : ℝ) ^ 2 + (j₁ : ℝ) ^ 2) < ((i₂ : ℝ) ^ 2 + (j₂ : ℝ) ^ 2) := by
    exact_mod_cast hlt
  have hdiv : ((i₁ : ℝ) ^ 2 + (j₁ : ℝ) ^ 2) / (σ_G ^ 2) <
      ((i₂ : ℝ) ^ 2 + (j₂ : ℝ) ^ 2) / (σ_G ^ 2) :=
    div_lt_div_of_pos_right hreal hσ2
  linarith

/-- Indexed `11 × 11` matrix form (`r = 5`, `2 * 5 + 1 = 11`) of `gaussianBlurKernel σ_G`. -/
def gaussianKernelMatrix (σ_G : ℝ) :
    Matrix (Fin (2 * 5 + 1)) (Fin (2 * 5 + 1)) ℝ :=
  Matrix.of fun a b ↦ gaussianBlurKernel σ_G ((a.1 : ℤ) - 5) ((b.1 : ℤ) - 5)

/-- Normalization sum of all `11 × 11` weights of `gaussianKernelMatrix σ_G`. -/
def gaussianKernelSum (σ_G : ℝ) : ℝ :=
  ∑ a : Fin (2 * 5 + 1), ∑ b : Fin (2 * 5 + 1), gaussianKernelMatrix σ_G a b

private lemma gaussianKernelMatrix_nonneg (σ_G : ℝ) (a b : Fin (2 * 5 + 1)) :
    0 ≤ gaussianKernelMatrix σ_G a b :=
  gaussianBlurKernel_nonneg σ_G _ _

theorem one_le_gaussianKernelSum (σ_G : ℝ) : 1 ≤ gaussianKernelSum σ_G := by
  let a₀ : Fin (2 * 5 + 1) := ⟨5, by decide⟩
  have hrow : 1 ≤ ∑ b : Fin (2 * 5 + 1), gaussianKernelMatrix σ_G a₀ b := by
    calc (1 : ℝ) = gaussianKernelMatrix σ_G a₀ a₀ := by
          simp [gaussianKernelMatrix, a₀]
      _ ≤ ∑ b : Fin (2 * 5 + 1), gaussianKernelMatrix σ_G a₀ b :=
          Finset.single_le_sum (fun b _ ↦ gaussianKernelMatrix_nonneg σ_G a₀ b)
            (Finset.mem_univ a₀)
  calc (1 : ℝ) ≤ ∑ b : Fin (2 * 5 + 1), gaussianKernelMatrix σ_G a₀ b := hrow
    _ ≤ ∑ a : Fin (2 * 5 + 1), ∑ b : Fin (2 * 5 + 1), gaussianKernelMatrix σ_G a b :=
        Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
          gaussianKernelMatrix_nonneg σ_G a b) (Finset.mem_univ a₀)

/-- Unit-sum normalized `11 × 11` Gaussian filter kernel matrix. -/
def normalizedGaussianKernelMatrix (σ_G : ℝ) :
    Matrix (Fin (2 * 5 + 1)) (Fin (2 * 5 + 1)) ℝ :=
  (gaussianKernelSum σ_G)⁻¹ • gaussianKernelMatrix σ_G

theorem normalizedGaussianKernelMatrix_nonneg (σ_G : ℝ) (a b : Fin (2 * 5 + 1)) :
    0 ≤ normalizedGaussianKernelMatrix σ_G a b := by
  have hpos : 0 < gaussianKernelSum σ_G := lt_of_lt_of_le zero_lt_one (one_le_gaussianKernelSum σ_G)
  exact mul_nonneg (inv_nonneg.mpr hpos.le) (gaussianBlurKernel_nonneg σ_G _ _)

theorem sum_normalizedGaussianKernelMatrix (σ_G : ℝ) :
    ∑ a : Fin (2 * 5 + 1), ∑ b : Fin (2 * 5 + 1), normalizedGaussianKernelMatrix σ_G a b = 1 := by
  have hpos : 0 < gaussianKernelSum σ_G := lt_of_lt_of_le zero_lt_one (one_le_gaussianKernelSum σ_G)
  simp only [normalizedGaussianKernelMatrix, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [← gaussianKernelSum, inv_mul_cancel₀ hpos.ne']

/-- Embedding `Matrix (Fin p) (Fin p) ℝ → EuclideanSpace ℝ (Fin (p * p))`. -/
def matrixToEuclid {p : ℕ} (U : Matrix (Fin p) (Fin p) ℝ) : EuclideanSpace ℝ (Fin (p * p)) :=
  WithLp.toLp 2 (fun k ↦ U (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

/-- Inverse embedding `EuclideanSpace ℝ (Fin (p * p)) → Matrix (Fin p) (Fin p) ℝ`. -/
def euclidToMatrix {p : ℕ} (u : EuclideanSpace ℝ (Fin (p * p))) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ u (finProdFinEquiv (i, j))

private lemma norm_sq_matrixToEuclid {p : ℕ} (U : Matrix (Fin p) (Fin p) ℝ) :
    ‖matrixToEuclid U‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin p, U i j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ k : Fin (p * p),
      ‖U (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2‖ ^ 2) = _
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs]

private lemma norm_sq_euclidToMatrix {p : ℕ} (u : EuclideanSpace ℝ (Fin (p * p))) :
    ‖u‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin p, euclidToMatrix u i j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [euclidToMatrix, Real.norm_eq_abs]

private lemma conv2DWrapIndex_bijective {p : ℕ} [NeZero p] (r : ℕ) (a : Fin (2 * r + 1)) :
    Function.Bijective (fun i : Fin p ↦ NeuralNetwork.conv2DWrapIndex i r a) := by
  refine (Finite.injective_iff_bijective).mp fun i₁ i₂ h ↦ ?_
  have hp : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hval := congrArg Fin.val h
  simp only [NeuralNetwork.conv2DWrapIndex_def] at hval
  have hmod1 : 0 ≤ ((i₁.1 : ℤ) + (a.1 : ℤ) - (r : ℤ)) % (p : ℤ) := Int.emod_nonneg _ hp.ne'
  have hmod2 : 0 ≤ ((i₂.1 : ℤ) + (a.1 : ℤ) - (r : ℤ)) % (p : ℤ) := Int.emod_nonneg _ hp.ne'
  have hmod : ((i₁.1 : ℤ) + (a.1 : ℤ) - (r : ℤ)) % (p : ℤ) =
      ((i₂.1 : ℤ) + (a.1 : ℤ) - (r : ℤ)) % (p : ℤ) := by
    omega
  have hsub : ((i₁.1 : ℤ) - (i₂.1 : ℤ)) % (p : ℤ) = 0 := by
    have hdiff : ((i₁.1 : ℤ) - (i₂.1 : ℤ)) =
        (((i₁.1 : ℤ) + (a.1 : ℤ) - (r : ℤ)) - ((i₂.1 : ℤ) + (a.1 : ℤ) - (r : ℤ))) := by ring
    rw [hdiff, Int.sub_emod, hmod, sub_self, Int.zero_emod]
  rcases Int.dvd_of_emod_eq_zero hsub with ⟨c, hc⟩
  have hbounds1 : (0 : ℤ) ≤ i₁.1 ∧ (i₁.1 : ℤ) < p := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr i₁.2⟩
  have hbounds2 : (0 : ℤ) ≤ i₂.1 ∧ (i₂.1 : ℤ) < p := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr i₂.2⟩
  have hc0 : c = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : (p : ℤ) * c ≤ -(p : ℤ) := by nlinarith
      omega
    · have : (p : ℤ) ≤ (p : ℤ) * c := by nlinarith
      omega
  subst hc0
  ext
  omega

/-- Linear 2D periodic convolution filter operator `u ↦ G * u` on `EuclideanSpace ℝ (Fin (p * p))`
backed by `NeuralNetwork.conv2DSame`. -/
def conv2DFilterOp {p r : ℕ} [NeZero p]
    (G : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℝ) :
    EuclideanSpace ℝ (Fin (p * p)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (p * p)) where
  toFun u := matrixToEuclid (NeuralNetwork.conv2DSame G (euclidToMatrix u))
  map_add' u₁ u₂ := by
    ext k
    simp [matrixToEuclid, euclidToMatrix, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext k
    simp [matrixToEuclid, euclidToMatrix, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_left_comm]

/-- Any nonnegative unit-sum 2D periodic filter kernel `G` induces a nonexpansive linear operator
`‖conv2DFilterOp G u‖ ≤ ‖u‖` on `EuclideanSpace ℝ (Fin (p * p))`. -/
theorem norm_conv2DFilterOp_le_of_nonneg_sum_eq_one {p r : ℕ} [NeZero p]
    (G : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℝ)
    (hnonneg : ∀ a b, 0 ≤ G a b) (hsum : ∑ a, ∑ b, G a b = 1)
    (u : EuclideanSpace ℝ (Fin (p * p))) :
    ‖conv2DFilterOp G u‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  change ‖matrixToEuclid (NeuralNetwork.conv2DSame G (euclidToMatrix u))‖ ^ 2 ≤ ‖u‖ ^ 2
  rw [norm_sq_matrixToEuclid, norm_sq_euclidToMatrix]
  have hpoint : ∀ i j : Fin p,
      NeuralNetwork.conv2DSame G (euclidToMatrix u) i j ^ 2 ≤
        ∑ a : Fin (2 * r + 1), ∑ b : Fin (2 * r + 1),
          G a b * euclidToMatrix u
            (NeuralNetwork.conv2DWrapIndex i r a) (NeuralNetwork.conv2DWrapIndex j r b) ^ 2 := by
    intro i j
    rw [NeuralNetwork.conv2DSame_apply]
    let s : Finset (Fin (2 * r + 1) × Fin (2 * r + 1)) := Finset.univ
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun q ↦ Real.sqrt (G q.1 q.2))
      (fun q ↦ Real.sqrt (G q.1 q.2) *
        euclidToMatrix u
          (NeuralNetwork.conv2DWrapIndex i r q.1) (NeuralNetwork.conv2DWrapIndex j r q.2))
    have hlhs : (∑ q ∈ s, Real.sqrt (G q.1 q.2) * (Real.sqrt (G q.1 q.2) *
        euclidToMatrix u
          (NeuralNetwork.conv2DWrapIndex i r q.1) (NeuralNetwork.conv2DWrapIndex j r q.2))) =
        ∑ a : Fin (2 * r + 1), ∑ b : Fin (2 * r + 1),
          G a b * euclidToMatrix u
            (NeuralNetwork.conv2DWrapIndex i r a) (NeuralNetwork.conv2DWrapIndex j r b) := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hnonneg q.1 q.2)]
    have hrhs1 : (∑ q ∈ s, Real.sqrt (G q.1 q.2) ^ 2) = 1 := by
      have h1 : (∑ q ∈ s, Real.sqrt (G q.1 q.2) ^ 2) = ∑ q ∈ s, G q.1 q.2 :=
        Finset.sum_congr rfl fun q _ ↦ Real.sq_sqrt (hnonneg q.1 q.2)
      rw [h1]
      change ∑ q : Fin (2 * r + 1) × Fin (2 * r + 1), G q.1 q.2 = 1
      rw [Fintype.sum_prod_type]
      exact hsum
    have hrhs2 : (∑ q ∈ s, (Real.sqrt (G q.1 q.2) *
        euclidToMatrix u
          (NeuralNetwork.conv2DWrapIndex i r q.1)
          (NeuralNetwork.conv2DWrapIndex j r q.2)) ^ 2) =
        ∑ a : Fin (2 * r + 1), ∑ b : Fin (2 * r + 1),
          G a b * euclidToMatrix u
            (NeuralNetwork.conv2DWrapIndex i r a) (NeuralNetwork.conv2DWrapIndex j r b) ^ 2 := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hnonneg q.1 q.2)]
    rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
    exact hcs
  calc ∑ i : Fin p, ∑ j : Fin p, NeuralNetwork.conv2DSame G (euclidToMatrix u) i j ^ 2
      ≤ ∑ i : Fin p, ∑ j : Fin p, ∑ a : Fin (2 * r + 1), ∑ b : Fin (2 * r + 1),
          G a b * euclidToMatrix u
            (NeuralNetwork.conv2DWrapIndex i r a) (NeuralNetwork.conv2DWrapIndex j r b) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpoint i j
    _ = ∑ a : Fin (2 * r + 1), ∑ b : Fin (2 * r + 1), G a b *
          (∑ i : Fin p, ∑ j : Fin p,
            euclidToMatrix u
              (NeuralNetwork.conv2DWrapIndex i r a)
              (NeuralNetwork.conv2DWrapIndex j r b) ^ 2) := by
        have hstep1 :
            (∑ i : Fin p, ∑ j : Fin p, ∑ a : Fin (2 * r + 1), ∑ b : Fin (2 * r + 1),
              G a b * euclidToMatrix u
                (NeuralNetwork.conv2DWrapIndex i r a)
                (NeuralNetwork.conv2DWrapIndex j r b) ^ 2) =
            ∑ i : Fin p, ∑ a : Fin (2 * r + 1), ∑ b : Fin (2 * r + 1), ∑ j : Fin p,
              G a b * euclidToMatrix u
                (NeuralNetwork.conv2DWrapIndex i r a)
                (NeuralNetwork.conv2DWrapIndex j r b) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        rw [hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp_rw [← Finset.mul_sum]
    _ = ∑ a : Fin (2 * r + 1), ∑ b : Fin (2 * r + 1), G a b *
          (∑ i : Fin p, ∑ j : Fin p, euclidToMatrix u i j ^ 2) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        congr 1
        refine Fintype.sum_bijective _ (conv2DWrapIndex_bijective r a) _ _ fun i ↦ ?_
        exact Fintype.sum_bijective _ (conv2DWrapIndex_bijective r b) _ _ fun j ↦ rfl
    _ = (∑ a : Fin (2 * r + 1), ∑ b : Fin (2 * r + 1), G a b) *
          (∑ i : Fin p, ∑ j : Fin p, euclidToMatrix u i j ^ 2) := by
        simp_rw [← Finset.sum_mul]
    _ = ∑ i : Fin p, ∑ j : Fin p, euclidToMatrix u i j ^ 2 := by rw [hsum, one_mul]

/-- The 2D normalized `11 × 11` periodic Gaussian filter operator `φ_G` on `p × p` images
(`[NeZero p]`). -/
def gaussianFilter2DOp (p : ℕ) [NeZero p] (σ_G : ℝ) :
    EuclideanSpace ℝ (Fin (p * p)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (p * p)) :=
  conv2DFilterOp (normalizedGaussianKernelMatrix σ_G)

/-- **2D FiNN Stability Constant `C^δ_{φ_G} = 1`.**
For every image side `p > 0`, every `σ_G`, every nonempty `X`, every `K`, and every `δ > 0`, the
normalized `11 × 11` Gaussian filter `gaussianFilter2DOp p σ_G` is nonexpansive and fixes the
all-ones signal, so its stability constant equals `1` and it is NOT a `δ`-stabilizer. -/
theorem stabilizerStabilityConstant_gaussianFilter2DOp (p : ℕ) [NeZero p] (σ_G : ℝ)
    {X : Set (EuclideanSpace ℝ (Fin (p * p)))} (hX : X.Nonempty)
    (K : EuclideanSpace ℝ (Fin (p * p)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (p * p)))
    {δ : ℝ} (hδ : 0 < δ) :
    stabilizerStabilityConstant X K δ (gaussianFilter2DOp p σ_G) = 1 ∧
      ¬ IsDeltaStabilizer X K δ (gaussianFilter2DOp p σ_G) := by
  let u_const : EuclideanSpace ℝ (Fin (p * p)) := matrixToEuclid (Matrix.of fun _ _ ↦ 1)
  have hu_ne : u_const ≠ 0 := by
    intro h0
    have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hmul : 0 < p * p := Nat.mul_pos hp hp
    have hv := congrArg (fun z : EuclideanSpace ℝ (Fin (p * p)) ↦ z ⟨0, hmul⟩) h0
    simp [u_const, matrixToEuclid] at hv
  have hfix : gaussianFilter2DOp p σ_G u_const = u_const := by
    ext k
    change (∑ a : Fin (2 * 5 + 1), ∑ b : Fin (2 * 5 + 1),
      normalizedGaussianKernelMatrix σ_G a b * 1) = 1
    simp only [mul_one]
    exact sum_normalizedGaussianKernelMatrix σ_G
  have hnorm_eq : ‖gaussianFilter2DOp p σ_G u_const‖ = ‖u_const‖ := congrArg norm hfix
  have hnonexp : ∀ e : EuclideanSpace ℝ (Fin (p * p)), ‖gaussianFilter2DOp p σ_G e‖ ≤ ‖e‖ :=
    norm_conv2DFilterOp_le_of_nonneg_sum_eq_one (normalizedGaussianKernelMatrix σ_G)
      (normalizedGaussianKernelMatrix_nonneg σ_G) (sum_normalizedGaussianKernelMatrix σ_G)
  exact ⟨stabilizerStabilityConstant_eq_one_of_norm_eq hX K _ hδ hnonexp hu_ne hnorm_eq,
    not_isDeltaStabilizer_of_norm_eq hX K _ hδ hu_ne hnorm_eq⟩

end GaussianBlurAndFiNN

end Papers.arxiv_2305_19774
