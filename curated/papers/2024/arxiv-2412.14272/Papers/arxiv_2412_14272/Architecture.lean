module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos G. Evgenidis, Nikos A. Mitsiou,
   Sotiris A. Tegos, Panagiotis D. Diamantoulakis, George K. Karagiannidis, "Split Learning in
   Computer Vision for Semantic Segmentation Delay Minimization", arXiv:2412.14272 (v1),
   https://arxiv.org/abs/2412.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Semantic Segmentation CNN and Bottleneck Module Architecture (`arXiv:2412.14272`)

Formalization of the semantic segmentation neural architecture and split-learning slicing model from
Sections II and III of Nikos G. Evgenidis, Nikos A. Mitsiou, Sotiris A. Tegos, Panagiotis D.
Diamantoulakis, and George K. Karagiannidis, *"Split Learning in Computer Vision for Semantic
Segmentation Delay Minimization"* (`arXiv:2412.14272v1`).

## Main declarations

- **CNN & Pooling Layer Models (`Table I`, `Table II`)**: `LayerGeometry`, `convOutSize`,
  `convFlops`, `transposeConvOutSize`, `transposeConvFlops`, `maxPoolOutSize`, `maxPoolFlops`,
  `maxUnpoolOutSize`, exact `ℝ`/`ℤ` floor-division equivalence (`convOutSize_eq_floor`,
  `convOutSize_coe_int`, `transposeConvOutSize_coe_int`, `maxUnpoolOutSize_coe_int`,
  `maxPoolFlops_coe_int`), and spatial dimension-preservation theorems.
- **Bottleneck Module & Slicing Architecture (`Fig. 1`, `Fig. 2`, `Section III`)**:
  `PrimitiveLayer`, `LayerKind`, `BottleneckModule`, `BottleneckModule.branchFlops`,
  `SegArchitecture`, `SegArchitecture.hasBalancedSampling`, `SegArchitecture.cumWorkload`,
  `SegArchitecture.remWorkload`, `SegArchitecture.indexDataBits`, and two-stage cut-index theorem
  `SegArchitecture.indexDataBits_two_stage_cuts`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.14272v1`):
- Section II: `Table \ref{tab:Params}`, `Table \ref{tab:Works}`,
  `Fig. \ref{fig:BM}`, and `Fig. \ref{fig:CV_arch}`.
- Section III: workload $W_{k,l}$, output activation data $D_{k,l}$, and
  pooling-index data $\tau_{k,l}$.
-/

public section

namespace Papers.arxiv_2412_14272

/-! ### Convolutional and Pooling Layer Dimensions and FLOPS (Tables I–II) -/

section LayerModels

/-- Spatial and channel geometry of a 2D convolutional, transpose-convolutional, or pooling layer
(`Table I`). -/
@[ext]
structure LayerGeometry where
  /-- Number of input channels $C_{\mathrm{in}}$. -/
  cIn : ℕ
  /-- Number of output channels $C_{\mathrm{out}}$. -/
  cOut : ℕ
  /-- Input spatial width $W_{\mathrm{in}}$. -/
  wIn : ℕ
  /-- Input spatial height $H_{\mathrm{in}}$. -/
  hIn : ℕ
  /-- Kernel width $K_w$. -/
  kW : ℕ
  /-- Kernel height $K_h$. -/
  kH : ℕ
  /-- Padding width $P_w$. -/
  pW : ℕ
  /-- Padding height $P_h$. -/
  pH : ℕ
  /-- Stride width $S_w$. -/
  sW : ℕ
  /-- Stride height $S_h$. -/
  sH : ℕ
  /-- Dilation width $D_w$. -/
  dW : ℕ
  /-- Dilation height $D_h$. -/
  dH : ℕ
  /-- Output padding width $P_{wo}$ (used in transpose convolution). -/
  pWo : ℕ
  /-- Output padding height $P_{ho}$ (used in transpose convolution). -/
  pHo : ℕ

/-- Output spatial dimension $X_{\mathrm{out}} = \lfloor (X_{\mathrm{in}} + 2 P_x - D_x (K_x - 1)
- 1) / S_x + 1 \rfloor$ for convolutional and max-pooling layers (`Table II`). -/
def convOutSize (xIn pX dX kX sX : ℕ) : ℕ :=
  (xIn + 2 * pX - dX * (kX - 1) - 1) / sX + 1
lemma convOutSize_def (xIn pX dX kX sX : ℕ) :
    convOutSize xIn pX dX kX sX = (xIn + 2 * pX - dX * (kX - 1) - 1) / sX + 1 := by rfl
@[simp, grind =] lemma convOutSize_apply (xIn pX dX kX sX : ℕ) :
    convOutSize xIn pX dX kX sX = (xIn + 2 * pX - dX * (kX - 1) - 1) / sX + 1 := by rfl

/-- Exact signed-integer division formula for `convOutSize` on valid kernel inputs
(`1 ≤ kX`, `dX * (kX - 1) + 1 ≤ xIn + 2 * pX`). -/
theorem convOutSize_coe_int {xIn pX dX kX sX : ℕ} (hk : 1 ≤ kX)
    (hvalid : dX * (kX - 1) + 1 ≤ xIn + 2 * pX) :
    (convOutSize xIn pX dX kX sX : ℤ) =
      ((xIn : ℤ) + 2 * pX - dX * ((kX : ℤ) - 1) - 1) / sX + 1 := by
  rw [convOutSize_apply]
  have h1 : 1 ≤ xIn + 2 * pX - dX * (kX - 1) := by omega
  have h2 : dX * (kX - 1) ≤ xIn + 2 * pX := by omega
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub hk]
  rfl

/-- Exact real floor formula $\lfloor (X_{\mathrm{in}} + 2 P_x - D_x (K_x - 1) - 1) / S_x + 1
\rfloor$ matching `Table II` verbatim on valid kernel inputs. -/
theorem convOutSize_eq_floor {xIn pX dX kX sX : ℕ} (hk : 1 ≤ kX)
    (hvalid : dX * (kX - 1) + 1 ≤ xIn + 2 * pX) :
    (convOutSize xIn pX dX kX sX : ℤ) =
      ⌊((xIn : ℝ) + 2 * pX - dX * ((kX : ℝ) - 1) - 1) / sX + 1⌋ := by
  let num : ℤ := (xIn : ℤ) + 2 * pX - dX * ((kX : ℤ) - 1) - 1
  have hcast : ((xIn : ℝ) + 2 * pX - dX * ((kX : ℝ) - 1) - 1) = (num : ℝ) := by
    dsimp [num]; push_cast; ring
  rw [convOutSize_coe_int hk hvalid, hcast, Int.floor_add_one, Int.floor_div_natCast,
    Int.floor_intCast]

/-- Output spatial dimension $X_{\mathrm{out}} = (X_{\mathrm{in}} - 1) S_x - 2 P_x + D_x (K_x - 1)
+ P_{xo} + 1$ for a transpose convolutional layer (`Table II`). -/
def transposeConvOutSize (xIn sX pX dX kX pXo : ℕ) : ℕ :=
  (xIn - 1) * sX - 2 * pX + dX * (kX - 1) + pXo + 1
lemma transposeConvOutSize_def (xIn sX pX dX kX pXo : ℕ) :
    transposeConvOutSize xIn sX pX dX kX pXo =
      (xIn - 1) * sX - 2 * pX + dX * (kX - 1) + pXo + 1 := by rfl
@[simp, grind =] lemma transposeConvOutSize_apply (xIn sX pX dX kX pXo : ℕ) :
    transposeConvOutSize xIn sX pX dX kX pXo =
      (xIn - 1) * sX - 2 * pX + dX * (kX - 1) + pXo + 1 := by rfl

/-- Exact signed-integer formula for `transposeConvOutSize` on valid inputs (`1 ≤ xIn`, `1 ≤ kX`,
`2 * pX ≤ (xIn - 1) * sX`). -/
theorem transposeConvOutSize_coe_int {xIn sX pX dX kX pXo : ℕ} (hx : 1 ≤ xIn) (hk : 1 ≤ kX)
    (hvalid : 2 * pX ≤ (xIn - 1) * sX) :
    (transposeConvOutSize xIn sX pX dX kX pXo : ℤ) =
      ((xIn : ℤ) - 1) * sX - 2 * pX + dX * ((kX : ℤ) - 1) + pXo + 1 := by
  rw [transposeConvOutSize_apply]
  push_cast [Nat.cast_sub hvalid, Nat.cast_sub hx, Nat.cast_sub hk]
  rfl

/-- Output spatial dimension for a MaxPooling layer (`Table II`). -/
def maxPoolOutSize (xIn pX dX kX sX : ℕ) : ℕ := convOutSize xIn pX dX kX sX
lemma maxPoolOutSize_def (xIn pX dX kX sX : ℕ) :
    maxPoolOutSize xIn pX dX kX sX = convOutSize xIn pX dX kX sX := by rfl
@[simp, grind =] lemma maxPoolOutSize_apply (xIn pX dX kX sX : ℕ) :
    maxPoolOutSize xIn pX dX kX sX = convOutSize xIn pX dX kX sX := by rfl

/-- Output spatial dimension $X_{\mathrm{out}} = (X_{\mathrm{in}} - 1) S_x - 2 P_x + K_x$ for a
MaxUnpooling layer (`Table II`). -/
def maxUnpoolOutSize (xIn sX pX kX : ℕ) : ℕ := (xIn - 1) * sX - 2 * pX + kX
lemma maxUnpoolOutSize_def (xIn sX pX kX : ℕ) :
    maxUnpoolOutSize xIn sX pX kX = (xIn - 1) * sX - 2 * pX + kX := by rfl
@[simp, grind =] lemma maxUnpoolOutSize_apply (xIn sX pX kX : ℕ) :
    maxUnpoolOutSize xIn sX pX kX = (xIn - 1) * sX - 2 * pX + kX := by rfl

/-- Exact signed-integer formula for `maxUnpoolOutSize` when `1 ≤ xIn` and
`2 * pX ≤ (xIn - 1) * sX`. -/
theorem maxUnpoolOutSize_coe_int {xIn sX pX kX : ℕ} (hx : 1 ≤ xIn)
    (hvalid : 2 * pX ≤ (xIn - 1) * sX) :
    (maxUnpoolOutSize xIn sX pX kX : ℤ) = ((xIn : ℤ) - 1) * sX - 2 * pX + kX := by
  rw [maxUnpoolOutSize_apply]
  push_cast [Nat.cast_sub hvalid, Nat.cast_sub hx]
  rfl

/-- FLOPS workload
$O = 2 C_{\mathrm{in}} C_{\mathrm{out}} K_w K_h W_{\mathrm{out}} H_{\mathrm{out}}$
of a convolutional layer (`Table II`). -/
def convFlops (p : LayerGeometry) : ℕ :=
  2 * p.cIn * p.cOut * p.kW * p.kH *
    convOutSize p.wIn p.pW p.dW p.kW p.sW * convOutSize p.hIn p.pH p.dH p.kH p.sH
lemma convFlops_def (p : LayerGeometry) :
    convFlops p = 2 * p.cIn * p.cOut * p.kW * p.kH *
      convOutSize p.wIn p.pW p.dW p.kW p.sW * convOutSize p.hIn p.pH p.dH p.kH p.sH := by rfl
@[simp, grind =] lemma convFlops_apply (p : LayerGeometry) :
    convFlops p = 2 * p.cIn * p.cOut * p.kW * p.kH *
      convOutSize p.wIn p.pW p.dW p.kW p.sW * convOutSize p.hIn p.pH p.dH p.kH p.sH := by rfl

/-- FLOPS workload
$O = 2 C_{\mathrm{in}} C_{\mathrm{out}} K_w K_h W_{\mathrm{out}} H_{\mathrm{out}}$
of a transpose convolutional layer (`Table II`). -/
def transposeConvFlops (p : LayerGeometry) : ℕ :=
  2 * p.cIn * p.cOut * p.kW * p.kH *
    transposeConvOutSize p.wIn p.sW p.pW p.dW p.kW p.pWo *
    transposeConvOutSize p.hIn p.sH p.pH p.dH p.kH p.pHo
lemma transposeConvFlops_def (p : LayerGeometry) :
    transposeConvFlops p = 2 * p.cIn * p.cOut * p.kW * p.kH *
      transposeConvOutSize p.wIn p.sW p.pW p.dW p.kW p.pWo *
      transposeConvOutSize p.hIn p.sH p.pH p.dH p.kH p.pHo := by rfl
@[simp, grind =] lemma transposeConvFlops_apply (p : LayerGeometry) :
    transposeConvFlops p = 2 * p.cIn * p.cOut * p.kW * p.kH *
      transposeConvOutSize p.wIn p.sW p.pW p.dW p.kW p.pWo *
      transposeConvOutSize p.hIn p.sH p.pH p.dH p.kH p.pHo := by rfl

/-- FLOPS workload $O = (K_w K_h - 1) C_{\mathrm{out}} W_{\mathrm{out}} H_{\mathrm{out}}$ of a
MaxPooling layer (`Table II`). -/
def maxPoolFlops (p : LayerGeometry) : ℕ :=
  (p.kW * p.kH - 1) * p.cOut *
    maxPoolOutSize p.wIn p.pW p.dW p.kW p.sW * maxPoolOutSize p.hIn p.pH p.dH p.kH p.sH
lemma maxPoolFlops_def (p : LayerGeometry) :
    maxPoolFlops p = (p.kW * p.kH - 1) * p.cOut *
      maxPoolOutSize p.wIn p.pW p.dW p.kW p.sW * maxPoolOutSize p.hIn p.pH p.dH p.kH p.sH := by rfl
@[simp, grind =] lemma maxPoolFlops_apply (p : LayerGeometry) :
    maxPoolFlops p = (p.kW * p.kH - 1) * p.cOut *
      maxPoolOutSize p.wIn p.pW p.dW p.kW p.sW * maxPoolOutSize p.hIn p.pH p.dH p.kH p.sH := by rfl

/-- Exact signed-integer formula for `maxPoolFlops` when `1 ≤ p.kW` and `1 ≤ p.kH` (guarding
`p.kW * p.kH - 1` against natural-number truncation). -/
theorem maxPoolFlops_coe_int {p : LayerGeometry} (hkW : 1 ≤ p.kW) (hkH : 1 ≤ p.kH) :
    (maxPoolFlops p : ℤ) = ((p.kW : ℤ) * p.kH - 1) * p.cOut *
      maxPoolOutSize p.wIn p.pW p.dW p.kW p.sW * maxPoolOutSize p.hIn p.pH p.dH p.kH p.sH := by
  rw [maxPoolFlops_apply]
  have h1 : 1 ≤ p.kW * p.kH := Nat.mul_le_mul hkW hkH
  push_cast [Nat.cast_sub h1]
  rfl

/-- Non-overlapping MaxPooling (`kX = sX > 0`, `pX = 0`, `dX = 1`) on `sX ∣ xIn` paired with
MaxUnpooling restores `xIn` (`Fig. 2`, `Section II`). -/
theorem maxUnpoolOutSize_maxPoolOutSize_eq {xIn sX : ℕ} (hs : 0 < sX) (hx : 0 < xIn)
    (hdvd : sX ∣ xIn) :
    maxUnpoolOutSize (maxPoolOutSize xIn 0 1 sX sX) sX 0 sX = xIn := by
  obtain ⟨m, rfl⟩ := hdvd; rcases m with _ | m
  · simp at hx
  · have hnum : sX * (m + 1) - (sX - 1) - 1 = sX * m := by
      rw [Nat.mul_add, Nat.mul_one, Nat.sub_sub, Nat.sub_add_cancel hs]
      exact Nat.add_sub_cancel (sX * m) sX
    simp only [maxPoolOutSize_apply, convOutSize_apply, maxUnpoolOutSize_apply, Nat.mul_zero,
      Nat.add_zero, Nat.one_mul, Nat.sub_zero]
    rw [hnum, Nat.mul_comm sX m, Nat.mul_div_left m hs, Nat.add_sub_cancel, Nat.mul_comm m sX,
      ← Nat.mul_add_one sX m]

/-- Same-padding convolution (`sX = 1`, `dX = 1`, `kX = 2 * pX + 1`) preserves positive `xIn`. -/
theorem convOutSize_same_padding {xIn pX : ℕ} (hx : 0 < xIn) :
    convOutSize xIn pX 1 (2 * pX + 1) 1 = xIn := by
  simp only [convOutSize_apply, Nat.one_mul, Nat.add_sub_cancel, Nat.div_one]
  exact Nat.sub_add_cancel hx

/-- Strided convolution (`sX > 0`, `pX = 0`, `dX = 1`, `kX = sX`) paired with matching transpose
convolution (`pXo = 0`) preserves positive spatial dimensions divisible by `sX`. -/
theorem transposeConvOutSize_convOutSize_eq {xIn sX : ℕ} (hs : 0 < sX) (hx : 0 < xIn)
    (hdvd : sX ∣ xIn) :
    transposeConvOutSize (convOutSize xIn 0 1 sX sX) sX 0 1 sX 0 = xIn := by
  have h := maxUnpoolOutSize_maxPoolOutSize_eq hs hx hdvd
  simp only [maxPoolOutSize_apply, maxUnpoolOutSize_apply, Nat.mul_zero, Nat.sub_zero] at h
  simp only [transposeConvOutSize_apply, Nat.one_mul, Nat.mul_zero, Nat.sub_zero, Nat.add_zero]
  rw [show (convOutSize xIn 0 1 sX sX - 1) * sX + (sX - 1) + 1 =
      (convOutSize xIn 0 1 sX sX - 1) * sX + sX by rw [Nat.add_assoc, Nat.sub_add_cancel hs], h]

end LayerModels

/-! ### Bottleneck Modules and Semantic Segmentation Slicing Policy (Figs. 1–2, Sec. III) -/

section Architecture

/-- Primitive layer operator inside a bottleneck module (`Table II`, `Fig. 1`). -/
inductive PrimitiveLayer
  /-- Standard, strided, dilated, or asymmetric convolutional layer. -/
  | conv (geom : LayerGeometry)
  /-- Transpose (full) convolutional layer used in upsampling. -/
  | transposeConv (geom : LayerGeometry)
  /-- MaxPooling layer used in downsampling. -/
  | maxPool (geom : LayerGeometry)
  /-- MaxUnpooling index-placement layer (negligible arithmetic FLOPS, `---` in Table II). -/
  | maxUnpool (geom : LayerGeometry)

/-- Table II FLOPS workload of a single `PrimitiveLayer`. -/
def PrimitiveLayer.flops : PrimitiveLayer → ℕ
  | .conv p => convFlops p
  | .transposeConv p => transposeConvFlops p
  | .maxPool p => maxPoolFlops p
  | .maxUnpool _ => 0

@[simp, grind =] lemma PrimitiveLayer.flops_conv (p : LayerGeometry) :
    (PrimitiveLayer.conv p).flops = convFlops p := by rfl
@[simp, grind =] lemma PrimitiveLayer.flops_transposeConv (p : LayerGeometry) :
    (PrimitiveLayer.transposeConv p).flops = transposeConvFlops p := by rfl
@[simp, grind =] lemma PrimitiveLayer.flops_maxPool (p : LayerGeometry) :
    (PrimitiveLayer.maxPool p).flops = maxPoolFlops p := by rfl
@[simp, grind =] lemma PrimitiveLayer.flops_maxUnpool (p : LayerGeometry) :
    (PrimitiveLayer.maxUnpool p).flops = 0 := by rfl

/-- Role of a bottleneck module (BM) in a semantic segmentation encoder-decoder network. -/
inductive LayerKind
  /-- Standard regular bottleneck module preserving channels and spatial size. -/
  | regular
  /-- Downsampling bottleneck module (other branch has MaxPooling, or strided convolution). -/
  | downsampling
  /-- Upsampling bottleneck module (other branch has MaxUnpooling, or TransposeConv). -/
  | upsampling
  deriving DecidableEq, Repr

/-- A single Bottleneck Module (BM) with residual (`otherBranch`) and bottleneck (`mainBranch`)
branches summed at its output (`Fig. 1`), atomic with respect to split-learning slicing. -/
@[ext]
structure BottleneckModule where
  /-- Functional role of the bottleneck module. -/
  kind : LayerKind
  /-- Residual/skip ("Other branch" in `Fig. 1`) primitive layers. -/
  otherBranch : List PrimitiveLayer
  /-- Main bottleneck ("Main branch" in `Fig. 1`) primitive layers. -/
  mainBranch : List PrimitiveLayer
  /-- Computational workload $W_{k,l}$ (FLOPS). -/
  workload : ℝ
  /-- Output activation data size $D_{k,l}$ (in bits) passed to the next BM or transmitted. -/
  outputBits : ℝ
  /-- Pooling-index data $\tau_{\mathrm{bm}}$ generated by a downsampling MaxPooling BM. -/
  indexBits : ℝ

/-- Total Table II FLOPS summed across both branches of a `BottleneckModule` (`Section II`). -/
def BottleneckModule.branchFlops (bm : BottleneckModule) : ℕ :=
  (bm.otherBranch.map PrimitiveLayer.flops).sum + (bm.mainBranch.map PrimitiveLayer.flops).sum
lemma BottleneckModule.branchFlops_def (bm : BottleneckModule) :
    bm.branchFlops = (bm.otherBranch.map PrimitiveLayer.flops).sum +
      (bm.mainBranch.map PrimitiveLayer.flops).sum := by rfl

/-- Semantic segmentation DNN architecture composed of $L$ consecutive bottleneck modules. -/
@[ext]
structure SegArchitecture (L : ℕ) where
  /-- Sequence of bottleneck modules indexed by $l \in \{0, \dots, L - 1\}$. -/
  modules : Fin L → BottleneckModule
  /-- All workloads are nonnegative. -/
  workload_nonneg : ∀ l, 0 ≤ (modules l).workload
  /-- All transmitted output data sizes are nonnegative. -/
  outputBits_nonneg : ∀ l, 0 ≤ (modules l).outputBits
  /-- All pooling-index data sizes are nonnegative. -/
  indexBits_nonneg : ∀ l, 0 ≤ (modules l).indexBits

namespace SegArchitecture

variable {L : ℕ}

/-- Balanced downsampling and upsampling BM counts (`Section II`). -/
def hasBalancedSampling (arch : SegArchitecture L) : Prop :=
  (Finset.univ.filter fun l ↦ (arch.modules l).kind = .downsampling).card =
    (Finset.univ.filter fun l ↦ (arch.modules l).kind = .upsampling).card
lemma hasBalancedSampling_def (arch : SegArchitecture L) :
    arch.hasBalancedSampling =
      ((Finset.univ.filter fun l ↦ (arch.modules l).kind = .downsampling).card =
        (Finset.univ.filter fun l ↦ (arch.modules l).kind = .upsampling).card) := by rfl
@[simp, grind =] lemma hasBalancedSampling_iff (arch : SegArchitecture L) :
    arch.hasBalancedSampling ↔
      (Finset.univ.filter fun l ↦ (arch.modules l).kind = .downsampling).card =
        (Finset.univ.filter fun l ↦ (arch.modules l).kind = .upsampling).card := by rfl

/-- Cumulative local workload $\sum_{j=0}^{l} W_{k,j}$ processed on the edge device (`Eq. (2)`). -/
def cumWorkload (arch : SegArchitecture L) (l : Fin L) : ℝ :=
  ∑ j : Fin L, if j ≤ l then (arch.modules j).workload else 0
lemma cumWorkload_def (arch : SegArchitecture L) (l : Fin L) :
    arch.cumWorkload l = ∑ j : Fin L, if j ≤ l then (arch.modules j).workload else 0 := by rfl

/-- Remaining server workload $\sum_{j=l+1}^{L-1} W_{k,j}$ offloaded to the BS (`Eqs. (2), (4)`). -/
def remWorkload (arch : SegArchitecture L) (l : Fin L) : ℝ :=
  ∑ j : Fin L, if l < j then (arch.modules j).workload else 0
lemma remWorkload_def (arch : SegArchitecture L) (l : Fin L) :
    arch.remWorkload l = ∑ j : Fin L, if l < j then (arch.modules j).workload else 0 := by rfl

/-- Total workload of the architecture across all `L` bottleneck modules. -/
def totalWorkload (arch : SegArchitecture L) : ℝ := ∑ j : Fin L, (arch.modules j).workload
lemma totalWorkload_def (arch : SegArchitecture L) :
    arch.totalWorkload = ∑ j : Fin L, (arch.modules j).workload := by rfl

/-- At every cut layer `l`, the device workload and server workload sum to the total workload. -/
theorem cumWorkload_add_remWorkload (arch : SegArchitecture L) (l : Fin L) :
    arch.cumWorkload l + arch.remWorkload l = arch.totalWorkload := by
  simp only [cumWorkload_def, remWorkload_def, totalWorkload_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : j ≤ l
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

theorem cumWorkload_nonneg (arch : SegArchitecture L) (l : Fin L) : 0 ≤ arch.cumWorkload l := by
  rw [cumWorkload_def]
  exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> simp [arch.workload_nonneg j]

theorem remWorkload_nonneg (arch : SegArchitecture L) (l : Fin L) : 0 ≤ arch.remWorkload l := by
  rw [remWorkload_def]
  exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> simp [arch.workload_nonneg j]

/-- At the last bottleneck module (`l = Fin.last _`), zero workload remains at the server. -/
theorem remWorkload_last (n : ℕ) (arch : SegArchitecture (n + 1)) :
    arch.remWorkload (Fin.last n) = 0 := by
  rw [remWorkload_def]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [not_lt.mpr (Fin.le_last j)]

/-- Predicate deciding whether downsampling layer `j` sends pooling indices across cut `l`. -/
def indexCrossesCut (pairedUpsample : Fin L → Option (Fin L)) (j l : Fin L) : Bool :=
  decide (j ≤ l) && match pairedUpsample j with | some u => decide (l < u) | none => false
lemma indexCrossesCut_def (pairedUpsample : Fin L → Option (Fin L)) (j l : Fin L) :
    indexCrossesCut pairedUpsample j l =
      (decide (j ≤ l) && match pairedUpsample j with | some u => decide (l < u) | none => false) :=
  by rfl

/-- Additional pooling-index data $\tau_{k,l}$ needed at the BS when slicing after BM `l`
(`Fig. 2`, `Section III`). -/
def indexDataBits (arch : SegArchitecture L) (pairedUpsample : Fin L → Option (Fin L))
    (l : Fin L) : ℝ :=
  ∑ j : Fin L, if indexCrossesCut pairedUpsample j l then (arch.modules j).indexBits else 0
lemma indexDataBits_def (arch : SegArchitecture L) (pairedUpsample : Fin L → Option (Fin L))
    (l : Fin L) : arch.indexDataBits pairedUpsample l =
      ∑ j : Fin L, if indexCrossesCut pairedUpsample j l then (arch.modules j).indexBits else 0 :=
  by rfl

theorem indexDataBits_nonneg (arch : SegArchitecture L)
    (pairedUpsample : Fin L → Option (Fin L)) (l : Fin L) :
    0 ≤ arch.indexDataBits pairedUpsample l := by
  rw [indexDataBits_def]
  exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> simp [arch.indexBits_nonneg j]

theorem indexCrossesCut_last (n : ℕ) (pairedUpsample : Fin (n + 1) → Option (Fin (n + 1)))
    (j : Fin (n + 1)) : indexCrossesCut pairedUpsample j (Fin.last n) = false := by
  rw [indexCrossesCut_def]
  cases pairedUpsample j with
  | none => simp
  | some u => simp [not_lt.mpr (Fin.le_last u)]

/-- At the final bottleneck module `Fin.last n`, no upsampling remains after the cut, so
$\tau_{k,L} = 0$ (`Section III`). -/
theorem indexDataBits_last (n : ℕ) (arch : SegArchitecture (n + 1))
    (pairedUpsample : Fin (n + 1) → Option (Fin (n + 1))) :
    arch.indexDataBits pairedUpsample (Fin.last n) = 0 := by
  rw [indexDataBits_def]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [indexCrossesCut_last]; simp

/-- Formalization of `Fig. 2` (`Section III`, `main.tex` lines 249–250): in a two-stage nested
encoder-decoder (`0` paired with `4`, `1` paired with `3`, regular bottleneck `2`), slicing at the
two outer green cuts (`0` or `3`) transmits index data from one downsampling BM, while slicing at
an inner black cut (`1` or `2`) transmits index data from both downsampling BMs. -/
theorem indexDataBits_two_stage_cuts (arch : SegArchitecture 5) :
    let pair : Fin 5 → Option (Fin 5) := fun | 0 => some 4 | 1 => some 3 | _ => none
    arch.indexDataBits pair 0 = (arch.modules 0).indexBits ∧
      arch.indexDataBits pair 1 = (arch.modules 0).indexBits + (arch.modules 1).indexBits ∧
      arch.indexDataBits pair 2 = (arch.modules 0).indexBits + (arch.modules 1).indexBits ∧
      arch.indexDataBits pair 3 = (arch.modules 0).indexBits ∧
      arch.indexDataBits pair 4 = 0 := by
  intro pair
  simp [indexDataBits_def, indexCrossesCut_def, Fin.sum_univ_five, pair]

end SegArchitecture

end Architecture

/-! ### Shared Binary Slicing and Bandwidth Feasibility Predicates (`Section IV`) -/

section SlicingAndBandwidth

/-- Binary one-hot slicing constraint (`C₃` in `(P1)`, `C₂` in `(P2)`/`(P3)`):
`a k l ∈ {0, 1}` and `∑ l, a k l = 1` for every device `k`. -/
def IsSlicingFeasible {K L : ℕ} (a : Fin K → Fin L → ℝ) : Prop :=
  (∀ k l, a k l = 0 ∨ a k l = 1) ∧ ∀ k, ∑ l, a k l = 1
theorem isSlicingFeasible_def {K L : ℕ} (a : Fin K → Fin L → ℝ) :
    IsSlicingFeasible a = ((∀ k l, a k l = 0 ∨ a k l = 1) ∧ ∀ k, ∑ l, a k l = 1) := by rfl
@[simp, grind =] theorem isSlicingFeasible_iff {K L : ℕ} (a : Fin K → Fin L → ℝ) :
    IsSlicingFeasible a ↔ (∀ k l, a k l = 0 ∨ a k l = 1) ∧ ∀ k, ∑ l, a k l = 1 := by rfl

/-- One-hot matrix representation of a discrete cut-layer selection `cut : Fin K → Fin L`. -/
def oneHotSlicing {K L : ℕ} (cut : Fin K → Fin L) (k : Fin K) (l : Fin L) : ℝ :=
  if l = cut k then 1 else 0
theorem oneHotSlicing_def {K L : ℕ} (cut : Fin K → Fin L) :
    oneHotSlicing cut = fun k l ↦ if l = cut k then 1 else 0 := by rfl
@[simp, grind =] theorem oneHotSlicing_apply {K L : ℕ} (cut : Fin K → Fin L)
    (k : Fin K) (l : Fin L) : oneHotSlicing cut k l = if l = cut k then 1 else 0 := by rfl

theorem isSlicingFeasible_oneHotSlicing {K L : ℕ} (cut : Fin K → Fin L) :
    IsSlicingFeasible (oneHotSlicing cut) :=
  ⟨fun k l ↦ by by_cases h : l = cut k <;> simp [h], fun k ↦ by simp⟩

theorem oneHotSlicing_injective {K L : ℕ} :
    Function.Injective (oneHotSlicing (K := K) (L := L)) := by
  intro c₁ c₂ h; funext k
  have hk := congrFun (congrFun h k) (c₁ k); simp only [oneHotSlicing_apply, ↓reduceIte] at hk
  by_contra hne; have hne' : c₁ k ≠ c₂ k := hne; simp [hne'] at hk

theorem sum_oneHotSlicing_mul {K L : ℕ} (cut : Fin K → Fin L) (k : Fin K) (f : Fin L → ℝ) :
    ∑ l, oneHotSlicing cut k l * f l = f (cut k) := by simp [oneHotSlicing_apply]

theorem isSlicingFeasible_iff_exists_oneHotSlicing {K L : ℕ} (a : Fin K → Fin L → ℝ) :
    IsSlicingFeasible a ↔ ∃ cut : Fin K → Fin L, a = oneHotSlicing cut := by
  refine ⟨fun ⟨hbin, hsum⟩ ↦ ?_, fun ⟨cut, h⟩ ↦ h ▸ isSlicingFeasible_oneHotSlicing cut⟩
  have hnn : ∀ k l, 0 ≤ a k l := fun k l ↦ by rcases hbin k l with h0 | h1 <;> linarith
  have hex : ∀ k, ∃ l₀ : Fin L, a k l₀ = 1 := fun k ↦ by
    by_contra hnone; push Not at hnone
    have hs := hsum k; simp [fun l ↦ (hbin k l).resolve_right (hnone l)] at hs
  choose cut hcut using hex
  refine ⟨cut, funext fun k ↦ funext fun l ↦ ?_⟩
  by_cases hl : l = cut k
  · subst hl; simp [hcut k]
  · simp only [oneHotSlicing_apply, hl, ↓reduceIte]
    refine (hbin k l).resolve_right fun h1 ↦ ?_
    have hpair : ∑ j ∈ ({l, cut k} : Finset (Fin L)), a k j ≤ ∑ j, a k j :=
      Finset.sum_le_univ_sum_of_nonneg (hnn k)
    rw [Finset.sum_pair hl] at hpair; linarith [hcut k, hsum k]

/-- Bandwidth allocation constraint (`C₂` in `(P1)`, `C₁` in `(P3)`):
positive bandwidths summing to `bTot`. -/
def IsBandwidthFeasible {K : ℕ} (bTot : ℝ) (B : Fin K → ℝ) : Prop :=
  (∀ k, 0 < B k) ∧ ∑ k, B k = bTot
theorem isBandwidthFeasible_def {K : ℕ} (bTot : ℝ) (B : Fin K → ℝ) :
    IsBandwidthFeasible bTot B = ((∀ k, 0 < B k) ∧ ∑ k, B k = bTot) := by rfl
@[simp, grind =] theorem isBandwidthFeasible_iff {K : ℕ} (bTot : ℝ) (B : Fin K → ℝ) :
    IsBandwidthFeasible bTot B ↔ (∀ k, 0 < B k) ∧ ∑ k, B k = bTot := by rfl

end SlicingAndBandwidth

end Papers.arxiv_2412_14272
