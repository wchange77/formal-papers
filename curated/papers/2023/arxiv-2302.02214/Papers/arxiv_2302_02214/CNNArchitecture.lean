module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Gruber, Johannes Schwab, Sebastien
   Court, Elke Gizewski, Markus Haltmeier, "Variational multichannel multiclass segmentation
   using unsupervised lifting with CNNs", arXiv:2302.02214 (v2),
   https://arxiv.org/abs/2302.02214. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Unsupervised Decomposition-Reconstruction CNN Architecture and Domain Embedding

Formalization of the unsupervised convolutional neural network (CNN) lifting and reconstruction
architecture (`\mathbf{\Psi}^\theta` and `\tilde{\boldsymbol{\Psi}}^\eta`), the planar
rectangular image domain `\Omega = (0, H) \times (0, W) \subset \mathbb{R}^2`, and the
piecewise-constant embedding of discrete two-dimensional feature maps into `L^\infty(\Omega)`
from Gruber, Schwab, Court, Gizewski, and Haltmeier ("Variational multichannel multiclass
segmentation using unsupervised lifting with CNNs", `arXiv:2302.02214v2`).

## Main declarations

- **Convolutional building blocks (`ConvBlock2D`)**:
  `ConvBlock2D`, `ConvBlock2D.eval`, `ConvBlock2D.paramCount`, `ConvBlock2D.continuous_eval`,
  `ConvBlock2D.contDiff_eval`.
- **Decomposition and reconstruction CNNs**:
  `DecompositionCNN`, `DecompositionCNN.extractFeatureMaps`, `DecompositionCNN.summedMaps`,
  `DecompositionCNN.paramCount`, `DecompositionCNN.continuous_extractFeatureMaps`,
  `DecompositionCNN.contDiff_extractFeatureMaps`, `ReconstructionCNN`, `SegmentationCNN`,
  `SegmentationCNN.reconstruct`, `SegmentationCNN.paramCount`, `paperSegmentationCNN`,
  `paperThreeClassCNN`, `paramCount_paperSegmentationCNN`, `paramCount_paperThreeClassCNN`.
- **Rectangular 2D image domain and `L^\infty(\Omega)` embedding**:
  `rectDomain2D`, `isBounded_rectDomain2D`, `volume_rectDomain2D`, `volume_rectDomain2D_ne_top`,
  `volume_rectDomain2D_pos`, `gridToEuclideanFun`, `gridToEuclideanFun_pixel`,
  `measurable_gridToEuclideanFun`, `memLp_top_gridToEuclideanFun`, `gridToLpInf`,
  `gridToLpInf_nonneg`, `gridToLpInf_le_one`, `gridToLpInf_injective`, `cnnToFeatureMaps`,
  `cnnToFeatureMaps_eq_iff`, `SegmentationCNN.featureMaps`.
- **Concrete non-vacuity witness**:
  `exists_paperThreeClassCNN_witness_3x3` exhibiting a `paperThreeClassCNN` with
  `NeuralNetwork.relu` activations on `3 × 3` images producing non-zero, pairwise orthogonal
  feature maps and exact input reconstruction.

## Source correspondence

Formalizes the CNN decomposition-reconstruction architecture (`\mathbf{\Psi}^\theta` and
`\tilde{\boldsymbol{\Psi}}^\eta`), the 32-channel `3 × 3` four-block network configuration, and
the `L^\infty(\Omega)` feature-map space on `\Omega = (0, H) \times (0, W)` from Section 2
(`arXiv:2302.02214v2`).
-/

@[expose] public section

namespace NeuralNetwork

/-- Output spatial dimension of a valid 1D convolution of length `inDim` with kernel size `k`. -/
def validOutDim (inDim k : ℕ) : ℕ :=
  inDim + 1 - k

/-- Total zero-padding needed along one spatial axis to preserve dimension under kernel size `k`. -/
def samePadTotal (k : ℕ) : ℕ :=
  k - 1

/-- Unfolding lemma for `samePadTotal`. -/
lemma samePadTotal_def (k : ℕ) : samePadTotal k = k - 1 :=
  rfl

/-- Leading zero-padding for same-padded convolution with kernel size `k`. -/
def samePadBefore (k : ℕ) : ℕ :=
  (k - 1) / 2

/-- For an odd kernel size `2 * m + 1`, the leading same-padding is `m`. -/
theorem samePadBefore_two_mul_add_one (m : ℕ) : samePadBefore (2 * m + 1) = m := by
  dsimp [samePadBefore]
  omega

/-- Valid convolution after adding `samePadTotal k` preserves spatial dimension when `1 ≤ k`. -/
theorem validOutDim_samePad {inDim k : ℕ} (hk : 1 ≤ k) :
    validOutDim (inDim + samePadTotal k) k = inDim := by
  dsimp [validOutDim, samePadTotal]
  omega

/-- Zero-pad a 2D multichannel feature map `x` with offsets `(padTop, padLeft)` into shape
`outH × outW × ch`. -/
def zeroPad2D (padTop padLeft outH outW : ℕ) {inH inW ch : ℕ}
    (x : Fin inH → Fin inW → Fin ch → ℝ) :
    Fin outH → Fin outW → Fin ch → ℝ :=
  fun r s c ↦
    if h : padTop ≤ r.1 ∧ r.1 - padTop < inH ∧ padLeft ≤ s.1 ∧ s.1 - padLeft < inW then
      x ⟨r.1 - padTop, h.2.1⟩ ⟨s.1 - padLeft, h.2.2.2⟩ c
    else 0

/-- Entrywise unfolding lemma for `zeroPad2D`. -/
lemma zeroPad2D_apply (padTop padLeft outH outW : ℕ) {inH inW ch : ℕ}
    (x : Fin inH → Fin inW → Fin ch → ℝ) (r : Fin outH) (s : Fin outW) (c : Fin ch) :
    zeroPad2D padTop padLeft outH outW x r s c =
      if h : padTop ≤ r.1 ∧ r.1 - padTop < inH ∧ padLeft ≤ s.1 ∧ s.1 - padLeft < inW then
        x ⟨r.1 - padTop, h.2.1⟩ ⟨s.1 - padLeft, h.2.2.2⟩ c
      else 0 :=
  rfl

/-- Interior evaluation formula for `zeroPad2D`. -/
lemma zeroPad2D_of_mem {padTop padLeft outH outW inH inW ch : ℕ}
    (x : Fin inH → Fin inW → Fin ch → ℝ) {r : Fin outH} {s : Fin outW}
    (hr1 : padTop ≤ r.1) (hr2 : r.1 - padTop < inH)
    (hs1 : padLeft ≤ s.1) (hs2 : s.1 - padLeft < inW) (c : Fin ch) :
    zeroPad2D padTop padLeft outH outW x r s c =
      x ⟨r.1 - padTop, hr2⟩ ⟨s.1 - padLeft, hs2⟩ c := by
  simp [zeroPad2D, hr1, hr2, hs1, hs2]

/-- Continuity of `zeroPad2D` in the input feature map. -/
theorem continuous_zeroPad2D (padTop padLeft outH outW inH inW ch : ℕ) :
    Continuous (zeroPad2D padTop padLeft outH outW (inH := inH) (inW := inW) (ch := ch)) := by
  refine continuous_pi fun r ↦ continuous_pi fun s ↦ continuous_pi fun c ↦ ?_
  by_cases h : padTop ≤ r.1 ∧ r.1 - padTop < inH ∧ padLeft ≤ s.1 ∧ s.1 - padLeft < inW
  · simp only [zeroPad2D_apply, h]
    exact (continuous_apply c).comp
      ((continuous_apply (⟨s.1 - padLeft, h.2.2.2⟩ : Fin inW)).comp
        (continuous_apply (⟨r.1 - padTop, h.2.1⟩ : Fin inH)))
  · simp only [zeroPad2D_apply, h, ↓reduceDIte]
    exact continuous_const

/-- Smoothness (`ContDiff ℝ n`) of `zeroPad2D` in the input feature map. -/
theorem contDiff_zeroPad2D (padTop padLeft outH outW inH inW ch : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (zeroPad2D padTop padLeft outH outW (inH := inH) (inW := inW) (ch := ch)) := by
  refine contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun s ↦ contDiff_pi.mpr fun c ↦ ?_
  by_cases h : padTop ≤ r.1 ∧ r.1 - padTop < inH ∧ padLeft ≤ s.1 ∧ s.1 - padLeft < inW
  · simp only [zeroPad2D_apply, h]
    exact (contDiff_apply ℝ _ c).comp
      ((contDiff_apply ℝ _ (⟨s.1 - padLeft, h.2.2.2⟩ : Fin inW)).comp
        (contDiff_apply ℝ _ (⟨r.1 - padTop, h.2.1⟩ : Fin inH)))
  · simp only [zeroPad2D_apply, h, ↓reduceDIte]
    exact contDiff_const

/-- Sum across all channels of a 2D feature map into a single-channel 2D feature map. -/
def sumChannels2D {H W ch : ℕ} (x : Fin H → Fin W → Fin ch → ℝ) :
    Fin H → Fin W → Fin 1 → ℝ :=
  fun r s _ ↦ ∑ k : Fin ch, x r s k

/-- A two-dimensional multichannel convolutional layer with filter kernel and per-channel bias. -/
@[ext]
structure Conv2DLayer (inCh outCh kH kW : ℕ) where
  /-- Convolutional filter kernel indexed by `(outChannel, kRow, kCol, inChannel)`. -/
  kernel : Fin outCh → Fin kH → Fin kW → Fin inCh → ℝ
  /-- Per-output-channel additive bias. -/
  bias : Fin outCh → ℝ

namespace Conv2DLayer

/-- Total scalar parameter count of a `Conv2DLayer`. -/
def paramCount {inCh outCh kH kW : ℕ} (_L : Conv2DLayer inCh outCh kH kW) : ℕ :=
  outCh * (kH * kW * inCh + 1)

/-- Valid-padded 2D convolution evaluation of `L` on `x`. -/
def validEval {inCh outCh kH kW inH inW : ℕ} (L : Conv2DLayer inCh outCh kH kW)
    (x : Fin inH → Fin inW → Fin inCh → ℝ) :
    Fin (validOutDim inH kH) → Fin (validOutDim inW kW) → Fin outCh → ℝ :=
  fun r s c ↦
    (∑ kh : Fin kH, ∑ kw : Fin kW, ∑ i : Fin inCh,
      L.kernel c kh kw i *
        x ⟨r.1 + kh.1, by have := r.2; have := kh.2; dsimp [validOutDim] at *; omega⟩
          ⟨s.1 + kw.1, by have := s.2; have := kw.2; dsimp [validOutDim] at *; omega⟩ i) +
      L.bias c

/-- Entrywise formula for `Conv2DLayer.validEval`. -/
lemma validEval_apply {inCh outCh kH kW inH inW : ℕ} (L : Conv2DLayer inCh outCh kH kW)
    (x : Fin inH → Fin inW → Fin inCh → ℝ)
    (r : Fin (validOutDim inH kH)) (s : Fin (validOutDim inW kW)) (c : Fin outCh) :
    L.validEval x r s c =
      (∑ kh : Fin kH, ∑ kw : Fin kW, ∑ i : Fin inCh,
        L.kernel c kh kw i *
          x ⟨r.1 + kh.1, by have := r.2; have := kh.2; dsimp [validOutDim] at *; omega⟩
            ⟨s.1 + kw.1, by have := s.2; have := kw.2; dsimp [validOutDim] at *; omega⟩ i) +
        L.bias c :=
  rfl

/-- Same-padded 2D convolution evaluation of `L` on `x`. -/
def sameEval {inCh outCh kH kW inH inW : ℕ} (L : Conv2DLayer inCh outCh kH kW)
    (x : Fin inH → Fin inW → Fin inCh → ℝ) :
    Fin (validOutDim (inH + samePadTotal kH) kH) →
    Fin (validOutDim (inW + samePadTotal kW) kW) → Fin outCh → ℝ :=
  L.validEval (zeroPad2D (samePadBefore kH) (samePadBefore kW)
    (inH + samePadTotal kH) (inW + samePadTotal kW) x)

/-- Entrywise formula for `Conv2DLayer.sameEval`. -/
lemma sameEval_apply {inCh outCh kH kW inH inW : ℕ} (L : Conv2DLayer inCh outCh kH kW)
    (x : Fin inH → Fin inW → Fin inCh → ℝ)
    (r : Fin (validOutDim (inH + samePadTotal kH) kH))
    (s : Fin (validOutDim (inW + samePadTotal kW) kW)) (c : Fin outCh) :
    L.sameEval x r s c =
      L.validEval (zeroPad2D (samePadBefore kH) (samePadBefore kW)
        (inH + samePadTotal kH) (inW + samePadTotal kW) x) r s c :=
  rfl

/-- Same-padded 2D convolution followed by entrywise scalar activation `act`. -/
def sameEvalAct {inCh outCh kH kW inH inW : ℕ} (L : Conv2DLayer inCh outCh kH kW)
    (act : ℝ → ℝ) (x : Fin inH → Fin inW → Fin inCh → ℝ) :
    Fin (validOutDim (inH + samePadTotal kH) kH) →
    Fin (validOutDim (inW + samePadTotal kW) kW) → Fin outCh → ℝ :=
  fun r s c ↦ act (L.sameEval x r s c)

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have hadd : Continuous (fun x ↦ f a x + ∑ i ∈ t, f i x) :=
      (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using hadd

/-- Continuity of `Conv2DLayer.validEval`. -/
theorem continuous_validEval {inCh outCh kH kW inH inW : ℕ} (L : Conv2DLayer inCh outCh kH kW) :
    Continuous (L.validEval (inH := inH) (inW := inW)) := by
  refine continuous_pi fun r ↦ continuous_pi fun s ↦ continuous_pi fun c ↦ ?_
  refine (continuous_finset_sum_real _ _ fun kh _ ↦ continuous_finset_sum_real _ _ fun kw _ ↦
    continuous_finset_sum_real _ _ fun i _ ↦ ?_).add continuous_const
  have hr : r.1 + kh.1 < inH := by have := r.2; have := kh.2; dsimp [validOutDim] at *; omega
  have hs : s.1 + kw.1 < inW := by have := s.2; have := kw.2; dsimp [validOutDim] at *; omega
  exact continuous_const.mul ((continuous_apply i).comp
    ((continuous_apply (⟨s.1 + kw.1, hs⟩ : Fin inW)).comp
      (continuous_apply (⟨r.1 + kh.1, hr⟩ : Fin inH))))

/-- Smoothness (`ContDiff ℝ n`) of `Conv2DLayer.validEval`. -/
theorem contDiff_validEval {inCh outCh kH kW inH inW : ℕ} (L : Conv2DLayer inCh outCh kH kW)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (L.validEval (inH := inH) (inW := inW)) := by
  refine contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun s ↦ contDiff_pi.mpr fun c ↦ ?_
  refine (ContDiff.sum fun kh _ ↦ ContDiff.sum fun kw _ ↦ ContDiff.sum fun i _ ↦ ?_).add
    contDiff_const
  have hr : r.1 + kh.1 < inH := by have := r.2; have := kh.2; dsimp [validOutDim] at *; omega
  have hs : s.1 + kw.1 < inW := by have := s.2; have := kw.2; dsimp [validOutDim] at *; omega
  exact contDiff_const.mul ((contDiff_apply ℝ _ i).comp
    ((contDiff_apply ℝ _ (⟨s.1 + kw.1, hs⟩ : Fin inW)).comp
      (contDiff_apply ℝ _ (⟨r.1 + kh.1, hr⟩ : Fin inH))))

/-- Continuity of `Conv2DLayer.sameEvalAct` when `act` is continuous. -/
theorem continuous_sameEvalAct {inCh outCh kH kW inH inW : ℕ} (L : Conv2DLayer inCh outCh kH kW)
    {act : ℝ → ℝ} (hact : Continuous act) :
    Continuous (L.sameEvalAct act (inH := inH) (inW := inW)) := by
  have hsame : Continuous (L.sameEval (inH := inH) (inW := inW)) :=
    L.continuous_validEval.comp (continuous_zeroPad2D _ _ _ _ _ _ _)
  exact continuous_pi fun r ↦ continuous_pi fun s ↦ continuous_pi fun c ↦
    hact.comp ((continuous_apply c).comp
      ((continuous_apply s).comp ((continuous_apply r).comp hsame)))

/-- Smoothness (`ContDiff ℝ n`) of `Conv2DLayer.sameEvalAct` when `act` is `ContDiff ℝ n`. -/
theorem contDiff_sameEvalAct {inCh outCh kH kW inH inW : ℕ} (L : Conv2DLayer inCh outCh kH kW)
    {n : WithTop ℕ∞} {act : ℝ → ℝ} (hact : ContDiff ℝ n act) :
    ContDiff ℝ n (L.sameEvalAct act (inH := inH) (inW := inW)) := by
  have hsame : ContDiff ℝ n (L.sameEval (inH := inH) (inW := inW)) :=
    L.contDiff_validEval.comp (contDiff_zeroPad2D _ _ _ _ _ _ _)
  exact contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun s ↦ contDiff_pi.mpr fun c ↦
    hact.comp ((contDiff_apply ℝ _ c).comp
      ((contDiff_apply ℝ _ s).comp ((contDiff_apply ℝ _ r).comp hsame)))

end Conv2DLayer

end NeuralNetwork

namespace Papers.arxiv_2302_02214

open MeasureTheory TopologicalSpace Filter Set
open scoped ENNReal NNReal Topology BigOperators

/-! ### Two-Dimensional Convolutional Blocks -/

/-- A two-dimensional convolutional block pairing a multichannel `Conv2DLayer` with a scalar
activation function applied entrywise after same-padded convolution. -/
@[ext]
structure ConvBlock2D (inCh outCh kH kW : ℕ) where
  /-- Underlying 2D convolutional filter kernel and per-channel bias. -/
  layer : NeuralNetwork.Conv2DLayer inCh outCh kH kW
  /-- Scalar activation function applied entrywise to the convolved feature map. -/
  act : ℝ → ℝ

namespace ConvBlock2D

/-- Total number of scalar parameters `outCh * (kH * kW * inCh + 1)` in a `ConvBlock2D`. -/
def paramCount {inCh outCh kH kW : ℕ} (B : ConvBlock2D inCh outCh kH kW) : ℕ :=
  B.layer.paramCount

/-- Unfolding lemma for `ConvBlock2D.paramCount`. -/
lemma paramCount_def {inCh outCh kH kW : ℕ} (B : ConvBlock2D inCh outCh kH kW) :
    B.paramCount = B.layer.paramCount :=
  rfl

/-- Explicit closed-form parameter count for `ConvBlock2D`. -/
@[simp, grind =]
theorem paramCount_eq {inCh outCh kH kW : ℕ} (B : ConvBlock2D inCh outCh kH kW) :
    B.paramCount = outCh * (kH * kW * inCh + 1) :=
  rfl

/-- Spatial-dimension-preserving evaluation of a `ConvBlock2D` via same-padding and entrywise
activation, transporting output indices along `NeuralNetwork.validOutDim_samePad` for
`1 ≤ kH` and `1 ≤ kW`. -/
def eval {inCh outCh kH kW : ℕ} (B : ConvBlock2D inCh outCh kH kW)
    (hkH : 1 ≤ kH) (hkW : 1 ≤ kW) {inH inW : ℕ}
    (x : Fin inH → Fin inW → Fin inCh → ℝ) :
    Fin inH → Fin inW → Fin outCh → ℝ :=
  fun r s c ↦
    B.layer.sameEvalAct B.act x
      (r.cast (NeuralNetwork.validOutDim_samePad hkH).symm)
      (s.cast (NeuralNetwork.validOutDim_samePad hkW).symm) c

/-- Unfolding lemma for `ConvBlock2D.eval`. -/
lemma eval_def {inCh outCh kH kW : ℕ} (B : ConvBlock2D inCh outCh kH kW)
    (hkH : 1 ≤ kH) (hkW : 1 ≤ kW) {inH inW : ℕ}
    (x : Fin inH → Fin inW → Fin inCh → ℝ) :
    B.eval hkH hkW x = fun r s c ↦
      B.layer.sameEvalAct B.act x
        (r.cast (NeuralNetwork.validOutDim_samePad hkH).symm)
        (s.cast (NeuralNetwork.validOutDim_samePad hkW).symm) c :=
  rfl

/-- Entrywise evaluation formula for `ConvBlock2D.eval`. -/
@[grind =]
lemma eval_apply {inCh outCh kH kW : ℕ} (B : ConvBlock2D inCh outCh kH kW)
    (hkH : 1 ≤ kH) (hkW : 1 ≤ kW) {inH inW : ℕ}
    (x : Fin inH → Fin inW → Fin inCh → ℝ)
    (r : Fin inH) (s : Fin inW) (c : Fin outCh) :
    B.eval hkH hkW x r s c =
      B.act (B.layer.sameEval x
        (r.cast (NeuralNetwork.validOutDim_samePad hkH).symm)
        (s.cast (NeuralNetwork.validOutDim_samePad hkW).symm) c) :=
  rfl

/-- If `B.act` is continuous, then `B.eval hkH hkW` is continuous on feature-map space. -/
theorem continuous_eval {inCh outCh kH kW : ℕ} (B : ConvBlock2D inCh outCh kH kW)
    (hkH : 1 ≤ kH) (hkW : 1 ≤ kW) {inH inW : ℕ} (hact : Continuous B.act) :
    Continuous (B.eval hkH hkW (inH := inH) (inW := inW)) := by
  refine continuous_pi fun r ↦ continuous_pi fun s ↦ continuous_pi fun c ↦ ?_
  let r' : Fin (NeuralNetwork.validOutDim (inH + NeuralNetwork.samePadTotal kH) kH) :=
    r.cast (NeuralNetwork.validOutDim_samePad hkH).symm
  let s' : Fin (NeuralNetwork.validOutDim (inW + NeuralNetwork.samePadTotal kW) kW) :=
    s.cast (NeuralNetwork.validOutDim_samePad hkW).symm
  exact (continuous_apply c).comp
    ((continuous_apply s').comp
      ((continuous_apply r').comp (B.layer.continuous_sameEvalAct hact)))

/-- If `B.act` is `ContDiff ℝ n`, then `B.eval hkH hkW` is `ContDiff ℝ n`. -/
theorem contDiff_eval {inCh outCh kH kW : ℕ} (B : ConvBlock2D inCh outCh kH kW)
    (hkH : 1 ≤ kH) (hkW : 1 ≤ kW) {inH inW : ℕ} {n : WithTop ℕ∞}
    (hact : ContDiff ℝ n B.act) :
    ContDiff ℝ n (B.eval hkH hkW (inH := inH) (inW := inW)) := by
  refine contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun s ↦ contDiff_pi.mpr fun c ↦ ?_
  let r' : Fin (NeuralNetwork.validOutDim (inH + NeuralNetwork.samePadTotal kH) kH) :=
    r.cast (NeuralNetwork.validOutDim_samePad hkH).symm
  let s' : Fin (NeuralNetwork.validOutDim (inW + NeuralNetwork.samePadTotal kW) kW) :=
    s.cast (NeuralNetwork.validOutDim_samePad hkW).symm
  exact (contDiff_apply ℝ _ c).comp
    ((contDiff_apply ℝ _ s').comp
      ((contDiff_apply ℝ _ r').comp (B.layer.contDiff_sameEvalAct hact)))

end ConvBlock2D

/-! ### Decomposition, Reconstruction, and Full Segmentation CNN Architectures -/

/-- Three-block convolutional decomposition path `\mathbf{\Psi}^\theta` mapping a single-channel
two-dimensional input image to `K` spatial feature maps through three `3 × 3` same-padded
convolutional blocks with `hiddenCh` intermediate channels. -/
@[ext]
structure DecompositionCNN (hiddenCh K : ℕ) where
  /-- First `3 × 3` convolutional block mapping `1` input channel to `hiddenCh` hidden channels. -/
  block1 : ConvBlock2D 1 hiddenCh 3 3
  /-- Second `3 × 3` convolutional block mapping `hiddenCh` channels to `hiddenCh` channels. -/
  block2 : ConvBlock2D hiddenCh hiddenCh 3 3
  /-- Third `3 × 3` convolutional block mapping `hiddenCh` hidden channels to `K` feature maps. -/
  block3 : ConvBlock2D hiddenCh K 3 3

namespace DecompositionCNN

/-- Forward evaluation of the decomposition CNN `\mathbf{\Psi}^\theta` on a single-channel
`H × W` image `f`, returning the `K`-tuple of extracted `H × W` feature maps. -/
def extractFeatureMaps {hiddenCh K H W : ℕ} (D : DecompositionCNN hiddenCh K)
    (f : Fin H → Fin W → Fin 1 → ℝ) : Fin K → Fin H → Fin W → ℝ :=
  let h1 := D.block1.eval (by decide) (by decide) f
  let h2 := D.block2.eval (by decide) (by decide) h1
  let h3 := D.block3.eval (by decide) (by decide) h2
  fun k r s ↦ h3 r s k

/-- Unfolding lemma for `DecompositionCNN.extractFeatureMaps`. -/
lemma extractFeatureMaps_def {hiddenCh K H W : ℕ} (D : DecompositionCNN hiddenCh K)
    (f : Fin H → Fin W → Fin 1 → ℝ) :
    D.extractFeatureMaps f =
      fun k r s ↦
        (D.block3.eval (by decide) (by decide)
          (D.block2.eval (by decide) (by decide)
            (D.block1.eval (by decide) (by decide) f))) r s k :=
  rfl

/-- Pixelwise formula for `DecompositionCNN.extractFeatureMaps`. -/
@[grind =]
lemma extractFeatureMaps_apply {hiddenCh K H W : ℕ} (D : DecompositionCNN hiddenCh K)
    (f : Fin H → Fin W → Fin 1 → ℝ) (k : Fin K) (r : Fin H) (s : Fin W) :
    D.extractFeatureMaps f k r s =
      (D.block3.eval (by decide) (by decide)
        (D.block2.eval (by decide) (by decide)
          (D.block1.eval (by decide) (by decide) f))) r s k :=
  rfl

/-- Channel-wise sum `\sum_{k=1}^K \boldsymbol{\Psi}_k^\theta(f)` of the extracted feature maps,
packed as a single-channel `H × W × 1` tensor for the reconstruction block. -/
def summedMaps {hiddenCh K H W : ℕ} (D : DecompositionCNN hiddenCh K)
    (f : Fin H → Fin W → Fin 1 → ℝ) : Fin H → Fin W → Fin 1 → ℝ :=
  fun r s _ ↦ ∑ k : Fin K, D.extractFeatureMaps f k r s

/-- Unfolding lemma for `DecompositionCNN.summedMaps`. -/
lemma summedMaps_def {hiddenCh K H W : ℕ} (D : DecompositionCNN hiddenCh K)
    (f : Fin H → Fin W → Fin 1 → ℝ) :
    D.summedMaps f = fun r s _ ↦ ∑ k : Fin K, D.extractFeatureMaps f k r s :=
  rfl

/-- Entrywise evaluation of `DecompositionCNN.summedMaps`. -/
@[simp, grind =]
lemma summedMaps_apply {hiddenCh K H W : ℕ} (D : DecompositionCNN hiddenCh K)
    (f : Fin H → Fin W → Fin 1 → ℝ) (r : Fin H) (s : Fin W) (c : Fin 1) :
    D.summedMaps f r s c = ∑ k : Fin K, D.extractFeatureMaps f k r s :=
  rfl

/-- `DecompositionCNN.summedMaps` agrees with `NeuralNetwork.sumChannels2D` applied to the
`K`-channel output of `block3`. -/
lemma summedMaps_eq_sumChannels2D {hiddenCh K H W : ℕ} (D : DecompositionCNN hiddenCh K)
    (f : Fin H → Fin W → Fin 1 → ℝ) :
    D.summedMaps f =
      NeuralNetwork.sumChannels2D
        (D.block3.eval (by decide) (by decide)
          (D.block2.eval (by decide) (by decide)
            (D.block1.eval (by decide) (by decide) f))) :=
  rfl

/-- Total number of scalar parameters in `DecompositionCNN`. -/
def paramCount {hiddenCh K : ℕ} (D : DecompositionCNN hiddenCh K) : ℕ :=
  D.block1.paramCount + D.block2.paramCount + D.block3.paramCount

/-- Unfolding lemma for `DecompositionCNN.paramCount`. -/
lemma paramCount_def {hiddenCh K : ℕ} (D : DecompositionCNN hiddenCh K) :
    D.paramCount = D.block1.paramCount + D.block2.paramCount + D.block3.paramCount :=
  rfl

/-- Closed-form parameter count for `DecompositionCNN`. -/
@[simp, grind =]
theorem paramCount_eq {hiddenCh K : ℕ} (D : DecompositionCNN hiddenCh K) :
    D.paramCount =
      hiddenCh * (3 * 3 * 1 + 1) +
      hiddenCh * (3 * 3 * hiddenCh + 1) +
      K * (3 * 3 * hiddenCh + 1) :=
  rfl

/-- Continuity of `DecompositionCNN.extractFeatureMaps` when all three block activations are
continuous. -/
theorem continuous_extractFeatureMaps {hiddenCh K H W : ℕ} (D : DecompositionCNN hiddenCh K)
    (h1 : Continuous D.block1.act) (h2 : Continuous D.block2.act)
    (h3 : Continuous D.block3.act) :
    Continuous (D.extractFeatureMaps (H := H) (W := W)) := by
  refine continuous_pi fun k ↦ continuous_pi fun r ↦ continuous_pi fun s ↦ ?_
  change Continuous fun f : Fin H → Fin W → Fin 1 → ℝ ↦
    (D.block3.eval (by decide) (by decide)
      (D.block2.eval (by decide) (by decide)
        (D.block1.eval (by decide) (by decide) f))) r s k
  have hcomp : Continuous fun f : Fin H → Fin W → Fin 1 → ℝ ↦
      D.block3.eval (by decide) (by decide)
        (D.block2.eval (by decide) (by decide)
          (D.block1.eval (by decide) (by decide) f)) :=
    (D.block3.continuous_eval (by decide) (by decide) h3).comp
      ((D.block2.continuous_eval (by decide) (by decide) h2).comp
        (D.block1.continuous_eval (by decide) (by decide) h1))
  exact (continuous_apply k).comp ((continuous_apply s).comp ((continuous_apply r).comp hcomp))

/-- `ContDiff ℝ n` smoothness of `DecompositionCNN.extractFeatureMaps` when all three block
activations are `ContDiff ℝ n`. -/
theorem contDiff_extractFeatureMaps {hiddenCh K H W : ℕ} (D : DecompositionCNN hiddenCh K)
    {n : WithTop ℕ∞} (h1 : ContDiff ℝ n D.block1.act) (h2 : ContDiff ℝ n D.block2.act)
    (h3 : ContDiff ℝ n D.block3.act) :
    ContDiff ℝ n (D.extractFeatureMaps (H := H) (W := W)) := by
  refine contDiff_pi.mpr fun k ↦ contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun s ↦ ?_
  change ContDiff ℝ n fun f : Fin H → Fin W → Fin 1 → ℝ ↦
    (D.block3.eval (by decide) (by decide)
      (D.block2.eval (by decide) (by decide)
        (D.block1.eval (by decide) (by decide) f))) r s k
  have hcomp : ContDiff ℝ n fun f : Fin H → Fin W → Fin 1 → ℝ ↦
      D.block3.eval (by decide) (by decide)
        (D.block2.eval (by decide) (by decide)
          (D.block1.eval (by decide) (by decide) f)) :=
    (D.block3.contDiff_eval (by decide) (by decide) h3).comp
      ((D.block2.contDiff_eval (by decide) (by decide) h2).comp
        (D.block1.contDiff_eval (by decide) (by decide) h1))
  exact (contDiff_apply ℝ _ k).comp
    ((contDiff_apply ℝ _ s).comp ((contDiff_apply ℝ _ r).comp hcomp))

/-- Continuity of `DecompositionCNN.summedMaps` when all three block activations are
continuous. -/
theorem continuous_summedMaps {hiddenCh K H W : ℕ} (D : DecompositionCNN hiddenCh K)
    (h1 : Continuous D.block1.act) (h2 : Continuous D.block2.act)
    (h3 : Continuous D.block3.act) :
    Continuous (D.summedMaps (H := H) (W := W)) := by
  have hex := D.continuous_extractFeatureMaps (H := H) (W := W) h1 h2 h3
  refine continuous_pi fun r ↦ continuous_pi fun s ↦ continuous_pi fun _ ↦ ?_
  have hterm : ∀ k : Fin K,
      Continuous fun f : Fin H → Fin W → Fin 1 → ℝ ↦ D.extractFeatureMaps f k r s :=
    fun k ↦ (continuous_apply s).comp ((continuous_apply r).comp ((continuous_apply k).comp hex))
  change Continuous fun f : Fin H → Fin W → Fin 1 → ℝ ↦
    ∑ k : Fin K, D.extractFeatureMaps f k r s
  refine Finset.induction_on (Finset.univ : Finset (Fin K)) ?_ ?_
  · simpa using continuous_const
  · intro k t hk ih
    have hadd : Continuous fun f : Fin H → Fin W → Fin 1 → ℝ ↦
        D.extractFeatureMaps f k r s + ∑ j ∈ t, D.extractFeatureMaps f j r s :=
      (hterm k).add ih
    simpa [Finset.sum_insert hk] using hadd

/-- `ContDiff ℝ n` smoothness of `DecompositionCNN.summedMaps` when all three block activations
are `ContDiff ℝ n`. -/
theorem contDiff_summedMaps {hiddenCh K H W : ℕ} (D : DecompositionCNN hiddenCh K)
    {n : WithTop ℕ∞} (h1 : ContDiff ℝ n D.block1.act) (h2 : ContDiff ℝ n D.block2.act)
    (h3 : ContDiff ℝ n D.block3.act) :
    ContDiff ℝ n (D.summedMaps (H := H) (W := W)) := by
  have hex := D.contDiff_extractFeatureMaps (H := H) (W := W) h1 h2 h3
  refine contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun s ↦ contDiff_pi.mpr fun _ ↦ ?_
  exact ContDiff.sum fun k _ ↦
    (contDiff_apply ℝ _ s).comp ((contDiff_apply ℝ _ r).comp ((contDiff_apply ℝ _ k).comp hex))

end DecompositionCNN

/-- Single-block `3 × 3` convolutional reconstruction network `\tilde{\boldsymbol{\Psi}}^\eta`
mapping the summed single-channel feature map back to a single-channel image. -/
abbrev ReconstructionCNN : Type :=
  ConvBlock2D 1 1 3 3

/-- Full unsupervised decomposition-reconstruction CNN combining the three-block decomposition
path `\mathbf{\Psi}^\theta` with the single-block reconstruction path
`\tilde{\boldsymbol{\Psi}}^\eta`. -/
@[ext]
structure SegmentationCNN (hiddenCh K : ℕ) where
  /-- Three-block convolutional decomposition path `\mathbf{\Psi}^\theta`. -/
  decomp : DecompositionCNN hiddenCh K
  /-- Single-block convolutional reconstruction path `\tilde{\boldsymbol{\Psi}}^\eta`. -/
  recon : ReconstructionCNN

namespace SegmentationCNN

/-- Reconstruct a single-channel `H × W` image by summing the `K` feature maps produced by
`S.decomp` and applying the reconstruction convolutional block `S.recon`. -/
def reconstruct {hiddenCh K H W : ℕ} (S : SegmentationCNN hiddenCh K)
    (f : Fin H → Fin W → Fin 1 → ℝ) : Fin H → Fin W → Fin 1 → ℝ :=
  S.recon.eval (by decide) (by decide) (S.decomp.summedMaps f)

/-- Unfolding lemma for `SegmentationCNN.reconstruct`. -/
lemma reconstruct_def {hiddenCh K H W : ℕ} (S : SegmentationCNN hiddenCh K)
    (f : Fin H → Fin W → Fin 1 → ℝ) :
    S.reconstruct f = S.recon.eval (by decide) (by decide) (S.decomp.summedMaps f) :=
  rfl

/-- Total number of scalar parameters in `SegmentationCNN` across all four convolutional
blocks. -/
def paramCount {hiddenCh K : ℕ} (S : SegmentationCNN hiddenCh K) : ℕ :=
  S.decomp.paramCount + S.recon.paramCount

/-- Unfolding lemma for `SegmentationCNN.paramCount`. -/
lemma paramCount_def {hiddenCh K : ℕ} (S : SegmentationCNN hiddenCh K) :
    S.paramCount = S.decomp.paramCount + S.recon.paramCount :=
  rfl

/-- Explicit closed-form parameter count for `SegmentationCNN`. -/
@[simp, grind =]
theorem paramCount_eq {hiddenCh K : ℕ} (S : SegmentationCNN hiddenCh K) :
    S.paramCount =
      hiddenCh * (3 * 3 * 1 + 1) +
      hiddenCh * (3 * 3 * hiddenCh + 1) +
      K * (3 * 3 * hiddenCh + 1) +
      1 * (3 * 3 * 1 + 1) :=
  rfl

/-- Continuity of `SegmentationCNN.reconstruct` when all four block activations are
continuous. -/
theorem continuous_reconstruct {hiddenCh K H W : ℕ} (S : SegmentationCNN hiddenCh K)
    (h1 : Continuous S.decomp.block1.act) (h2 : Continuous S.decomp.block2.act)
    (h3 : Continuous S.decomp.block3.act) (h4 : Continuous S.recon.act) :
    Continuous (S.reconstruct (H := H) (W := W)) := by
  change Continuous fun f ↦ S.recon.eval (by decide) (by decide) (S.decomp.summedMaps f)
  exact (S.recon.continuous_eval (by decide) (by decide) h4).comp
    (S.decomp.continuous_summedMaps h1 h2 h3)

/-- `ContDiff ℝ n` smoothness of `SegmentationCNN.reconstruct` when all four block activations
are `ContDiff ℝ n`. -/
theorem contDiff_reconstruct {hiddenCh K H W : ℕ} (S : SegmentationCNN hiddenCh K)
    {n : WithTop ℕ∞} (h1 : ContDiff ℝ n S.decomp.block1.act)
    (h2 : ContDiff ℝ n S.decomp.block2.act) (h3 : ContDiff ℝ n S.decomp.block3.act)
    (h4 : ContDiff ℝ n S.recon.act) :
    ContDiff ℝ n (S.reconstruct (H := H) (W := W)) := by
  change ContDiff ℝ n fun f ↦ S.recon.eval (by decide) (by decide) (S.decomp.summedMaps f)
  exact (S.recon.contDiff_eval (by decide) (by decide) h4).comp
    (S.decomp.contDiff_summedMaps h1 h2 h3)

end SegmentationCNN

/-- Four-block `K`-class segmentation CNN architecture with `32` hidden channels and `3 × 3`
convolutional kernels in every block. -/
abbrev paperSegmentationCNN (K : ℕ) : Type :=
  SegmentationCNN 32 K

/-- Three-class (`K = 3`) segmentation CNN architecture with `32` hidden channels and `3 × 3`
convolutional kernels in every block. -/
abbrev paperThreeClassCNN : Type :=
  SegmentationCNN 32 3

/-- Exact scalar parameter count `289 * K + 9578` of `paperSegmentationCNN K`. -/
@[grind =]
theorem paramCount_paperSegmentationCNN (K : ℕ) (S : paperSegmentationCNN K) :
    S.paramCount = 289 * K + 9578 := by
  rw [SegmentationCNN.paramCount_eq]
  ring

/-- Exact scalar parameter count `10445` of `paperThreeClassCNN`. -/
@[grind =]
theorem paramCount_paperThreeClassCNN (S : paperThreeClassCNN) :
    S.paramCount = 10445 := by
  simp [SegmentationCNN.paramCount_eq]

/-! ### Rectangular Planar Image Domain `(0, H) × (0, W)` -/

/-- Open rectangular two-dimensional image domain
`\Omega = (0, H) \times (0, W) \subset \mathbb{R}^2` for an `H × W` image. -/
def rectDomain2D (H W : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < H ∧ 0 < x 1 ∧ x 1 < W}
  is_open' := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    exact (isOpen_Ioi.preimage h0).and ((isOpen_Iio.preimage h0).and
      ((isOpen_Ioi.preimage h1).and (isOpen_Iio.preimage h1)))

/-- Membership characterization for `rectDomain2D H W`. -/
@[grind =]
theorem mem_rectDomain2D_iff (H W : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2))) ↔
      0 < x 0 ∧ x 0 < H ∧ 0 < x 1 ∧ x 1 < W :=
  Iff.rfl

/-- Every point of `rectDomain2D H W` has Euclidean norm at most `(H : ℝ) + W`. -/
theorem norm_le_of_mem_rectDomain2D {H W : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2)))) :
    ‖x‖ ≤ (H : ℝ) + W := by
  rcases (mem_rectDomain2D_iff H W x).mp hx with ⟨hx0_pos, hx0_lt, hx1_pos, hx1_lt⟩
  have hnorm_sq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hsum_sq : ‖x‖ ^ 2 ≤ ((H : ℝ) + W) ^ 2 := by
    rw [hnorm_sq]
    have h0 : (x 0) ^ 2 ≤ (H : ℝ) ^ 2 := by nlinarith
    have h1 : (x 1) ^ 2 ≤ (W : ℝ) ^ 2 := by nlinarith
    have hHW : 0 ≤ (H : ℝ) * W := by positivity
    nlinarith
  exact le_of_sq_le_sq hsum_sq (by positivity)

/-- The rectangular image domain `rectDomain2D H W` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_rectDomain2D (H W : ℕ) :
    Bornology.IsBounded (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (Metric.isBounded_closedBall
    (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := (H : ℝ) + W)).subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_mem_rectDomain2D hx

/-- Exact two-dimensional Lebesgue measure of `rectDomain2D H W`:
`ENNReal.ofReal H * ENNReal.ofReal W`. -/
theorem volume_rectDomain2D (H W : ℕ) :
    volume (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal H * ENNReal.ofReal W := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  let box : Set (Fin 2 → ℝ) :=
    Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Set.Ioo (0 : ℝ) H else Set.Ioo (0 : ℝ) W
  have hbox_meas : MeasurableSet box :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Ioo
  have hpre : (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2))) =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' box := by
    ext x
    simp only [mem_rectDomain2D_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Fin.forall_fin_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      Set.mem_Ioo, box]
    tauto
  rw [hpre, hmp.measure_preimage hbox_meas.nullMeasurableSet]
  have hvol : (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ : Fin 2 ↦ volume) := rfl
  rw [hvol, Measure.pi_pi, Fin.prod_univ_two]
  simp [Real.volume_Ioo]

/-- The rectangular image domain `rectDomain2D H W` has finite Lebesgue volume. -/
theorem volume_rectDomain2D_ne_top (H W : ℕ) :
    volume (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := by
  rw [volume_rectDomain2D]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- Whenever `0 < H` and `0 < W`, `rectDomain2D H W` has strictly positive Lebesgue volume. -/
theorem volume_rectDomain2D_pos {H W : ℕ} (hH : 0 < H) (hW : 0 < W) :
    0 < volume (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [volume_rectDomain2D]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr hH)).ne'
    (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr hW)).ne'

/-! ### Embedding Discrete 2D Feature Maps into `L^\infty(\Omega)` -/

/-- Piecewise-constant extension of a discrete `H × W` grid map `g : Fin H → Fin W → ℝ` to
`EuclideanSpace ℝ (Fin 2)`, assigning `g i j` on each pixel cell `[i, i + 1) × [j, j + 1)`
and `0` outside `[0, H) × [0, W)`. -/
noncomputable def gridToEuclideanFun {H W : ℕ} (g : Fin H → Fin W → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin H, ∑ j : Fin W,
    if (i : ℝ) ≤ x 0 ∧ x 0 < (i + 1 : ℝ) ∧ (j : ℝ) ≤ x 1 ∧ x 1 < (j + 1 : ℝ)
    then g i j else 0

/-- Unfolding lemma for `gridToEuclideanFun`. -/
lemma gridToEuclideanFun_def {H W : ℕ} (g : Fin H → Fin W → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gridToEuclideanFun g x =
      ∑ i : Fin H, ∑ j : Fin W,
        if (i : ℝ) ≤ x 0 ∧ x 0 < (i + 1 : ℝ) ∧ (j : ℝ) ≤ x 1 ∧ x 1 < (j + 1 : ℝ)
        then g i j else 0 :=
  rfl

/-- On pixel cell `[i, i + 1) × [j, j + 1)`, `gridToEuclideanFun g` evaluates to `g i j`. -/
theorem gridToEuclideanFun_pixel {H W : ℕ} (g : Fin H → Fin W → ℝ)
    {i : Fin H} {j : Fin W} {x : EuclideanSpace ℝ (Fin 2)}
    (hi0 : (i : ℝ) ≤ x 0) (hi1 : x 0 < (i + 1 : ℝ))
    (hj0 : (j : ℝ) ≤ x 1) (hj1 : x 1 < (j + 1 : ℝ)) :
    gridToEuclideanFun g x = g i j := by
  rw [gridToEuclideanFun_def]
  have hrow : ∀ i' : Fin H, i' ≠ i →
      (∑ j' : Fin W,
        if (i' : ℝ) ≤ x 0 ∧ x 0 < (i' + 1 : ℝ) ∧ (j' : ℝ) ≤ x 1 ∧ x 1 < (j' + 1 : ℝ)
        then g i' j' else 0) = 0 := by
    intro i' hii'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    rw [ite_eq_right_iff]
    intro hmem
    have hne : (i' : ℕ) ≠ i := Fin.val_ne_of_ne hii'
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (i' + 1 : ℝ) ≤ i := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hmem.2.1]
    · have hle : (i + 1 : ℝ) ≤ i' := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hmem.1]
  rw [Finset.sum_eq_single i (fun i' _ hii' ↦ hrow i' hii')
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  have hcol : ∀ j' : Fin W, j' ≠ j →
      (if (i : ℝ) ≤ x 0 ∧ x 0 < (i + 1 : ℝ) ∧ (j' : ℝ) ≤ x 1 ∧ x 1 < (j' + 1 : ℝ)
        then g i j' else 0) = 0 := by
    intro j' hjj'
    rw [ite_eq_right_iff]
    intro hmem
    have hne : (j' : ℕ) ≠ j := Fin.val_ne_of_ne hjj'
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (j' + 1 : ℝ) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hmem.2.2.2]
    · have hle : (j + 1 : ℝ) ≤ j' := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hmem.2.2.1]
  rw [Finset.sum_eq_single j (fun j' _ hjj' ↦ hcol j' hjj')
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp [hi0, hi1, hj0, hj1]

/-- Outside `[0, H) × [0, W)`, `gridToEuclideanFun g` vanishes everywhere. -/
theorem gridToEuclideanFun_outside {H W : ℕ} (g : Fin H → Fin W → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ¬ (0 ≤ x 0 ∧ x 0 < (H : ℕ) ∧ 0 ≤ x 1 ∧ x 1 < (W : ℕ))) :
    gridToEuclideanFun g x = 0 := by
  rw [gridToEuclideanFun_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [ite_eq_right_iff]
  intro hmem
  have hi_nonneg : (0 : ℝ) ≤ x 0 := le_trans (Nat.cast_nonneg _) hmem.1
  have hi_lt : x 0 < (H : ℕ) := by
    have hiH : (i + 1 : ℝ) ≤ (H : ℕ) := by exact_mod_cast i.isLt
    linarith [hmem.2.1]
  have hj_nonneg : (0 : ℝ) ≤ x 1 := le_trans (Nat.cast_nonneg _) hmem.2.2.1
  have hj_lt : x 1 < (W : ℕ) := by
    have hjW : (j + 1 : ℝ) ≤ (W : ℕ) := by exact_mod_cast j.isLt
    linarith [hmem.2.2.2]
  exact absurd ⟨hi_nonneg, hi_lt, hj_nonneg, hj_lt⟩ hx

/-- `gridToEuclideanFun g` is Borel measurable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurable_gridToEuclideanFun {H W : ℕ} (g : Fin H → Fin W → ℝ) :
    Measurable (gridToEuclideanFun g) := by
  have h0 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have h1 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  refine Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hs : MeasurableSet
      {x : EuclideanSpace ℝ (Fin 2) |
        (i : ℝ) ≤ x 0 ∧ x 0 < (i + 1 : ℝ) ∧ (j : ℝ) ≤ x 1 ∧ x 1 < (j + 1 : ℝ)} :=
    (measurableSet_Ici.preimage h0).inter
      ((measurableSet_Iio.preimage h0).inter
        ((measurableSet_Ici.preimage h1).inter (measurableSet_Iio.preimage h1)))
  exact Measurable.ite hs measurable_const measurable_const

/-- `gridToEuclideanFun g` is essentially bounded (`MemLp ... ⊤`) on `rectDomain2D H W`. -/
theorem memLp_top_gridToEuclideanFun {H W : ℕ} (g : Fin H → Fin W → ℝ) :
    MeasureTheory.MemLp (gridToEuclideanFun g) ⊤
      (MeasureTheory.volume.restrict (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2)))) := by
  refine MeasureTheory.memLp_top_of_bound (measurable_gridToEuclideanFun g).aestronglyMeasurable
    (∑ i : Fin H, ∑ j : Fin W, ‖g i j‖) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [gridToEuclideanFun_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  split_ifs
  · exact le_rfl
  · simp

/-- Canonical embedding of a discrete `H × W` grid map into
`L^\infty(\Omega)` for `\Omega = \mathrm{rectDomain2D}\, H\, W`. -/
noncomputable def gridToLpInf {H W : ℕ} (g : Fin H → Fin W → ℝ) :
    MeasureTheory.Lp ℝ ⊤
      (MeasureTheory.volume.restrict (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (memLp_top_gridToEuclideanFun g).toLp (gridToEuclideanFun g)

/-- Almost-everywhere equality between `gridToLpInf g` and `gridToEuclideanFun g` on
`rectDomain2D H W`. -/
theorem gridToLpInf_ae_eq {H W : ℕ} (g : Fin H → Fin W → ℝ) :
    gridToLpInf g =ᵐ[MeasureTheory.volume.restrict
      (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2)))]
      gridToEuclideanFun g :=
  (memLp_top_gridToEuclideanFun g).coeFn_toLp

/-- `gridToLpInf` maps the zero grid map to `0` in `L^\infty(\Omega)`. -/
@[simp]
theorem gridToLpInf_zero {H W : ℕ} :
    gridToLpInf (0 : Fin H → Fin W → ℝ) = 0 := by
  ext1
  have hzero : (0 : MeasureTheory.Lp ℝ ⊤
      (MeasureTheory.volume.restrict (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2))))) =ᵐ[
      MeasureTheory.volume.restrict (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2)))] 0 :=
    MeasureTheory.Lp.coeFn_zero ℝ ⊤ _
  filter_upwards [gridToLpInf_ae_eq (0 : Fin H → Fin W → ℝ), hzero] with x hx1 hx0
  rw [hx1, hx0, Pi.zero_apply]
  simp [gridToEuclideanFun_def]

/-- `gridToLpInf` preserves addition of grid maps. -/
theorem gridToLpInf_add {H W : ℕ} (g₁ g₂ : Fin H → Fin W → ℝ) :
    gridToLpInf (g₁ + g₂) = gridToLpInf g₁ + gridToLpInf g₂ := by
  ext1
  filter_upwards [gridToLpInf_ae_eq (g₁ + g₂), gridToLpInf_ae_eq g₁, gridToLpInf_ae_eq g₂,
    MeasureTheory.Lp.coeFn_add (gridToLpInf g₁) (gridToLpInf g₂)] with x h12 h1 h2 hadd
  rw [hadd, Pi.add_apply, h12, h1, h2]
  simp only [gridToEuclideanFun_def, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- `gridToLpInf` preserves scalar multiplication of grid maps. -/
theorem gridToLpInf_smul {H W : ℕ} (c : ℝ) (g : Fin H → Fin W → ℝ) :
    gridToLpInf (c • g) = c • gridToLpInf g := by
  ext1
  have hsmul : (c • gridToLpInf g : MeasureTheory.Lp ℝ ⊤
      (MeasureTheory.volume.restrict (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2))))) =ᵐ[
      MeasureTheory.volume.restrict (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2)))]
      c • ⇑(gridToLpInf g) :=
    MeasureTheory.Lp.coeFn_smul c (gridToLpInf g)
  filter_upwards [gridToLpInf_ae_eq (c • g), gridToLpInf_ae_eq g, hsmul] with x hcg hg hsm
  rw [hsm, Pi.smul_apply, hcg, hg]
  simp only [gridToEuclideanFun_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- The piecewise-constant embedding `gridToLpInf` from `Fin H → Fin W → ℝ` into `L^\infty(\Omega)`
is injective. -/
theorem gridToLpInf_injective {H W : ℕ} :
    Function.Injective (gridToLpInf (H := H) (W := W)) := by
  intro g₁ g₂ h
  ext i j
  let cell : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | (i : ℝ) < x 0 ∧ x 0 < (i + 1 : ℝ) ∧ (j : ℝ) < x 1 ∧ x 1 < (j + 1 : ℝ)}
  have hcell_open : IsOpen cell := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    exact (isOpen_Ioi.preimage h0).and ((isOpen_Iio.preimage h0).and
      ((isOpen_Ioi.preimage h1).and (isOpen_Iio.preimage h1)))
  have hcell_sub : cell ⊆ (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    rw [mem_rectDomain2D_iff]
    have hi_le : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hi_lt : (i + 1 : ℝ) ≤ H := by exact_mod_cast i.isLt
    have hj_le : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hj_lt : (j + 1 : ℝ) ≤ W := by exact_mod_cast j.isLt
    exact ⟨by linarith [hx.1], by linarith [hx.2.1],
      by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
  have hcell_ne : cell.Nonempty := by
    refine ⟨WithLp.toLp 2
      (fun k : Fin 2 ↦ if k = 0 then (i : ℝ) + 1 / 2 else (j : ℝ) + 1 / 2), ?_⟩
    simp only [cell, Set.mem_ofPred_eq, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff]
    constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]
  have hpos : 0 < volume cell := hcell_open.measure_pos volume hcell_ne
  have hae : ∀ᵐ x ∂(volume.restrict cell),
      gridToEuclideanFun g₁ x = gridToEuclideanFun g₂ x := by
    have h12 : (gridToLpInf g₁ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict
        (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2)))]
        gridToLpInf g₂ := by
      rw [h]
    have hres : ∀ᵐ x ∂(volume.restrict (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2)))),
        gridToEuclideanFun g₁ x = gridToEuclideanFun g₂ x := by
      filter_upwards [gridToLpInf_ae_eq g₁, gridToLpInf_ae_eq g₂, h12] with x hx1 hx2 hxx
      exact hx1.symm.trans (hxx.trans hx2)
    exact MeasureTheory.ae_restrict_of_ae_restrict_of_subset hcell_sub hres
  have hex : ∃ x ∈ cell, gridToEuclideanFun g₁ x = gridToEuclideanFun g₂ x := by
    by_contra hnone
    push Not at hnone
    have hsub_null :
        cell ⊆ {x | ¬ (x ∈ cell → gridToEuclideanFun g₁ x = gridToEuclideanFun g₂ x)} :=
      fun x hx hmem ↦ hnone x hx (hmem hx)
    have hle : volume cell ≤ 0 :=
      (measure_mono hsub_null).trans
        (ae_iff.mp ((ae_restrict_iff' hcell_open.measurableSet).mp hae)).le
    exact absurd hle (not_le_of_gt hpos)
  rcases hex with ⟨x, hx_cell, hx_eq⟩
  have hg1 := gridToEuclideanFun_pixel g₁ hx_cell.1.le hx_cell.2.1 hx_cell.2.2.1.le hx_cell.2.2.2
  have hg2 := gridToEuclideanFun_pixel g₂ hx_cell.1.le hx_cell.2.1 hx_cell.2.2.1.le hx_cell.2.2.2
  exact hg1.symm.trans (hx_eq.trans hg2)

/-- If `0 ≤ g i j` for every pixel `(i, j)`, then `0 ≤ gridToLpInf g x` almost everywhere on
`rectDomain2D H W`. -/
theorem gridToLpInf_nonneg {H W : ℕ} {g : Fin H → Fin W → ℝ}
    (hg : ∀ i j, 0 ≤ g i j) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict
      (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2)))),
      0 ≤ gridToLpInf g x := by
  filter_upwards [gridToLpInf_ae_eq g] with x hx
  rw [hx, gridToEuclideanFun_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact hg i j
  · exact le_rfl

/-- If `g i j ≤ 1` for every pixel `(i, j)`, then `gridToLpInf g x ≤ 1` almost everywhere on
`rectDomain2D H W`. -/
theorem gridToLpInf_le_one {H W : ℕ} {g : Fin H → Fin W → ℝ}
    (hg : ∀ i j, g i j ≤ 1) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict
      (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2)))),
      gridToLpInf g x ≤ 1 := by
  filter_upwards [gridToLpInf_ae_eq g] with x hx
  rw [hx]
  by_cases hxy : 0 ≤ x 0 ∧ x 0 < (H : ℕ) ∧ 0 ≤ x 1 ∧ x 1 < (W : ℕ)
  · let i : Fin H := ⟨Nat.floor (x 0), Nat.floor_lt hxy.1 |>.mpr hxy.2.1⟩
    let j : Fin W := ⟨Nat.floor (x 1), Nat.floor_lt hxy.2.2.1 |>.mpr hxy.2.2.2⟩
    have hi0 : (i : ℝ) ≤ x 0 := Nat.floor_le hxy.1
    have hi1 : x 0 < (i + 1 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (x 0)
    have hj0 : (j : ℝ) ≤ x 1 := Nat.floor_le hxy.2.2.1
    have hj1 : x 1 < (j + 1 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (x 1)
    rw [gridToEuclideanFun_pixel g hi0 hi1 hj0 hj1]
    exact hg i j
  · rw [gridToEuclideanFun_outside g hxy]
    exact zero_le_one

/-- Lift the `K` discrete feature maps extracted by a `DecompositionCNN` on an `H × W` image
into `K`-tuples of functions in `L^\infty(\Omega)` over `\Omega = \mathrm{rectDomain2D}\, H\, W`. -/
noncomputable def cnnToFeatureMaps {hiddenCh K H W : ℕ} (D : DecompositionCNN hiddenCh K)
    (f : Fin H → Fin W → Fin 1 → ℝ) :
    Fin K → MeasureTheory.Lp ℝ ⊤
      (MeasureTheory.volume.restrict (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2)))) :=
  fun k ↦ gridToLpInf (D.extractFeatureMaps f k)

/-- Unfolding lemma for `cnnToFeatureMaps`. -/
lemma cnnToFeatureMaps_def {hiddenCh K H W : ℕ} (D : DecompositionCNN hiddenCh K)
    (f : Fin H → Fin W → Fin 1 → ℝ) :
    cnnToFeatureMaps D f = fun k ↦ gridToLpInf (D.extractFeatureMaps f k) :=
  rfl

/-- Componentwise evaluation of `cnnToFeatureMaps`. -/
@[simp, grind =]
lemma cnnToFeatureMaps_apply {hiddenCh K H W : ℕ} (D : DecompositionCNN hiddenCh K)
    (f : Fin H → Fin W → Fin 1 → ℝ) (k : Fin K) :
    cnnToFeatureMaps D f k = gridToLpInf (D.extractFeatureMaps f k) :=
  rfl

/-- Two inputs yield identical lifted `L^\infty(\Omega)` feature maps under `D` if and only if
their discrete extracted feature maps coincide entrywise. -/
theorem cnnToFeatureMaps_eq_iff {hiddenCh K H W : ℕ} (D : DecompositionCNN hiddenCh K)
    (f₁ f₂ : Fin H → Fin W → Fin 1 → ℝ) :
    cnnToFeatureMaps D f₁ = cnnToFeatureMaps D f₂ ↔
      D.extractFeatureMaps f₁ = D.extractFeatureMaps f₂ := by
  constructor
  · intro h
    ext k r s
    have hk := gridToLpInf_injective (congrFun h k)
    exact congrFun (congrFun hk r) s
  · intro h
    simp [cnnToFeatureMaps_def, h]

/-- Lift the `K` extracted feature maps of a `SegmentationCNN` into `L^\infty(\Omega)`. -/
noncomputable def SegmentationCNN.featureMaps {hiddenCh K H W : ℕ}
    (S : SegmentationCNN hiddenCh K) (f : Fin H → Fin W → Fin 1 → ℝ) :
    Fin K → MeasureTheory.Lp ℝ ⊤
      (MeasureTheory.volume.restrict (rectDomain2D H W : Set (EuclideanSpace ℝ (Fin 2)))) :=
  cnnToFeatureMaps S.decomp f

/-! ### Concrete Non-Vacuity Witness on `3 × 3` Images with ReLU -/

private lemma add_one_lt_add_samePadTotal3 {n : ℕ} (r : Fin n) :
    r.1 + 1 < n + NeuralNetwork.samePadTotal 3 := by
  rw [NeuralNetwork.samePadTotal_def]
  omega

private lemma validOutDim_add_lt_samePadTotal3 {n : ℕ}
    (r : Fin (NeuralNetwork.validOutDim (n + NeuralNetwork.samePadTotal 3) 3)) (k : Fin 3) :
    r.1 + k.1 < n + NeuralNetwork.samePadTotal 3 := by
  have hr : r.1 < n := by
    simpa [NeuralNetwork.validOutDim_samePad (by decide : 1 ≤ 3)] using r.2
  change r.1 + k.1 < n + (3 - 1)
  omega

private lemma zeroPad2D_same3_interior {inH inW ch : ℕ}
    (x : Fin inH → Fin inW → Fin ch → ℝ) (r : Fin inH) (s : Fin inW) (c : Fin ch) :
    NeuralNetwork.zeroPad2D (NeuralNetwork.samePadBefore 3) (NeuralNetwork.samePadBefore 3)
      (inH + NeuralNetwork.samePadTotal 3) (inW + NeuralNetwork.samePadTotal 3) x
      ⟨r.1 + 1, add_one_lt_add_samePadTotal3 r⟩
      ⟨s.1 + 1, add_one_lt_add_samePadTotal3 s⟩ c = x r s c := by
  have hp : NeuralNetwork.samePadBefore 3 = 1 := NeuralNetwork.samePadBefore_two_mul_add_one 1
  rw [NeuralNetwork.zeroPad2D_of_mem x
    (by dsimp; omega) (by dsimp; have := r.2; omega)
    (by dsimp; omega) (by dsimp; have := s.2; omega) c]
  congr 1

private lemma eval_center_3x3 {inCh outCh inH inW : ℕ}
    (B : ConvBlock2D inCh outCh 3 3)
    (hcenter : ∀ c (kh kw : Fin 3) i, ¬ (kh.1 = 1 ∧ kw.1 = 1) →
      B.layer.kernel c kh kw i = 0)
    (x : Fin inH → Fin inW → Fin inCh → ℝ) (r : Fin inH) (s : Fin inW) (c : Fin outCh) :
    B.eval (by decide) (by decide) x r s c =
      B.act ((∑ i : Fin inCh, B.layer.kernel c 1 1 i * x r s i) + B.layer.bias c) := by
  rw [ConvBlock2D.eval_apply, NeuralNetwork.Conv2DLayer.sameEval_apply,
    NeuralNetwork.Conv2DLayer.validEval_apply]
  congr 2
  have hkh : ∀ kh : Fin 3, kh ≠ 1 →
      (∑ kw : Fin 3, ∑ i : Fin inCh,
        B.layer.kernel c kh kw i *
          NeuralNetwork.zeroPad2D (NeuralNetwork.samePadBefore 3) (NeuralNetwork.samePadBefore 3)
            (inH + NeuralNetwork.samePadTotal 3) (inW + NeuralNetwork.samePadTotal 3) x
            ⟨(r.cast (NeuralNetwork.validOutDim_samePad (by decide : 1 ≤ 3)).symm).1 + kh.1,
              validOutDim_add_lt_samePadTotal3 _ kh⟩
            ⟨(s.cast (NeuralNetwork.validOutDim_samePad (by decide : 1 ≤ 3)).symm).1 + kw.1,
              validOutDim_add_lt_samePadTotal3 _ kw⟩
            i) = 0 := by
    intro kh hne
    refine Finset.sum_eq_zero fun kw _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : ¬ (kh.1 = 1 ∧ kw.1 = 1) := fun h ↦ hne (Fin.ext h.1)
    rw [hcenter c kh kw i hnot, zero_mul]
  rw [Finset.sum_eq_single (1 : Fin 3) (fun kh _ hne ↦ hkh kh hne)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hkw : ∀ kw : Fin 3, kw ≠ 1 →
      (∑ i : Fin inCh,
        B.layer.kernel c 1 kw i *
          NeuralNetwork.zeroPad2D (NeuralNetwork.samePadBefore 3) (NeuralNetwork.samePadBefore 3)
            (inH + NeuralNetwork.samePadTotal 3) (inW + NeuralNetwork.samePadTotal 3) x
            ⟨(r.cast (NeuralNetwork.validOutDim_samePad (by decide : 1 ≤ 3)).symm).1 +
              (1 : Fin 3).1, validOutDim_add_lt_samePadTotal3 _ 1⟩
            ⟨(s.cast (NeuralNetwork.validOutDim_samePad (by decide : 1 ≤ 3)).symm).1 + kw.1,
              validOutDim_add_lt_samePadTotal3 _ kw⟩
            i) = 0 := by
    intro kw hne
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : ¬ ((1 : Fin 3).1 = 1 ∧ kw.1 = 1) := fun h ↦ hne (Fin.ext h.2)
    rw [hcenter c 1 kw i hnot, zero_mul]
  rw [Finset.sum_eq_single (1 : Fin 3) (fun kw _ hne ↦ hkw kw hne)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hz :
      NeuralNetwork.zeroPad2D (NeuralNetwork.samePadBefore 3) (NeuralNetwork.samePadBefore 3)
        (inH + NeuralNetwork.samePadTotal 3) (inW + NeuralNetwork.samePadTotal 3) x
        ⟨(r.cast (NeuralNetwork.validOutDim_samePad (by decide : 1 ≤ 3)).symm).1 +
          (1 : Fin 3).1, validOutDim_add_lt_samePadTotal3 _ 1⟩
        ⟨(s.cast (NeuralNetwork.validOutDim_samePad (by decide : 1 ≤ 3)).symm).1 +
          (1 : Fin 3).1, validOutDim_add_lt_samePadTotal3 _ 1⟩
        i = x r s i := by
    rw [← zeroPad2D_same3_interior x r s i]
    congr 2
  rw [hz]

private lemma sum_fin32_of_ge_three {f : Fin 32 → ℝ}
    (hf : ∀ i : Fin 32, 3 ≤ i.1 → f i = 0) :
    ∑ i : Fin 32, f i = f 0 + f 1 + f 2 := by
  have hsplit : (∑ i : Fin 32, f i) = ∑ i ∈ ({0, 1, 2} : Finset (Fin 32)), f i := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    refine hf i ?_
    have h0 : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
    have h1 : i.1 ≠ 1 := fun h ↦ hi.2.1 (Fin.ext h)
    have h2 : i.1 ≠ 2 := fun h ↦ hi.2.2 (Fin.ext h)
    omega
  rw [hsplit]
  simp [add_assoc]

private def witnessInput3x3 : Fin 3 → Fin 3 → Fin 1 → ℝ :=
  fun r _ _ ↦ (r.1 : ℝ) + 1

private def witnessBlock1 : ConvBlock2D 1 32 3 3 where
  layer :=
    { kernel := fun c kh kw _ ↦
        if kh.1 = 1 ∧ kw.1 = 1 ∧ c.1 < 3 then 1 else 0
      bias := fun c ↦
        if c.1 = 1 then -1 else if c.1 = 2 then -2 else 0 }
  act := NeuralNetwork.relu

private def witnessBlock2 : ConvBlock2D 32 32 3 3 where
  layer :=
    { kernel := fun c kh kw i ↦
        if kh.1 = 1 ∧ kw.1 = 1 then
          if c.1 = 0 then if i.1 = 0 then 1 else if i.1 = 1 then -2 else 0
          else if c.1 = 1 then if i.1 = 1 then 1 else if i.1 = 2 then -2 else 0
          else if c.1 = 2 then if i.1 = 2 then 1 else 0
          else 0
        else 0
      bias := 0 }
  act := NeuralNetwork.relu

private def witnessBlock3 : ConvBlock2D 32 3 3 3 where
  layer :=
    { kernel := fun k kh kw i ↦
        if kh.1 = 1 ∧ kw.1 = 1 ∧ i.1 = k.1 then 1 else 0
      bias := 0 }
  act := NeuralNetwork.relu

private def witnessRecon : ReconstructionCNN where
  layer :=
    { kernel := fun _ kh kw _ ↦
        if kw.1 = 1 then
          if kh.1 = 0 then 1 else if kh.1 = 1 then 2 else -1
        else 0
      bias := 0 }
  act := NeuralNetwork.relu

private def witnessCNN : paperThreeClassCNN where
  decomp :=
    { block1 := witnessBlock1
      block2 := witnessBlock2
      block3 := witnessBlock3 }
  recon := witnessRecon

private lemma relu_val (x : ℝ) : NeuralNetwork.relu x = max x 0 :=
  NeuralNetwork.relu_def x

private lemma witnessBlock1_center (c : Fin 32) (kh kw : Fin 3) (i : Fin 1)
    (hne : ¬ (kh.1 = 1 ∧ kw.1 = 1)) :
    witnessBlock1.layer.kernel c kh kw i = 0 := by
  change (if kh.1 = 1 ∧ kw.1 = 1 ∧ c.1 < 3 then (1 : ℝ) else 0) = 0
  split_ifs with h
  · exact absurd ⟨h.1, h.2.1⟩ hne
  · rfl

private lemma witnessBlock2_center (c : Fin 32) (kh kw : Fin 3) (i : Fin 32)
    (hne : ¬ (kh.1 = 1 ∧ kw.1 = 1)) :
    witnessBlock2.layer.kernel c kh kw i = 0 := by
  by_cases h : kh.1 = 1 ∧ kw.1 = 1
  · exact absurd h hne
  · simp [witnessBlock2, h]

private lemma witnessBlock3_center (k : Fin 3) (kh kw : Fin 3) (i : Fin 32)
    (hne : ¬ (kh.1 = 1 ∧ kw.1 = 1)) :
    witnessBlock3.layer.kernel k kh kw i = 0 := by
  change (if kh.1 = 1 ∧ kw.1 = 1 ∧ i.1 = k.1 then (1 : ℝ) else 0) = 0
  split_ifs with h
  · exact absurd ⟨h.1, h.2.1⟩ hne
  · rfl

private lemma witnessBlock1_eval_eq (r s : Fin 3) (c : Fin 32) :
    witnessBlock1.eval (by decide) (by decide) witnessInput3x3 r s c =
      if c.1 < 3 then
        NeuralNetwork.relu (((r.1 : ℝ) + 1) +
          (if c.1 = 1 then -1 else if c.1 = 2 then -2 else 0))
      else 0 := by
  rw [eval_center_3x3 witnessBlock1 witnessBlock1_center]
  simp only [witnessBlock1, Fin.sum_univ_one, Fin.isValue, witnessInput3x3]
  by_cases hc : c.1 < 3
  · simp [hc]
  · have h1 : c.1 ≠ 1 := by omega
    have h2 : c.1 ≠ 2 := by omega
    simp [hc, h1, h2, NeuralNetwork.relu_zero]

private lemma witnessBlock2_eval_eq (r s : Fin 3) (c : Fin 32) :
    witnessBlock2.eval (by decide) (by decide)
      (witnessBlock1.eval (by decide) (by decide) witnessInput3x3) r s c =
      if c.1 = r.1 then 1 else 0 := by
  rw [eval_center_3x3 witnessBlock2 witnessBlock2_center]
  let h1 := witnessBlock1.eval (by decide) (by decide) witnessInput3x3
  change NeuralNetwork.relu
    ((∑ i : Fin 32, witnessBlock2.layer.kernel c 1 1 i * h1 r s i) +
      witnessBlock2.layer.bias c) = if c.1 = r.1 then 1 else 0
  have hsum : (∑ i : Fin 32, witnessBlock2.layer.kernel c 1 1 i * h1 r s i) =
      witnessBlock2.layer.kernel c 1 1 0 * h1 r s 0 +
      witnessBlock2.layer.kernel c 1 1 1 * h1 r s 1 +
      witnessBlock2.layer.kernel c 1 1 2 * h1 r s 2 := by
    refine sum_fin32_of_ge_three fun i hi ↦ ?_
    have h0 : i.1 ≠ 0 := by omega
    have h1' : i.1 ≠ 1 := by omega
    have h2 : i.1 ≠ 2 := by omega
    have hk0 : witnessBlock2.layer.kernel c 1 1 i = 0 := by
      dsimp only [witnessBlock2]
      simp [h0, h1', h2]
    rw [hk0, zero_mul]
  rw [hsum]
  have hb : witnessBlock2.layer.bias c = 0 := rfl
  rw [hb, add_zero]
  have e0 : h1 r s 0 = NeuralNetwork.relu ((r.1 : ℝ) + 1) := by
    simpa [h1] using witnessBlock1_eval_eq r s 0
  have e1 : h1 r s 1 = NeuralNetwork.relu (((r.1 : ℝ) + 1) + -1) := by
    simpa [h1] using witnessBlock1_eval_eq r s 1
  have e2 : h1 r s 2 = NeuralNetwork.relu (((r.1 : ℝ) + 1) + -2) := by
    simpa [h1] using witnessBlock1_eval_eq r s 2
  rw [e0, e1, e2]
  simp only [witnessBlock2, Fin.isValue]
  by_cases hc0 : c.1 = 0
  · fin_cases r <;> simp only [hc0, relu_val] <;> norm_num
  · by_cases hc1 : c.1 = 1
    · fin_cases r <;> simp only [hc1, relu_val] <;> norm_num
    · by_cases hc2 : c.1 = 2
      · fin_cases r <;> simp only [hc2, relu_val] <;> norm_num
      · have hne : c.1 ≠ r.1 := by omega
        simp [hc0, hc1, hc2, hne, NeuralNetwork.relu_zero]

private lemma witness_extractFeatureMaps_eq (k r s : Fin 3) :
    witnessCNN.decomp.extractFeatureMaps witnessInput3x3 k r s =
      if k = r then 1 else 0 := by
  rw [DecompositionCNN.extractFeatureMaps_apply]
  let h1 := witnessBlock1.eval (by decide) (by decide) witnessInput3x3
  let h2 := witnessBlock2.eval (by decide) (by decide) h1
  change witnessBlock3.eval (by decide) (by decide) h2 r s k = if k = r then 1 else 0
  rw [eval_center_3x3 witnessBlock3 witnessBlock3_center]
  change NeuralNetwork.relu
    ((∑ i : Fin 32, witnessBlock3.layer.kernel k 1 1 i * h2 r s i) +
      witnessBlock3.layer.bias k) = if k = r then 1 else 0
  have hsum : (∑ i : Fin 32, witnessBlock3.layer.kernel k 1 1 i * h2 r s i) =
      witnessBlock3.layer.kernel k 1 1 0 * h2 r s 0 +
      witnessBlock3.layer.kernel k 1 1 1 * h2 r s 1 +
      witnessBlock3.layer.kernel k 1 1 2 * h2 r s 2 := by
    refine sum_fin32_of_ge_three fun i hi ↦ ?_
    have hik : i.1 ≠ k.1 := by omega
    have hk0 : witnessBlock3.layer.kernel k 1 1 i = 0 := by
      dsimp only [witnessBlock3]
      simp [hik]
    rw [hk0, zero_mul]
  rw [hsum]
  have hb : witnessBlock3.layer.bias k = 0 := rfl
  rw [hb, add_zero]
  have e0 : h2 r s 0 = if (0 : ℕ) = r.1 then 1 else 0 := by
    simpa [h2, h1] using witnessBlock2_eval_eq r s 0
  have e1 : h2 r s 1 = if (1 : ℕ) = r.1 then 1 else 0 := by
    simpa [h2, h1] using witnessBlock2_eval_eq r s 1
  have e2 : h2 r s 2 = if (2 : ℕ) = r.1 then 1 else 0 := by
    simpa [h2, h1] using witnessBlock2_eval_eq r s 2
  rw [e0, e1, e2]
  simp only [witnessBlock3, Fin.isValue]
  fin_cases k <;> fin_cases r <;> simp [relu_val]

private lemma witness_summedMaps_eq (r s : Fin 3) (c : Fin 1) :
    witnessCNN.decomp.summedMaps witnessInput3x3 r s c = 1 := by
  rw [DecompositionCNN.summedMaps_apply, Fin.sum_univ_three,
    witness_extractFeatureMaps_eq 0 r s, witness_extractFeatureMaps_eq 1 r s,
    witness_extractFeatureMaps_eq 2 r s]
  fin_cases r <;> norm_num

private lemma witness_reconstruct_eq :
    witnessCNN.reconstruct witnessInput3x3 = witnessInput3x3 := by
  ext r s c
  have hc0 : c = 0 := Fin.eq_zero c
  subst hc0
  rw [SegmentationCNN.reconstruct_def, ConvBlock2D.eval_apply,
    NeuralNetwork.Conv2DLayer.sameEval_apply, NeuralNetwork.Conv2DLayer.validEval_apply]
  have hsm : witnessCNN.decomp.summedMaps witnessInput3x3 = fun _ _ _ ↦ (1 : ℝ) := by
    ext r' s' c'
    exact witness_summedMaps_eq r' s' c'
  have hpb : NeuralNetwork.samePadBefore 3 = 1 := NeuralNetwork.samePadBefore_two_mul_add_one 1
  have hpt : NeuralNetwork.samePadTotal 3 = 2 := by rw [NeuralNetwork.samePadTotal_def]
  change witnessRecon.act
    ((∑ kh : Fin 3, ∑ kw : Fin 3, ∑ i : Fin 1,
      witnessRecon.layer.kernel 0 kh kw i *
        NeuralNetwork.zeroPad2D (NeuralNetwork.samePadBefore 3) (NeuralNetwork.samePadBefore 3)
          (3 + NeuralNetwork.samePadTotal 3) (3 + NeuralNetwork.samePadTotal 3)
          (witnessCNN.decomp.summedMaps witnessInput3x3)
          ⟨(r.cast (NeuralNetwork.validOutDim_samePad (by decide : 1 ≤ 3)).symm).1 + kh.1,
            validOutDim_add_lt_samePadTotal3 _ kh⟩
          ⟨(s.cast (NeuralNetwork.validOutDim_samePad (by decide : 1 ≤ 3)).symm).1 + kw.1,
            validOutDim_add_lt_samePadTotal3 _ kw⟩
          i) + witnessRecon.layer.bias 0) = witnessInput3x3 r s 0
  rw [hsm]
  simp only [witnessRecon, Fin.sum_univ_one, Fin.sum_univ_three, Pi.zero_apply, add_zero]
  fin_cases r <;> fin_cases s <;>
    simp [hpb, hpt, NeuralNetwork.zeroPad2D_apply, relu_val, witnessInput3x3] <;> norm_num

/-- Non-vacuity witness for `paperThreeClassCNN` on `3 × 3` single-channel images with
`NeuralNetwork.relu` activations: there exists a concrete `paperThreeClassCNN` (`10445`
parameters) and a non-zero `3 × 3` input image `f` whose three extracted feature maps are
non-zero, pairwise orthogonal in both discrete inner product and `L^2(\Omega)`, non-zero in
`L^\infty(\Omega)`, and reconstruct `f` identically through the fourth `3 × 3` ReLU block. -/
theorem exists_paperThreeClassCNN_witness_3x3 :
    ∃ (S : paperThreeClassCNN) (f : Fin 3 → Fin 3 → Fin 1 → ℝ),
      S.decomp.block1.act = NeuralNetwork.relu ∧
      S.decomp.block2.act = NeuralNetwork.relu ∧
      S.decomp.block3.act = NeuralNetwork.relu ∧
      S.recon.act = NeuralNetwork.relu ∧
      S.paramCount = 10445 ∧
      f ≠ 0 ∧
      (∀ k : Fin 3, S.decomp.extractFeatureMaps f k ≠ 0) ∧
      (∀ k j : Fin 3, k ≠ j →
        ∑ r : Fin 3, ∑ s : Fin 3,
          S.decomp.extractFeatureMaps f k r s *
            S.decomp.extractFeatureMaps f j r s = 0) ∧
      (∀ k j : Fin 3, k ≠ j →
        (∫ x in (rectDomain2D 3 3 : Set (EuclideanSpace ℝ (Fin 2))),
          gridToEuclideanFun (S.decomp.extractFeatureMaps f k) x *
            gridToEuclideanFun (S.decomp.extractFeatureMaps f j) x) = 0) ∧
      (∀ k : Fin 3, cnnToFeatureMaps S.decomp f k ≠ 0) ∧
      S.reconstruct f = f := by
  refine ⟨witnessCNN, witnessInput3x3, rfl, rfl, rfl, rfl,
    paramCount_paperThreeClassCNN witnessCNN, ?_, ?_, ?_, ?_, ?_, witness_reconstruct_eq⟩
  · intro hf
    have h0 : witnessInput3x3 0 0 0 = 0 := congrFun (congrFun (congrFun hf 0) 0) 0
    simp [witnessInput3x3] at h0
  · intro k hk
    have hk0 : witnessCNN.decomp.extractFeatureMaps witnessInput3x3 k k 0 = 0 :=
      congrFun (congrFun hk k) 0
    rw [witness_extractFeatureMaps_eq] at hk0
    simp at hk0
  · intro k j hkj
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    rw [witness_extractFeatureMaps_eq k r s, witness_extractFeatureMaps_eq j r s]
    by_cases hkr : k = r
    · subst hkr
      have hjr : j ≠ k := hkj.symm
      simp [hjr]
    · simp [hkr]
  · intro k j hkj
    have hprod : ∀ x : EuclideanSpace ℝ (Fin 2),
        gridToEuclideanFun (witnessCNN.decomp.extractFeatureMaps witnessInput3x3 k) x *
          gridToEuclideanFun (witnessCNN.decomp.extractFeatureMaps witnessInput3x3 j) x = 0 := by
      intro x
      by_cases hx : 0 ≤ x 0 ∧ x 0 < (3 : ℕ) ∧ 0 ≤ x 1 ∧ x 1 < (3 : ℕ)
      · let r : Fin 3 := ⟨Nat.floor (x 0), Nat.floor_lt hx.1 |>.mpr hx.2.1⟩
        let s : Fin 3 := ⟨Nat.floor (x 1), Nat.floor_lt hx.2.2.1 |>.mpr hx.2.2.2⟩
        have hr0 : (r : ℝ) ≤ x 0 := Nat.floor_le hx.1
        have hr1 : x 0 < (r + 1 : ℝ) := by
          exact_mod_cast Nat.lt_floor_add_one (x 0)
        have hs0 : (s : ℝ) ≤ x 1 := Nat.floor_le hx.2.2.1
        have hs1 : x 1 < (s + 1 : ℝ) := by
          exact_mod_cast Nat.lt_floor_add_one (x 1)
        rw [gridToEuclideanFun_pixel _ hr0 hr1 hs0 hs1,
          gridToEuclideanFun_pixel _ hr0 hr1 hs0 hs1,
          witness_extractFeatureMaps_eq k r s, witness_extractFeatureMaps_eq j r s]
        by_cases hkr : k = r
        · subst hkr
          simp [hkj.symm]
        · simp [hkr]
      · rw [gridToEuclideanFun_outside _ hx, zero_mul]
    simp [hprod]
  · intro k hk
    rw [cnnToFeatureMaps_apply, ← gridToLpInf_zero (H := 3) (W := 3)] at hk
    have hgrid : witnessCNN.decomp.extractFeatureMaps witnessInput3x3 k = 0 :=
      gridToLpInf_injective hk
    have hk0 : witnessCNN.decomp.extractFeatureMaps witnessInput3x3 k k 0 = 0 :=
      congrFun (congrFun hgrid k) 0
    rw [witness_extractFeatureMaps_eq] at hk0
    simp at hk0

end Papers.arxiv_2302_02214
