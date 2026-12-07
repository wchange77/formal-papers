module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Daniel Sanz-Alonso, Rebecca
   Willett, "Reduced-order autodifferentiable ensemble Kalman filters", arXiv:2301.11961,
   https://arxiv.org/abs/2301.11961, DOI: https://doi.org/10.1088/1361-6420/acff14. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11961.SpatialDFT

import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Fourier Layers, Fourier Neural Decoder, and Fourier Dynamics Surrogates

Complete, `sorry`-free formalization under standard Lean axioms of the Fourier operator-learning
architectures in Yuming Chen, Daniel Sanz-Alonso, and Rebecca Willett, *Reduced-Order
Autodifferentiable Ensemble Kalman Filters* (`ROAD-EnKF.tex`,
Section 4.1 and Appendix A), covering `specConvLayer` circular-shift equivariance, `FourierLayer`
stacks, one-sided Hermitian latent lifting, `FourierNeuralDecoder` ($\mathcal{D}_\gamma$),
Appendix A `FourierDynamicsNet` ($F_\alpha$), global $\mathbb{R}$-differentiability, `relu`
continuity, and an intended-domain multi-layer witness.

## Main declarations

- `Papers.arxiv_2301_11961.specConvLayer_spatialCircularShift`,
  `Papers.arxiv_2301_11961.oneByOneConv`, `Papers.arxiv_2301_11961.channelLayerNorm`,
  `Papers.arxiv_2301_11961.relu`, `Papers.arxiv_2301_11961.FourierLayerParams`,
  `Papers.arxiv_2301_11961.fourierLayer`, `Papers.arxiv_2301_11961.fourierLayerStack`.
- `Papers.arxiv_2301_11961.hermitianSpectrumFromLatent`,
  `Papers.arxiv_2301_11961.FourierNeuralDecoderParams`,
  `Papers.arxiv_2301_11961.fourierNeuralDecoder`,
  `Papers.arxiv_2301_11961.FourierDynamicsNetParams`,
  `Papers.arxiv_2301_11961.fourierDynamicsNet`,
  `Papers.arxiv_2301_11961.differentiable_fourierNeuralDecoder`,
  `Papers.arxiv_2301_11961.differentiable_fourierDynamicsNet`,
  `Papers.arxiv_2301_11961.fourierDynamicsNet_euclideanCircularShift`,
  `Papers.arxiv_2301_11961.exists_nonconstant_differentiable_fourierNeuralDecoder`.

## Source correspondence

Corresponds to `ROAD-EnKF.tex`:
- Section 4.1 (`\label{ssec:decoder_design}`, lines 388–405, Footnote 2, Table 1
  `\label{tb:exp_network_param}`): `oneByOneConv`, `channelLayerNorm`, `relu`, `fourierLayer`,
  `fourierLayerStack`, `complexLinearLift`, `truncateOrZeroPad`, `hermitianSpectrumFromLatent`,
  `channelTwoLayerMLP`, `fourierNeuralDecoder`.
- Appendix A (`\label{sec:improving-AD-EnKF}`, lines 875–879): `fourierDynamicsNet`,
  `fourierNeuralDecoder_eq_fourierDynamicsNet`, `fourierDynamicsNet_euclideanCircularShift`.

## Formalization Notes

None (see `SpatialDFT.lean` for Section 4.1 Footnote 1).
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2301_11961

/-- **Spatial circular-shift equivariance of `specConvLayer`**. -/
theorem specConvLayer_spatialCircularShift {nout nin du : ℕ}
    (W : Fin nout → Fin nin → Fin du → ℂ) (s : ℕ) (v : Fin nin → Fin du → ℝ) :
    specConvLayer W (fun j ↦ spatialCircularShift s (v j)) =
      fun i ↦ spatialCircularShift s (specConvLayer W v i) := by
  ext i x
  have hrc : realToComplexChannels (fun j ↦ spatialCircularShift s (v j)) =
      fun j ↦ spatialCircularShift s (realToComplexChannels v j) := rfl
  have hmix : specChannelMix W
        (channelDFT (fun j ↦ spatialCircularShift s (realToComplexChannels v j))) i =
      fun k ↦ Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (s : ℂ) / (du : ℂ)) *
        specChannelMix W (channelDFT (realToComplexChannels v)) i k := by
    ext k; simp only [specChannelMix_apply, channelDFT_apply, spatialDFT_spatialCircularShift,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [specConvLayer_apply, spatialCircularShift_apply, hrc, hmix, spatialIDFT_phase_mul]

/-! ### Section 4: Fourier Layers, `FourierNeuralDecoder`, and `FourierDynamicsNet` -/

/-- Pointwise `1 × 1` convolutional layer (`1x1Conv`, Section 4.1, line 392). -/
def oneByOneConv {nout nin du : ℕ} (A : Matrix (Fin nout) (Fin nin) ℝ) (b : Fin nout → ℝ)
    (v : Fin nin → Fin du → ℝ) : Fin nout → Fin du → ℝ :=
  fun i x ↦ (A.mulVec (fun j ↦ v j x)) i + b i
theorem oneByOneConv_def {nout nin du : ℕ} (A : Matrix (Fin nout) (Fin nin) ℝ)
    (b : Fin nout → ℝ) (v : Fin nin → Fin du → ℝ) :
    oneByOneConv A b v = fun i x ↦ (A.mulVec (fun j ↦ v j x)) i + b i := rfl
@[simp, grind =] theorem oneByOneConv_apply {nout nin du : ℕ} (A : Matrix (Fin nout) (Fin nin) ℝ)
    (b : Fin nout → ℝ) (v : Fin nin → Fin du → ℝ) (i : Fin nout) (x : Fin du) :
    oneByOneConv A b v i x = (A.mulVec (fun j ↦ v j x)) i + b i := rfl

/-- Identity residual connection specialization (`nout = nin`, `A = 1`, `b = 0`). -/
@[simp] theorem oneByOneConv_one_zero {n du : ℕ} (v : Fin n → Fin du → ℝ) :
    oneByOneConv (1 : Matrix (Fin n) (Fin n) ℝ) 0 v = v := by ext i x; simp

/-- `oneByOneConv` commutes with spatial circular shifts. -/
theorem oneByOneConv_spatialCircularShift {nout nin du : ℕ}
    (A : Matrix (Fin nout) (Fin nin) ℝ) (b : Fin nout → ℝ) (s : ℕ) (v : Fin nin → Fin du → ℝ) :
    oneByOneConv A b (fun j ↦ spatialCircularShift s (v j)) =
      fun i ↦ spatialCircularShift s (oneByOneConv A b v i) := rfl

/-- Per-grid-point empirical mean across `nc` channels. -/
noncomputable def channelMean {nc du : ℕ} (v : Fin nc → Fin du → ℝ) (x : Fin du) : ℝ :=
  (nc : ℝ)⁻¹ * ∑ i : Fin nc, v i x
theorem channelMean_def {nc du : ℕ} (v : Fin nc → Fin du → ℝ) :
    channelMean v = fun x ↦ (nc : ℝ)⁻¹ * ∑ i : Fin nc, v i x := rfl
@[simp, grind =] theorem channelMean_apply {nc du : ℕ} (v : Fin nc → Fin du → ℝ) (x : Fin du) :
    channelMean v x = (nc : ℝ)⁻¹ * ∑ i : Fin nc, v i x := rfl

/-- Per-grid-point empirical variance across `nc` channels. -/
noncomputable def channelVar {nc du : ℕ} (v : Fin nc → Fin du → ℝ) (x : Fin du) : ℝ :=
  (nc : ℝ)⁻¹ * ∑ i : Fin nc, (v i x - channelMean v x) ^ 2
theorem channelVar_def {nc du : ℕ} (v : Fin nc → Fin du → ℝ) :
    channelVar v = fun x ↦ (nc : ℝ)⁻¹ * ∑ i : Fin nc, (v i x - channelMean v x) ^ 2 := rfl
@[simp, grind =] theorem channelVar_apply {nc du : ℕ} (v : Fin nc → Fin du → ℝ) (x : Fin du) :
    channelVar v x = (nc : ℝ)⁻¹ * ∑ i : Fin nc, (v i x - channelMean v x) ^ 2 := rfl

/-- Empirical channel variance is non-negative. -/
theorem channelVar_nonneg {nc du : ℕ} (v : Fin nc → Fin du → ℝ) (x : Fin du) :
    0 ≤ channelVar v x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg nc)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Channelwise LayerNorm (`Norm = LayerNorm` in Table 1, `ROAD-EnKF.tex`, line 568). -/
noncomputable def channelLayerNorm {nc du : ℕ} (eps : ℝ) (scale shift : Fin nc → ℝ)
    (v : Fin nc → Fin du → ℝ) : Fin nc → Fin du → ℝ :=
  fun i x ↦ scale i * ((v i x - channelMean v x) / Real.sqrt (channelVar v x + eps)) + shift i
theorem channelLayerNorm_def {nc du : ℕ} (eps : ℝ) (scale shift : Fin nc → ℝ)
    (v : Fin nc → Fin du → ℝ) : channelLayerNorm eps scale shift v = fun i x ↦
      scale i * ((v i x - channelMean v x) / Real.sqrt (channelVar v x + eps)) + shift i := rfl
@[simp, grind =] theorem channelLayerNorm_apply {nc du : ℕ} (eps : ℝ) (scale shift : Fin nc → ℝ)
    (v : Fin nc → Fin du → ℝ) (i : Fin nc) (x : Fin du) :
    channelLayerNorm eps scale shift v i x =
      scale i * ((v i x - channelMean v x) / Real.sqrt (channelVar v x + eps)) + shift i := rfl

/-- With unit scale `1` and zero shift `0`, `channelLayerNorm` has zero sum across channels. -/
theorem sum_channelLayerNorm_one_zero {nc du : ℕ} (eps : ℝ) (v : Fin nc → Fin du → ℝ)
    (x : Fin du) : ∑ i : Fin nc, channelLayerNorm eps 1 0 v i x = 0 := by
  rcases Nat.eq_zero_or_pos nc with rfl | hnc
  · simp
  · have hne : (nc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnc.ne'
    simp only [channelLayerNorm_apply, Pi.one_apply, Pi.zero_apply, one_mul, add_zero,
      ← Finset.sum_div]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, channelMean_apply, mul_inv_cancel_left₀ hne, sub_self, zero_div]

/-- With unit scale `1` and zero shift `0`, `channelLayerNorm` produces zero channel mean. -/
theorem channelMean_channelLayerNorm_one_zero {nc du : ℕ} (eps : ℝ)
    (v : Fin nc → Fin du → ℝ) (x : Fin du) :
    channelMean (channelLayerNorm eps 1 0 v) x = 0 := by
  rw [channelMean_apply, sum_channelLayerNorm_one_zero, mul_zero]

/-- `channelLayerNorm` commutes with spatial circular shifts. -/
theorem channelLayerNorm_spatialCircularShift {nc du : ℕ} (eps : ℝ) (scale shift : Fin nc → ℝ)
    (s : ℕ) (v : Fin nc → Fin du → ℝ) :
    channelLayerNorm eps scale shift (fun j ↦ spatialCircularShift s (v j)) =
      fun i ↦ spatialCircularShift s (channelLayerNorm eps scale shift v i) := rfl

/-- Scalar Rectified Linear Unit `relu x = max x 0` (`ROAD-EnKF.tex`, Table 1, line 569). -/
def relu (x : ℝ) : ℝ := max x 0
theorem relu_def (x : ℝ) : relu x = max x 0 := rfl
@[simp, grind =] theorem relu_apply (x : ℝ) : relu x = max x 0 := rfl
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_right x 0
theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_left hx
theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_right hx

/-- Global continuity of `relu`. -/
theorem continuous_relu : Continuous relu := continuous_id.max continuous_const

/-- Learned parameters of a single 1D Fourier layer (`ROAD-EnKF.tex`). -/
@[ext] structure FourierLayerParams (nin nout du : ℕ) where
  /-- Complex spectral mixing weights `W ∈ ℂ^{nout × nin × du}` of `specConvLayer`. -/
  specWeight : Fin nout → Fin nin → Fin du → ℂ
  /-- Channel mixing matrix `A ∈ ℝ^{nout × nin}` of `oneByOneConv`. -/
  convWeight : Matrix (Fin nout) (Fin nin) ℝ
  /-- Channel bias vector `b ∈ ℝ^{nout}` of `oneByOneConv`. -/
  convBias : Fin nout → ℝ
  /-- Affine scale vector `γ ∈ ℝ^{nout}` of `channelLayerNorm`. -/
  normScale : Fin nout → ℝ
  /-- Affine shift vector `β ∈ ℝ^{nout}` of `channelLayerNorm`. -/
  normShift : Fin nout → ℝ
  /-- Variance floor `ε` of `channelLayerNorm`. -/
  normEps : ℝ

/-- Single Fourier layer `v ↦ Act(Norm(SpecConv(v) + 1x1Conv(v)))`. -/
noncomputable def fourierLayer {nin nout du : ℕ} (act : ℝ → ℝ)
    (params : FourierLayerParams nin nout du) (v : Fin nin → Fin du → ℝ) : Fin nout → Fin du → ℝ :=
  fun i x ↦ act (channelLayerNorm params.normEps params.normScale params.normShift
    (specConvLayer params.specWeight v + oneByOneConv params.convWeight params.convBias v) i x)
theorem fourierLayer_def {nin nout du : ℕ} (act : ℝ → ℝ)
    (params : FourierLayerParams nin nout du) (v : Fin nin → Fin du → ℝ) :
    fourierLayer act params v = fun i x ↦
      act (channelLayerNorm params.normEps params.normScale params.normShift
        (specConvLayer params.specWeight v +
          oneByOneConv params.convWeight params.convBias v) i x) := rfl
@[simp, grind =] theorem fourierLayer_apply {nin nout du : ℕ} (act : ℝ → ℝ)
    (params : FourierLayerParams nin nout du) (v : Fin nin → Fin du → ℝ)
    (i : Fin nout) (x : Fin du) : fourierLayer act params v i x =
      act (channelLayerNorm params.normEps params.normScale params.normShift
        (specConvLayer params.specWeight v +
          oneByOneConv params.convWeight params.convBias v) i x) := rfl

/-- Every Fourier layer commutes with spatial circular shifts. -/
theorem fourierLayer_spatialCircularShift {nin nout du : ℕ} (act : ℝ → ℝ)
    (params : FourierLayerParams nin nout du) (s : ℕ) (v : Fin nin → Fin du → ℝ) :
    fourierLayer act params (fun j ↦ spatialCircularShift s (v j)) =
      fun i ↦ spatialCircularShift s (fourierLayer act params v i) := by
  have hsum : specConvLayer params.specWeight (fun j ↦ spatialCircularShift s (v j)) +
        oneByOneConv params.convWeight params.convBias (fun j ↦ spatialCircularShift s (v j)) =
      fun i ↦ spatialCircularShift s
        ((specConvLayer params.specWeight v +
          oneByOneConv params.convWeight params.convBias v) i) := by
    rw [specConvLayer_spatialCircularShift, oneByOneConv_spatialCircularShift]; rfl
  ext i x; simp only [fourierLayer_apply, hsum, channelLayerNorm_spatialCircularShift,
    spatialCircularShift_apply]

/-- Sequential composition of `L` Fourier layers across widths `channels : Fin (L + 1) → ℕ`. -/
noncomputable def fourierLayerStack :
    {L : ℕ} → {channels : Fin (L + 1) → ℕ} → {du : ℕ} → (act : ℝ → ℝ) →
    ((l : Fin L) → FourierLayerParams (channels l.castSucc) (channels l.succ) du) →
    (Fin (channels 0) → Fin du → ℝ) → (Fin (channels (Fin.last L)) → Fin du → ℝ)
  | 0, _, _, _, _, v => v
  | L + 1, channels, _, act, layers, v =>
      fourierLayerStack (L := L) (channels := fun l ↦ channels l.succ) act
        (fun l ↦ layers l.succ) (fourierLayer act (layers 0) v)
@[simp] theorem fourierLayerStack_zero {channels : Fin 1 → ℕ} {du : ℕ} (act : ℝ → ℝ)
    (layers : (l : Fin 0) → FourierLayerParams (channels l.castSucc) (channels l.succ) du)
    (v : Fin (channels 0) → Fin du → ℝ) : fourierLayerStack act layers v = v := rfl
@[simp] theorem fourierLayerStack_succ {L : ℕ} {channels : Fin (L + 2) → ℕ} {du : ℕ} (act : ℝ → ℝ)
    (layers : (l : Fin (L + 1)) → FourierLayerParams (channels l.castSucc) (channels l.succ) du)
    (v : Fin (channels 0) → Fin du → ℝ) : fourierLayerStack act layers v =
      fourierLayerStack (L := L) (channels := fun l ↦ channels l.succ) act
        (fun l ↦ layers l.succ) (fourierLayer act (layers 0) v) := rfl

/-- Multi-layer Fourier stacks commute with spatial circular shifts. -/
theorem fourierLayerStack_spatialCircularShift :
    ∀ {L : ℕ} {channels : Fin (L + 1) → ℕ} {du : ℕ} (act : ℝ → ℝ)
      (layers : (l : Fin L) → FourierLayerParams (channels l.castSucc) (channels l.succ) du)
      (s : ℕ) (v : Fin (channels 0) → Fin du → ℝ),
      fourierLayerStack act layers (fun j ↦ spatialCircularShift s (v j)) =
        fun i ↦ spatialCircularShift s (fourierLayerStack act layers v i)
  | 0, _, _, _, _, _, _ => rfl
  | L + 1, channels, du, act, layers, s, v => by
      let p0 : FourierLayerParams (channels 0) (channels (0 : Fin (L + 1)).succ) du := layers 0
      exact (congrArg (fourierLayerStack (L := L) (channels := fun l ↦ channels l.succ) act
        fun l ↦ layers l.succ) (fourierLayer_spatialCircularShift act p0 s v)).trans
        (fourierLayerStack_spatialCircularShift (L := L) (channels := fun l ↦ channels l.succ)
          act (fun l ↦ layers l.succ) s (fourierLayer act p0 v))

/-- Channel width schedule `(1, n_1, ..., n_L)` starting at `n_0 = 1`. -/
abbrev channelSchedule {L : ℕ} (channels : Fin L → ℕ) : Fin (L + 1) → ℕ :=
  Fin.cons (α := fun _ ↦ ℕ) 1 channels

/-- Initial complex affine lifting `f₀(z) = W₀ z + b₀ ∈ ℂ^h` (`ROAD-EnKF.tex`, line 388). -/
def complexLinearLift {dz h : ℕ} (W0 : Matrix (Fin h) (Fin dz) ℂ) (b0 : Fin h → ℂ)
    (z : EuclideanSpace ℝ (Fin dz)) : Fin h → ℂ := fun m ↦ (∑ j : Fin dz, W0 m j * (z j : ℂ)) + b0 m
theorem complexLinearLift_def {dz h : ℕ} (W0 : Matrix (Fin h) (Fin dz) ℂ) (b0 : Fin h → ℂ)
    (z : EuclideanSpace ℝ (Fin dz)) :
    complexLinearLift W0 b0 z = fun m ↦ (∑ j : Fin dz, W0 m j * (z j : ℂ)) + b0 m := rfl
@[simp, grind =] theorem complexLinearLift_apply {dz h : ℕ} (W0 : Matrix (Fin h) (Fin dz) ℂ)
    (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz)) (m : Fin h) :
    complexLinearLift W0 b0 z m = (∑ j : Fin dz, W0 m j * (z j : ℂ)) + b0 m := rfl

/-- Truncation (`m ≤ h`) or zero-padding (`h < m`) of `z0 : Fin h → ℂ` (Footnote 2, line 388). -/
def truncateOrZeroPad {h : ℕ} (m : ℕ) (z0 : Fin h → ℂ) (k : Fin m) : ℂ :=
  if hk : k.val < h then z0 ⟨k.val, hk⟩ else 0
theorem truncateOrZeroPad_def {h : ℕ} (m : ℕ) (z0 : Fin h → ℂ) :
    truncateOrZeroPad m z0 = fun k : Fin m ↦ if hk : k.val < h then z0 ⟨k.val, hk⟩ else 0 := rfl
@[simp, grind =] theorem truncateOrZeroPad_apply {h : ℕ} (m : ℕ) (z0 : Fin h → ℂ) (k : Fin m) :
    truncateOrZeroPad m z0 k = if hk : k.val < h then z0 ⟨k.val, hk⟩ else 0 := rfl

/-- Real-part projection at self-conjugate Fourier modes (`k = 0`, and Nyquist `k = du / 2` when
`du % 2 = 0`). -/
def realProjectSelfConjModes {du : ℕ} (c : Fin (du / 2 + 1) → ℂ) (k : Fin (du / 2 + 1)) : ℂ :=
  if k.val = 0 ∨ (du % 2 = 0 ∧ k.val = du / 2) then ((c k).re : ℂ) else c k
@[simp, grind =] theorem realProjectSelfConjModes_apply {du : ℕ} (c : Fin (du / 2 + 1) → ℂ)
    (k : Fin (du / 2 + 1)) : realProjectSelfConjModes c k =
      if k.val = 0 ∨ (du % 2 = 0 ∧ k.val = du / 2) then ((c k).re : ℂ) else c k := rfl

/-- Full latent-to-spectrum map combining `complexLinearLift`, Footnote 2 truncation/zero-padding,
and one-sided Hermitian extension (`ROAD-EnKF.tex`, Section 4.1, line 388 & Footnote 2). -/
def hermitianSpectrumFromLatent {dz h : ℕ} (du : ℕ) (W0 : Matrix (Fin h) (Fin dz) ℂ)
    (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz)) : Fin du → ℂ :=
  extendHalfSpectrum1D (realProjectSelfConjModes
    (truncateOrZeroPad (du / 2 + 1) (complexLinearLift W0 b0 z)))
theorem hermitianSpectrumFromLatent_def {dz h : ℕ} (du : ℕ) (W0 : Matrix (Fin h) (Fin dz) ℂ)
    (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz)) : hermitianSpectrumFromLatent du W0 b0 z =
      extendHalfSpectrum1D (realProjectSelfConjModes
        (truncateOrZeroPad (du / 2 + 1) (complexLinearLift W0 b0 z))) := rfl
@[simp, grind =] theorem hermitianSpectrumFromLatent_apply {dz h : ℕ} (du : ℕ)
    (W0 : Matrix (Fin h) (Fin dz) ℂ) (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz)) (k : Fin du) :
    hermitianSpectrumFromLatent du W0 b0 z k =
      extendHalfSpectrum1D (realProjectSelfConjModes
        (truncateOrZeroPad (du / 2 + 1) (complexLinearLift W0 b0 z))) k := rfl

/-- `hermitianSpectrumFromLatent du W0 b0 z` is unconditionally conjugate-symmetric. -/
theorem isConjugateSymmetric_hermitianSpectrumFromLatent {dz h : ℕ} (du : ℕ)
    (W0 : Matrix (Fin h) (Fin dz) ℂ) (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz)) :
    IsConjugateSymmetric (hermitianSpectrumFromLatent du W0 b0 z) :=
  isConjugateSymmetric_extendHalfSpectrum1D (by simp) fun heven ↦ by simp [Nat.even_iff.mp heven]

/-- The spatial inverse DFT of `hermitianSpectrumFromLatent du W0 b0 z` is strictly real-valued. -/
theorem im_spatialIDFT_hermitianSpectrumFromLatent {dz h : ℕ} (du : ℕ)
    (W0 : Matrix (Fin h) (Fin dz) ℂ) (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz))
    (x : Fin du) : (spatialIDFT (hermitianSpectrumFromLatent du W0 b0 z) x).im = 0 :=
  im_spatialIDFT_eq_zero_of_isConjugateSymmetric
    (isConjugateSymmetric_hermitianSpectrumFromLatent du W0 b0 z) x

/-- Initial single-channel spatial representation `v₀ ∈ ℝ^{1 × du}` (`n₀ = 1`, line 392). -/
noncomputable def latentToInitialChannel {dz h : ℕ} (du : ℕ) (W0 : Matrix (Fin h) (Fin dz) ℂ)
    (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz)) : Fin 1 → Fin du → ℝ :=
  fun _ x ↦ (spatialIDFT (hermitianSpectrumFromLatent du W0 b0 z) x).re
theorem latentToInitialChannel_def {dz h : ℕ} (du : ℕ) (W0 : Matrix (Fin h) (Fin dz) ℂ)
    (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz)) : latentToInitialChannel du W0 b0 z =
      fun _ x ↦ (spatialIDFT (hermitianSpectrumFromLatent du W0 b0 z) x).re := rfl
@[simp, grind =] theorem latentToInitialChannel_apply {dz h : ℕ} (du : ℕ)
    (W0 : Matrix (Fin h) (Fin dz) ℂ) (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz))
    (c : Fin 1) (x : Fin du) : latentToInitialChannel du W0 b0 z c x =
      (spatialIDFT (hermitianSpectrumFromLatent du W0 b0 z) x).re := rfl

/-- Complex-lifting `latentToInitialChannel` recovers `spatialIDFT` identically. -/
theorem ofReal_latentToInitialChannel {dz h : ℕ} (du : ℕ) (W0 : Matrix (Fin h) (Fin dz) ℂ)
    (b0 : Fin h → ℂ) (z : EuclideanSpace ℝ (Fin dz)) (c : Fin 1) (x : Fin du) :
    (latentToInitialChannel du W0 b0 z c x : ℂ) =
      spatialIDFT (hermitianSpectrumFromLatent du W0 b0 z) x :=
  Complex.ext (Complex.ofReal_re _)
    ((Complex.ofReal_im _).trans (im_spatialIDFT_hermitianSpectrumFromLatent du W0 b0 z x).symm)

/-- Parameters of the channelwise two-layer fully-connected readout (`ROAD-EnKF.tex`, line 392). -/
@[ext] structure ChannelReadoutParams (nL hidden : ℕ) where
  /-- First-layer weight matrix `W₁ ∈ ℝ^{hidden × nL}`. -/
  weight1 : Matrix (Fin hidden) (Fin nL) ℝ
  /-- First-layer hidden bias `b₁ ∈ ℝ^{hidden}`. -/
  bias1 : Fin hidden → ℝ
  /-- Second-layer output weight vector `w₂ ∈ ℝ^{hidden}`. -/
  weight2 : Fin hidden → ℝ
  /-- Second-layer scalar output bias `b₂ ∈ ℝ`. -/
  bias2 : ℝ

/-- Channelwise two-layer fully-connected readout to `EuclideanSpace ℝ (Fin du)`. -/
noncomputable def channelTwoLayerMLP {nL hidden du : ℕ} (act : ℝ → ℝ)
    (params : ChannelReadoutParams nL hidden) (v : Fin nL → Fin du → ℝ) :
    EuclideanSpace ℝ (Fin du) :=
  WithLp.toLp 2 fun x ↦ (∑ r : Fin hidden,
    params.weight2 r * act ((params.weight1.mulVec (fun c ↦ v c x)) r + params.bias1 r)) +
    params.bias2
theorem channelTwoLayerMLP_def {nL hidden du : ℕ} (act : ℝ → ℝ)
    (params : ChannelReadoutParams nL hidden) (v : Fin nL → Fin du → ℝ) :
    channelTwoLayerMLP act params v = WithLp.toLp 2 fun x ↦ (∑ r : Fin hidden,
      params.weight2 r * act ((params.weight1.mulVec (fun c ↦ v c x)) r + params.bias1 r)) +
      params.bias2 := rfl
@[simp, grind =] theorem channelTwoLayerMLP_apply {nL hidden du : ℕ} (act : ℝ → ℝ)
    (params : ChannelReadoutParams nL hidden) (v : Fin nL → Fin du → ℝ) (x : Fin du) :
    channelTwoLayerMLP act params v x = (∑ r : Fin hidden,
      params.weight2 r * act ((params.weight1.mulVec (fun c ↦ v c x)) r + params.bias1 r)) +
      params.bias2 := rfl

/-- Parameter bundle `γ` of the Fourier Neural Decoder $\mathcal{D}_\gamma$ (`ROAD-EnKF.tex`,
Section 4.1, Figure 3a, Table 1) with `n₀ = 1` and layer channel widths `channels`. -/
@[ext] structure FourierNeuralDecoderParams (dz h du L : ℕ)
    (channels : Fin L → ℕ) (hidden : ℕ) where
  /-- Initial complex weight matrix `W₀ ∈ ℂ^{h × dz}` of `f₀(z) = W₀ z + b₀`. -/
  liftWeight : Matrix (Fin h) (Fin dz) ℂ
  /-- Initial complex bias vector `b₀ ∈ ℂ^h` of `f₀(z) = W₀ z + b₀`. -/
  liftBias : Fin h → ℂ
  /-- Parameters of the `L` sequential Fourier layers. -/
  layers : (l : Fin L) →
    FourierLayerParams (channelSchedule channels l.castSucc) (channelSchedule channels l.succ) du
  /-- Parameters of the channelwise two-layer fully-connected readout network. -/
  readout : ChannelReadoutParams (channelSchedule channels (Fin.last L)) hidden

/-- **Fourier Neural Decoder** $\mathcal{D}_\gamma : \mathbb{R}^{d_z} \to \mathbb{R}^{d_u}$
(`ROAD-EnKF.tex`, Section 4.1 & Figure 3a). -/
noncomputable def fourierNeuralDecoder {dz h du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    (act : ℝ → ℝ) (params : FourierNeuralDecoderParams dz h du L channels hidden)
    (z : EuclideanSpace ℝ (Fin dz)) : EuclideanSpace ℝ (Fin du) :=
  channelTwoLayerMLP act params.readout
    (fourierLayerStack act params.layers
      (latentToInitialChannel du params.liftWeight params.liftBias z))
theorem fourierNeuralDecoder_def {dz h du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    (act : ℝ → ℝ) (params : FourierNeuralDecoderParams dz h du L channels hidden)
    (z : EuclideanSpace ℝ (Fin dz)) : fourierNeuralDecoder act params z =
      channelTwoLayerMLP act params.readout (fourierLayerStack act params.layers
        (latentToInitialChannel du params.liftWeight params.liftBias z)) := rfl

/-- Single-channel embedding `v₀(0, x) = u'(x)` of `u' : EuclideanSpace ℝ (Fin du)`. -/
def stateToInitialChannel {du : ℕ} (u : EuclideanSpace ℝ (Fin du)) : Fin 1 → Fin du → ℝ :=
  fun _ x ↦ u x
theorem stateToInitialChannel_def {du : ℕ} (u : EuclideanSpace ℝ (Fin du)) :
    stateToInitialChannel u = fun _ x ↦ u x := rfl
@[simp, grind =] theorem stateToInitialChannel_apply {du : ℕ} (u : EuclideanSpace ℝ (Fin du))
    (c : Fin 1) (x : Fin du) : stateToInitialChannel u c x = u x := rfl

/-- Parameter bundle `α` of the Appendix A Fourier state-dynamics surrogate
$F_\alpha / f_\alpha$. -/
@[ext] structure FourierDynamicsNetParams (du L : ℕ) (channels : Fin L → ℕ) (hidden : ℕ) where
  /-- Parameters of the `L` sequential Fourier layers. -/
  layers : (l : Fin L) →
    FourierLayerParams (channelSchedule channels l.castSucc) (channelSchedule channels l.succ) du
  /-- Parameters of the channelwise two-layer fully-connected readout network. -/
  readout : ChannelReadoutParams (channelSchedule channels (Fin.last L)) hidden

/-- **Appendix A Fourier State-Dynamics Surrogate** $F_\alpha / f_\alpha : \mathbb{R}^{d_u} \to
\mathbb{R}^{d_u}$ (`ROAD-EnKF.tex`, lines 875–879). -/
noncomputable def fourierDynamicsNet {du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    (act : ℝ → ℝ) (params : FourierDynamicsNetParams du L channels hidden)
    (u : EuclideanSpace ℝ (Fin du)) : EuclideanSpace ℝ (Fin du) :=
  channelTwoLayerMLP act params.readout
    (fourierLayerStack act params.layers (stateToInitialChannel u))
theorem fourierDynamicsNet_def {du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    (act : ℝ → ℝ) (params : FourierDynamicsNetParams du L channels hidden)
    (u : EuclideanSpace ℝ (Fin du)) : fourierDynamicsNet act params u =
      channelTwoLayerMLP act params.readout
        (fourierLayerStack act params.layers (stateToInitialChannel u)) := rfl

/-- Post-`v₀` `FourierDynamicsNetParams` trunk extracted from `FourierNeuralDecoderParams`. -/
def FourierNeuralDecoderParams.toDynamicsNetParams {dz h du L : ℕ} {channels : Fin L → ℕ}
    {hidden : ℕ} (params : FourierNeuralDecoderParams dz h du L channels hidden) :
    FourierDynamicsNetParams du L channels hidden := ⟨params.layers, params.readout⟩

/-- Structural factorization of Section 4.1 & Appendix A (`ROAD-EnKF.tex`, line 878):
`fourierNeuralDecoder` equals `fourierDynamicsNet` applied to `v₀`. -/
theorem fourierNeuralDecoder_eq_fourierDynamicsNet {dz h du L : ℕ} {channels : Fin L → ℕ}
    {hidden : ℕ} (act : ℝ → ℝ) (params : FourierNeuralDecoderParams dz h du L channels hidden)
    (z : EuclideanSpace ℝ (Fin dz)) :
    fourierNeuralDecoder act params z =
      fourierDynamicsNet act params.toDynamicsNetParams
        (WithLp.toLp 2 (latentToInitialChannel du params.liftWeight params.liftBias z 0)) := rfl

/-- Spatial circular shift on `EuclideanSpace ℝ (Fin du)`. -/
def euclideanCircularShift {du : ℕ} (s : ℕ) (u : EuclideanSpace ℝ (Fin du)) :
    EuclideanSpace ℝ (Fin du) := WithLp.toLp 2 (spatialCircularShift s (WithLp.ofLp u))
theorem euclideanCircularShift_def {du : ℕ} (s : ℕ) (u : EuclideanSpace ℝ (Fin du)) :
    euclideanCircularShift s u = WithLp.toLp 2 (spatialCircularShift s (WithLp.ofLp u)) := rfl
@[simp, grind =] theorem euclideanCircularShift_apply {du : ℕ} (s : ℕ)
    (u : EuclideanSpace ℝ (Fin du)) (x : Fin du) :
    euclideanCircularShift s u x = u (circularShiftIndex s x) := rfl

/-- **Spatial circular-shift equivariance of `fourierDynamicsNet`**. -/
theorem fourierDynamicsNet_euclideanCircularShift {du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    (act : ℝ → ℝ) (params : FourierDynamicsNetParams du L channels hidden)
    (s : ℕ) (u : EuclideanSpace ℝ (Fin du)) :
    fourierDynamicsNet act params (euclideanCircularShift s u) =
      euclideanCircularShift s (fourierDynamicsNet act params u) := by
  have hmlp := congrArg (channelTwoLayerMLP act params.readout)
    (fourierLayerStack_spatialCircularShift act params.layers s (stateToInitialChannel u))
  ext x; exact congrArg (fun w : EuclideanSpace ℝ (Fin du) ↦ w x) hmlp

/-! ### Section 5: Continuity, Autodifferentiability (`Differentiable ℝ`), and Non-Vacuity -/

private lemma differentiable_euclid_coord {d : ℕ} (j : Fin d) :
    Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ z j) :=
  ((differentiable_apply j).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).differentiable :)
private lemma differentiableAt_pi2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {f : E → Fin m → Fin n → ℝ} {v : E} (hf : DifferentiableAt ℝ f v)
    (i : Fin m) (x : Fin n) : DifferentiableAt ℝ (fun w ↦ f w i x) v :=
  (differentiableAt_pi.mp ((differentiableAt_pi.mp hf) i)) x
private lemma differentiable_toLp {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {d : ℕ}
    {f : α → Fin d → ℝ} (hf : ∀ x : Fin d, Differentiable ℝ (fun a ↦ f a x)) :
    Differentiable ℝ (fun a ↦ (WithLp.toLp 2 (f a) : EuclideanSpace ℝ (Fin d))) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.differentiable.comp
    (differentiable_pi.mpr hf)
private lemma continuous_toLp {α : Type*} [TopologicalSpace α] {d : ℕ}
    {f : α → Fin d → ℝ} (hf : ∀ x : Fin d, Continuous (fun a ↦ f a x)) :
    Continuous (fun a ↦ (WithLp.toLp 2 (f a) : EuclideanSpace ℝ (Fin d))) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.comp (continuous_pi hf)
private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma differentiable_specConvLayer {nout nin : ℕ} (du : ℕ)
    (W : Fin nout → Fin nin → Fin du → ℂ) : Differentiable ℝ (specConvLayer W) := by
  have hre := (Complex.reCLM : ℂ →L[ℝ] ℝ).differentiable
  have hofReal := (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).differentiable
  rw [differentiable_pi]; intro i; rw [differentiable_pi]; intro x v
  simp only [specConvLayer_apply, spatialIDFT_apply, specChannelMix_apply, channelDFT_apply,
    spatialDFT_apply, realToComplexChannels_apply]
  refine (hre _).comp v ((DifferentiableAt.fun_sum fun k _ ↦ ?_).const_mul _)
  refine (DifferentiableAt.fun_sum fun j _ ↦ ?_).mul_const _
  exact (DifferentiableAt.fun_sum fun y _ ↦
    ((hofReal _).comp v (differentiableAt_pi2 differentiableAt_id j y)).mul_const _).const_mul _

private lemma differentiable_oneByOneConv {nout nin : ℕ} (du : ℕ)
    (A : Matrix (Fin nout) (Fin nin) ℝ) (b : Fin nout → ℝ) :
    Differentiable ℝ (oneByOneConv (du := du) A b) := by
  rw [differentiable_pi]; intro i; rw [differentiable_pi]; intro x v
  simp only [oneByOneConv_apply, Matrix.mulVec, dotProduct]
  exact (DifferentiableAt.fun_sum fun j _ ↦
    (differentiableAt_pi2 differentiableAt_id j x).const_mul (A i j)).add_const (b i)

/-- For positive variance floor `0 < eps`, `channelLayerNorm eps scale shift` is globally
`ℝ`-differentiable. -/
theorem differentiable_channelLayerNorm {nc : ℕ} (du : ℕ) {eps : ℝ} (heps : 0 < eps)
    (scale shift : Fin nc → ℝ) :
    Differentiable ℝ (channelLayerNorm (du := du) eps scale shift) := by
  have hmean (x : Fin du) (v : Fin nc → Fin du → ℝ) :
      DifferentiableAt ℝ (fun w : Fin nc → Fin du → ℝ ↦ channelMean w x) v := by
    simp only [channelMean_apply]
    exact (DifferentiableAt.fun_sum fun j _ ↦
      differentiableAt_pi2 differentiableAt_id j x).const_mul _
  have hvar (x : Fin du) (v : Fin nc → Fin du → ℝ) :
      DifferentiableAt ℝ (fun w : Fin nc → Fin du → ℝ ↦ channelVar w x) v := by
    simp only [channelVar_apply]
    exact (DifferentiableAt.fun_sum fun j _ ↦
      ((differentiableAt_pi2 differentiableAt_id j x).sub (hmean x v)).pow 2).const_mul _
  rw [differentiable_pi]; intro i; rw [differentiable_pi]; intro x v
  simp only [channelLayerNorm_apply, div_eq_mul_inv]
  have hpos : 0 < channelVar v x + eps := add_pos_of_nonneg_of_pos (channelVar_nonneg v x) heps
  have hsqrt : DifferentiableAt ℝ (fun w ↦ Real.sqrt (channelVar w x + eps)) v :=
    ((hvar x v).add_const eps).sqrt hpos.ne'
  have hnum : DifferentiableAt ℝ (fun w ↦ w i x - channelMean w x) v :=
    (differentiableAt_pi2 differentiableAt_id i x).sub (hmean x v)
  exact ((hnum.mul (hsqrt.inv (Real.sqrt_ne_zero'.mpr hpos))).const_mul (scale i)).add_const
    (shift i)

/-- Smoothness of `fourierLayer` when `Differentiable ℝ act` and `0 < params.normEps`. -/
theorem differentiable_fourierLayer {nin nout du : ℕ} {act : ℝ → ℝ} (hact : Differentiable ℝ act)
    {params : FourierLayerParams nin nout du} (heps : 0 < params.normEps) :
    Differentiable ℝ (fourierLayer act params) := by
  have hinner : Differentiable ℝ (fun v ↦
      channelLayerNorm params.normEps params.normScale params.normShift
        (specConvLayer params.specWeight v + oneByOneConv params.convWeight params.convBias v)) :=
    (differentiable_channelLayerNorm du heps params.normScale params.normShift).comp
      ((differentiable_specConvLayer du params.specWeight).add
        (differentiable_oneByOneConv du params.convWeight params.convBias))
  rw [differentiable_pi]; intro i; rw [differentiable_pi]; intro x v
  exact (hact _).comp v (differentiableAt_pi2 (hinner v) i x)

private lemma continuous_fourierLayer {nin nout du : ℕ} {act : ℝ → ℝ} (hact : Continuous act)
    {params : FourierLayerParams nin nout du} (heps : 0 < params.normEps) :
    Continuous (fourierLayer act params) := by
  have hinner : Continuous (fun v ↦
      channelLayerNorm params.normEps params.normScale params.normShift
        (specConvLayer params.specWeight v + oneByOneConv params.convWeight params.convBias v)) :=
    ((differentiable_channelLayerNorm du heps params.normScale params.normShift).comp
      ((differentiable_specConvLayer du params.specWeight).add
        (differentiable_oneByOneConv du params.convWeight params.convBias))).continuous
  exact continuous_pi fun i ↦ continuous_pi fun x ↦
    hact.comp ((continuous_apply x).comp ((continuous_apply i).comp hinner))

/-- Smoothness of `fourierLayerStack` when `Differentiable ℝ act` and `0 < (layers l).normEps`. -/
theorem differentiable_fourierLayerStack :
    ∀ {L : ℕ} {channels : Fin (L + 1) → ℕ} {du : ℕ} {act : ℝ → ℝ}, Differentiable ℝ act →
      ∀ {layers : (l : Fin L) → FourierLayerParams (channels l.castSucc) (channels l.succ) du},
      (∀ l : Fin L, 0 < (layers l).normEps) → Differentiable ℝ (fourierLayerStack act layers)
  | 0, _, _, _, _, _, _ => differentiable_id
  | _ + 1, _, _, _, hact, _, heps =>
      (differentiable_fourierLayerStack hact fun l ↦ heps l.succ).comp
        (differentiable_fourierLayer hact (heps 0))

private lemma continuous_fourierLayerStack :
    ∀ {L : ℕ} {channels : Fin (L + 1) → ℕ} {du : ℕ} {act : ℝ → ℝ}, Continuous act →
      ∀ {layers : (l : Fin L) → FourierLayerParams (channels l.castSucc) (channels l.succ) du},
      (∀ l : Fin L, 0 < (layers l).normEps) → Continuous (fourierLayerStack act layers)
  | 0, _, _, _, _, _, _ => continuous_id
  | _ + 1, _, _, _, hact, _, heps =>
      (continuous_fourierLayerStack hact fun l ↦ heps l.succ).comp
        (continuous_fourierLayer hact (heps 0))

private lemma differentiable_latentToInitialChannel {dz h : ℕ} (du : ℕ)
    (W0 : Matrix (Fin h) (Fin dz) ℂ) (b0 : Fin h → ℂ) :
    Differentiable ℝ (latentToInitialChannel du W0 b0) := by
  have hre := (Complex.reCLM : ℂ →L[ℝ] ℝ).differentiable
  have hofReal := (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).differentiable
  have hconj := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).differentiable
  have hlift (m : Fin h) :
      Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin dz) ↦ complexLinearLift W0 b0 z m) := by
    intro z; simp only [complexLinearLift_apply]
    exact (DifferentiableAt.fun_sum fun j _ ↦
      ((hofReal _).comp z (differentiable_euclid_coord j z)).const_mul (W0 m j)).add_const (b0 m)
  have htrunc (k : Fin (du / 2 + 1)) :
      Differentiable ℝ (fun z ↦ truncateOrZeroPad (du / 2 + 1) (complexLinearLift W0 b0 z) k) := by
    simp only [truncateOrZeroPad_apply]; split_ifs with hk
    · exact hlift ⟨k.val, hk⟩
    · exact differentiable_const 0
  have hproj (k : Fin (du / 2 + 1)) : Differentiable ℝ (fun z ↦
      realProjectSelfConjModes (truncateOrZeroPad (du / 2 + 1) (complexLinearLift W0 b0 z)) k) := by
    simp only [realProjectSelfConjModes_apply]; split_ifs
    · exact fun z ↦ (hofReal _).comp z ((hre _).comp z (htrunc k z))
    · exact htrunc k
  have hspec (k : Fin du) :
      Differentiable ℝ (fun z ↦ hermitianSpectrumFromLatent du W0 b0 z k) := by
    simp only [hermitianSpectrumFromLatent_apply, extendHalfSpectrum1D_apply]; split_ifs with hk
    · exact hproj ⟨k.val, Nat.lt_succ_of_le hk⟩
    · exact fun z ↦ (hconj _).comp z (hproj ⟨du - k.val, by omega⟩ z)
  rw [differentiable_pi]; intro c; rw [differentiable_pi]; intro x z
  simp only [latentToInitialChannel_apply, spatialIDFT_apply]
  exact (hre _).comp z
    ((DifferentiableAt.fun_sum fun k _ ↦ (hspec k z).mul_const _).const_mul _)

private lemma differentiable_channelTwoLayerMLP {nL hidden : ℕ} (du : ℕ) {act : ℝ → ℝ}
    (hact : Differentiable ℝ act) (params : ChannelReadoutParams nL hidden) :
    Differentiable ℝ (channelTwoLayerMLP (du := du) act params) := by
  refine differentiable_toLp fun x v ↦ ?_
  refine (DifferentiableAt.fun_sum fun r _ ↦ ?_).add_const params.bias2
  have hlin : DifferentiableAt ℝ (fun w : Fin nL → Fin du → ℝ ↦
      (params.weight1.mulVec (fun c ↦ w c x)) r + params.bias1 r) v := by
    simp only [Matrix.mulVec, dotProduct]
    exact (DifferentiableAt.fun_sum fun c _ ↦
      (differentiableAt_pi2 differentiableAt_id c x).const_mul _).add_const _
  exact ((hact _).comp v hlin).const_mul (params.weight2 r)

private lemma continuous_channelTwoLayerMLP {nL hidden : ℕ} (du : ℕ) {act : ℝ → ℝ}
    (hact : Continuous act) (params : ChannelReadoutParams nL hidden) :
    Continuous (channelTwoLayerMLP (du := du) act params) := by
  refine continuous_toLp fun x ↦ (continuous_sum_finset fun r _ ↦ ?_).add continuous_const
  refine continuous_const.mul (hact.comp ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact (continuous_sum_finset fun c _ ↦
    continuous_const.mul ((continuous_apply x).comp (continuous_apply c))).add continuous_const

/-- **Global `ℝ`-differentiability of `fourierNeuralDecoder`** ($\mathcal{D}_\gamma$). -/
theorem differentiable_fourierNeuralDecoder {dz h du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    {act : ℝ → ℝ} (hact : Differentiable ℝ act)
    {params : FourierNeuralDecoderParams dz h du L channels hidden}
    (heps : ∀ l : Fin L, 0 < (params.layers l).normEps) :
    Differentiable ℝ (fourierNeuralDecoder act params) :=
  (differentiable_channelTwoLayerMLP du hact params.readout).comp
    ((differentiable_fourierLayerStack hact heps).comp
      (differentiable_latentToInitialChannel du params.liftWeight params.liftBias))

/-- **Global continuity of `fourierNeuralDecoder`** ($\mathcal{D}_\gamma$). -/
theorem continuous_fourierNeuralDecoder {dz h du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    {act : ℝ → ℝ} (hact : Continuous act)
    {params : FourierNeuralDecoderParams dz h du L channels hidden}
    (heps : ∀ l : Fin L, 0 < (params.layers l).normEps) :
    Continuous (fourierNeuralDecoder act params) :=
  (continuous_channelTwoLayerMLP du hact params.readout).comp
    ((continuous_fourierLayerStack hact heps).comp
      (differentiable_latentToInitialChannel du params.liftWeight params.liftBias).continuous)

/-- Global continuity of the Table 1 ReLU `fourierNeuralDecoder` (`act = relu`). -/
theorem continuous_fourierNeuralDecoder_relu {dz h du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    {params : FourierNeuralDecoderParams dz h du L channels hidden}
    (heps : ∀ l : Fin L, 0 < (params.layers l).normEps) :
    Continuous (fourierNeuralDecoder relu params) :=
  continuous_fourierNeuralDecoder continuous_relu heps

/-- **Global `ℝ`-differentiability of Appendix A `fourierDynamicsNet`** ($F_\alpha / f_\alpha$). -/
theorem differentiable_fourierDynamicsNet {du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    {act : ℝ → ℝ} (hact : Differentiable ℝ act)
    {params : FourierDynamicsNetParams du L channels hidden}
    (heps : ∀ l : Fin L, 0 < (params.layers l).normEps) :
    Differentiable ℝ (fourierDynamicsNet act params) := by
  have hinit : Differentiable ℝ (stateToInitialChannel (du := du)) :=
    differentiable_pi.mpr fun _ ↦ differentiable_pi.mpr fun x ↦ differentiable_euclid_coord x
  exact (differentiable_channelTwoLayerMLP du hact params.readout).comp
    ((differentiable_fourierLayerStack hact heps).comp hinit)

/-- **Global continuity of Appendix A `fourierDynamicsNet`** ($F_\alpha / f_\alpha$). -/
theorem continuous_fourierDynamicsNet {du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    {act : ℝ → ℝ} (hact : Continuous act)
    {params : FourierDynamicsNetParams du L channels hidden}
    (heps : ∀ l : Fin L, 0 < (params.layers l).normEps) :
    Continuous (fourierDynamicsNet act params) :=
  (continuous_channelTwoLayerMLP du hact params.readout).comp
    ((continuous_fourierLayerStack hact heps).comp
      (continuous_pi fun _ ↦ continuous_pi fun x ↦ (differentiable_euclid_coord x).continuous))

/-- Global continuity of the ReLU Appendix A `fourierDynamicsNet` (`act = relu`). -/
theorem continuous_fourierDynamicsNet_relu {du L : ℕ} {channels : Fin L → ℕ} {hidden : ℕ}
    {params : FourierDynamicsNetParams du L channels hidden}
    (heps : ∀ l : Fin L, 0 < (params.layers l).normEps) :
    Continuous (fourierDynamicsNet relu params) :=
  continuous_fourierDynamicsNet continuous_relu heps

/-- **Intended-domain joint non-vacuity witness**: multi-layer, multi-channel reduced-order decoder
parameters (`dz = 3`, `h = 6`, `du = 4`, `L = 2`, channel schedule `(1, 2, 2)`, hidden width `2`)
with conjugate-symmetric spectral weights, positive variance floors, global `ℝ`-differentiability,
`relu` continuity, and non-constancy on `EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_nonconstant_differentiable_fourierNeuralDecoder :
    ∃ (params : FourierNeuralDecoderParams 3 6 4 2 (fun _ ↦ 2) 2)
      (z₁ z₂ : EuclideanSpace ℝ (Fin 3)),
      (∀ l : Fin 2, IsWeightConjugateSymmetric (params.layers l).specWeight) ∧
      (∀ l : Fin 2, 0 < (params.layers l).normEps) ∧
      Differentiable ℝ (fourierNeuralDecoder id params) ∧
      Continuous (fourierNeuralDecoder relu params) ∧
      fourierNeuralDecoder id params z₁ ≠ fourierNeuralDecoder id params z₂ := by
  let W0 : Matrix (Fin 6) (Fin 3) ℂ := Matrix.of fun m j ↦ if m.val = 0 ∧ j.val = 0 then 4 else 0
  let layer0 : FourierLayerParams 1 2 4 :=
    { specWeight := extendHalfSpectrum (fun i _ _ ↦ if i.val = 0 then 1 else 0), convWeight := 0,
      convBias := 0, normScale := fun i ↦ if i.val = 0 then 1 else 0, normShift := 0, normEps := 1 }
  let layer1 : FourierLayerParams 2 2 4 :=
    { specWeight := 0, convWeight := 1, convBias := 0,
      normScale := fun i ↦ if i.val = 0 then 1 else 0, normShift := 0, normEps := 1 }
  let layers : (l : Fin 2) → FourierLayerParams
      (channelSchedule (fun _ : Fin 2 ↦ 2) l.castSucc)
      (channelSchedule (fun _ : Fin 2 ↦ 2) l.succ) 4 :=
    Fin.cases layer0 (Fin.cases layer1 fun i ↦ Fin.elim0 i)
  let readout : ChannelReadoutParams 2 2 :=
    { weight1 := Matrix.of fun r c ↦ if r.val = 0 ∧ c.val = 0 then 1 else 0, bias1 := 0,
      weight2 := fun r ↦ if r.val = 0 then 1 else 0, bias2 := 0 }
  let params : FourierNeuralDecoderParams 3 6 4 2 (fun _ ↦ 2) 2 := ⟨W0, 0, layers, readout⟩
  have hsym : ∀ l : Fin 2, IsWeightConjugateSymmetric (params.layers l).specWeight := by
    intro l; fin_cases l
    · simp only [params, layers]
      exact isWeightConjugateSymmetric_extendHalfSpectrum
        (Whalf := fun i _ _ ↦ if i.val = 0 then (1 : ℂ) else 0)
        (fun i _ ↦ by split_ifs <;> simp) (fun _ i _ ↦ by split_ifs <;> simp)
    · change IsWeightConjugateSymmetric layer1.specWeight; intro _ _ _; simp [layer1]
  have heps : ∀ l : Fin 2, 0 < (params.layers l).normEps := fun l ↦ by
    fin_cases l <;> exact zero_lt_one
  let z₁ : EuclideanSpace ℝ (Fin 3) := 0
  let z₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j ↦ if j.val = 0 then 1 else 0
  refine ⟨params, z₁, z₂, hsym, heps, differentiable_fourierNeuralDecoder differentiable_id heps,
    continuous_fourierNeuralDecoder_relu heps, fun heq ↦ ?_⟩
  have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u 0) heq
  have hz1_lift : latentToInitialChannel 4 W0 0 z₁ = 0 := by
    ext c x
    have hcl : complexLinearLift W0 0 z₁ = 0 := by ext m; simp [complexLinearLift_apply, z₁]
    have hex : hermitianSpectrumFromLatent 4 W0 0 z₁ = 0 := by
      ext k; simp [hermitianSpectrumFromLatent_apply, extendHalfSpectrum1D_apply,
        realProjectSelfConjModes_apply, truncateOrZeroPad_apply, hcl]
    simp [latentToInitialChannel_apply, hex]
  have hz1_val : fourierNeuralDecoder id params z₁ 0 = 0 := by
    have hl0 : fourierLayer id layer0 0 = 0 := by
      ext i x; simp [fourierLayer_apply, channelLayerNorm_apply, channelMean_apply,
        oneByOneConv_apply, layer0]
    have hl1 : fourierLayer id layer1 0 = 0 := by
      ext i x; simp [fourierLayer_apply, channelLayerNorm_apply, channelMean_apply, layer1]
    change channelTwoLayerMLP id readout
      (fourierLayer id layer1 (fourierLayer id layer0 (latentToInitialChannel 4 W0 0 z₁))) 0 = 0
    rw [hz1_lift, hl0, hl1]; simp [channelTwoLayerMLP_apply, readout, Matrix.mulVec, dotProduct]
  have hz2_spec : hermitianSpectrumFromLatent 4 W0 0 z₂ =
      fun k : Fin 4 ↦ if k.val = 0 then (4 : ℂ) else 0 := by
    ext k; fin_cases k <;> simp [hermitianSpectrumFromLatent_apply, extendHalfSpectrum1D_apply,
      realProjectSelfConjModes_apply, truncateOrZeroPad_apply, W0, z₂]
  have hz2_init0 : latentToInitialChannel 4 W0 0 z₂ 0 0 = 1 := by
    rw [latentToInitialChannel_apply, hz2_spec, spatialIDFT_apply, Fin.sum_univ_four]; norm_num
  have hz2_l0_pos : 0 < fourierLayer id layer0 (latentToInitialChannel 4 W0 0 z₂) 0 0 := by
    have hmix_eq : specChannelMix layer0.specWeight
        (channelDFT (realToComplexChannels (latentToInitialChannel 4 W0 0 z₂))) =
        fun i : Fin 2 ↦ if i.val = 0 then
          spatialDFT (realToComplexChannels (latentToInitialChannel 4 W0 0 z₂) 0) else 0 := by
      ext i k; rw [specChannelMix_apply, Fin.sum_univ_one]
      fin_cases i <;> simp [layer0, extendHalfSpectrum_apply, extendHalfSpectrum1D_apply,
        channelDFT_apply]
    have hsc0 : specConvLayer layer0.specWeight (latentToInitialChannel 4 W0 0 z₂) 0 0 = 1 := by
      rw [specConvLayer_apply, hmix_eq]; simp only [Fin.val_zero, ↓reduceIte]
      rw [congrFun (spatialIDFT_spatialDFT (by decide : 0 < 4)
        (realToComplexChannels (latentToInitialChannel 4 W0 0 z₂) 0)) 0,
        realToComplexChannels_apply, Complex.ofReal_re, hz2_init0]
    have hsc1 : specConvLayer layer0.specWeight (latentToInitialChannel 4 W0 0 z₂) 1 0 = 0 := by
      rw [specConvLayer_apply, hmix_eq]; simp
    have hob : oneByOneConv layer0.convWeight layer0.convBias
        (latentToInitialChannel 4 W0 0 z₂) = 0 := by ext i x; simp [layer0, oneByOneConv_apply]
    have hmean0 : channelMean (specConvLayer layer0.specWeight
        (latentToInitialChannel 4 W0 0 z₂)) 0 = 1 / 2 := by
      rw [channelMean_apply, Fin.sum_univ_two, hsc0, hsc1]; norm_num
    rw [fourierLayer_apply, hob, add_zero, channelLayerNorm_apply]
    simp only [id_eq, layer0, Fin.val_zero, ↓reduceIte, Pi.zero_apply, one_mul, add_zero,
      hsc0, hmean0]
    exact div_pos (by norm_num)
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (channelVar_nonneg _ 0) zero_lt_one))
  have hz2_l0_1 : fourierLayer id layer0 (latentToInitialChannel 4 W0 0 z₂) 1 0 = 0 := by
    simp [fourierLayer_apply, channelLayerNorm_apply, layer0]
  have hz2_val_pos : 0 < fourierNeuralDecoder id params z₂ 0 := by
    set v1 := fourierLayer id layer0 (latentToInitialChannel 4 W0 0 z₂)
    have hv1_sum : specConvLayer layer1.specWeight v1 +
        oneByOneConv layer1.convWeight layer1.convBias v1 = v1 := by
      have hsc_z : specConvLayer layer1.specWeight v1 = 0 := by
        ext i x; simp [specConvLayer_apply, specChannelMix_apply, layer1]
      rw [hsc_z, zero_add]; exact oneByOneConv_one_zero v1
    have hl1_pos : 0 < fourierLayer id layer1 v1 0 0 := by
      have hmean1 : channelMean v1 0 = v1 0 0 / 2 := by
        rw [channelMean_apply, Fin.sum_univ_two, hz2_l0_1]; ring
      rw [fourierLayer_apply, hv1_sum, channelLayerNorm_apply]
      simp only [id_eq, layer1, Fin.val_zero, ↓reduceIte, Pi.zero_apply, one_mul, add_zero, hmean1]
      exact div_pos (by linarith [hz2_l0_pos])
        (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (channelVar_nonneg _ 0) zero_lt_one))
    set v2 := fourierLayer id layer1 v1
    have hv2 : 0 < v2 0 0 := hl1_pos
    change 0 < channelTwoLayerMLP id readout v2 0
    clear_value v2
    rw [channelTwoLayerMLP_apply, Fin.sum_univ_two]
    simpa [readout, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv2
  linarith [hcoord, hz1_val, hz2_val_pos]


end Papers.arxiv_2301_11961
