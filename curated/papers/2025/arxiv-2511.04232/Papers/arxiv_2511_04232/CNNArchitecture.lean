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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2511_04232.CNNDefs

import all PaperLib.NumericalAnalysis.NeuralNetwork.ConvolutionalNetwork.ResidualStability

/-!
# Lightweight CNN Architecture and Visual Localization Objective

Formalizes the properties of the 4-stage convolutional neural network architecture and empirical
mean-squared localization objective from Section 3 (`\eqref{eq1}`–`\eqref{eq10}`, Table 1
`\label{cnn:architecture}`) of Jindi Zhong, Ziyuan Guo, Hongxia Wang, and Huanshui Zhang,
*"An Efficient Algorithm for Learning-Based Visual Localization"* (`arXiv:2511.04232v1`), built on
canonical `PaperLib.NumericalAnalysis` carriers (`Conv2DLayer`, `relu`, `featureBatchNorm2D`,
`dropoutMaskEval`, `AffineLayer`, `ANNChain`) and `CNNDefs` inside `Papers.arxiv_2511_04232`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `maxPool2x2_def`, `maxPool2x2_apply`, `maxPool2x2_const`, `maxPool2x2_nonneg_of_nonneg`,
  `le_maxPool2x2_topLeft`, `maxPool2x2_le_of_le`: unfolding and structural properties of `2 × 2`
  stride-`2` max pooling (`\eqref{eq3}`).
* `dropoutMaskMeasure_def`, `isProbabilityMeasure_dropoutMaskMeasure`,
  `integral_dropoutMaskMeasure`, `integral_dropoutMaskEval`: Bernoulli mask probability measure and
  Bochner-integral unbiasedness of `NeuralNetwork.dropoutMaskEval` (`\eqref{eq6}`).
* `batchChannelMean2D_def`, `batchChannelVar2D_def`, `batchChannelVar2D_add_pos`,
  `sqrt_batchChannelVar2D_add_pos`, `batchChannelMean2D_standardized_eq_zero`,
  `batchChannelVar2D_standardized_lt_one`, `convRegBlock_def`: per-channel mini-batch
  normalization moments and regularization block unfolding (`\eqref{eq4}`, `\eqref{eq5}`).
* `VisualLocalizationCNN.fcChain_realize`, `VisualLocalizationCNN.forward_def`,
  `visualLocalizationParamDim`, `VisualLocalizationCNN.paramCount_eq`,
  `visualLocalizationParamDim_lt_resnet18_one_percent`, `flattenVisualLocalizationEquiv`,
  `visualLocalizationParamEquiv`, `finrank_visualLocalizationCNN`: Table 1 dimensions, `89,378`
  parameter count, and linear isomorphism onto `EuclideanSpace ℝ (Fin 89378)`
  (`\eqref{eq7}`–`\eqref{eq9}`, `Table 1`).
* `visualLocalizationObjective`, `regressionMseLoss_def`, `regressionMseLoss_self`,
  `regressionMseLoss_comm`, `regressionMseLoss_nonneg`, `regressionMseLoss_eq_zero_iff`,
  `visualLocalizationObjective_def`, `visualLocalizationObjective_nonneg`,
  `bddBelow_range_visualLocalizationObjective`, `visualLocalizationObjective_eq_zero_iff`:
  empirical MSE objective and nonnegativity (`\eqref{eq10}`).
* `benchmarkLocalizationCNN`, `benchmarkImageBatch`, `benchmarkLocalizationCNN_ne_zero`,
  `visualLocalizationParamEquiv_benchmark_ne_zero`, `benchmarkLocalizationCNN_forward_strict`,
  `benchmarkLocalizationCNN_forward_distinguishes`: non-degenerate end-to-end forward witness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_04232

open MeasureTheory NeuralNetwork PaperLib.NeuralNetwork
open scoped BigOperators ENNReal

/-! ### Two-dimensional `2 × 2` stride-`2` max pooling (`\eqref{eq3}`) -/

section MaxPool

variable {c inH inW hPool wPool : ℕ}

/-- Unfolding equation for `maxPool2x2`. -/
theorem maxPool2x2_def (hH : 2 * hPool ≤ inH) (hW : 2 * wPool ≤ inW)
    (R : Fin inH → Fin inW → Fin c → ℝ) :
    maxPool2x2 hH hW R = fun r s ch ↦
      max (max (R ⟨2 * r.1, by omega⟩ ⟨2 * s.1, by omega⟩ ch)
            (R ⟨2 * r.1, by omega⟩ ⟨2 * s.1 + 1, by omega⟩ ch))
        (max (R ⟨2 * r.1 + 1, by omega⟩ ⟨2 * s.1, by omega⟩ ch)
          (R ⟨2 * r.1 + 1, by omega⟩ ⟨2 * s.1 + 1, by omega⟩ ch)) := rfl

/-- Pointwise evaluation of `maxPool2x2`. -/
@[simp, grind =]
theorem maxPool2x2_apply (hH : 2 * hPool ≤ inH) (hW : 2 * wPool ≤ inW)
    (R : Fin inH → Fin inW → Fin c → ℝ) (r : Fin hPool) (s : Fin wPool) (ch : Fin c) :
    maxPool2x2 hH hW R r s ch =
      max (max (R ⟨2 * r.1, by omega⟩ ⟨2 * s.1, by omega⟩ ch)
            (R ⟨2 * r.1, by omega⟩ ⟨2 * s.1 + 1, by omega⟩ ch))
        (max (R ⟨2 * r.1 + 1, by omega⟩ ⟨2 * s.1, by omega⟩ ch)
          (R ⟨2 * r.1 + 1, by omega⟩ ⟨2 * s.1 + 1, by omega⟩ ch)) := rfl

/-- Characterization of `maxPool2x2` as a `Finset.sup'` over the `2 × 2` pooling window. -/
theorem maxPool2x2_eq_sup' (hH : 2 * hPool ≤ inH) (hW : 2 * wPool ≤ inW)
    (R : Fin inH → Fin inW → Fin c → ℝ) (r : Fin hPool) (s : Fin wPool) (ch : Fin c) :
    maxPool2x2 hH hW R r s ch =
      (Finset.univ : Finset (Fin 2 × Fin 2)).sup' Finset.univ_nonempty fun uv ↦
        R ⟨2 * r.1 + uv.1.1, by omega⟩ ⟨2 * s.1 + uv.2.1, by omega⟩ ch := by
  let f : Fin 2 × Fin 2 → ℝ := fun uv ↦
    R ⟨2 * r.1 + uv.1.1, by omega⟩ ⟨2 * s.1 + uv.2.1, by omega⟩ ch
  apply le_antisymm
  · rw [maxPool2x2_apply]
    exact max_le
      (max_le (Finset.le_sup' f (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2))))
        (Finset.le_sup' f (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))))
      (max_le (Finset.le_sup' f (Finset.mem_univ ((1 : Fin 2), (0 : Fin 2))))
        (Finset.le_sup' f (Finset.mem_univ ((1 : Fin 2), (1 : Fin 2)))))
  · refine Finset.sup'_le _ _ fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ _ ↦ ?_
    rw [maxPool2x2_apply]
    interval_cases u <;> interval_cases v
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)

/-- Every entry in the `2 × 2` stride-`2` pooling window is bounded above by `maxPool2x2`. -/
theorem le_maxPool2x2 (hH : 2 * hPool ≤ inH) (hW : 2 * wPool ≤ inW)
    (R : Fin inH → Fin inW → Fin c → ℝ)
    (r : Fin hPool) (s : Fin wPool) (ch : Fin c) (u v : Fin 2) :
    R ⟨2 * r.1 + u.1, by omega⟩ ⟨2 * s.1 + v.1, by omega⟩ ch ≤ maxPool2x2 hH hW R r s ch := by
  rw [maxPool2x2_eq_sup']
  exact Finset.le_sup'
    (fun uv : Fin 2 × Fin 2 ↦ R ⟨2 * r.1 + uv.1.1, by omega⟩ ⟨2 * s.1 + uv.2.1, by omega⟩ ch)
    (Finset.mem_univ (u, v))

/-- The top-left entry of the `2 × 2` pooling window is bounded above by `maxPool2x2`. -/
theorem le_maxPool2x2_topLeft (hH : 2 * hPool ≤ inH) (hW : 2 * wPool ≤ inW)
    (R : Fin inH → Fin inW → Fin c → ℝ)
    (r : Fin hPool) (s : Fin wPool) (ch : Fin c) :
    R ⟨2 * r.1, by omega⟩ ⟨2 * s.1, by omega⟩ ch ≤ maxPool2x2 hH hW R r s ch :=
  le_maxPool2x2 hH hW R r s ch 0 0

/-- Universal upper-bound characterization of `maxPool2x2`. -/
theorem maxPool2x2_le_iff (hH : 2 * hPool ≤ inH) (hW : 2 * wPool ≤ inW)
    (R : Fin inH → Fin inW → Fin c → ℝ)
    (r : Fin hPool) (s : Fin wPool) (ch : Fin c) (bound : ℝ) :
    maxPool2x2 hH hW R r s ch ≤ bound ↔
      ∀ u v : Fin 2, R ⟨2 * r.1 + u.1, by omega⟩ ⟨2 * s.1 + v.1, by omega⟩ ch ≤ bound := by
  rw [maxPool2x2_eq_sup', Finset.sup'_le_iff]
  exact ⟨fun hb u v ↦ hb (u, v) (Finset.mem_univ _), fun hb ⟨u, v⟩ _ ↦ hb u v⟩

/-- `maxPool2x2` is bounded by any uniform upper bound on its `2 × 2` pooling window. -/
theorem maxPool2x2_le_of_le (hH : 2 * hPool ≤ inH) (hW : 2 * wPool ≤ inW)
    {R : Fin inH → Fin inW → Fin c → ℝ} {r : Fin hPool} {s : Fin wPool} {ch : Fin c}
    {bound : ℝ}
    (h : ∀ u v : Fin 2, R ⟨2 * r.1 + u.1, by omega⟩ ⟨2 * s.1 + v.1, by omega⟩ ch ≤ bound) :
    maxPool2x2 hH hW R r s ch ≤ bound :=
  (maxPool2x2_le_iff hH hW R r s ch bound).mpr h

/-- Spatially constant feature maps are invariant under `maxPool2x2`. -/
theorem maxPool2x2_const (hH : 2 * hPool ≤ inH) (hW : 2 * wPool ≤ inW) (val : Fin c → ℝ)
    (r : Fin hPool) (s : Fin wPool) (ch : Fin c) :
    maxPool2x2 hH hW (fun _ _ ↦ val) r s ch = val ch := by
  simp [maxPool2x2_apply]

/-- `maxPool2x2` preserves pointwise nonnegativity on channel `ch`. -/
theorem maxPool2x2_nonneg_of_nonneg (hH : 2 * hPool ≤ inH) (hW : 2 * wPool ≤ inW)
    {R : Fin inH → Fin inW → Fin c → ℝ} {ch : Fin c}
    (hR : ∀ r' s', 0 ≤ R r' s' ch) (r : Fin hPool) (s : Fin wPool) :
    0 ≤ maxPool2x2 hH hW R r s ch :=
  (hR _ _).trans (le_maxPool2x2_topLeft hH hW R r s ch)

/-- Applying `maxPool2x2` after a ReLU-activated `Conv2DLayer` yields nonnegative outputs. -/
theorem maxPool2x2_evalAct_relu_nonneg {cIn cOut inH' inW' : ℕ}
    (hH : 2 * hPool ≤ validOutDim inH' 3) (hW : 2 * wPool ≤ validOutDim inW' 3)
    (conv : Conv2DLayer cIn cOut 3 3) (x : Fin inH' → Fin inW' → Fin cIn → ℝ)
    (r : Fin hPool) (s : Fin wPool) (ch : Fin cOut) :
    0 ≤ maxPool2x2 hH hW (conv.evalAct relu x) r s ch :=
  maxPool2x2_nonneg_of_nonneg hH hW (fun _ _ ↦ relu_nonneg _) r s

/-- Pointwise monotonicity of `maxPool2x2` on channel `ch`. -/
theorem maxPool2x2_mono (hH : 2 * hPool ≤ inH) (hW : 2 * wPool ≤ inW)
    {R₁ R₂ : Fin inH → Fin inW → Fin c → ℝ} {ch : Fin c}
    (hR : ∀ r' s', R₁ r' s' ch ≤ R₂ r' s' ch) (r : Fin hPool) (s : Fin wPool) :
    maxPool2x2 hH hW R₁ r s ch ≤ maxPool2x2 hH hW R₂ r s ch :=
  maxPool2x2_le_of_le hH hW fun u v ↦ (hR _ _).trans (le_maxPool2x2 hH hW R₂ r s ch u v)

/-- Positive homogeneity of `maxPool2x2` for nonnegative scalars `0 ≤ a`. -/
theorem maxPool2x2_smul_of_nonneg (hH : 2 * hPool ≤ inH) (hW : 2 * wPool ≤ inW)
    {a : ℝ} (ha : 0 ≤ a) (R : Fin inH → Fin inW → Fin c → ℝ)
    (r : Fin hPool) (s : Fin wPool) (ch : Fin c) :
    maxPool2x2 hH hW (a • R) r s ch = a * maxPool2x2 hH hW R r s ch := by
  simp only [maxPool2x2_apply, Pi.smul_apply, smul_eq_mul, mul_max_of_nonneg _ _ ha]

end MaxPool

/-! ### Bernoulli dropout mask measure and unbiasedness (`\eqref{eq6}`) -/

section Dropout

/-- Unfolding equation for `dropoutMaskMeasure`. -/
theorem dropoutMaskMeasure_def (p : ℝ) :
    dropoutMaskMeasure p =
      ENNReal.ofReal (1 - p) • Measure.dirac true + ENNReal.ofReal p • Measure.dirac false := rfl

/-- For `0 ≤ p ≤ 1`, `dropoutMaskMeasure p` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_dropoutMaskMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (dropoutMaskMeasure p) := by
  refine ⟨?_⟩
  simp only [dropoutMaskMeasure_def, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]

/-- Closed-form Bochner integral of `g : Bool → ℝ` against `dropoutMaskMeasure p` for
`0 ≤ p ≤ 1`. -/
theorem integral_dropoutMaskMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : Bool → ℝ) :
    ∫ b, g b ∂dropoutMaskMeasure p = (1 - p) * g true + p * g false := by
  have : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac true) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac false) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have htrue : Integrable g (ENNReal.ofReal (1 - p) • Measure.dirac true) := Integrable.of_finite
  have hfalse : Integrable g (ENNReal.ofReal p • Measure.dirac false) := Integrable.of_finite
  rw [dropoutMaskMeasure_def, integral_add_measure htrue hfalse, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0]

/-- Bochner-integral unbiasedness of `NeuralNetwork.dropoutMaskEval` under `dropoutMaskMeasure p`
for `0 ≤ p < 1`. -/
theorem integral_dropoutMaskEval {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (x : Fin d → ℝ) (j : Fin d) :
    ∫ b, dropoutMaskEval p (fun _ ↦ b) x j ∂dropoutMaskMeasure p = x j := by
  rw [integral_dropoutMaskMeasure hp0 hp1.le]
  simpa [dropoutMaskEval_apply] using dropout_unbiased_single hp1.ne (x j)

end Dropout

/-! ### Mini-batch normalization and convolutional block (`\eqref{eq4}`–`\eqref{eq5}`) -/

section BatchNormAndConvBlock

variable {batch h w cOut : ℕ}

/-- Unfolding equation for `batchChannelMean2D`. -/
theorem batchChannelMean2D_def (P : Fin batch → Fin h → Fin w → Fin cOut → ℝ) (c : Fin cOut) :
    batchChannelMean2D P c =
      (∑ n : Fin batch, ∑ r : Fin h, ∑ s : Fin w, P n r s c) / ((batch * h * w : ℕ) : ℝ) := by
  rw [batchChannelMean2D]

/-- Unfolding equation for `batchChannelVar2D`. -/
theorem batchChannelVar2D_def (P : Fin batch → Fin h → Fin w → Fin cOut → ℝ) (c : Fin cOut) :
    batchChannelVar2D P c =
      (∑ n : Fin batch, ∑ r : Fin h, ∑ s : Fin w, (P n r s c - batchChannelMean2D P c) ^ 2) /
        ((batch * h * w : ℕ) : ℝ) := by
  rw [batchChannelVar2D]

/-- Adding `0 < ε` makes `batchChannelVar2D P c + ε` strictly positive. -/
theorem batchChannelVar2D_add_pos {ε : ℝ} (hε : 0 < ε)
    (P : Fin batch → Fin h → Fin w → Fin cOut → ℝ) (c : Fin cOut) :
    0 < batchChannelVar2D P c + ε :=
  add_pos_of_nonneg_of_pos (batchChannelVar2D_nonneg P c) hε

/-- Strict positivity of `√(batchChannelVar2D P c + ε)` for `0 < ε`. -/
theorem sqrt_batchChannelVar2D_add_pos {ε : ℝ} (hε : 0 < ε)
    (P : Fin batch → Fin h → Fin w → Fin cOut → ℝ) (c : Fin cOut) :
    0 < Real.sqrt (batchChannelVar2D P c + ε) :=
  Real.sqrt_pos_of_pos (batchChannelVar2D_add_pos hε P c)

section NonemptyBatchSpatial

variable [NeZero batch] [NeZero h] [NeZero w]

/-- Empirical mean of a spatially and batchwise constant channel equals its value. -/
@[simp]
theorem batchChannelMean2D_const (val : Fin cOut → ℝ) (c : Fin cOut) :
    batchChannelMean2D (fun (_ : Fin batch) (_ : Fin h) (_ : Fin w) ↦ val) c = val c := by
  have hb : (batch : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne batch)
  have hh : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  have hw : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne w)
  simp only [batchChannelMean2D_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  field_simp

/-- Empirical variance of a spatially and batchwise constant channel vanishes. -/
@[simp]
theorem batchChannelVar2D_const (val : Fin cOut → ℝ) (c : Fin cOut) :
    batchChannelVar2D (fun (_ : Fin batch) (_ : Fin h) (_ : Fin w) ↦ val) c = 0 := by
  simp [batchChannelVar2D_def]

private theorem sum_sub_batchChannelMean2D (P : Fin batch → Fin h → Fin w → Fin cOut → ℝ)
    (c : Fin cOut) :
    (∑ n : Fin batch, ∑ r : Fin h, ∑ s : Fin w, (P n r s c - batchChannelMean2D P c)) = 0 := by
  have hb : (batch : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne batch)
  have hh : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  have hw : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne w)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [batchChannelMean2D_def]
  have hmul : (batch : ℝ) * ((h : ℝ) * ((w : ℝ) *
      ((∑ n : Fin batch, ∑ r : Fin h, ∑ s : Fin w, P n r s c) /
        ((batch * h * w : ℕ) : ℝ)))) =
      ∑ n : Fin batch, ∑ r : Fin h, ∑ s : Fin w, P n r s c := by
    push_cast
    field_simp
  rw [hmul, sub_self]

/-- Equivariance of `batchChannelMean2D` under channelwise additive translations. -/
theorem batchChannelMean2D_add_channel (P : Fin batch → Fin h → Fin w → Fin cOut → ℝ)
    (δ : Fin cOut → ℝ) (c : Fin cOut) :
    batchChannelMean2D (fun n r s c' ↦ P n r s c' + δ c') c =
      batchChannelMean2D P c + δ c := by
  have hconst := batchChannelMean2D_const (batch := batch) (h := h) (w := w) δ c
  simp only [batchChannelMean2D_def, Finset.sum_add_distrib, add_div] at hconst ⊢
  rw [hconst]

/-- Shift invariance of `batchChannelVar2D` under channelwise additive translations. -/
theorem batchChannelVar2D_add_channel (P : Fin batch → Fin h → Fin w → Fin cOut → ℝ)
    (δ : Fin cOut → ℝ) (c : Fin cOut) :
    batchChannelVar2D (fun n r s c' ↦ P n r s c' + δ c') c = batchChannelVar2D P c := by
  simp only [batchChannelVar2D_def, batchChannelMean2D_add_channel, add_sub_add_right_eq_sub]

/-- Per-channel empirical mean of `featureBatchNorm2D` with mini-batch statistics equals `shift c`.
-/
theorem batchChannelMean2D_featureBatchNorm2D (scale shift : Fin cOut → ℝ) (ε : ℝ)
    (P : Fin batch → Fin h → Fin w → Fin cOut → ℝ) (c : Fin cOut) :
    batchChannelMean2D
      (fun n ↦ featureBatchNorm2D
        { mean := batchChannelMean2D P, var := batchChannelVar2D P,
          scale := scale, shift := shift, eps := ε } (P n)) c = shift c := by
  have hξ := batchChannelMean2D_const (batch := batch) (h := h) (w := w) shift c
  rw [batchChannelMean2D_def] at hξ ⊢
  simp only [featureBatchNorm2D_apply, Finset.sum_add_distrib, add_div]
  have hzero : (∑ n : Fin batch, ∑ r : Fin h, ∑ s : Fin w,
      scale c * ((P n r s c - batchChannelMean2D P c) /
        Real.sqrt (batchChannelVar2D P c + ε))) = 0 := by
    simp only [← Finset.mul_sum, div_eq_mul_inv, ← Finset.sum_mul,
      sum_sub_batchChannelMean2D (batch := batch) (h := h) (w := w) P c, zero_mul, mul_zero]
  rw [hzero, zero_div, zero_add, hξ]

/-- The empirical mean of standardized activations (`scale = 1`, `shift = 0`) vanishes on every
channel (`\eqref{eq4}`). -/
theorem batchChannelMean2D_standardized_eq_zero (ε : ℝ)
    (P : Fin batch → Fin h → Fin w → Fin cOut → ℝ) (c : Fin cOut) :
    batchChannelMean2D
      (fun n ↦ featureBatchNorm2D
        { mean := batchChannelMean2D P, var := batchChannelVar2D P,
          scale := fun _ ↦ 1, shift := 0, eps := ε } (P n)) c = 0 :=
  batchChannelMean2D_featureBatchNorm2D (fun _ ↦ 1) 0 ε P c

/-- Closed-form empirical variance `σ²_c / (σ²_c + ε)` of standardized activations (`0 < ε`). -/
theorem batchChannelVar2D_standardized_eq {ε : ℝ} (hε : 0 < ε)
    (P : Fin batch → Fin h → Fin w → Fin cOut → ℝ) (c : Fin cOut) :
    batchChannelVar2D
      (fun n ↦ featureBatchNorm2D
        { mean := batchChannelMean2D P, var := batchChannelVar2D P,
          scale := fun _ ↦ 1, shift := 0, eps := ε } (P n)) c =
      batchChannelVar2D P c / (batchChannelVar2D P c + ε) := by
  have hpos : 0 ≤ batchChannelVar2D P c + ε := (batchChannelVar2D_add_pos hε P c).le
  rw [batchChannelVar2D_def, batchChannelMean2D_standardized_eq_zero]
  have hsq : ∀ n r s,
      (featureBatchNorm2D
        { mean := batchChannelMean2D P, var := batchChannelVar2D P,
          scale := fun _ ↦ 1, shift := 0, eps := ε } (P n) r s c - 0) ^ 2 =
        (P n r s c - batchChannelMean2D P c) ^ 2 / (batchChannelVar2D P c + ε) := by
    intro n r s
    simp only [featureBatchNorm2D_apply, one_mul, Pi.zero_apply, add_zero, sub_zero, div_pow,
      Real.sq_sqrt hpos]
  simp only [hsq, ← Finset.sum_div]
  rw [batchChannelVar2D_def]
  ring

/-- For `0 < ε`, the empirical variance of standardized mini-batch activations is strictly bounded
by `1` (`\eqref{eq4}`). -/
theorem batchChannelVar2D_standardized_lt_one {ε : ℝ} (hε : 0 < ε)
    (P : Fin batch → Fin h → Fin w → Fin cOut → ℝ) (c : Fin cOut) :
    batchChannelVar2D
      (fun n ↦ featureBatchNorm2D
        { mean := batchChannelMean2D P, var := batchChannelVar2D P,
          scale := fun _ ↦ 1, shift := 0, eps := ε } (P n)) c < 1 := by
  rw [batchChannelVar2D_standardized_eq hε]
  exact (div_lt_one (batchChannelVar2D_add_pos hε P c)).mpr (lt_add_of_pos_right _ hε)

/-- Exact empirical variance `(scale c)^2 * (σ²_c / (σ²_c + ε))` of `featureBatchNorm2D`
(`\eqref{eq5}`). -/
theorem batchChannelVar2D_featureBatchNorm2D {ε : ℝ} (hε : 0 < ε)
    (scale shift : Fin cOut → ℝ)
    (P : Fin batch → Fin h → Fin w → Fin cOut → ℝ) (c : Fin cOut) :
    batchChannelVar2D
      (fun n ↦ featureBatchNorm2D
        { mean := batchChannelMean2D P, var := batchChannelVar2D P,
          scale := scale, shift := shift, eps := ε } (P n)) c =
      (scale c) ^ 2 * (batchChannelVar2D P c / (batchChannelVar2D P c + ε)) := by
  have hpos : 0 ≤ batchChannelVar2D P c + ε := (batchChannelVar2D_add_pos hε P c).le
  rw [batchChannelVar2D_def, batchChannelMean2D_featureBatchNorm2D]
  have hsq : ∀ n r s,
      (featureBatchNorm2D
        { mean := batchChannelMean2D P, var := batchChannelVar2D P,
          scale := scale, shift := shift, eps := ε } (P n) r s c - shift c) ^ 2 =
        (scale c) ^ 2 * ((P n r s c - batchChannelMean2D P c) ^ 2 /
          (batchChannelVar2D P c + ε)) := by
    intro n r s
    simp only [featureBatchNorm2D_apply, add_sub_cancel_right, mul_pow, div_pow, Real.sq_sqrt hpos]
  simp only [hsq, ← Finset.mul_sum, ← Finset.sum_div]
  rw [batchChannelVar2D_def]
  ring

end NonemptyBatchSpatial

/-- Unfolding equation for `convRegBlock`. -/
theorem convRegBlock_def {cIn inH inW hPool wPool : ℕ}
    (hH : 2 * hPool ≤ validOutDim inH 3) (hW : 2 * wPool ≤ validOutDim inW 3)
    (conv : Conv2DLayer cIn cOut 3 3) (scale shift : Fin cOut → ℝ) (ε p : ℝ)
    (mask : Fin batch → Fin hPool → Fin wPool → Fin cOut → Bool)
    (X : Fin batch → Fin inH → Fin inW → Fin cIn → ℝ) :
    convRegBlock hH hW conv scale shift ε p mask X =
      fun n r s c ↦ dropoutMaskEval p (mask n r s)
        (featureBatchNorm2D
          { mean := batchChannelMean2D (fun n' ↦ maxPool2x2 hH hW (conv.evalAct relu (X n'))),
            var := batchChannelVar2D (fun n' ↦ maxPool2x2 hH hW (conv.evalAct relu (X n'))),
            scale := scale, shift := shift, eps := ε }
          (maxPool2x2 hH hW (conv.evalAct relu (X n))) r s) c :=
  rfl

end BatchNormAndConvBlock

/-! ### Table 1 spatial dimensions, flattening, and `VisualLocalizationCNN` parameter space -/

section Architecture

/-- Table 1 Stage 1 valid convolution output dimension `128 → 126` (`2 * 63 ≤ 126`). -/
theorem table1_stage1_validOutDim : validOutDim 128 3 = 126 ∧ 2 * 63 ≤ validOutDim 128 3 := by
  decide

/-- Table 1 Stage 2 valid convolution output dimension `63 → 61` (`2 * 30 ≤ 61`). -/
theorem table1_stage2_validOutDim : validOutDim 63 3 = 61 ∧ 2 * 30 ≤ validOutDim 63 3 := by
  decide

/-- Table 1 Stage 3 valid convolution output dimension `30 → 28` (`2 * 14 ≤ 28`). -/
theorem table1_stage3_validOutDim : validOutDim 30 3 = 28 ∧ 2 * 14 ≤ validOutDim 30 3 := by
  decide

/-- Table 1 Stage 4 valid convolution output dimension `14 → 12` (`2 * 6 ≤ 12`). -/
theorem table1_stage4_validOutDim : validOutDim 14 3 = 12 ∧ 2 * 6 ≤ validOutDim 14 3 := by
  decide

@[simp, grind =]
theorem VisualLocalizationMask.keepAll_mask1 {batch : ℕ}
    (n : Fin batch) (r s : Fin 63) (c : Fin 8) :
    (VisualLocalizationMask.keepAll batch).mask1 n r s c = true := rfl

@[simp, grind =]
theorem VisualLocalizationMask.keepAll_mask2 {batch : ℕ}
    (n : Fin batch) (r s : Fin 30) (c : Fin 16) :
    (VisualLocalizationMask.keepAll batch).mask2 n r s c = true := rfl

@[simp, grind =]
theorem VisualLocalizationMask.keepAll_mask3 {batch : ℕ}
    (n : Fin batch) (r s : Fin 14) (c : Fin 32) :
    (VisualLocalizationMask.keepAll batch).mask3 n r s c = true := rfl

@[simp, grind =]
theorem VisualLocalizationMask.keepAll_mask4 {batch : ℕ}
    (n : Fin batch) (r s : Fin 6) (c : Fin 32) :
    (VisualLocalizationMask.keepAll batch).mask4 n r s c = true := rfl

@[simp, grind =]
theorem flattenFeatureMap6x6x32_apply_idx (D : Fin 6 → Fin 6 → Fin 32 → ℝ)
    (r s : Fin 6) (c : Fin 32) :
    flattenFeatureMap6x6x32 D (flattenIdx6x6x32 (r, s, c)) = D r s c := by
  change featureMapEuclidEquiv 6 6 32 D (flattenIdx6x6x32.symm (flattenIdx6x6x32 (r, s, c))) =
    D r s c
  simp

@[simp, grind =]
theorem flattenFeatureMap6x6x32_symm_apply (v : Fin 1152 → ℝ)
    (r s : Fin 6) (c : Fin 32) :
    flattenFeatureMap6x6x32.symm v r s c = v (flattenIdx6x6x32 (r, s, c)) := by
  change ((featureMapEuclidEquiv 6 6 32).symm (WithLp.toLp 2 (v ∘ flattenIdx6x6x32))) r s c =
    v (flattenIdx6x6x32 (r, s, c))
  simp

/-- Parseval identity: `flattenFeatureMap6x6x32` preserves the sum of squared entries. -/
theorem sum_sq_flattenFeatureMap6x6x32 (D : Fin 6 → Fin 6 → Fin 32 → ℝ) :
    (∑ k : Fin 1152, (flattenFeatureMap6x6x32 D k) ^ 2) =
      ∑ r : Fin 6, ∑ s : Fin 6, ∑ c : Fin 32, (D r s c) ^ 2 := by
  rw [← flattenIdx6x6x32.sum_comp (fun k ↦ (flattenFeatureMap6x6x32 D k) ^ 2)]
  simp only [Fintype.sum_prod_type, flattenFeatureMap6x6x32_apply_idx]

/-- Closed-form two-layer ReLU MLP realization of `VisualLocalizationCNN.fcChain`
(`\eqref{eq7}`–`\eqref{eq9}`). -/
theorem VisualLocalizationCNN.fcChain_realize (net : VisualLocalizationCNN)
    (x : Fin 1152 → ℝ) :
    net.fcChain.realize relu x = net.fc2.eval (multidimAct relu (net.fc1.eval x)) := rfl

/-- Unfolding equation for `VisualLocalizationCNN.convFeatures`. -/
theorem VisualLocalizationCNN.convFeatures_def {batch : ℕ} (net : VisualLocalizationCNN)
    (ε p : ℝ) (masks : VisualLocalizationMask batch)
    (inputs : Fin batch → Fin 128 → Fin 128 → Fin 3 → ℝ) :
    net.convFeatures ε p masks inputs =
      let d1 := convRegBlock (by decide) (by decide)
        net.conv1 net.bn1Scale net.bn1Shift ε p masks.mask1 inputs
      let d2 := convRegBlock (by decide) (by decide)
        net.conv2 net.bn2Scale net.bn2Shift ε p masks.mask2 d1
      let d3 := convRegBlock (by decide) (by decide)
        net.conv3 net.bn3Scale net.bn3Shift ε p masks.mask3 d2
      convRegBlock (by decide) (by decide) net.conv4 net.bn4Scale net.bn4Shift ε p masks.mask4 d3 :=
  rfl

/-- Unfolding equation for `VisualLocalizationCNN.forward`. -/
theorem VisualLocalizationCNN.forward_def {batch : ℕ} (net : VisualLocalizationCNN)
    (ε p : ℝ) (masks : VisualLocalizationMask batch)
    (inputs : Fin batch → Fin 128 → Fin 128 → Fin 3 → ℝ) (n : Fin batch) :
    net.forward ε p masks inputs n =
      net.fcChain.realize relu (flattenFeatureMap6x6x32 (net.convFeatures ε p masks inputs n)) :=
  rfl

/-- Explicit fully connected evaluation of `VisualLocalizationCNN.forward`
(`\eqref{eq7}`–`\eqref{eq9}`). -/
theorem VisualLocalizationCNN.forward_eq_fc {batch : ℕ} (net : VisualLocalizationCNN)
    (ε p : ℝ) (masks : VisualLocalizationMask batch)
    (inputs : Fin batch → Fin 128 → Fin 128 → Fin 3 → ℝ) (n : Fin batch) :
    net.forward ε p masks inputs n =
      net.fc2.eval (multidimAct relu (net.fc1.eval
        (flattenFeatureMap6x6x32 (net.convFeatures ε p masks inputs n)))) :=
  rfl

/-- Linear equivalence concatenating two finite real coordinate vectors into `Fin (m + n) → ℝ`. -/
@[expose] def appendFinVec (m n : ℕ) : ((Fin m → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin (m + n) → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) ℝ ℝ).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm)

/-- Row-major linear equivalence flattening an `m × n` real matrix into `Fin (m * n) → ℝ`. -/
@[expose] def flattenMatrix (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] (Fin (m * n) → ℝ) where
  toFun M k := M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v := Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
  left_inv M := by ext i j; simp
  right_inv v := by ext k; simp only [Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear equivalence flattening a `cOut × kH × kW × cIn` convolutional kernel tensor. -/
@[expose] def flattenConvKernel (cIn cOut kH kW : ℕ) :
    (Fin cOut → Fin kH → Fin kW → Fin cIn → ℝ) ≃ₗ[ℝ]
      (Fin (cOut * (kH * (kW * cIn))) → ℝ) :=
  let eIdx : (Fin cOut × Fin kH × Fin kW × Fin cIn) ≃ Fin (cOut * (kH * (kW * cIn))) :=
    (Equiv.prodCongrRight fun _ ↦
      (Equiv.prodCongrRight fun _ ↦ (finProdFinEquiv : Fin kW × Fin cIn ≃ Fin (kW * cIn))).trans
        finProdFinEquiv).trans finProdFinEquiv
  { toFun := fun W k ↦
      W (eIdx.symm k).1 (eIdx.symm k).2.1 (eIdx.symm k).2.2.1 (eIdx.symm k).2.2.2
    invFun := fun v c kh kw i ↦ v (eIdx (c, kh, kw, i))
    left_inv := fun W ↦ by ext c kh kw i; simp
    right_inv := fun v ↦ by ext k; simp
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-- Coordinate equivalence flattening a `Conv2DLayer cIn cOut kH kW`. -/
@[expose] def flattenConv2DLayerEquiv (cIn cOut kH kW : ℕ) :
    Conv2DLayer cIn cOut kH kW ≃ (Fin (cOut * (kH * (kW * cIn)) + cOut) → ℝ) where
  toFun L := appendFinVec _ _ (flattenConvKernel cIn cOut kH kW L.kernel, L.bias)
  invFun v :=
    let p := (appendFinVec (cOut * (kH * (kW * cIn))) cOut).symm v
    ⟨(flattenConvKernel cIn cOut kH kW).symm p.1, p.2⟩
  left_inv L := by cases L; simp
  right_inv v := by simp

/-- Coordinate equivalence flattening a `Conv2DLayer cIn cOut 3 3` and its batch-norm affine
pair. -/
@[expose] def flattenConvBnStageEquiv (cIn cOut : ℕ) :
    (Conv2DLayer cIn cOut 3 3 × (Fin cOut → ℝ) × (Fin cOut → ℝ)) ≃
      (Fin (cOut * (3 * (3 * cIn)) + cOut + (cOut + cOut)) → ℝ) :=
  (Equiv.prodCongr (flattenConv2DLayerEquiv cIn cOut 3 3)
    (appendFinVec cOut cOut).toEquiv).trans
    (appendFinVec (cOut * (3 * (3 * cIn)) + cOut) (cOut + cOut)).toEquiv

/-- Coordinate equivalence flattening an `AffineLayer dIn dOut`. -/
@[expose] def flattenAffineLayerEquiv (dIn dOut : ℕ) :
    AffineLayer dIn dOut ≃ (Fin (dOut * dIn + dOut) → ℝ) where
  toFun L := appendFinVec (dOut * dIn) dOut (flattenMatrix dOut dIn L.weight, L.bias)
  invFun v :=
    let p := (appendFinVec (dOut * dIn) dOut).symm v
    ⟨(flattenMatrix dOut dIn).symm p.1, p.2⟩
  left_inv L := by cases L; simp
  right_inv v := by simp

/-- Total number of learnable scalar parameters (`89,378`) of `VisualLocalizationCNN`. -/
@[expose] def visualLocalizationParamDim : ℕ := 89378

/-- Exact layer-by-layer decomposition of `visualLocalizationParamDim` across the four
convolutional + batch-normalization stages and two fully connected layers (`Table 1`). -/
theorem visualLocalizationParamDim_eq :
    visualLocalizationParamDim =
      8 * (3 * 3 * 3 + 1) + (8 + 8) +
      16 * (3 * 3 * 8 + 1) + (16 + 16) +
      32 * (3 * 3 * 16 + 1) + (32 + 32) +
      32 * (3 * 3 * 32 + 1) + (32 + 32) +
      64 * (1152 + 1) + 2 * (64 + 1) := rfl

/-- Exact parameter count of any `net : VisualLocalizationCNN`. -/
theorem VisualLocalizationCNN.paramCount_eq (net : VisualLocalizationCNN) :
    net.paramCount = visualLocalizationParamDim := by
  change net.conv1.paramCount + 16 + net.conv2.paramCount + 32 +
    net.conv3.paramCount + 64 + net.conv4.paramCount + 64 +
    net.fc1.paramCount + net.fc2.paramCount = visualLocalizationParamDim
  simp only [Conv2DLayer.paramCount_eq, AffineLayer.paramCount_eq, visualLocalizationParamDim]

/-- The parameter count `89,378` is strictly under `1%` (`117,000`) of ResNet-18's `~11.7M`
parameters. -/
theorem visualLocalizationParamDim_lt_resnet18_one_percent :
    visualLocalizationParamDim < 117000 := by decide

/-- Coordinate bijection flattening `VisualLocalizationCNN` into
`Fin visualLocalizationParamDim → ℝ`. -/
@[expose] def flattenVisualLocalizationEquiv :
    VisualLocalizationCNN ≃ (Fin visualLocalizationParamDim → ℝ) where
  toFun x :=
    appendFinVec 240 89138
      (flattenConvBnStageEquiv 3 8 (x.conv1, x.bn1Scale, x.bn1Shift),
       appendFinVec 1200 87938
         (flattenConvBnStageEquiv 8 16 (x.conv2, x.bn2Scale, x.bn2Shift),
          appendFinVec 4704 83234
            (flattenConvBnStageEquiv 16 32 (x.conv3, x.bn3Scale, x.bn3Shift),
             appendFinVec 9312 73922
               (flattenConvBnStageEquiv 32 32 (x.conv4, x.bn4Scale, x.bn4Shift),
                appendFinVec 73792 130
                  (flattenAffineLayerEquiv 1152 64 x.fc1,
                   flattenAffineLayerEquiv 64 2 x.fc2)))))
  invFun v :=
    let s1 := (appendFinVec 240 89138).symm v
    let b1 := (flattenConvBnStageEquiv 3 8).symm s1.1
    let s2 := (appendFinVec 1200 87938).symm s1.2
    let b2 := (flattenConvBnStageEquiv 8 16).symm s2.1
    let s3 := (appendFinVec 4704 83234).symm s2.2
    let b3 := (flattenConvBnStageEquiv 16 32).symm s3.1
    let s4 := (appendFinVec 9312 73922).symm s3.2
    let b4 := (flattenConvBnStageEquiv 32 32).symm s4.1
    let s5 := (appendFinVec 73792 130).symm s4.2
    ⟨b1.1, b1.2.1, b1.2.2, b2.1, b2.2.1, b2.2.2, b3.1, b3.2.1, b3.2.2, b4.1, b4.2.1, b4.2.2,
     (flattenAffineLayerEquiv 1152 64).symm s5.1, (flattenAffineLayerEquiv 64 2).symm s5.2⟩
  left_inv x := by cases x; simp
  right_inv v := by
    simp only [Prod.mk.eta, Equiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact (appendFinVec 240 89138).apply_symm_apply v

/-- Additive commutative group structure on `VisualLocalizationCNN`, transported coordinatewise
along `flattenVisualLocalizationEquiv`. -/
noncomputable instance instAddCommGroupVisualLocalizationCNN : AddCommGroup VisualLocalizationCNN :=
  flattenVisualLocalizationEquiv.addCommGroup

/-- Additive isomorphism between `VisualLocalizationCNN` and
`Fin visualLocalizationParamDim → ℝ`. -/
@[expose] noncomputable def flattenVisualLocalizationAddEquiv :
    VisualLocalizationCNN ≃+ (Fin visualLocalizationParamDim → ℝ) :=
  flattenVisualLocalizationEquiv.addEquiv

/-- Real vector space structure on `VisualLocalizationCNN`. -/
noncomputable instance instModuleRealVisualLocalizationCNN : Module ℝ VisualLocalizationCNN :=
  AddEquiv.module ℝ flattenVisualLocalizationAddEquiv

/-- Linear equivalence flattening `VisualLocalizationCNN` into
`Fin visualLocalizationParamDim → ℝ`. -/
@[expose] noncomputable def flattenVisualLocalizationCNN :
    VisualLocalizationCNN ≃ₗ[ℝ] (Fin visualLocalizationParamDim → ℝ) :=
  AddEquiv.linearEquiv ℝ flattenVisualLocalizationAddEquiv

/-- Explicit linear equivalence identifying `VisualLocalizationCNN` with
`EuclideanSpace ℝ (Fin visualLocalizationParamDim)`. -/
@[expose] noncomputable def visualLocalizationParamEquiv :
    VisualLocalizationCNN ≃ₗ[ℝ] EuclideanSpace ℝ (Fin visualLocalizationParamDim) :=
  flattenVisualLocalizationCNN.trans
    (EuclideanSpace.equiv (Fin visualLocalizationParamDim) ℝ).symm.toLinearEquiv

/-- Exact real vector-space dimension `Module.finrank ℝ VisualLocalizationCNN = 89,378`. -/
theorem finrank_visualLocalizationCNN :
    Module.finrank ℝ VisualLocalizationCNN = visualLocalizationParamDim := by
  rw [visualLocalizationParamEquiv.finrank_eq, finrank_euclideanSpace_fin]

/-- Zero parameter network has zero `fc2` bias. -/
@[simp]
theorem VisualLocalizationCNN.zero_fc2_bias : (0 : VisualLocalizationCNN).fc2.bias = 0 := by
  have h0 : flattenVisualLocalizationEquiv (0 : VisualLocalizationCNN) = 0 :=
    flattenVisualLocalizationCNN.map_zero
  simp only [flattenVisualLocalizationEquiv] at h0
  have h1 := (LinearEquiv.map_eq_zero_iff (appendFinVec 240 89138)).mp h0
  have h2 := (LinearEquiv.map_eq_zero_iff (appendFinVec 1200 87938)).mp (congrArg Prod.snd h1)
  have h3 := (LinearEquiv.map_eq_zero_iff (appendFinVec 4704 83234)).mp (congrArg Prod.snd h2)
  have h4 := (LinearEquiv.map_eq_zero_iff (appendFinVec 9312 73922)).mp (congrArg Prod.snd h3)
  have h5 := (LinearEquiv.map_eq_zero_iff (appendFinVec 73792 130)).mp (congrArg Prod.snd h4)
  have hfc2 := congrArg Prod.snd h5
  simp only [flattenAffineLayerEquiv, Prod.snd_zero] at hfc2
  exact congrArg Prod.snd ((LinearEquiv.map_eq_zero_iff (appendFinVec (2 * 64) 2)).mp hfc2)

end Architecture

/-! ### Empirical MSE localization objective (`\eqref{eq10}`) and non-degenerate witness -/

section Objective

/-- Empirical visual localization training objective on
`EuclideanSpace ℝ (Fin visualLocalizationParamDim)`, composing `visualLocalizationParamEquiv.symm`
with `VisualLocalizationCNN.forward` and `regressionMseLoss` (`\eqref{eq10}`). -/
@[expose] noncomputable def visualLocalizationObjective {batch : ℕ} (ε p : ℝ)
    (masks : VisualLocalizationMask batch)
    (inputs : Fin batch → Fin 128 → Fin 128 → Fin 3 → ℝ)
    (targets : Fin batch → Fin 2 → ℝ)
    (θ : EuclideanSpace ℝ (Fin visualLocalizationParamDim)) : ℝ :=
  regressionMseLoss ((visualLocalizationParamEquiv.symm θ).forward ε p masks inputs) targets

/-- Unfolding equation for `regressionMseLoss`. -/
theorem regressionMseLoss_def {batch : ℕ} (yHat yTrue : Fin batch → Fin 2 → ℝ) :
    regressionMseLoss yHat yTrue =
      (batch : ℝ)⁻¹ * ∑ n : Fin batch, ∑ j : Fin 2, (yHat n j - yTrue n j) ^ 2 := rfl

/-- Unfolding equation for `visualLocalizationObjective`. -/
theorem visualLocalizationObjective_def {batch : ℕ} (ε p : ℝ)
    (masks : VisualLocalizationMask batch)
    (inputs : Fin batch → Fin 128 → Fin 128 → Fin 3 → ℝ)
    (targets : Fin batch → Fin 2 → ℝ)
    (θ : EuclideanSpace ℝ (Fin visualLocalizationParamDim)) :
    visualLocalizationObjective ε p masks inputs targets θ =
      regressionMseLoss ((visualLocalizationParamEquiv.symm θ).forward ε p masks inputs) targets :=
  rfl

/-- Empirical MSE loss vanishes when predictions match targets identically. -/
@[simp, grind =]
theorem regressionMseLoss_self {batch : ℕ} (y : Fin batch → Fin 2 → ℝ) :
    regressionMseLoss y y = 0 := by
  rw [regressionMseLoss_def]
  simp

/-- Symmetry of `regressionMseLoss` in predicted and target coordinates. -/
theorem regressionMseLoss_comm {batch : ℕ} (yHat yTrue : Fin batch → Fin 2 → ℝ) :
    regressionMseLoss yHat yTrue = regressionMseLoss yTrue yHat := by
  simp only [regressionMseLoss_def]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Global nonnegativity `0 ≤ regressionMseLoss yHat yTrue`. -/
theorem regressionMseLoss_nonneg {batch : ℕ} (yHat yTrue : Fin batch → Fin 2 → ℝ) :
    0 ≤ regressionMseLoss yHat yTrue := by
  rw [regressionMseLoss_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg batch)) ?_
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Global nonnegativity `0 ≤ visualLocalizationObjective ... θ`, establishing the lower bound
`f* = 0` on `EuclideanSpace ℝ (Fin visualLocalizationParamDim)`. -/
theorem visualLocalizationObjective_nonneg {batch : ℕ} (ε p : ℝ)
    (masks : VisualLocalizationMask batch)
    (inputs : Fin batch → Fin 128 → Fin 128 → Fin 3 → ℝ)
    (targets : Fin batch → Fin 2 → ℝ)
    (θ : EuclideanSpace ℝ (Fin visualLocalizationParamDim)) :
    0 ≤ visualLocalizationObjective ε p masks inputs targets θ :=
  regressionMseLoss_nonneg _ _

/-- The range of `visualLocalizationObjective` is bounded below on parameter space. -/
theorem bddBelow_range_visualLocalizationObjective {batch : ℕ} (ε p : ℝ)
    (masks : VisualLocalizationMask batch)
    (inputs : Fin batch → Fin 128 → Fin 128 → Fin 3 → ℝ)
    (targets : Fin batch → Fin 2 → ℝ) :
    BddBelow (Set.range (visualLocalizationObjective ε p masks inputs targets)) :=
  ⟨0, by rintro _ ⟨θ, rfl⟩; exact visualLocalizationObjective_nonneg ε p masks inputs targets θ⟩

/-- For a nonempty mini-batch (`[NeZero batch]`), `regressionMseLoss yHat yTrue = 0` holds iff
`yHat = yTrue`. -/
@[simp, grind =]
theorem regressionMseLoss_eq_zero_iff {batch : ℕ} [NeZero batch]
    {yHat yTrue : Fin batch → Fin 2 → ℝ} :
    regressionMseLoss yHat yTrue = 0 ↔ yHat = yTrue := by
  constructor
  · intro h
    have hbatch : ((batch : ℝ))⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne batch))
    rw [regressionMseLoss_def, mul_eq_zero] at h
    have hsum := h.resolve_left hbatch
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      at hsum
    ext n j
    have hsum_n := hsum n (Finset.mem_univ n)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum_n
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum_n j (Finset.mem_univ j)))
  · rintro rfl; exact regressionMseLoss_self _

/-- For a nonempty mini-batch (`[NeZero batch]`), `visualLocalizationObjective` vanishes at `θ` iff
the network predictions match `targets` identically. -/
theorem visualLocalizationObjective_eq_zero_iff {batch : ℕ} [NeZero batch]
    (ε p : ℝ) (masks : VisualLocalizationMask batch)
    (inputs : Fin batch → Fin 128 → Fin 128 → Fin 3 → ℝ)
    (targets : Fin batch → Fin 2 → ℝ)
    (θ : EuclideanSpace ℝ (Fin visualLocalizationParamDim)) :
    visualLocalizationObjective ε p masks inputs targets θ = 0 ↔
      (visualLocalizationParamEquiv.symm θ).forward ε p masks inputs = targets :=
  regressionMseLoss_eq_zero_iff

/-- Top-left `(0, 0)`-indicator `3 × 3` convolutional kernel tensor across all channel pairs. -/
@[expose] def unitCornerKernel (cIn cOut : ℕ) : Fin cOut → Fin 3 → Fin 3 → Fin cIn → ℝ :=
  fun _ kh kw _ ↦ if kh = 0 ∧ kw = 0 then 1 else 0

/-- Concrete non-zero `VisualLocalizationCNN` witness built from `Conv2DLayer` and `AffineLayer`. -/
@[expose] def benchmarkLocalizationCNN : VisualLocalizationCNN :=
  { conv1 := ⟨unitCornerKernel 3 8, 0⟩, bn1Scale := fun _ ↦ 1, bn1Shift := 0
    conv2 := ⟨unitCornerKernel 8 16, 0⟩, bn2Scale := fun _ ↦ 1, bn2Shift := 0
    conv3 := ⟨unitCornerKernel 16 32, 0⟩, bn3Scale := fun _ ↦ 1, bn3Shift := 0
    conv4 := ⟨unitCornerKernel 32 32, 0⟩, bn4Scale := fun _ ↦ 1, bn4Shift := 0
    fc1 := ⟨Matrix.of fun _ f ↦ if f = 0 then 1 else 0, 0⟩
    fc2 := ⟨Matrix.of fun j i ↦ if i = Fin.castLE (by decide) j then 1 else 0, ![1, 2]⟩ }

/-- Two-sample HWC RGB image batch pairing a zero-intensity image (`n = 0`) with a unit-intensity
image (`n = 1`). -/
@[expose] def benchmarkImageBatch : Fin 2 → Fin 128 → Fin 128 → Fin 3 → ℝ :=
  fun n _ _ _ ↦ if n = 0 then 0 else 1

/-- `benchmarkLocalizationCNN` is a non-zero element of `VisualLocalizationCNN`. -/
theorem benchmarkLocalizationCNN_ne_zero : benchmarkLocalizationCNN ≠ 0 := by
  intro h
  have h1 : benchmarkLocalizationCNN.fc2.bias 0 = (0 : VisualLocalizationCNN).fc2.bias 0 :=
    congrFun (congrArg (fun net : VisualLocalizationCNN ↦ net.fc2.bias) h) 0
  norm_num [benchmarkLocalizationCNN] at h1

/-- The Euclidean parameter vector corresponding to `benchmarkLocalizationCNN` is non-zero. -/
theorem visualLocalizationParamEquiv_benchmark_ne_zero :
    visualLocalizationParamEquiv benchmarkLocalizationCNN ≠ 0 := by
  intro h
  exact benchmarkLocalizationCNN_ne_zero
    (visualLocalizationParamEquiv.injective (h.trans visualLocalizationParamEquiv.map_zero.symm))

private theorem conv2d_unitCornerKernel_const {cIn cOut inH inW : ℕ} (val : ℝ)
    (r : Fin (validOutDim inH 3)) (s : Fin (validOutDim inW 3)) (c : Fin cOut) :
    ({ kernel := unitCornerKernel cIn cOut, bias := 0 } : Conv2DLayer cIn cOut 3 3).validEval
      (fun _ _ _ ↦ val) r s c = (cIn : ℝ) * val := by
  simp only [Conv2DLayer.validEval_apply, unitCornerKernel, Pi.zero_apply, add_zero]
  have hinner : ∀ kh : Fin 3,
      (∑ kw : Fin 3, ∑ _ : Fin cIn, (if kh = 0 ∧ kw = 0 then (1 : ℝ) else 0) * val) =
        if kh = 0 then (cIn : ℝ) * val else 0 := fun ⟨kh, hkh⟩ ↦ by
    rw [Fin.sum_univ_three]
    interval_cases kh <;> simp [Fin.ext_iff]
  simp only [hinner, Fin.sum_univ_three]
  have h01 : ((1 : Fin 3) = 0) = False := by decide
  have h02 : ((2 : Fin 3) = 0) = False := by decide
  simp [h01, h02]

private theorem convRegBlock_two_sample_sign {cIn cOut inH inW hPool wPool : ℕ}
    [NeZero cIn] [NeZero cOut] [NeZero hPool] [NeZero wPool]
    (hH : 2 * hPool ≤ validOutDim inH 3) (hW : 2 * wPool ≤ validOutDim inW 3)
    {ε p c₀ c₁ : ℝ} (hε : 0 < ε) (hp : p < 1) (hc₀ : c₀ ≤ 0) (hc₁ : 0 < c₁) :
    ∃ d₀ d₁ : ℝ, d₀ ≤ 0 ∧ 0 < d₁ ∧
      convRegBlock hH hW ⟨unitCornerKernel cIn cOut, 0⟩ (fun _ ↦ 1) 0 ε p
        (fun _ _ _ _ ↦ true) (fun n _ _ _ ↦ if n = (0 : Fin 2) then c₀ else c₁) =
        fun n _ _ _ ↦ if n = (0 : Fin 2) then d₀ else d₁ := by
  have hcIn : 0 < (cIn : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne cIn))
  let a₁ : ℝ := (cIn : ℝ) * c₁
  have ha₁ : 0 < a₁ := mul_pos hcIn hc₁
  let conv : Conv2DLayer cIn cOut 3 3 := ⟨unitCornerKernel cIn cOut, 0⟩
  let P : Fin 2 → Fin hPool → Fin wPool → Fin cOut → ℝ :=
    fun n ↦ maxPool2x2 hH hW (conv.evalAct relu (fun _ _ _ ↦ if n = (0 : Fin 2) then c₀ else c₁))
  have hP : P = fun n _ _ _ ↦ if n = (0 : Fin 2) then 0 else a₁ := by
    ext n r s c; simp only [P]
    rcases Fin.eq_zero_or_eq_succ n with rfl | ⟨_, rfl⟩
    · have hrel : conv.evalAct relu (fun _ _ _ ↦ c₀) =
          fun (_ : Fin (validOutDim inH 3)) (_ : Fin (validOutDim inW 3)) (_ : Fin cOut) ↦
            (0 : ℝ) := by
        ext r' s' c'
        rw [Conv2DLayer.evalAct_apply, conv2d_unitCornerKernel_const]
        exact relu_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hcIn.le hc₀)
      simp [hrel]
    · have hrel : conv.evalAct relu (fun _ _ _ ↦ c₁) =
          fun (_ : Fin (validOutDim inH 3)) (_ : Fin (validOutDim inW 3)) (_ : Fin cOut) ↦ a₁ := by
        ext r' s' c'
        rw [Conv2DLayer.evalAct_apply, conv2d_unitCornerKernel_const]
        exact relu_eq_self_of_nonneg ha₁.le
      simp only [Fin.succ_ne_zero, ↓reduceIte, hrel, maxPool2x2_const]
  have hmean : ∀ c : Fin cOut, batchChannelMean2D P c = a₁ / 2 := fun c ↦ by
    have hh : (hPool : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne hPool))).ne'
    have hw : (wPool : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne wPool))).ne'
    rw [hP, batchChannelMean2D_def, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_zero, zero_add, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have hvar_eq : ∀ c₁' c₂' : Fin cOut, batchChannelVar2D P c₁' = batchChannelVar2D P c₂' :=
    fun c₁' c₂' ↦ by simp only [batchChannelVar2D_def, hmean]; rw [hP]
  let σ : ℝ := Real.sqrt (batchChannelVar2D P (0 : Fin cOut) + ε)
  have hσ : 0 < σ := sqrt_batchChannelVar2D_add_pos hε P (0 : Fin cOut)
  have h1p : 0 < 1 - p := sub_pos.mpr hp
  refine ⟨(1 - p)⁻¹ * (-(a₁ / 2) / σ), (1 - p)⁻¹ * ((a₁ / 2) / σ),
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr h1p.le)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le),
    mul_pos (inv_pos.mpr h1p) (div_pos (half_pos ha₁) hσ), ?_⟩
  ext n r s c
  rw [convRegBlock_def]
  dsimp only
  change dropoutMaskEval p (fun _ ↦ true) (featureBatchNorm2D
    { mean := batchChannelMean2D P, var := batchChannelVar2D P,
      scale := fun _ ↦ 1, shift := 0, eps := ε } (P n) r s) c = _
  simp only [dropoutMaskEval_apply, ↓reduceIte, featureBatchNorm2D_apply, one_mul, Pi.zero_apply,
    add_zero]
  rw [hmean c, ← hvar_eq (0 : Fin cOut) c]
  rcases Fin.eq_zero_or_eq_succ n with rfl | ⟨m, rfl⟩
  · simp [hP, σ, neg_div]
  · fin_cases m
    have hne : (1 : Fin 2) ≠ 0 := by decide
    have hsub : a₁ - a₁ / 2 = a₁ / 2 := by ring
    simp [hP, hne, hsub, σ]

/-- On `benchmarkImageBatch` with `0 < ε` and `p < 1`, `benchmarkLocalizationCNN.forward` maps the
zero-intensity sample `0` to `![1, 2]` and maps the unit-intensity sample `1` to coordinates
strictly exceeding `1` and `2`, witnessing non-degenerate end-to-end signal propagation. -/
theorem benchmarkLocalizationCNN_forward_strict {ε p : ℝ} (hε : 0 < ε) (hp : p < 1) :
    benchmarkLocalizationCNN.forward ε p (.keepAll 2) benchmarkImageBatch 0 = ![1, 2] ∧
      1 < benchmarkLocalizationCNN.forward ε p (.keepAll 2) benchmarkImageBatch 1 0 ∧
      2 < benchmarkLocalizationCNN.forward ε p (.keepAll 2) benchmarkImageBatch 1 1 := by
  obtain ⟨c₁₀, c₁₁, hc₁₀, hc₁₁, hd1⟩ :=
    convRegBlock_two_sample_sign (cIn := 3) (cOut := 8) (inH := 128) (inW := 128)
      (hPool := 63) (wPool := 63) (by decide) (by decide) hε hp le_rfl zero_lt_one
  obtain ⟨c₂₀, c₂₁, hc₂₀, hc₂₁, hd2⟩ :=
    convRegBlock_two_sample_sign (cIn := 8) (cOut := 16) (inH := 63) (inW := 63)
      (hPool := 30) (wPool := 30) (by decide) (by decide) hε hp hc₁₀ hc₁₁
  obtain ⟨c₃₀, c₃₁, hc₃₀, hc₃₁, hd3⟩ :=
    convRegBlock_two_sample_sign (cIn := 16) (cOut := 32) (inH := 30) (inW := 30)
      (hPool := 14) (wPool := 14) (by decide) (by decide) hε hp hc₂₀ hc₂₁
  obtain ⟨c₄₀, c₄₁, hc₄₀, hc₄₁, hd4⟩ :=
    convRegBlock_two_sample_sign (cIn := 32) (cOut := 32) (inH := 14) (inW := 14)
      (hPool := 6) (wPool := 6) (by decide) (by decide) hε hp hc₃₀ hc₃₁
  have hflat : ∀ v : ℝ, flattenFeatureMap6x6x32 (fun _ _ _ ↦ v) = fun _ ↦ v := fun v ↦ by
    ext k
    change featureMapEuclidEquiv 6 6 32 (fun _ _ _ ↦ v) (flattenIdx6x6x32.symm k) = v
    simp
  have hfc1 : ∀ v : ℝ, benchmarkLocalizationCNN.fc1.eval (fun _ ↦ v) = fun _ ↦ v :=
    fun _ ↦ by ext; simp [benchmarkLocalizationCNN, AffineLayer.eval_apply, Matrix.mulVec,
      dotProduct]
  have hfc2 : ∀ v : ℝ, benchmarkLocalizationCNN.fc2.eval (fun _ ↦ v) = ![v + 1, v + 2] :=
    fun _ ↦ by
      ext j; fin_cases j <;>
        simp [benchmarkLocalizationCNN, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  have hm1 : (VisualLocalizationMask.keepAll 2).mask1 = fun _ _ _ _ ↦ true := by ext; simp
  have hm2 : (VisualLocalizationMask.keepAll 2).mask2 = fun _ _ _ _ ↦ true := by ext; simp
  have hm3 : (VisualLocalizationMask.keepAll 2).mask3 = fun _ _ _ _ ↦ true := by ext; simp
  have hm4 : (VisualLocalizationMask.keepAll 2).mask4 = fun _ _ _ _ ↦ true := by ext; simp
  have hd4_eq : benchmarkLocalizationCNN.convFeatures ε p (.keepAll 2) benchmarkImageBatch =
      fun m _ _ _ ↦ if m = (0 : Fin 2) then c₄₀ else c₄₁ := by
    rw [VisualLocalizationCNN.convFeatures_def, hm1, hm2, hm3, hm4]
    dsimp only [benchmarkLocalizationCNN]
    rw [show benchmarkImageBatch = (fun n _ _ _ ↦ if n = (0 : Fin 2) then (0 : ℝ) else 1) from rfl,
      hd1, hd2, hd3, hd4]
  have hrel0 : multidimAct relu (fun _ : Fin 64 ↦ c₄₀) = fun _ ↦ (0 : ℝ) := by
    ext; exact relu_eq_zero_of_nonpos hc₄₀
  have hrel1 : multidimAct relu (fun _ : Fin 64 ↦ c₄₁) = fun _ ↦ c₄₁ := by
    ext; exact relu_eq_self_of_nonneg hc₄₁.le
  have hne : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp [VisualLocalizationCNN.forward_eq_fc, hd4_eq, hflat, hfc1, hrel0, hfc2]
  · simp only [VisualLocalizationCNN.forward_eq_fc, hd4_eq, hne, ↓reduceIte, hflat, hfc1, hrel1,
      hfc2, Matrix.cons_val_zero]
    linarith
  · simp only [VisualLocalizationCNN.forward_eq_fc, hd4_eq, hne, ↓reduceIte, hflat, hfc1, hrel1,
      hfc2, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith

/-- `benchmarkLocalizationCNN.forward` distinguishes the two samples of `benchmarkImageBatch` for
every `0 < ε` and `p < 1`. -/
theorem benchmarkLocalizationCNN_forward_distinguishes {ε p : ℝ} (hε : 0 < ε) (hp : p < 1) :
    benchmarkLocalizationCNN.forward ε p (.keepAll 2) benchmarkImageBatch 0 ≠
      benchmarkLocalizationCNN.forward ε p (.keepAll 2) benchmarkImageBatch 1 := by
  obtain ⟨h0, h10, _⟩ := benchmarkLocalizationCNN_forward_strict hε hp
  intro heq
  have hcoord := congrFun heq 0
  rw [h0] at hcoord
  simp only [Matrix.cons_val_zero] at hcoord
  linarith

end Objective

end Papers.arxiv_2511_04232
