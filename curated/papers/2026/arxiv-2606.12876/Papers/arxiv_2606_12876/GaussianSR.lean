module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liza Babaoglu, Shuangyi Chen, Ashish
   Khisti, "Multi-Bitwidth Quantization for LLMs Using Additive Codebooks", arXiv:2606.12876
   (v2), https://arxiv.org/abs/2606.12876v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.RateDistortion.BasicExtra
public import PaperLib.Probability.RandomMatrix.MatrixQuadraticLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Theoretical Foundations and Successive Refinability of Gaussian Sources

This module formalizes Appendix E (`\label{app:theory}`, "Theoretical Foundations and Successive
Refinement") of Liza Babaoglu, Shuangyi Chen, and Ashish Khisti, *"Multi-Bitwidth Quantization for
LLMs Using Additive Codebooks"*, `arXiv:2606.12876v2`, under standard Lean axioms:

1. **Operational two-stage and `K`-stage block source coding**: Definition 1 via measurable
`TwoStageBlockCode`, `ℝ≥0∞`-valued Lebesgue block
   distortions `blockDistortion₁` and `blockDistortion₂`, and canonical
   `InformationTheory.RateDistortion.rateDistortionBits`-coupled `IsSuccessivelyRefinableFromTo`
   and `IsGeneralSourceSuccessivelyRefinable`; Definition 2 via
   measurable `KStageBlockCode`, `kStageBlockDistortion`, `kStageIncrementalRate`,
   `IsSuccessivelyRefinableAcrossChain`, `IsVectorSourceSuccessivelyRefinable`, and bridges.
2. **Scalar Gaussian rate-distortion function and differential-entropy optimality**: `gaussianRD`,
   `gaussianRDBase2`, `gaussianActiveRD`, two-stage rate decomposition, and Gaussian differential
   entropy bounds (`coe_gaussianActiveRD_le_diffEntropy_sub`).
3. **Multi-stage additive Gaussian test channel**: `gaussianTestChannelMeasure`,
   `gaussianIncrement`, `gaussianStageRecon`, `gaussianSourceRV`, exact Gaussian error laws,
   and prefix independence.
4. **Multi-component independent vector Gaussian extension**: `vectorGaussianStageRate`,
   `vectorGaussianIncrementalRate`, `vectorGaussianTestChannelMeasure`, component independence,
   vector MSE identities, prefix error independence, and a 2D 3-stage witness.

## Main definitions

All declarations live in `namespace Papers.arxiv_2606_12876`:

- `TwoStageBlockCode`, `blockDistortion₁`, `blockDistortion₂`, `IsSuccessivelyRefinableFromTo`,
  `IsGeneralSourceSuccessivelyRefinable`, `KStageBlockCode`, `kStageBlockDistortion`,
  `kStageIncrementalRate`, `IsSuccessivelyRefinableAcrossChain`,
  `IsVectorSourceSuccessivelyRefinable`
- `gaussianRD`, `gaussianRDBase2`, `gaussianTestChannelMeasure`, `vectorGaussianStageRate`,
  `vectorGaussianTestChannelMeasure`

## Main results

- `IsSuccessivelyRefinableFromTo.exists_total_cardinality_bound`, `sum_kStageIncrementalRate_eq`,
  `IsSuccessivelyRefinableAcrossChain.exists_cumulative_cardinality_bound`,
  `isSuccessivelyRefinableFromTo_of_kStage`, `isSuccessivelyRefinableFromTo_refl_of_oneStage`,
  `isGeneralSourceSuccessivelyRefinable_of_isVectorSourceSuccessivelyRefinable`
- `coe_gaussianActiveRD_le_diffEntropy_sub`, `hasLaw_gaussianStageError`,
  `indepFun_gaussianStageError_prefix`, `integral_sum_sq_vectorGaussianStageError`,
  `indepFun_vectorGaussianStageError_prefix`

## Source correspondence

- `main.tex`, Appendix E (`\label{app:theory}`, lines 1469–1790):
  - Definition 1 (`\label{def:SR-general}`, lines 1481–1531): `TwoStageBlockCode`,
    `blockDistortion₁`, `blockDistortion₂`, `IsSuccessivelyRefinableFromTo`,
    `IsGeneralSourceSuccessivelyRefinable`.
  - Definition 2 (`\label{def:SR-vector}`, lines 1671–1691): `KStageBlockCode`,
    `kStageBlockDistortion`, `kStageIncrementalRate`, `IsSuccessivelyRefinableAcrossChain`,
    `IsVectorSourceSuccessivelyRefinable`.
  - Theorem 2 (`\label{thm:gaussian-sr}`, lines 1538–1667): `gaussianRD`,
    `gaussianTestChannelMeasure`, `hasLaw_gaussianStageError`,
    `indepFun_gaussianStageError_prefix`.
  - Theorem 3 (`\label{thm:gaussian-vector-sr}`, lines 1699–1790): `vectorGaussianStageRate`,
    `vectorGaussianTestChannelMeasure`, `integral_sum_sq_vectorGaussianStageError`,
    `indepFun_vectorGaussianStageError_prefix`.
-/

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2606_12876

open scoped Papers.arxiv_2606_12876

public section

/-! ### 1. Operational Two-Stage and `K`-Stage Block Source Coding -/

/-- A measurable two-stage block source code at blocklength `n` with index counts `M₁` and `M₂`. -/
@[ext]
structure TwoStageBlockCode (W W_hat₁ W_hat₂ : Type*) [MeasurableSpace W] (n M₁ M₂ : ℕ) where
  /-- First-stage encoder `i_n : W^n → Fin M₁`. -/
  encode₁ : (Fin n → W) → Fin M₁
  /-- Second-stage refinement encoder `j_n : W^n → Fin M₂`. -/
  encode₂ : (Fin n → W) → Fin M₂
  /-- Measurability of the first-stage encoder. -/
  measurable_encode₁ : Measurable encode₁
  /-- Measurability of the second-stage refinement encoder. -/
  measurable_encode₂ : Measurable encode₂
  /-- First-stage decoder `g_{1n} : Fin M₁ → W_hat₁^n`. -/
  decode₁ : Fin M₁ → (Fin n → W_hat₁)
  /-- Second-stage joint decoder `g_{2n} : Fin M₁ → Fin M₂ → W_hat₂^n`. -/
  decode₂ : Fin M₁ → Fin M₂ → (Fin n → W_hat₂)

/-- First-stage block reconstruction `g_{1n}(i_n(w))` produced by a two-stage block code `c`. -/
def TwoStageBlockCode.reconstruct₁ {W W_hat₁ W_hat₂ : Type*} [MeasurableSpace W] {n M₁ M₂ : ℕ}
    (c : TwoStageBlockCode W W_hat₁ W_hat₂ n M₁ M₂) (w : Fin n → W) : Fin n → W_hat₁ :=
  c.decode₁ (c.encode₁ w)

/-- Coordinate evaluation of `TwoStageBlockCode.reconstruct₁`. -/
@[simp, grind =] theorem TwoStageBlockCode.reconstruct₁_apply {W W_hat₁ W_hat₂ : Type*}
    [MeasurableSpace W] {n M₁ M₂ : ℕ} (c : TwoStageBlockCode W W_hat₁ W_hat₂ n M₁ M₂)
    (w : Fin n → W) (k : Fin n) :
    c.reconstruct₁ w k = c.decode₁ (c.encode₁ w) k := by rfl

/-- Measurability of the first-stage block reconstruction `TwoStageBlockCode.reconstruct₁`. -/
@[fun_prop] theorem TwoStageBlockCode.measurable_reconstruct₁ {W W_hat₁ W_hat₂ : Type*}
    [MeasurableSpace W] [MeasurableSpace W_hat₁] {n M₁ M₂ : ℕ}
    (c : TwoStageBlockCode W W_hat₁ W_hat₂ n M₁ M₂) :
    Measurable c.reconstruct₁ :=
  (measurable_of_countable c.decode₁).comp c.measurable_encode₁

/-- Second-stage block reconstruction `g_{2n}(i_n(w), j_n(w))` produced by a two-stage code `c`. -/
def TwoStageBlockCode.reconstruct₂ {W W_hat₁ W_hat₂ : Type*} [MeasurableSpace W] {n M₁ M₂ : ℕ}
    (c : TwoStageBlockCode W W_hat₁ W_hat₂ n M₁ M₂) (w : Fin n → W) : Fin n → W_hat₂ :=
  c.decode₂ (c.encode₁ w) (c.encode₂ w)

/-- Coordinate evaluation of `TwoStageBlockCode.reconstruct₂`. -/
@[simp, grind =] theorem TwoStageBlockCode.reconstruct₂_apply {W W_hat₁ W_hat₂ : Type*}
    [MeasurableSpace W] {n M₁ M₂ : ℕ} (c : TwoStageBlockCode W W_hat₁ W_hat₂ n M₁ M₂)
    (w : Fin n → W) (k : Fin n) :
    c.reconstruct₂ w k = c.decode₂ (c.encode₁ w) (c.encode₂ w) k := by rfl

/-- Measurability of the second-stage block reconstruction `TwoStageBlockCode.reconstruct₂`. -/
@[fun_prop] theorem TwoStageBlockCode.measurable_reconstruct₂ {W W_hat₁ W_hat₂ : Type*}
    [MeasurableSpace W] [MeasurableSpace W_hat₂] {n M₁ M₂ : ℕ}
    (c : TwoStageBlockCode W W_hat₁ W_hat₂ n M₁ M₂) :
    Measurable c.reconstruct₂ := by
  have h : c.reconstruct₂ = (fun p : Fin M₁ × Fin M₂ ↦ c.decode₂ p.1 p.2) ∘
      (fun w ↦ (c.encode₁ w, c.encode₂ w)) := by rfl
  rw [h]
  exact (measurable_of_countable _).comp (c.measurable_encode₁.prodMk c.measurable_encode₂)

/-- Expected per-symbol first-stage block distortion in `ℝ≥0∞` under
`Measure.pi (fun _ : Fin n ↦ μ)`. Using `∫⁻` guarantees non-integrable distortions evaluate to `⊤`
rather than Bochner `0`. -/
noncomputable def blockDistortion₁ {W W_hat₁ W_hat₂ : Type*} [MeasurableSpace W] {n M₁ M₂ : ℕ}
    (μ : Measure W) (d₁ : W → W_hat₁ → ℝ) (c : TwoStageBlockCode W W_hat₁ W_hat₂ n M₁ M₂) :
    ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n, d₁ (w t) (c.reconstruct₁ w t))
    ∂(Measure.pi fun _ : Fin n ↦ μ)

/-- Definitional unfolding of `blockDistortion₁`. -/
theorem blockDistortion₁_def {W W_hat₁ W_hat₂ : Type*} [MeasurableSpace W] {n M₁ M₂ : ℕ}
    (μ : Measure W) (d₁ : W → W_hat₁ → ℝ) (c : TwoStageBlockCode W W_hat₁ W_hat₂ n M₁ M₂) :
    blockDistortion₁ μ d₁ c =
      ∫⁻ w, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n, d₁ (w t) (c.reconstruct₁ w t))
        ∂(Measure.pi fun _ : Fin n ↦ μ) := by rfl

/-- Expected per-symbol second-stage block distortion in `ℝ≥0∞` under
`Measure.pi (fun _ : Fin n ↦ μ)`. Using `∫⁻` guarantees non-integrable distortions evaluate to `⊤`
rather than Bochner `0`. -/
noncomputable def blockDistortion₂ {W W_hat₁ W_hat₂ : Type*} [MeasurableSpace W] {n M₁ M₂ : ℕ}
    (μ : Measure W) (d₂ : W → W_hat₂ → ℝ) (c : TwoStageBlockCode W W_hat₁ W_hat₂ n M₁ M₂) :
    ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (w t) (c.reconstruct₂ w t))
    ∂(Measure.pi fun _ : Fin n ↦ μ)

/-- Definitional unfolding of `blockDistortion₂`. -/
theorem blockDistortion₂_def {W W_hat₁ W_hat₂ : Type*} [MeasurableSpace W] {n M₁ M₂ : ℕ}
    (μ : Measure W) (d₂ : W → W_hat₂ → ℝ) (c : TwoStageBlockCode W W_hat₁ W_hat₂ n M₁ M₂) :
    blockDistortion₂ μ d₂ c =
      ∫⁻ w, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (w t) (c.reconstruct₂ w t))
        ∂(Measure.pi fun _ : Fin n ↦ μ) := by rfl

/-- For nonnegative integrable per-symbol distortion `d₁`, `(blockDistortion₁ μ d₁ c).toReal`
recovers the Bochner expected per-symbol first-stage block distortion. -/
theorem toReal_blockDistortion₁_of_integrable {W W_hat₁ W_hat₂ : Type*} [MeasurableSpace W]
    {n M₁ M₂ : ℕ} {μ : Measure W} {d₁ : W → W_hat₁ → ℝ}
    (hd₁ : ∀ w w_hat, 0 ≤ d₁ w w_hat) (c : TwoStageBlockCode W W_hat₁ W_hat₂ n M₁ M₂)
    (hint : Integrable (fun w ↦ (n : ℝ)⁻¹ * ∑ t : Fin n, d₁ (w t) (c.reconstruct₁ w t))
      (Measure.pi fun _ : Fin n ↦ μ)) :
    (blockDistortion₁ μ d₁ c).toReal =
      ∫ w, ((n : ℝ)⁻¹ * ∑ t : Fin n, d₁ (w t) (c.reconstruct₁ w t))
        ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  rw [blockDistortion₁_def, ← integral_eq_lintegral_of_nonneg_ae]
  · exact Filter.Eventually.of_forall fun w ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun t _ ↦ hd₁ _ _)
  · exact hint.aestronglyMeasurable

/-- For nonnegative integrable per-symbol distortion `d₂`, `(blockDistortion₂ μ d₂ c).toReal`
recovers the Bochner expected per-symbol second-stage block distortion. -/
theorem toReal_blockDistortion₂_of_integrable {W W_hat₁ W_hat₂ : Type*} [MeasurableSpace W]
    {n M₁ M₂ : ℕ} {μ : Measure W} {d₂ : W → W_hat₂ → ℝ}
    (hd₂ : ∀ w w_hat, 0 ≤ d₂ w w_hat) (c : TwoStageBlockCode W W_hat₁ W_hat₂ n M₁ M₂)
    (hint : Integrable (fun w ↦ (n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (w t) (c.reconstruct₂ w t))
      (Measure.pi fun _ : Fin n ↦ μ)) :
    (blockDistortion₂ μ d₂ c).toReal =
      ∫ w, ((n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (w t) (c.reconstruct₂ w t))
        ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  rw [blockDistortion₂_def, ← integral_eq_lintegral_of_nonneg_ae]
  · exact Filter.Eventually.of_forall fun w ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun t _ ↦ hd₂ _ _)
  · exact hint.aestronglyMeasurable

/-- Empirical first-stage operational rate `R₁ = RD(D₁) + ε₁`. -/
def stageOneOperationalRate (RD : ℝ → ℝ) (D₁ ε₁ : ℝ) : ℝ := RD D₁ + ε₁

/-- Empirical second-stage refinement rate `R_{2|1} = RD(D₂) - RD(D₁) + ε₂`. -/
def stageTwoRefinementRate (RD : ℝ → ℝ) (D₁ D₂ ε₂ : ℝ) : ℝ := RD D₂ - RD D₁ + ε₂

/-- The sum of the first-stage operational rate and the second-stage refinement rate cancels the
intermediate rate `RD D₁`, yielding `RD D₂ + ε₁ + ε₂`. -/
@[simp, grind =] theorem totalOperationalRate_eq (RD : ℝ → ℝ) (D₁ D₂ ε₁ ε₂ : ℝ) :
    stageOneOperationalRate RD D₁ ε₁ + stageTwoRefinementRate RD D₁ D₂ ε₂ = RD D₂ + ε₁ + ε₂ := by
  unfold stageOneOperationalRate stageTwoRefinementRate; ring

/-- When `ε₁ n` and `ε₂ n` tend to `0`, the total two-stage operational rate converges to `RD D₂`
with zero asymptotic rate penalty. -/
theorem tendsto_totalOperationalRate (RD : ℝ → ℝ) (D₁ D₂ : ℝ) {ε₁ ε₂ : ℕ → ℝ}
    (hε₁ : Filter.Tendsto ε₁ Filter.atTop (nhds 0))
    (hε₂ : Filter.Tendsto ε₂ Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n ↦ stageOneOperationalRate RD D₁ (ε₁ n) + stageTwoRefinementRate RD D₁ D₂ (ε₂ n))
      Filter.atTop (nhds (RD D₂)) := by
  simp_rw [totalOperationalRate_eq]
  simpa only [add_zero] using (tendsto_const_nhds.add hε₁).add hε₂

/-- Operational two-stage successive refinability of a stationary memoryless source `μ` from target
distortion `D₁` to target distortion `D₂` (Definition 1), using the
canonical rate-distortion function `InformationTheory.RateDistortion.rateDistortionBits`. -/
def IsSuccessivelyRefinableFromTo {W W_hat₁ W_hat₂ : Type*}
    [MeasurableSpace W] [MeasurableSpace W_hat₁] [MeasurableSpace W_hat₂]
    (μ : Measure W) (d₁ : W → W_hat₁ → ℝ) (d₂ : W → W_hat₂ → ℝ) (D₁ D₂ : ℝ) : Prop :=
  InformationTheory.RateDistortion.rateDistortionBits μ d₁ D₁ ≠ ⊤ ∧
  InformationTheory.RateDistortion.rateDistortionBits μ d₂ D₂ ≠ ⊤ ∧
  ∀ ε₁ : ℝ, 0 < ε₁ → ∀ ε₂ : ℝ, 0 < ε₂ →
    ∃ (M₁ M₂ : ℕ → ℕ)
      (c : ∀ n, TwoStageBlockCode W W_hat₁ W_hat₂ n (M₁ n) (M₂ n)),
      (∀ n, 1 ≤ n → 1 ≤ M₁ n ∧ 1 ≤ M₂ n) ∧
      (∀ n, 1 ≤ n → (M₁ n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) *
        stageOneOperationalRate
          (fun D ↦ (InformationTheory.RateDistortion.rateDistortionBits μ d₁ D).toReal) D₁ ε₁)) ∧
      (∀ n, 1 ≤ n → (M₂ n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) *
        ((InformationTheory.RateDistortion.rateDistortionBits μ d₂ D₂).toReal -
          (InformationTheory.RateDistortion.rateDistortionBits μ d₁ D₁).toReal + ε₂))) ∧
      Filter.limsup (fun n ↦ blockDistortion₁ μ d₁ (c n)) Filter.atTop ≤ ENNReal.ofReal D₁ ∧
      Filter.limsup (fun n ↦ blockDistortion₂ μ d₂ (c n)) Filter.atTop ≤ ENNReal.ofReal D₂

/-- Logical equivalence unfolding `IsSuccessivelyRefinableFromTo`. -/
theorem isSuccessivelyRefinableFromTo_iff {W W_hat₁ W_hat₂ : Type*}
    [MeasurableSpace W] [MeasurableSpace W_hat₁] [MeasurableSpace W_hat₂]
    (μ : Measure W) (d₁ : W → W_hat₁ → ℝ) (d₂ : W → W_hat₂ → ℝ) (D₁ D₂ : ℝ) :
    IsSuccessivelyRefinableFromTo μ d₁ d₂ D₁ D₂ ↔
      InformationTheory.RateDistortion.rateDistortionBits μ d₁ D₁ ≠ ⊤ ∧
      InformationTheory.RateDistortion.rateDistortionBits μ d₂ D₂ ≠ ⊤ ∧
      ∀ ε₁ : ℝ, 0 < ε₁ → ∀ ε₂ : ℝ, 0 < ε₂ →
        ∃ (M₁ M₂ : ℕ → ℕ)
          (c : ∀ n, TwoStageBlockCode W W_hat₁ W_hat₂ n (M₁ n) (M₂ n)),
          (∀ n, 1 ≤ n → 1 ≤ M₁ n ∧ 1 ≤ M₂ n) ∧
          (∀ n, 1 ≤ n → (M₁ n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) *
            stageOneOperationalRate
              (fun D ↦ (InformationTheory.RateDistortion.rateDistortionBits μ d₁ D).toReal)
              D₁ ε₁)) ∧
          (∀ n, 1 ≤ n → (M₂ n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) *
            ((InformationTheory.RateDistortion.rateDistortionBits μ d₂ D₂).toReal -
              (InformationTheory.RateDistortion.rateDistortionBits μ d₁ D₁).toReal + ε₂))) ∧
          Filter.limsup (fun n ↦ blockDistortion₁ μ d₁ (c n)) Filter.atTop ≤ ENNReal.ofReal D₁ ∧
          Filter.limsup (fun n ↦ blockDistortion₂ μ d₂ (c n)) Filter.atTop ≤ ENNReal.ofReal D₂ := by
  rfl

/-- Under `IsSuccessivelyRefinableFromTo`, for any rate excesses `ε₁ > 0` and `ε₂ > 0`, the
combined index cardinality `M₁ n * M₂ n` is bounded by `2 ^ (n * (R₂(D₂) + ε₁ + ε₂))` for every
`n ≥ 1`, while achieving both `limsup` distortion targets. -/
theorem IsSuccessivelyRefinableFromTo.exists_total_cardinality_bound
    {W W_hat₁ W_hat₂ : Type*}
    [MeasurableSpace W] [MeasurableSpace W_hat₁] [MeasurableSpace W_hat₂]
    {μ : Measure W} {d₁ : W → W_hat₁ → ℝ} {d₂ : W → W_hat₂ → ℝ} {D₁ D₂ : ℝ}
    (h : IsSuccessivelyRefinableFromTo μ d₁ d₂ D₁ D₂)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ (M₁ M₂ : ℕ → ℕ)
      (c : ∀ n, TwoStageBlockCode W W_hat₁ W_hat₂ n (M₁ n) (M₂ n)),
      (∀ n, 1 ≤ n → 1 ≤ M₁ n ∧ 1 ≤ M₂ n) ∧
      (∀ n, 1 ≤ n → ((M₁ n * M₂ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) *
        ((InformationTheory.RateDistortion.rateDistortionBits μ d₂ D₂).toReal + ε₁ + ε₂))) ∧
      Filter.limsup (fun n ↦ blockDistortion₁ μ d₁ (c n)) Filter.atTop ≤ ENNReal.ofReal D₁ ∧
      Filter.limsup (fun n ↦ blockDistortion₂ μ d₂ (c n)) Filter.atTop ≤ ENNReal.ofReal D₂ := by
  rcases h.2.2 ε₁ hε₁ ε₂ hε₂ with ⟨M₁, M₂, c, hpos, hM₁, hM₂, hd₁, hd₂⟩
  refine ⟨M₁, M₂, c, hpos, fun n hn ↦ ?_, hd₁, hd₂⟩
  rw [Nat.cast_mul]
  have hmul := mul_le_mul (hM₁ n hn) (hM₂ n hn) (Nat.cast_nonneg _) (by positivity)
  rw [← Real.rpow_add two_pos, ← mul_add] at hmul
  convert hmul using 2
  unfold stageOneOperationalRate
  ring

/-- A stationary memoryless source `μ` with distortion measure `d` is successively refinable
(Definition 1) if two-stage successive refinement from `D₁` to `D₂` is
achievable for every distortion pair `0 < D₂ ≤ D₁`. -/
def IsGeneralSourceSuccessivelyRefinable {W W_hat : Type*}
    [MeasurableSpace W] [MeasurableSpace W_hat]
    (μ : Measure W) (d : W → W_hat → ℝ) : Prop :=
  ∀ ⦃D₁ D₂ : ℝ⦄, 0 < D₂ → D₂ ≤ D₁ → IsSuccessivelyRefinableFromTo μ d d D₁ D₂

/-- Logical equivalence unfolding `IsGeneralSourceSuccessivelyRefinable`. -/
theorem isGeneralSourceSuccessivelyRefinable_iff {W W_hat : Type*}
    [MeasurableSpace W] [MeasurableSpace W_hat]
    (μ : Measure W) (d : W → W_hat → ℝ) :
    IsGeneralSourceSuccessivelyRefinable μ d ↔
      ∀ ⦃D₁ D₂ : ℝ⦄, 0 < D₂ → D₂ ≤ D₁ → IsSuccessivelyRefinableFromTo μ d d D₁ D₂ := by
  rfl

/-- A measurable `K`-stage embedded block source code at blocklength `n` with per-stage index
counts `M : Fin K → ℕ` (Definition 2). -/
@[ext]
structure KStageBlockCode (W W_hat : Type*) [MeasurableSpace W]
    (K n : ℕ) (M : Fin K → ℕ) where
  /-- Stage-`k` encoder `i_n^{(k)} : W^n → Fin (M k)`. -/
  encode : ∀ k : Fin K, (Fin n → W) → Fin (M k)
  /-- Measurability of every stage encoder `i_n^{(k)}`. -/
  measurable_encode : ∀ k : Fin K, Measurable (encode k)
  /-- Stage-`k` prefix decoder `g_n^{(k)} : (Π j ≤ k, Fin (M j)) → W_hat^n`. -/
  decode : ∀ k : Fin K, (∀ j : {j : Fin K // j ≤ k}, Fin (M j.1)) → (Fin n → W_hat)

/-- Stage-`k` block reconstruction `g_n^{(k)}(i_n^{(0)}(w), ..., i_n^{(k)}(w))` produced by a
`K`-stage block code `c`. -/
def KStageBlockCode.reconstruct {W W_hat : Type*} [MeasurableSpace W] {K n : ℕ}
    {M : Fin K → ℕ} (c : KStageBlockCode W W_hat K n M) (k : Fin K) (w : Fin n → W) :
    Fin n → W_hat :=
  c.decode k (fun j ↦ c.encode j.1 w)

/-- Coordinate evaluation of `KStageBlockCode.reconstruct`. -/
@[simp, grind =] theorem KStageBlockCode.reconstruct_apply {W W_hat : Type*} [MeasurableSpace W]
    {K n : ℕ} {M : Fin K → ℕ} (c : KStageBlockCode W W_hat K n M) (k : Fin K)
    (w : Fin n → W) (t : Fin n) :
    c.reconstruct k w t = c.decode k (fun j ↦ c.encode j.1 w) t := by rfl

/-- Measurability of the stage-`k` block reconstruction `KStageBlockCode.reconstruct`. -/
@[fun_prop] theorem KStageBlockCode.measurable_reconstruct {W W_hat : Type*}
    [MeasurableSpace W] [MeasurableSpace W_hat] {K n : ℕ} {M : Fin K → ℕ}
    (c : KStageBlockCode W W_hat K n M) (k : Fin K) :
    Measurable (c.reconstruct k) :=
  (measurable_of_countable (c.decode k)).comp
    (measurable_pi_iff.mpr fun j ↦ c.measurable_encode j.1)

/-- Expected per-symbol stage-`k` block distortion in `ℝ≥0∞` under
`Measure.pi (fun _ : Fin n ↦ μ)`. -/
noncomputable def kStageBlockDistortion {W W_hat : Type*} [MeasurableSpace W] {K n : ℕ}
    {M : Fin K → ℕ} (μ : Measure W) (d : W → W_hat → ℝ) (c : KStageBlockCode W W_hat K n M)
    (k : Fin K) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n, d (w t) (c.reconstruct k w t))
    ∂(Measure.pi fun _ : Fin n ↦ μ)

/-- Definitional unfolding of `kStageBlockDistortion`. -/
theorem kStageBlockDistortion_def {W W_hat : Type*} [MeasurableSpace W] {K n : ℕ}
    {M : Fin K → ℕ} (μ : Measure W) (d : W → W_hat → ℝ) (c : KStageBlockCode W W_hat K n M)
    (k : Fin K) :
    kStageBlockDistortion μ d c k =
      ∫⁻ w, ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ t : Fin n, d (w t) (c.reconstruct k w t))
        ∂(Measure.pi fun _ : Fin n ↦ μ) := by rfl

/-- For nonnegative integrable per-symbol distortion `d`, `(kStageBlockDistortion μ d c k).toReal`
recovers the Bochner expected per-symbol stage-`k` block distortion. -/
theorem toReal_kStageBlockDistortion_of_integrable {W W_hat : Type*} [MeasurableSpace W]
    {K n : ℕ} {M : Fin K → ℕ} {μ : Measure W} {d : W → W_hat → ℝ}
    (hd : ∀ w w_hat, 0 ≤ d w w_hat) (c : KStageBlockCode W W_hat K n M) (k : Fin K)
    (hint : Integrable (fun w ↦ (n : ℝ)⁻¹ * ∑ t : Fin n, d (w t) (c.reconstruct k w t))
      (Measure.pi fun _ : Fin n ↦ μ)) :
    (kStageBlockDistortion μ d c k).toReal =
      ∫ w, ((n : ℝ)⁻¹ * ∑ t : Fin n, d (w t) (c.reconstruct k w t))
        ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  rw [kStageBlockDistortion_def, ← integral_eq_lintegral_of_nonneg_ae]
  · exact Filter.Eventually.of_forall fun w ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun t _ ↦ hd _ _)
  · exact hint.aestronglyMeasurable

/-- Incremental rate at stage `k : Fin K` along distortion chain `D : Fin K → ℝ`:
`RD (D 0)` at stage `0`, and `RD (D k) - RD (D (k - 1))` for `k > 0`. -/
def kStageIncrementalRate (RD : ℝ → ℝ) {K : ℕ} (D : Fin K → ℝ) (k : Fin K) : ℝ :=
  if 0 < k.1 then RD (D k) - RD (D ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩)
  else RD (D k)

/-- Definitional unfolding of `kStageIncrementalRate`. -/
theorem kStageIncrementalRate_def (RD : ℝ → ℝ) {K : ℕ} (D : Fin K → ℝ) (k : Fin K) :
    kStageIncrementalRate RD D k =
      if 0 < k.1 then RD (D k) - RD (D ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩)
      else RD (D k) := by
  rfl

/-- At stage `0`, the incremental rate equals `RD (D 0)`. -/
theorem kStageIncrementalRate_of_val_eq_zero (RD : ℝ → ℝ) {K : ℕ} (D : Fin K → ℝ) {k : Fin K}
    (hk : k.1 = 0) : kStageIncrementalRate RD D k = RD (D k) := by
  rw [kStageIncrementalRate_def, ite_eq_right (by omega)]

/-- At any refinement stage `k` with `0 < k.1`, the incremental rate equals
`RD (D k) - RD (D (k - 1))`. -/
theorem kStageIncrementalRate_of_pos (RD : ℝ → ℝ) {K : ℕ} (D : Fin K → ℝ) {k : Fin K}
    (hk : 0 < k.1) :
    kStageIncrementalRate RD D k =
      RD (D k) - RD (D ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩) := by
  rw [kStageIncrementalRate_def, ite_eq_left hk]

/-- The incremental rates `kStageIncrementalRate RD D j` telescope over all `j ≤ k` to
`RD (D k)`. -/
theorem sum_kStageIncrementalRate_eq (RD : ℝ → ℝ) {K : ℕ} (D : Fin K → ℝ) (k : Fin K) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), kStageIncrementalRate RD D j = RD (D k) := by
  suffices aux : ∀ (m : ℕ) (hm : m < K),
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 ≤ m), kStageIncrementalRate RD D j =
        RD (D ⟨m, hm⟩) from aux k.1 k.2
  intro m
  induction m with
  | zero =>
    intro hm
    have hfilt : Finset.univ.filter (fun j : Fin K ↦ j.1 ≤ 0) = {⟨0, hm⟩} := by
      ext j; simp [Fin.ext_iff]
    rw [hfilt, Finset.sum_singleton, kStageIncrementalRate, ite_eq_right (lt_irrefl 0)]
  | succ m ih =>
    intro hm
    have hm' : m < K := Nat.lt_of_succ_lt hm
    have hmem : (⟨m + 1, hm⟩ : Fin K) ∉ Finset.univ.filter (fun j : Fin K ↦ j.1 ≤ m) := by simp
    have hfilt : Finset.univ.filter (fun j : Fin K ↦ j.1 ≤ m + 1) =
        insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun j : Fin K ↦ j.1 ≤ m)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_insert hmem, ih hm', kStageIncrementalRate, ite_eq_left (Nat.succ_pos m)]
    simp

/-- Operational `K`-stage successive refinability of a stationary memoryless source `μ` across a
distortion chain `D : Fin K → ℝ` (Definition 2), coupled directly to the
canonical rate-distortion function `InformationTheory.RateDistortion.rateDistortionBits`. -/
def IsSuccessivelyRefinableAcrossChain {W W_hat : Type*}
    [MeasurableSpace W] [MeasurableSpace W_hat]
    (μ : Measure W) (d : W → W_hat → ℝ) {K : ℕ} (D : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, InformationTheory.RateDistortion.rateDistortionBits μ d (D k) ≠ ⊤) ∧
  ∀ ε : Fin K → ℝ, (∀ k : Fin K, 0 < ε k) →
    ∃ (M : ℕ → Fin K → ℕ) (c : ∀ n, KStageBlockCode W W_hat K n (M n)),
      (∀ n, 1 ≤ n → ∀ k : Fin K, 1 ≤ M n k) ∧
      (∀ n, 1 ≤ n → ∀ k : Fin K,
        (M n k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) *
          (kStageIncrementalRate
            (fun D' ↦ (InformationTheory.RateDistortion.rateDistortionBits μ d D').toReal) D k +
            ε k))) ∧
      (∀ k : Fin K,
        Filter.limsup (fun n ↦ kStageBlockDistortion μ d (c n) k) Filter.atTop ≤
          ENNReal.ofReal (D k))

/-- Logical equivalence unfolding `IsSuccessivelyRefinableAcrossChain`. -/
theorem isSuccessivelyRefinableAcrossChain_iff {W W_hat : Type*}
    [MeasurableSpace W] [MeasurableSpace W_hat]
    (μ : Measure W) (d : W → W_hat → ℝ) {K : ℕ} (D : Fin K → ℝ) :
    IsSuccessivelyRefinableAcrossChain μ d D ↔
      (∀ k : Fin K, InformationTheory.RateDistortion.rateDistortionBits μ d (D k) ≠ ⊤) ∧
      ∀ ε : Fin K → ℝ, (∀ k : Fin K, 0 < ε k) →
        ∃ (M : ℕ → Fin K → ℕ) (c : ∀ n, KStageBlockCode W W_hat K n (M n)),
          (∀ n, 1 ≤ n → ∀ k : Fin K, 1 ≤ M n k) ∧
          (∀ n, 1 ≤ n → ∀ k : Fin K,
            (M n k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) *
              (kStageIncrementalRate
                (fun D' ↦ (InformationTheory.RateDistortion.rateDistortionBits μ d D').toReal)
                D k + ε k))) ∧
          (∀ k : Fin K,
            Filter.limsup (fun n ↦ kStageBlockDistortion μ d (c n) k) Filter.atTop ≤
              ENNReal.ofReal (D k)) := by
  rfl

/-- Operational successive refinability of a vector or general source across every strictly
decreasing positive distortion chain `D^{(1)} > D^{(2)} > ... > D^{(K)} > 0`
(Definition 2). -/
def IsVectorSourceSuccessivelyRefinable {W W_hat : Type*}
    [MeasurableSpace W] [MeasurableSpace W_hat]
    (μ : Measure W) (d : W → W_hat → ℝ) : Prop :=
  ∀ (K : ℕ) (D : Fin K → ℝ), StrictAnti D → (∀ k : Fin K, 0 < D k) →
    IsSuccessivelyRefinableAcrossChain μ d D

/-- Logical equivalence unfolding `IsVectorSourceSuccessivelyRefinable`. -/
theorem isVectorSourceSuccessivelyRefinable_iff {W W_hat : Type*}
    [MeasurableSpace W] [MeasurableSpace W_hat]
    (μ : Measure W) (d : W → W_hat → ℝ) :
    IsVectorSourceSuccessivelyRefinable μ d ↔
      ∀ (K : ℕ) (D : Fin K → ℝ), StrictAnti D → (∀ k : Fin K, 0 < D k) →
        IsSuccessivelyRefinableAcrossChain μ d D := by
  rfl

/-- Under `IsSuccessivelyRefinableAcrossChain`, for any positive rate excesses `ε : Fin K → ℝ`,
the cumulative index product `∏_{j ≤ k} M n j` is bounded by
`2 ^ (n * (R(D k) + ∑_{j ≤ k} ε j))` for every `n ≥ 1` and `k : Fin K`, while achieving all
stagewise `limsup` distortion targets. -/
theorem IsSuccessivelyRefinableAcrossChain.exists_cumulative_cardinality_bound
    {W W_hat : Type*} [MeasurableSpace W] [MeasurableSpace W_hat]
    {μ : Measure W} {d : W → W_hat → ℝ} {K : ℕ} {D : Fin K → ℝ}
    (h : IsSuccessivelyRefinableAcrossChain μ d D)
    {ε : Fin K → ℝ} (hε : ∀ k : Fin K, 0 < ε k) :
    ∃ (M : ℕ → Fin K → ℕ) (c : ∀ n, KStageBlockCode W W_hat K n (M n)),
      (∀ n, 1 ≤ n → ∀ k : Fin K, 1 ≤ M n k) ∧
      (∀ n, 1 ≤ n → ∀ k : Fin K,
        ((∏ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), M n j : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) *
            ((InformationTheory.RateDistortion.rateDistortionBits μ d (D k)).toReal +
              ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), ε j))) ∧
      (∀ k : Fin K,
        Filter.limsup (fun n ↦ kStageBlockDistortion μ d (c n) k) Filter.atTop ≤
          ENNReal.ofReal (D k)) := by
  rcases h.2 ε hε with ⟨M, c, hpos, hM, hdist⟩
  refine ⟨M, c, hpos, fun n hn k ↦ ?_, hdist⟩
  let s : Finset (Fin K) := Finset.univ.filter (fun j : Fin K ↦ j ≤ k)
  let R : ℝ → ℝ := fun D' ↦ (InformationTheory.RateDistortion.rateDistortionBits μ d D').toReal
  rw [Nat.cast_prod]
  calc
    ∏ j ∈ s, (M n j : ℝ)
        ≤ ∏ j ∈ s, (2 : ℝ) ^ ((n : ℝ) * (kStageIncrementalRate R D j + ε j)) := by
          gcongr with j _
          exact hM n hn j
    _ = (2 : ℝ) ^ (∑ j ∈ s, (n : ℝ) * (kStageIncrementalRate R D j + ε j)) :=
          (Real.rpow_sum_of_pos two_pos _ _).symm
    _ = (2 : ℝ) ^ ((n : ℝ) * (R (D k) + ∑ j ∈ s, ε j)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_kStageIncrementalRate_eq R D k]

/-- Two-stage successive refinability from `D₁` to `D₂` follows from the `K = 2` case of
`K`-stage successive refinability across `![D₁, D₂]`. -/
theorem isSuccessivelyRefinableFromTo_of_kStage {W W_hat : Type*}
    [MeasurableSpace W] [MeasurableSpace W_hat]
    {μ : Measure W} {d : W → W_hat → ℝ} {D₁ D₂ : ℝ}
    (h : IsSuccessivelyRefinableAcrossChain μ d ![D₁, D₂]) :
    IsSuccessivelyRefinableFromTo μ d d D₁ D₂ := by
  refine ⟨by simpa using h.1 0, by simpa using h.1 1, fun ε₁ hε₁ ε₂ hε₂ ↦ ?_⟩
  rcases h.2 ![ε₁, ε₂] (Fin.forall_fin_two.mpr ⟨hε₁, hε₂⟩) with ⟨M, c, hpos, hM, hdist⟩
  let c₂ : ∀ n, TwoStageBlockCode W W_hat W_hat n (M n 0) (M n 1) := fun n ↦
    { encode₁ := (c n).encode 0
      encode₂ := (c n).encode 1
      measurable_encode₁ := (c n).measurable_encode 0
      measurable_encode₂ := (c n).measurable_encode 1
      decode₁ := fun m₁ ↦ (c n).decode 0 fun j ↦
        match j with
        | ⟨⟨0, _⟩, _⟩ => m₁
        | ⟨⟨_ + 1, _⟩, hj⟩ => absurd (Fin.le_iff_val_le_val.mp hj) (by simp)
      decode₂ := fun m₁ m₂ ↦ (c n).decode 1 fun j ↦
        match j with
        | ⟨⟨0, _⟩, _⟩ => m₁
        | ⟨⟨1, _⟩, _⟩ => m₂
        | ⟨⟨_ + 2, hk⟩, _⟩ => absurd hk (by omega) }
  have hrec₁ : ∀ n w, (c₂ n).reconstruct₁ w = (c n).reconstruct 0 w := fun n w ↦ by
    change (c n).decode 0 _ = (c n).decode 0 _
    congr 1; funext j
    rcases j with ⟨⟨_|_, _⟩, hj⟩
    · rfl
    · exact absurd (Fin.le_iff_val_le_val.mp hj) (by simp)
  have hrec₂ : ∀ n w, (c₂ n).reconstruct₂ w = (c n).reconstruct 1 w := fun n w ↦ by
    change (c n).decode 1 _ = (c n).decode 1 _
    congr 1; funext j
    rcases j with ⟨⟨_|⟨_|_⟩, hk⟩, _⟩
    · rfl
    · rfl
    · omega
  have hbd₁ : ∀ n, blockDistortion₁ μ d (c₂ n) = kStageBlockDistortion μ d (c n) 0 := fun n ↦ by
    simp only [blockDistortion₁_def, kStageBlockDistortion_def, hrec₁]
  have hbd₂ : ∀ n, blockDistortion₂ μ d (c₂ n) = kStageBlockDistortion μ d (c n) 1 := fun n ↦ by
    simp only [blockDistortion₂_def, kStageBlockDistortion_def, hrec₂]
  refine ⟨fun n ↦ M n 0, fun n ↦ M n 1, c₂, fun n hn ↦ ⟨hpos n hn 0, hpos n hn 1⟩,
    fun n hn ↦ by simpa [stageOneOperationalRate, kStageIncrementalRate] using hM n hn 0,
    fun n hn ↦ by simpa [kStageIncrementalRate] using hM n hn 1,
    by simpa [hbd₁] using hdist 0, by simpa [hbd₂] using hdist 1⟩

/-- Reflexive two-stage successive refinability (`D₂ = D₁`) follows from the `K = 1` case of
`K`-stage successive refinability across `![D]`, by repeating the stage-1 reconstruction with
a trivial refinement index (`M₂ n = 1`). -/
theorem isSuccessivelyRefinableFromTo_refl_of_oneStage {W W_hat : Type*}
    [MeasurableSpace W] [MeasurableSpace W_hat]
    {μ : Measure W} {d : W → W_hat → ℝ} {D : ℝ}
    (h : IsSuccessivelyRefinableAcrossChain μ d ![D]) :
    IsSuccessivelyRefinableFromTo μ d d D D := by
  refine ⟨by simpa using h.1 0, by simpa using h.1 0, fun ε₁ hε₁ ε₂ hε₂ ↦ ?_⟩
  rcases h.2 ![ε₁] (Fin.forall_fin_one.mpr hε₁) with ⟨M, c, hpos, hM, hdist⟩
  let dec₁ : ∀ n, Fin (M n 0) → (Fin n → W_hat) := fun n m₁ ↦
    (c n).decode 0 fun j ↦
      match j with
      | ⟨⟨0, _⟩, _⟩ => m₁
      | ⟨⟨_ + 1, hk⟩, _⟩ => absurd hk (by omega)
  let c₂ : ∀ n, TwoStageBlockCode W W_hat W_hat n (M n 0) 1 := fun n ↦
    { encode₁ := (c n).encode 0
      encode₂ := fun _ ↦ 0
      measurable_encode₁ := (c n).measurable_encode 0
      measurable_encode₂ := measurable_const
      decode₁ := dec₁ n
      decode₂ := fun m₁ _ ↦ dec₁ n m₁ }
  have hrec₁ : ∀ n w, (c₂ n).reconstruct₁ w = (c n).reconstruct 0 w := fun n w ↦ by
    change (c n).decode 0 _ = (c n).decode 0 _
    congr 1; funext j
    rcases j with ⟨⟨_|_, hk⟩, _⟩
    · rfl
    · omega
  have hrec₂ : ∀ n w, (c₂ n).reconstruct₂ w = (c n).reconstruct 0 w := hrec₁
  have hbd₁ : ∀ n, blockDistortion₁ μ d (c₂ n) = kStageBlockDistortion μ d (c n) 0 := fun n ↦ by
    simp only [blockDistortion₁_def, kStageBlockDistortion_def, hrec₁]
  have hbd₂ : ∀ n, blockDistortion₂ μ d (c₂ n) = kStageBlockDistortion μ d (c n) 0 := fun n ↦ by
    simp only [blockDistortion₂_def, kStageBlockDistortion_def, hrec₂]
  refine ⟨fun n ↦ M n 0, fun _ ↦ 1, c₂, fun n hn ↦ ⟨hpos n hn 0, le_rfl⟩,
    fun n hn ↦ by simpa [stageOneOperationalRate, kStageIncrementalRate] using hM n hn 0,
    fun n _ ↦ by
      simp only [Nat.cast_one, sub_self, zero_add]
      exact Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hε₂.le),
    by simpa [hbd₁] using hdist 0, by simpa [hbd₂] using hdist 0⟩

/-- Every vector-successively-refinable source (Definition 2) is
two-stage successively refinable (Definition 1). -/
theorem isGeneralSourceSuccessivelyRefinable_of_isVectorSourceSuccessivelyRefinable
    {W W_hat : Type*} [MeasurableSpace W] [MeasurableSpace W_hat]
    {μ : Measure W} {d : W → W_hat → ℝ}
    (h : IsVectorSourceSuccessivelyRefinable μ d) :
    IsGeneralSourceSuccessivelyRefinable μ d := by
  intro D₁ D₂ hD₂ hle
  rcases hle.lt_or_eq with hlt | rfl
  · refine isSuccessivelyRefinableFromTo_of_kStage (h 2 ![D₁, D₂] ?_ ?_)
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · exact Fin.forall_fin_two.mpr ⟨lt_trans hD₂ hlt, hD₂⟩
  · refine isSuccessivelyRefinableFromTo_refl_of_oneStage (h 1 ![D₂] ?_ ?_)
    · intro i j hij; fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
    · exact Fin.forall_fin_one.mpr hD₂

end

public section

/-! ### 2. Scalar Gaussian Rate-Distortion Function and Differential-Entropy Optimality -/

/-- Natural-logarithm Gaussian rate-distortion function `R(D) = 2⁻¹ * log (σ_sq / D)` for
`D < σ_sq`, and `0` for `σ_sq ≤ D`. -/
noncomputable def gaussianRD (σ_sq D : ℝ) : ℝ :=
  if D < σ_sq then (2 : ℝ)⁻¹ * Real.log (σ_sq / D) else 0
/-- Definitional unfolding of `gaussianRD`. -/
theorem gaussianRD_def (σ_sq D : ℝ) :
    gaussianRD σ_sq D = if D < σ_sq then (2 : ℝ)⁻¹ * Real.log (σ_sq / D) else 0 := by rfl
/-- Base-2 Gaussian rate-distortion function `R₂(D) = 2⁻¹ * logb 2 (σ_sq / D)` for `D < σ_sq`. -/
noncomputable def gaussianRDBase2 (σ_sq D : ℝ) : ℝ :=
  if D < σ_sq then (2 : ℝ)⁻¹ * Real.logb 2 (σ_sq / D) else 0
/-- Definitional unfolding of `gaussianRDBase2`. -/
theorem gaussianRDBase2_def (σ_sq D : ℝ) :
    gaussianRDBase2 σ_sq D = if D < σ_sq then (2 : ℝ)⁻¹ * Real.logb 2 (σ_sq / D) else 0 := by rfl
/-- Active-regime Gaussian rate-distortion formula `2⁻¹ * log (σ_sq / D)` for `0 < D ≤ σ_sq`. -/
noncomputable def gaussianActiveRD (σ_sq D : ℝ) : ℝ := (2 : ℝ)⁻¹ * Real.log (σ_sq / D)
/-- Definitional unfolding of `gaussianActiveRD`. -/
theorem gaussianActiveRD_def (σ_sq D : ℝ) :
    gaussianActiveRD σ_sq D = (2 : ℝ)⁻¹ * Real.log (σ_sq / D) := by rfl
/-- Conversion from nats (`gaussianRD`) to bits (`gaussianRDBase2`) via division by `Real.log 2`. -/
theorem gaussianRDBase2_eq_div_log_two (σ_sq D : ℝ) :
    gaussianRDBase2 σ_sq D = gaussianRD σ_sq D / Real.log 2 := by
  unfold gaussianRDBase2 gaussianRD Real.logb; split_ifs <;> [ring; simp]
/-- In the strict active regime `D < σ_sq`, `gaussianRD σ_sq D = 2⁻¹ * log (σ_sq / D)`. -/
theorem gaussianRD_of_lt {σ_sq D : ℝ} (h : D < σ_sq) :
    gaussianRD σ_sq D = (2 : ℝ)⁻¹ * Real.log (σ_sq / D) := ite_eq_left h
/-- At `D = σ_sq`, `gaussianActiveRD σ_sq σ_sq = 0`. -/
@[simp, grind =] theorem gaussianActiveRD_self (σ_sq : ℝ) : gaussianActiveRD σ_sq σ_sq = 0 := by
  unfold gaussianActiveRD; by_cases h : σ_sq = 0 <;> [(subst h; simp); simp [div_self h]]
/-- In the active regime `D ≤ σ_sq`, `gaussianRD σ_sq D = 2⁻¹ * log (σ_sq / D)`. -/
theorem gaussianRD_of_le {σ_sq D : ℝ} (h : D ≤ σ_sq) :
    gaussianRD σ_sq D = (2 : ℝ)⁻¹ * Real.log (σ_sq / D) := by
  rcases h.lt_or_eq with hlt | rfl
  · exact gaussianRD_of_lt hlt
  · unfold gaussianRD; rw [ite_eq_right (lt_irrefl D)]; exact (gaussianActiveRD_self D).symm
/-- Agreement of `gaussianRD` and `gaussianActiveRD` whenever `D ≤ σ_sq`. -/
theorem gaussianRD_eq_gaussianActiveRD {σ_sq D : ℝ} (h : D ≤ σ_sq) :
    gaussianRD σ_sq D = gaussianActiveRD σ_sq D := gaussianRD_of_le h
/-- In the inactive regime `σ_sq ≤ D`, `gaussianRD σ_sq D = 0`. -/
theorem gaussianRD_of_ge {σ_sq D : ℝ} (h : σ_sq ≤ D) : gaussianRD σ_sq D = 0 :=
  ite_eq_right (not_lt.mpr h)
/-- At `D = σ_sq`, `gaussianRD σ_sq σ_sq = 0`. -/
@[simp, grind =] theorem gaussianRD_self (σ_sq : ℝ) : gaussianRD σ_sq σ_sq = 0 :=
  gaussianRD_of_ge le_rfl
/-- Nonnegativity of `gaussianRD σ_sq D` for `0 < D`. -/
theorem gaussianRD_nonneg {σ_sq D : ℝ} (hD : 0 < D) : 0 ≤ gaussianRD σ_sq D := by
  unfold gaussianRD; split_ifs with h
  · exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hD).mpr h.le))
  · exact le_rfl
/-- Nonnegativity of `gaussianActiveRD σ_sq D` for `0 < D ≤ σ_sq`. -/
theorem gaussianActiveRD_nonneg {σ_sq D : ℝ} (hD : 0 < D) (h : D ≤ σ_sq) :
    0 ≤ gaussianActiveRD σ_sq D := by
  rw [← gaussianRD_eq_gaussianActiveRD h]; exact gaussianRD_nonneg hD
/-- Strict positivity of `gaussianActiveRD σ_sq D` for `0 < D < σ_sq`. -/
theorem gaussianActiveRD_pos {σ_sq D : ℝ} (hD : 0 < D) (h : D < σ_sq) :
    0 < gaussianActiveRD σ_sq D :=
  mul_pos (by positivity) (Real.log_pos ((one_lt_div hD).mpr h))
/-- `gaussianRD σ_sq` is antitone on `Set.Ioi 0`. -/
theorem gaussianRD_antitoneOn (σ_sq : ℝ) : AntitoneOn (gaussianRD σ_sq) (Set.Ioi 0) := by
  intro D₁ hD₁ D₂ hD₂ hle; rw [Set.mem_Ioi] at hD₁ hD₂
  by_cases h₂ : D₂ < σ_sq
  · have h₁ : D₁ < σ_sq := lt_of_le_of_lt hle h₂
    have hσ : 0 < σ_sq := lt_trans hD₂ h₂
    rw [gaussianRD_of_lt h₁, gaussianRD_of_lt h₂]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos hσ hD₂) (div_le_div_of_nonneg_left hσ.le hD₁ hle)) (by positivity)
  · rw [gaussianRD_of_ge (not_lt.mp h₂)]; exact gaussianRD_nonneg hD₁
/-- Two-stage Gaussian rate decomposition in the active regime:
`R(D₁) + 2⁻¹ * log (D₁ / D₂) = R(D₂)` for `0 < σ_sq`, `0 < D₁`, `0 < D₂`. -/
theorem gaussianActiveRD_add_refinement {σ_sq D₁ D₂ : ℝ}
    (hσ : 0 < σ_sq) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) :
    gaussianActiveRD σ_sq D₁ + (2 : ℝ)⁻¹ * Real.log (D₁ / D₂) = gaussianActiveRD σ_sq D₂ := by
  unfold gaussianActiveRD
  rw [← mul_add, ← Real.log_mul (div_pos hσ hD₁).ne' (div_pos hD₁ hD₂).ne',
    div_mul_div_cancel₀ hD₁.ne']
/-- Equivalently, the Gaussian refinement rate `R(D₂) - R(D₁)` equals `2⁻¹ * log (D₁ / D₂)`. -/
theorem gaussianActiveRD_sub_eq_refinement {σ_sq D₁ D₂ : ℝ}
    (hσ : 0 < σ_sq) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) :
    gaussianActiveRD σ_sq D₂ - gaussianActiveRD σ_sq D₁ = (2 : ℝ)⁻¹ * Real.log (D₁ / D₂) := by
  linarith [gaussianActiveRD_add_refinement hσ hD₁ hD₂]
/-- Two-stage rate decomposition for `gaussianRD` when `0 < D₂ ≤ D₁ ≤ σ_sq`. -/
theorem gaussianRD_add_refinement {σ_sq D₁ D₂ : ℝ}
    (hD₂ : 0 < D₂) (hD₂₁ : D₂ ≤ D₁) (hD₁σ : D₁ ≤ σ_sq) :
    gaussianRD σ_sq D₁ + (2 : ℝ)⁻¹ * Real.log (D₁ / D₂) = gaussianRD σ_sq D₂ := by
  have hD₁ : 0 < D₁ := lt_of_lt_of_le hD₂ hD₂₁
  rw [gaussianRD_eq_gaussianActiveRD hD₁σ, gaussianRD_eq_gaussianActiveRD (le_trans hD₂₁ hD₁σ)]
  exact gaussianActiveRD_add_refinement (lt_of_lt_of_le hD₁ hD₁σ) hD₁ hD₂
/-- Exact differential-entropy difference `h(N(0, D₁)) - h(N(0, D₂)) = 2⁻¹ * log (D₁ / D₂)`. -/
theorem diffEntropy_gaussianReal_sub_diffEntropy_gaussianReal {D₁ D₂ : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) :
    InformationTheory.diffEntropy (ProbabilityTheory.gaussianReal 0 D₁.toNNReal) -
      InformationTheory.diffEntropy (ProbabilityTheory.gaussianReal 0 D₂.toNNReal) =
      (((2 : ℝ)⁻¹ * Real.log (D₁ / D₂) : ℝ) : EReal) := by
  have h₁ : D₁.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hD₁).ne'
  have h₂ : D₂.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hD₂).ne'
  rw [InformationTheory.diffEntropy_gaussianReal 0 h₁,
    InformationTheory.diffEntropy_gaussianReal 0 h₂,
    Real.coe_toNNReal D₁ hD₁.le, Real.coe_toNNReal D₂ hD₂.le, ← EReal.coe_sub]
  refine congrArg (fun x : ℝ ↦ (x : EReal)) ?_
  have hc : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  rw [← mul_sub, ← Real.log_div (mul_pos hc hD₁).ne' (mul_pos hc hD₂).ne',
    mul_div_mul_left D₁ D₂ hc.ne']
/-- Differential-entropy lower bound `h(N(0, σ_sq)) - h(P_err) ≥ 2⁻¹ * log (σ_sq / D)` for any
square-integrable error law `P_err` with variance at most `D > 0`. -/
theorem coe_gaussianActiveRD_le_diffEntropy_sub {σ_sq D : ℝ}
    (hσ : 0 < σ_sq) (hD : 0 < D) {P_err : Measure ℝ} [IsProbabilityMeasure P_err]
    (h2 : MemLp id 2 P_err) (hvar : Var[id; P_err] ≤ D) :
    ((gaussianActiveRD σ_sq D : ℝ) : EReal) ≤
      InformationTheory.diffEntropy (ProbabilityTheory.gaussianReal 0 σ_sq.toNNReal) -
        InformationTheory.diffEntropy P_err := by
  have hD_ne : D.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hD).ne'
  have hP_le : InformationTheory.diffEntropy P_err ≤
      InformationTheory.diffEntropy (ProbabilityTheory.gaussianReal 0 D.toNNReal) := by
    rw [InformationTheory.diffEntropy_gaussianReal 0 hD_ne, Real.coe_toNNReal D hD.le]
    exact InformationTheory.diffEntropy_le_of_variance_le h2 hD hvar
  rw [gaussianActiveRD_def, ← diffEntropy_gaussianReal_sub_diffEntropy_gaussianReal hσ hD]
  exact EReal.sub_le_sub le_rfl hP_le
/-- Equality in `coe_gaussianActiveRD_le_diffEntropy_sub` holds iff `P_err` is Gaussian of
variance `D`. -/
theorem diffEntropy_gaussianReal_sub_eq_coe_gaussianActiveRD_iff {σ_sq D : ℝ}
    (hσ : 0 < σ_sq) (hD : 0 < D) {P_err : Measure ℝ} [IsProbabilityMeasure P_err]
    (h2 : MemLp id 2 P_err) (hvar : Var[id; P_err] ≤ D) :
    InformationTheory.diffEntropy (ProbabilityTheory.gaussianReal 0 σ_sq.toNNReal) -
        InformationTheory.diffEntropy P_err =
      ((gaussianActiveRD σ_sq D : ℝ) : EReal) ↔
      P_err = ProbabilityTheory.gaussianReal (∫ x, x ∂P_err) D.toNNReal := by
  have hσ_ne : σ_sq.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hσ).ne'
  rw [← InformationTheory.diffEntropy_eq_iff_gaussianReal h2 hD hvar]
  set cσ : ℝ := 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ_sq)
  set cD : ℝ := 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * D)
  have hσ_ent : InformationTheory.diffEntropy (ProbabilityTheory.gaussianReal 0 σ_sq.toNNReal) =
      (cσ : EReal) := by
    rw [InformationTheory.diffEntropy_gaussianReal 0 hσ_ne, Real.coe_toNNReal σ_sq hσ.le]
  have hc_sub : cσ - cD = gaussianActiveRD σ_sq D := by
    dsimp only [cσ, cD, gaussianActiveRD]
    have hc : 0 < 2 * Real.pi * Real.exp 1 := by positivity
    rw [← mul_sub, ← Real.log_div (mul_pos hc hσ).ne' (mul_pos hc hD).ne',
      mul_div_mul_left σ_sq D hc.ne']
  rw [hσ_ent, ← hc_sub]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, EReal.coe_sub]⟩
  rcases eq_bot_or_bot_lt (InformationTheory.diffEntropy P_err) with hbot | hbot
  · rw [hbot] at h
    have htop : (cσ : EReal) - ⊥ = ⊤ := by simp
    rw [htop] at h; exact absurd h.symm (EReal.coe_ne_top _)
  · have htop : InformationTheory.diffEntropy P_err ≠ ⊤ :=
      InformationTheory.diffEntropy_ne_top_of_memLp_two h2
    lift InformationTheory.diffEntropy P_err to ℝ using ⟨htop, hbot.ne'⟩ with hP
    rw [← EReal.coe_sub, EReal.coe_eq_coe_iff] at h
    rw [EReal.coe_eq_coe_iff]; linarith

/-! ### 3. Multi-Stage Additive Gaussian Test Channel on Genuine Probability Spaces -/

/-- Increment variance at coordinate `j : Fin (K + 1)` of the `K`-stage additive Gaussian test
channel with stage distortion profile `D : Fin (K + 1) → ℝ`. -/
noncomputable def gaussianTestChannelVar {K : ℕ} (D : Fin (K + 1) → ℝ) (j : Fin (K + 1)) : ℝ≥0 :=
  Fin.lastCases (D (Fin.last K)).toNNReal
    (fun k : Fin K ↦ (D k.castSucc - D k.succ).toNNReal) j
/-- Definitional unfolding of `gaussianTestChannelVar`. -/
theorem gaussianTestChannelVar_def {K : ℕ} (D : Fin (K + 1) → ℝ) (j : Fin (K + 1)) :
    gaussianTestChannelVar D j =
      Fin.lastCases (D (Fin.last K)).toNNReal
        (fun k : Fin K ↦ (D k.castSucc - D k.succ).toNNReal) j := by rfl
/-- Evaluation of `gaussianTestChannelVar` on a refinement stage `k.castSucc` (`k : Fin K`). -/
@[simp, grind =] theorem gaussianTestChannelVar_castSucc {K : ℕ} (D : Fin (K + 1) → ℝ)
    (k : Fin K) :
    gaussianTestChannelVar D k.castSucc = (D k.castSucc - D k.succ).toNNReal :=
  Fin.lastCases_castSucc k
/-- Evaluation of `gaussianTestChannelVar` at the terminal coordinate `Fin.last K`. -/
@[simp, grind =] theorem gaussianTestChannelVar_last {K : ℕ} (D : Fin (K + 1) → ℝ) :
    gaussianTestChannelVar D (Fin.last K) = (D (Fin.last K)).toNNReal := Fin.lastCases_last
/-- Canonical product probability measure of the `K`-stage additive Gaussian test channel on
`Fin (K + 1) → ℝ`, with independent centered Gaussian increments of variances
`gaussianTestChannelVar D j`. -/
noncomputable def gaussianTestChannelMeasure {K : ℕ} (D : Fin (K + 1) → ℝ) :
    Measure (Fin (K + 1) → ℝ) :=
  Measure.pi fun j : Fin (K + 1) ↦ ProbabilityTheory.gaussianReal 0 (gaussianTestChannelVar D j)
/-- Definitional unfolding of `gaussianTestChannelMeasure`. -/
theorem gaussianTestChannelMeasure_def {K : ℕ} (D : Fin (K + 1) → ℝ) :
    gaussianTestChannelMeasure D =
      Measure.pi fun j : Fin (K + 1) ↦
        ProbabilityTheory.gaussianReal 0 (gaussianTestChannelVar D j) := by rfl
/-- `gaussianTestChannelMeasure D` is a probability measure for every distortion profile `D`. -/
scoped instance isProbabilityMeasure_gaussianTestChannelMeasure
    {K : ℕ} (D : Fin (K + 1) → ℝ) :
    IsProbabilityMeasure (gaussianTestChannelMeasure D) := by
  rw [gaussianTestChannelMeasure_def]; infer_instance
/-- Coordinate increment random variable `z^{(j)}(ω) = ω j` on `Fin (K + 1) → ℝ`. -/
def gaussianIncrement {K : ℕ} (j : Fin (K + 1)) (ω : Fin (K + 1) → ℝ) : ℝ := ω j
/-- Definitional unfolding of `gaussianIncrement`. -/
@[simp, grind =] theorem gaussianIncrement_apply {K : ℕ} (j : Fin (K + 1))
    (ω : Fin (K + 1) → ℝ) : gaussianIncrement j ω = ω j := by rfl
/-- Measurability of `gaussianIncrement j`. -/
@[fun_prop] theorem measurable_gaussianIncrement {K : ℕ} (j : Fin (K + 1)) :
    Measurable (gaussianIncrement j) := measurable_pi_apply j
/-- Stage-`k` additive reconstruction `w_hat^{(k)}(ω) = ∑_{j < k} ω j` on `Fin (K + 1) → ℝ`. -/
def gaussianStageRecon {K : ℕ} (k : Fin (K + 1)) (ω : Fin (K + 1) → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ j.val < k.val), ω j
/-- Definitional unfolding of `gaussianStageRecon`. -/
theorem gaussianStageRecon_def {K : ℕ} (k : Fin (K + 1)) (ω : Fin (K + 1) → ℝ) :
    gaussianStageRecon k ω =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ j.val < k.val), ω j := by rfl
/-- Measurability of `gaussianStageRecon k`. -/
@[fun_prop] theorem measurable_gaussianStageRecon {K : ℕ} (k : Fin (K + 1)) :
    Measurable (gaussianStageRecon k) :=
  Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
/-- Reconstructed Gaussian source random variable `w(ω) = ∑_{j = 0}^K ω j`. -/
def gaussianSourceRV {K : ℕ} (ω : Fin (K + 1) → ℝ) : ℝ := ∑ j : Fin (K + 1), ω j
/-- Definitional unfolding of `gaussianSourceRV`. -/
theorem gaussianSourceRV_def {K : ℕ} (ω : Fin (K + 1) → ℝ) :
    gaussianSourceRV ω = ∑ j : Fin (K + 1), ω j := by rfl
/-- Measurability of `gaussianSourceRV`. -/
@[fun_prop] theorem measurable_gaussianSourceRV {K : ℕ} : Measurable (gaussianSourceRV (K := K)) :=
  Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
/-- At stage `0`, the initial reconstruction vanishes identically: `w_hat^{(0)} = 0`. -/
@[simp, grind =] theorem gaussianStageRecon_zero {K : ℕ} (ω : Fin (K + 1) → ℝ) :
    gaussianStageRecon (0 : Fin (K + 1)) ω = 0 := by
  rw [gaussianStageRecon_def]; convert Finset.sum_empty; ext j; simp
private lemma filter_lt_succ_eq_insert_castSucc {K : ℕ} (k : Fin K) :
    Finset.univ.filter (fun j : Fin (K + 1) ↦ j.val < k.succ.val) =
      insert k.castSucc (Finset.univ.filter (fun j : Fin (K + 1) ↦ j.val < k.castSucc.val)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
    Fin.val_castSucc, Nat.lt_succ_iff, le_iff_eq_or_lt, Fin.ext_iff]
private lemma castSucc_notMem_filter_lt {K : ℕ} (k : Fin K) :
    k.castSucc ∉ Finset.univ.filter (fun j : Fin (K + 1) ↦ j.val < k.castSucc.val) := by simp
/-- Additive stage-refinement recursion: `w_hat^{(k+1)} = w_hat^{(k)} + z^{(k)}`. -/
theorem gaussianStageRecon_castSucc_add {K : ℕ} (k : Fin K) (ω : Fin (K + 1) → ℝ) :
    gaussianStageRecon k.succ ω =
      gaussianStageRecon k.castSucc ω + gaussianIncrement k.castSucc ω := by
  rw [gaussianStageRecon_def, filter_lt_succ_eq_insert_castSucc k,
    Finset.sum_insert (castSucc_notMem_filter_lt k), add_comm]; rfl
private lemma filter_lt_last_eq_erase_last (K : ℕ) :
    Finset.univ.filter (fun j : Fin (K + 1) ↦ j.val < (Fin.last K).val) =
      Finset.univ.erase (Fin.last K) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Fin.val_last]
  exact ⟨fun h ↦ ⟨fun heq ↦ h.ne (congrArg Fin.val heq), trivial⟩,
    fun h ↦ lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (Fin.val_ne_of_ne h.1)⟩
/-- Terminal test-channel decomposition: `w = w_hat^{(K)} + z^{(K)}`. -/
theorem gaussianSourceRV_eq_last_add {K : ℕ} (ω : Fin (K + 1) → ℝ) :
    gaussianSourceRV ω =
      gaussianStageRecon (Fin.last K) ω + gaussianIncrement (Fin.last K) ω := by
  rw [gaussianSourceRV_def, gaussianStageRecon_def, filter_lt_last_eq_erase_last K,
    gaussianIncrement_apply]
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
/-- The stage-`k` residual error `w - w_hat^{(k)}` is the sum of all increments with `j ≥ k`. -/
theorem gaussianSourceRV_sub_gaussianStageRecon {K : ℕ} (k : Fin (K + 1)) (ω : Fin (K + 1) → ℝ) :
    gaussianSourceRV ω - gaussianStageRecon k ω =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ k.val ≤ j.val), ω j := by
  rw [gaussianSourceRV_def, gaussianStageRecon_def]
  have hpart := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun j : Fin (K + 1) ↦ j.val < k.val) (f := fun j ↦ ω j)
  have hnot : Finset.univ.filter (fun j : Fin (K + 1) ↦ ¬ j.val < k.val) =
      Finset.univ.filter (fun j : Fin (K + 1) ↦ k.val ≤ j.val) := by ext j; simp [not_lt]
  rw [hnot] at hpart; linarith
/-- The coordinate increments `gaussianIncrement j` are mutually independent under
`gaussianTestChannelMeasure D`. -/
theorem iIndepFun_gaussianIncrement {K : ℕ} (D : Fin (K + 1) → ℝ) :
    ProbabilityTheory.iIndepFun (fun j ω ↦ gaussianIncrement j ω)
      (gaussianTestChannelMeasure D) := by
  rw [gaussianTestChannelMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
/-- Each increment `gaussianIncrement j` has law `gaussianReal 0 (gaussianTestChannelVar D j)`. -/
theorem hasLaw_gaussianIncrement {K : ℕ} (D : Fin (K + 1) → ℝ) (j : Fin (K + 1)) :
    ProbabilityTheory.HasLaw (gaussianIncrement j)
      (ProbabilityTheory.gaussianReal 0 (gaussianTestChannelVar D j))
      (gaussianTestChannelMeasure D) := by
  rw [gaussianTestChannelMeasure_def]
  exact (MeasureTheory.measurePreserving_eval
    (fun i : Fin (K + 1) ↦ ProbabilityTheory.gaussianReal 0 (gaussianTestChannelVar D i)) j).hasLaw
private lemma sum_filter_lt_gaussianTestChannelVar {K : ℕ} {D : Fin (K + 1) → ℝ}
    (hD : Antitone D) (hD_nonneg : 0 ≤ D (Fin.last K)) (k : Fin (K + 1)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ j.val < k.val),
      gaussianTestChannelVar D j = (D 0 - D k).toNNReal := by
  apply NNReal.coe_injective
  have hk_nonneg : 0 ≤ D k := le_trans hD_nonneg (hD (Fin.le_last k))
  have h0_nonneg : 0 ≤ D 0 := le_trans hk_nonneg (hD (Fin.zero_le k))
  have hle : D k ≤ D 0 := by linarith [hD (Fin.zero_le k), hk_nonneg, h0_nonneg]
  rw [NNReal.coe_sum, Real.coe_toNNReal _ (sub_nonneg.mpr hle)]
  induction k using Fin.induction with
  | zero =>
      have hemp : Finset.univ.filter (fun j : Fin (K + 1) ↦ j.val < (0 : Fin (K + 1)).val) = ∅ := by
        ext j; simp
      rw [hemp, Finset.sum_empty, sub_self]
  | succ k ih =>
      have hk_prev : 0 ≤ D k.castSucc := le_trans hk_nonneg (hD k.castSucc_le_succ)
      rw [filter_lt_succ_eq_insert_castSucc k, Finset.sum_insert (castSucc_notMem_filter_lt k),
        ih hk_prev (hD (Fin.zero_le k.castSucc)), gaussianTestChannelVar_castSucc,
        Real.coe_toNNReal _ (sub_nonneg.mpr (hD k.castSucc_le_succ))]
      ring
private lemma sum_univ_gaussianTestChannelVar {K : ℕ} {D : Fin (K + 1) → ℝ}
    (hD : Antitone D) (hD_nonneg : 0 ≤ D (Fin.last K)) :
    ∑ j : Fin (K + 1), gaussianTestChannelVar D j = (D 0).toNNReal := by
  have hsplit : (∑ j : Fin (K + 1), gaussianTestChannelVar D j) =
      gaussianTestChannelVar D (Fin.last K) +
        ∑ j ∈ Finset.univ.erase (Fin.last K), gaussianTestChannelVar D j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  rw [hsplit, ← filter_lt_last_eq_erase_last K,
    sum_filter_lt_gaussianTestChannelVar hD hD_nonneg (Fin.last K), gaussianTestChannelVar_last]
  apply NNReal.coe_injective
  have h0 : 0 ≤ D 0 := le_trans hD_nonneg (hD (Fin.zero_le (Fin.last K)))
  rw [NNReal.coe_add, Real.coe_toNNReal _ hD_nonneg,
    Real.coe_toNNReal _ (sub_nonneg.mpr (hD (Fin.zero_le (Fin.last K)))),
    Real.coe_toNNReal _ h0, add_sub_cancel]
private lemma sum_filter_ge_gaussianTestChannelVar {K : ℕ} {D : Fin (K + 1) → ℝ}
    (hD : Antitone D) (hD_nonneg : 0 ≤ D (Fin.last K)) (k : Fin (K + 1)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ k.val ≤ j.val),
      gaussianTestChannelVar D j = (D k).toNNReal := by
  have hpart := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun j : Fin (K + 1) ↦ j.val < k.val) (f := fun j ↦ (gaussianTestChannelVar D j : ℝ))
  have hnot : Finset.univ.filter (fun j : Fin (K + 1) ↦ ¬ j.val < k.val) =
      Finset.univ.filter (fun j : Fin (K + 1) ↦ k.val ≤ j.val) := by ext j; simp [not_lt]
  rw [hnot] at hpart
  have hlt := congrArg (fun x : ℝ≥0 ↦ (x : ℝ))
    (sum_filter_lt_gaussianTestChannelVar hD hD_nonneg k)
  have huniv := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (sum_univ_gaussianTestChannelVar hD hD_nonneg)
  have hk_nonneg : 0 ≤ D k := le_trans hD_nonneg (hD (Fin.le_last k))
  have h0_nonneg : 0 ≤ D 0 := le_trans hk_nonneg (hD (Fin.zero_le k))
  rw [NNReal.coe_sum, Real.coe_toNNReal _ (sub_nonneg.mpr (hD (Fin.zero_le k)))] at hlt
  rw [NNReal.coe_sum, Real.coe_toNNReal _ h0_nonneg] at huniv
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, Real.coe_toNNReal _ hk_nonneg]; linarith
/-- The stage-`k` reconstruction `gaussianStageRecon k` has law
`gaussianReal 0 (D 0 - D k).toNNReal` under `gaussianTestChannelMeasure D`. -/
theorem hasLaw_gaussianStageRecon {K : ℕ} {D : Fin (K + 1) → ℝ}
    (hD : Antitone D) (hD_nonneg : 0 ≤ D (Fin.last K)) (k : Fin (K + 1)) :
    ProbabilityTheory.HasLaw (gaussianStageRecon k)
      (ProbabilityTheory.gaussianReal 0 (D 0 - D k).toNNReal)
      (gaussianTestChannelMeasure D) := by
  have hsum := PaperLib.ProbabilityTheory.iIndepFun.hasLaw_finset_sum_gaussianReal
    (iIndepFun_gaussianIncrement D)
    (Finset.univ.filter (fun j : Fin (K + 1) ↦ j.val < k.val))
    (fun j _ ↦ hasLaw_gaussianIncrement D j)
  rw [show gaussianStageRecon k =
      fun ω ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ j.val < k.val),
        gaussianIncrement j ω from rfl]
  simpa only [Finset.sum_const_zero,
    sum_filter_lt_gaussianTestChannelVar hD hD_nonneg k] using hsum
/-- The reconstructed source `gaussianSourceRV` has law `gaussianReal 0 (D 0).toNNReal` under
`gaussianTestChannelMeasure D`. -/
theorem hasLaw_gaussianSourceRV {K : ℕ} {D : Fin (K + 1) → ℝ}
    (hD : Antitone D) (hD_nonneg : 0 ≤ D (Fin.last K)) :
    ProbabilityTheory.HasLaw gaussianSourceRV
      (ProbabilityTheory.gaussianReal 0 (D 0).toNNReal)
      (gaussianTestChannelMeasure D) := by
  have hsum := PaperLib.ProbabilityTheory.iIndepFun.hasLaw_sum_gaussianReal
    (iIndepFun_gaussianIncrement D)
    (fun j ↦ hasLaw_gaussianIncrement D j)
  rw [show (gaussianSourceRV (K := K)) =
      fun ω ↦ ∑ j : Fin (K + 1), gaussianIncrement j ω from rfl]
  simpa only [Finset.sum_const_zero, sum_univ_gaussianTestChannelVar hD hD_nonneg] using hsum
/-- The stage-`k` residual error `w - w_hat^{(k)}` has law `gaussianReal 0 (D k).toNNReal` under
`gaussianTestChannelMeasure D`. -/
theorem hasLaw_gaussianStageError {K : ℕ} {D : Fin (K + 1) → ℝ}
    (hD : Antitone D) (hD_nonneg : 0 ≤ D (Fin.last K)) (k : Fin (K + 1)) :
    ProbabilityTheory.HasLaw (fun ω ↦ gaussianSourceRV ω - gaussianStageRecon k ω)
      (ProbabilityTheory.gaussianReal 0 (D k).toNNReal)
      (gaussianTestChannelMeasure D) := by
  have hsum := PaperLib.ProbabilityTheory.iIndepFun.hasLaw_finset_sum_gaussianReal
    (iIndepFun_gaussianIncrement D)
    (Finset.univ.filter (fun j : Fin (K + 1) ↦ k.val ≤ j.val))
    (fun j _ ↦ hasLaw_gaussianIncrement D j)
  have hfun : (fun ω ↦ gaussianSourceRV ω - gaussianStageRecon k ω) =
      fun ω ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ k.val ≤ j.val),
        gaussianIncrement j ω :=
    funext fun ω ↦ gaussianSourceRV_sub_gaussianStageRecon k ω
  rw [hfun]
  simpa only [Finset.sum_const_zero,
    sum_filter_ge_gaussianTestChannelVar hD hD_nonneg k] using hsum
/-- Square-integrability of the stage-`k` residual error under `gaussianTestChannelMeasure D`. -/
theorem integrable_sq_gaussianStageError {K : ℕ} {D : Fin (K + 1) → ℝ}
    (hD : Antitone D) (hD_nonneg : 0 ≤ D (Fin.last K)) (k : Fin (K + 1)) :
    Integrable (fun ω ↦ (gaussianSourceRV ω - gaussianStageRecon k ω) ^ 2)
      (gaussianTestChannelMeasure D) :=
  (hasLaw_gaussianStageError hD hD_nonneg k).integrable_comp
    ((ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq)
/-- Exact stage-`k` mean squared error distortion identity: `E[(w - w_hat^{(k)})²] = D k`. -/
theorem integral_sq_gaussianStageError {K : ℕ} {D : Fin (K + 1) → ℝ}
    (hD : Antitone D) (hD_nonneg : 0 ≤ D (Fin.last K)) (k : Fin (K + 1)) :
    ∫ ω, (gaussianSourceRV ω - gaussianStageRecon k ω) ^ 2
      ∂(gaussianTestChannelMeasure D) = D k := by
  have hlaw := hasLaw_gaussianStageError hD hD_nonneg k
  have hk_nonneg : 0 ≤ D k := le_trans hD_nonneg (hD (Fin.le_last k))
  have hint := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  dsimp only [Function.comp_def] at hint
  rw [hint, TauCeti.Probability.integral_sq_gaussianReal, Real.coe_toNNReal _ hk_nonneg]; ring
/-- Each refinement increment `gaussianIncrement k.castSucc` is independent of the previous stage
reconstruction `gaussianStageRecon k.castSucc`. -/
theorem indepFun_gaussianIncrement_gaussianStageRecon {K : ℕ} (D : Fin (K + 1) → ℝ) (k : Fin K) :
    ProbabilityTheory.IndepFun (gaussianIncrement k.castSucc) (gaussianStageRecon k.castSucc)
      (gaussianTestChannelMeasure D) := by
  have hind := (iIndepFun_gaussianIncrement D).indepFun_finsetSum_of_notMem₀
    (fun j ↦ (measurable_gaussianIncrement j).aemeasurable) (castSucc_notMem_filter_lt k)
  have hfun : gaussianStageRecon k.castSucc =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) ↦ j.val < k.castSucc.val),
        fun ω ↦ gaussianIncrement j ω := by
    funext ω; rw [gaussianStageRecon_def]; exact (Finset.sum_apply ω _ gaussianIncrement).symm
  rw [hfun]; exact hind.symm
/-- Markov-chain prefix error independence: the stage-`k` residual error `w - w_hat^{(k)}` is
jointly independent of the entire prefix `(w_hat^{(j)})_{j ≤ k}`. -/
theorem indepFun_gaussianStageError_prefix {K : ℕ} (D : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    ProbabilityTheory.IndepFun
      (fun ω ↦ gaussianSourceRV ω - gaussianStageRecon k ω)
      (fun ω (j : {j : Fin (K + 1) // j ≤ k}) ↦ gaussianStageRecon j.val ω)
      (gaussianTestChannelMeasure D) := by
  let S_tail : Finset (Fin (K + 1)) := Finset.univ.filter (fun j : Fin (K + 1) ↦ k.val ≤ j.val)
  let S_head : Finset (Fin (K + 1)) := Finset.univ.filter (fun j : Fin (K + 1) ↦ j.val < k.val)
  have hdisj : Disjoint S_tail S_head := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
    simp only [S_tail, S_head, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact not_lt_of_ge hj₁ hj₂
  have hind := ((iIndepFun_gaussianIncrement D).indepFun_finset S_tail S_head hdisj
    fun i ↦ measurable_gaussianIncrement i).comp
    (Finset.measurable_sum (Finset.univ : Finset S_tail) fun i _ ↦ measurable_pi_apply i)
    (measurable_pi_iff.mpr fun j : {j : Fin (K + 1) // j ≤ k} ↦
      Finset.measurable_sum (Finset.univ.filter fun i : S_head ↦ i.1.val < j.1.val)
        fun i _ ↦ measurable_pi_apply i)
  have h_tail : ((fun y : S_tail → ℝ ↦ ∑ i : S_tail, y i) ∘
      fun ω (i : S_tail) ↦ gaussianIncrement i.1 ω) =
      fun ω ↦ gaussianSourceRV ω - gaussianStageRecon k ω := by
    funext ω; dsimp only [Function.comp_def, gaussianIncrement_apply]
    rw [gaussianSourceRV_sub_gaussianStageRecon k ω]; exact Finset.sum_coe_sort S_tail fun j ↦ ω j
  have h_head : ((fun (z : S_head → ℝ) (j : {j : Fin (K + 1) // j ≤ k}) ↦
      ∑ i ∈ Finset.univ.filter (fun i : S_head ↦ i.1.val < j.1.val), z i) ∘
      fun ω (i : S_head) ↦ gaussianIncrement i.1 ω) =
      fun ω (j : {j : Fin (K + 1) // j ≤ k}) ↦ gaussianStageRecon j.val ω := by
    funext ω j; dsimp only [Function.comp_def, gaussianIncrement_apply]; rw [gaussianStageRecon_def]
    refine Finset.sum_bij (fun (i : S_head) _ ↦ i.1) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_fin_lt] at hi
      exact ⟨⟨i, by simp [S_head, lt_of_lt_of_le hi j.2]⟩, by simp [hi], rfl⟩
  rwa [h_tail, h_head] at hind
/-- Pairwise prefix independence: for `j₁, j₂ ≤ k`, `w - w_hat^{(k)}` is independent of
`(w_hat^{(j₁)}, w_hat^{(j₂)})`. -/
theorem indepFun_gaussianStageError_pair {K : ℕ} (D : Fin (K + 1) → ℝ)
    {k j₁ j₂ : Fin (K + 1)} (hj₁ : j₁ ≤ k) (hj₂ : j₂ ≤ k) :
    ProbabilityTheory.IndepFun
      (fun ω ↦ gaussianSourceRV ω - gaussianStageRecon k ω)
      (fun ω ↦ (gaussianStageRecon j₁ ω, gaussianStageRecon j₂ ω))
      (gaussianTestChannelMeasure D) :=
  (indepFun_gaussianStageError_prefix D k).comp measurable_id
    ((measurable_pi_apply (⟨j₁, hj₁⟩ : {j : Fin (K + 1) // j ≤ k})).prodMk
      (measurable_pi_apply (⟨j₂, hj₂⟩ : {j : Fin (K + 1) // j ≤ k})))
/-- Markov consistency identity for the stage-`k` error differential entropy. -/
theorem diffEntropy_gaussianStageError_markov_consistency {K : ℕ} {D : Fin (K + 1) → ℝ}
    (hD : Antitone D) (hD_nonneg : 0 ≤ D (Fin.last K)) (k : Fin (K + 1)) (hk : 0 < D k) :
    InformationTheory.diffEntropy
        ((gaussianTestChannelMeasure D).map
          (fun ω ↦ gaussianSourceRV ω - gaussianStageRecon k ω)) -
      InformationTheory.diffEntropy
        (ProbabilityTheory.gaussianReal 0 (D k).toNNReal) = 0 := by
  have hlaw := hasLaw_gaussianStageError hD hD_nonneg k
  have hk_ne : (D k).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hk).ne'
  rw [hlaw.map_eq, InformationTheory.diffEntropy_gaussianReal 0 hk_ne, ← EReal.coe_sub, sub_self,
    EReal.coe_zero]

/-! ### 4. Multi-Component Independent Vector Gaussian Extension -/

/-- Stage-`k` rate `R^{(k)} = 2⁻¹ * ∑ i : ι, log (σ_sq i / D_k i)` for independent Gaussian source
components with initial variances `σ_sq : ι → ℝ` and stage distortions `D_k : ι → ℝ`. -/
noncomputable def vectorGaussianStageRate {ι : Type*} [Fintype ι] (σ_sq D_k : ι → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ i : ι, Real.log (σ_sq i / D_k i)
/-- Definitional unfolding of `vectorGaussianStageRate`. -/
theorem vectorGaussianStageRate_def {ι : Type*} [Fintype ι] (σ_sq D_k : ι → ℝ) :
    vectorGaussianStageRate σ_sq D_k = (2 : ℝ)⁻¹ * ∑ i : ι, Real.log (σ_sq i / D_k i) := by rfl
/-- Additive decomposition of `vectorGaussianStageRate` into scalar `gaussianActiveRD` terms. -/
theorem vectorGaussianStageRate_eq_sum_gaussianActiveRD {ι : Type*} [Fintype ι]
    (σ_sq D_k : ι → ℝ) :
    vectorGaussianStageRate σ_sq D_k = ∑ i : ι, gaussianActiveRD (σ_sq i) (D_k i) := by
  rw [vectorGaussianStageRate_def, Finset.mul_sum]; rfl
/-- At `D_k = σ_sq`, the vector Gaussian stage rate vanishes. -/
@[simp, grind =] theorem vectorGaussianStageRate_self {ι : Type*} [Fintype ι] (σ_sq : ι → ℝ) :
    vectorGaussianStageRate σ_sq σ_sq = 0 := by
  simp [vectorGaussianStageRate_eq_sum_gaussianActiveRD]
/-- Incremental (refinement) rate `ΔR^{(k)} = 2⁻¹ * ∑ i : ι, log (D k.castSucc i / D k.succ i)`. -/
noncomputable def vectorGaussianIncrementalRate {K : ℕ} {ι : Type*} [Fintype ι]
    (D : Fin (K + 1) → ι → ℝ) (k : Fin K) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ i : ι, Real.log (D k.castSucc i / D k.succ i)
/-- Definitional unfolding of `vectorGaussianIncrementalRate`. -/
theorem vectorGaussianIncrementalRate_def {K : ℕ} {ι : Type*} [Fintype ι]
    (D : Fin (K + 1) → ι → ℝ) (k : Fin K) :
    vectorGaussianIncrementalRate D k =
      (2 : ℝ)⁻¹ * ∑ i : ι, Real.log (D k.castSucc i / D k.succ i) := by rfl
/-- Stage-rate difference identity: `ΔR^{(k)} = R^{(k)} - R^{(k-1)}`. -/
theorem vectorGaussianIncrementalRate_eq_sub {K : ℕ} {ι : Type*} [Fintype ι]
    (σ_sq : ι → ℝ) (D : Fin (K + 1) → ι → ℝ) (k : Fin K)
    (hσ : ∀ i, 0 < σ_sq i) (hD_prev : ∀ i, 0 < D k.castSucc i)
    (hD_next : ∀ i, 0 < D k.succ i) :
    vectorGaussianIncrementalRate D k =
      vectorGaussianStageRate σ_sq (D k.succ) -
        vectorGaussianStageRate σ_sq (D k.castSucc) := by
  rw [vectorGaussianIncrementalRate_def, vectorGaussianStageRate_eq_sum_gaussianActiveRD,
    vectorGaussianStageRate_eq_sum_gaussianActiveRD, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (gaussianActiveRD_sub_eq_refinement (hσ i) (hD_prev i) (hD_next i)).symm
/-- Single-step additive rate identity: `R^{(k-1)} + ΔR^{(k)} = R^{(k)}`. -/
theorem vectorGaussianStageRate_add_incrementalRate {K : ℕ} {ι : Type*} [Fintype ι]
    (σ_sq : ι → ℝ) (D : Fin (K + 1) → ι → ℝ) (k : Fin K)
    (hσ : ∀ i, 0 < σ_sq i) (hD_prev : ∀ i, 0 < D k.castSucc i)
    (hD_next : ∀ i, 0 < D k.succ i) :
    vectorGaussianStageRate σ_sq (D k.castSucc) + vectorGaussianIncrementalRate D k =
      vectorGaussianStageRate σ_sq (D k.succ) := by
  linarith [vectorGaussianIncrementalRate_eq_sub σ_sq D k hσ hD_prev hD_next]
/-- Telescopic single-shot rate equivalence across `k` refinement stages:
`∑_{j < k} ΔR^{(j)} = R(D^{(k)})` with initial variance profile `D 0`. -/
theorem sum_vectorGaussianIncrementalRate_eq_stageRate {K : ℕ} {ι : Type*} [Fintype ι]
    (D : Fin (K + 1) → ι → ℝ) (hD_pos : ∀ k i, 0 < D k i) (k : Fin (K + 1)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.val < k.val),
      vectorGaussianIncrementalRate D j = vectorGaussianStageRate (D 0) (D k) := by
  induction k using Fin.induction with
  | zero =>
      have hemp : Finset.univ.filter (fun j : Fin K ↦ j.val < (0 : Fin (K + 1)).val) = ∅ := by
        ext j; simp
      rw [hemp, Finset.sum_empty, vectorGaussianStageRate_self]
  | succ k ih =>
      have hfilt : Finset.univ.filter (fun j : Fin K ↦ j.val < k.succ.val) =
          insert k (Finset.univ.filter (fun j : Fin K ↦ j.val < k.castSucc.val)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff, le_iff_eq_or_lt, Fin.ext_iff]
      have hnotMem : k ∉ Finset.univ.filter (fun j : Fin K ↦ j.val < k.castSucc.val) := by simp
      rw [hfilt, Finset.sum_insert hnotMem, ih, add_comm]
      exact vectorGaussianStageRate_add_incrementalRate (D 0) D k
        (hD_pos 0) (hD_pos k.castSucc) (hD_pos k.succ)
/-- Full `K`-stage telescopic single-shot rate equivalence:
`∑_{j : Fin K} ΔR^{(j)} = R(D^{(K)})`. -/
theorem sum_univ_vectorGaussianIncrementalRate_eq_stageRate {K : ℕ} {ι : Type*} [Fintype ι]
    (D : Fin (K + 1) → ι → ℝ) (hD_pos : ∀ k i, 0 < D k i) :
    ∑ j : Fin K, vectorGaussianIncrementalRate D j =
      vectorGaussianStageRate (D 0) (D (Fin.last K)) := by
  have h := sum_vectorGaussianIncrementalRate_eq_stageRate D hD_pos (Fin.last K)
  have hall : Finset.univ.filter (fun j : Fin K ↦ j.val < (Fin.last K).val) = Finset.univ := by
    ext j; simp [Fin.val_last]
  rwa [hall] at h
/-- Product Gaussian differential-entropy bridge for the vector refinement rate:
`h(N(0, diag(D^{(k-1)}))) - h(N(0, diag(D^{(k)}))) = ΔR^{(k)}`. -/
theorem relDiffEntropy_vectorGaussian_sub_relDiffEntropy_vectorGaussian
    {K : ℕ} {ι : Type*} [Fintype ι] (D : Fin (K + 1) → ι → ℝ) (k : Fin K)
    (hD_prev : ∀ i, 0 < D k.castSucc i) (hD_next : ∀ i, 0 < D k.succ i) :
    InformationTheory.relDiffEntropy
        (Measure.pi fun _ : ι ↦ (volume : Measure ℝ))
        (Measure.pi fun i : ι ↦ ProbabilityTheory.gaussianReal 0 (D k.castSucc i).toNNReal) -
      InformationTheory.relDiffEntropy
        (Measure.pi fun _ : ι ↦ (volume : Measure ℝ))
        (Measure.pi fun i : ι ↦ ProbabilityTheory.gaussianReal 0 (D k.succ i).toNNReal) =
      ((vectorGaussianIncrementalRate D k : ℝ) : EReal) := by
  have hv_prev : ∀ i : ι, (D k.castSucc i).toNNReal ≠ 0 :=
    fun i ↦ (Real.toNNReal_pos.mpr (hD_prev i)).ne'
  have hv_next : ∀ i : ι, (D k.succ i).toNNReal ≠ 0 :=
    fun i ↦ (Real.toNNReal_pos.mpr (hD_next i)).ne'
  rw [InformationTheory.relDiffEntropy_pi_gaussianReal (fun _ ↦ 0) hv_prev,
    InformationTheory.relDiffEntropy_pi_gaussianReal (fun _ ↦ 0) hv_next, ← EReal.coe_sub]
  refine congrArg (fun x : ℝ ↦ (x : EReal)) ?_
  rw [vectorGaussianIncrementalRate_def, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg ((2 : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Real.coe_toNNReal _ (hD_prev i).le, Real.coe_toNNReal _ (hD_next i).le]
  have hc : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  rw [← Real.log_div (mul_pos hc (hD_prev i)).ne' (mul_pos hc (hD_next i)).ne',
    mul_div_mul_left _ _ hc.ne']
/-- Canonical product probability measure for an `ι`-indexed family of independent `K`-stage
additive Gaussian test channels on `ι → Fin (K + 1) → ℝ`. -/
noncomputable def vectorGaussianTestChannelMeasure {K : ℕ} {ι : Type*} [Fintype ι]
    (D : Fin (K + 1) → ι → ℝ) : Measure (ι → Fin (K + 1) → ℝ) :=
  Measure.pi fun i : ι ↦ gaussianTestChannelMeasure (fun k ↦ D k i)
/-- Definitional unfolding of `vectorGaussianTestChannelMeasure`. -/
theorem vectorGaussianTestChannelMeasure_def {K : ℕ} {ι : Type*} [Fintype ι]
    (D : Fin (K + 1) → ι → ℝ) :
    vectorGaussianTestChannelMeasure D =
      Measure.pi fun i : ι ↦ gaussianTestChannelMeasure (fun k ↦ D k i) := by rfl
/-- `vectorGaussianTestChannelMeasure D` is a probability measure for every schedule `D`. -/
scoped instance isProbabilityMeasure_vectorGaussianTestChannelMeasure
    {K : ℕ} {ι : Type*} [Fintype ι] (D : Fin (K + 1) → ι → ℝ) :
    IsProbabilityMeasure (vectorGaussianTestChannelMeasure D) := by
  rw [vectorGaussianTestChannelMeasure_def]; infer_instance
/-- Vector increment random variable `z^{(j)}(ω) : ι → ℝ` at stage coordinate `j : Fin (K + 1)`. -/
def vectorGaussianIncrement {K : ℕ} {ι : Type*} (j : Fin (K + 1))
    (ω : ι → Fin (K + 1) → ℝ) : ι → ℝ := fun i ↦ gaussianIncrement j (ω i)
/-- Component evaluation of `vectorGaussianIncrement`. -/
@[simp, grind =] theorem vectorGaussianIncrement_apply {K : ℕ} {ι : Type*} (j : Fin (K + 1))
    (ω : ι → Fin (K + 1) → ℝ) (i : ι) : vectorGaussianIncrement j ω i = ω i j := by rfl
/-- Measurability of `vectorGaussianIncrement j`. -/
@[fun_prop] theorem measurable_vectorGaussianIncrement {K : ℕ} {ι : Type*} (j : Fin (K + 1)) :
    Measurable (vectorGaussianIncrement (K := K) (ι := ι) j) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_gaussianIncrement j).comp (measurable_pi_apply i)
/-- Vector stage-`k` reconstruction `w_hat^{(k)}(ω) : ι → ℝ` for `k : Fin (K + 1)`. -/
def vectorGaussianStageRecon {K : ℕ} {ι : Type*} (k : Fin (K + 1))
    (ω : ι → Fin (K + 1) → ℝ) : ι → ℝ := fun i ↦ gaussianStageRecon k (ω i)
/-- Component evaluation of `vectorGaussianStageRecon`. -/
@[simp, grind =] theorem vectorGaussianStageRecon_apply {K : ℕ} {ι : Type*} (k : Fin (K + 1))
    (ω : ι → Fin (K + 1) → ℝ) (i : ι) :
    vectorGaussianStageRecon k ω i = gaussianStageRecon k (ω i) := by rfl
/-- Measurability of `vectorGaussianStageRecon k`. -/
@[fun_prop] theorem measurable_vectorGaussianStageRecon {K : ℕ} {ι : Type*} (k : Fin (K + 1)) :
    Measurable (vectorGaussianStageRecon (K := K) (ι := ι) k) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_gaussianStageRecon k).comp (measurable_pi_apply i)
/-- Vector Gaussian source random variable `w(ω) : ι → ℝ`. -/
def vectorGaussianSourceRV {K : ℕ} {ι : Type*} (ω : ι → Fin (K + 1) → ℝ) : ι → ℝ :=
  fun i ↦ gaussianSourceRV (ω i)
/-- Component evaluation of `vectorGaussianSourceRV`. -/
@[simp, grind =] theorem vectorGaussianSourceRV_apply {K : ℕ} {ι : Type*}
    (ω : ι → Fin (K + 1) → ℝ) (i : ι) :
    vectorGaussianSourceRV ω i = gaussianSourceRV (ω i) := by rfl
/-- Measurability of `vectorGaussianSourceRV`. -/
@[fun_prop] theorem measurable_vectorGaussianSourceRV {K : ℕ} {ι : Type*} :
    Measurable (vectorGaussianSourceRV (K := K) (ι := ι)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_gaussianSourceRV.comp (measurable_pi_apply i)
/-- At stage `0`, the vector reconstruction vanishes identically. -/
@[simp, grind =] theorem vectorGaussianStageRecon_zero {K : ℕ} {ι : Type*}
    (ω : ι → Fin (K + 1) → ℝ) : vectorGaussianStageRecon (0 : Fin (K + 1)) ω = 0 := by
  ext i; simp
/-- Vector additive refinement recursion: `w_hat^{(k+1)} = w_hat^{(k)} + z^{(k)}`. -/
theorem vectorGaussianStageRecon_castSucc_add {K : ℕ} {ι : Type*}
    (k : Fin K) (ω : ι → Fin (K + 1) → ℝ) :
    vectorGaussianStageRecon k.succ ω =
      vectorGaussianStageRecon k.castSucc ω + vectorGaussianIncrement k.castSucc ω := by
  ext i; exact gaussianStageRecon_castSucc_add k (ω i)
/-- Terminal vector test-channel decomposition: `w = w_hat^{(K)} + z^{(K)}`. -/
theorem vectorGaussianSourceRV_eq_last_add {K : ℕ} {ι : Type*}
    (ω : ι → Fin (K + 1) → ℝ) :
    vectorGaussianSourceRV ω =
      vectorGaussianStageRecon (Fin.last K) ω + vectorGaussianIncrement (Fin.last K) ω := by
  ext i; exact gaussianSourceRV_eq_last_add (ω i)
/-- Mutual independence of the component trajectories `ω ↦ ω i` (`i : ι`) under
`vectorGaussianTestChannelMeasure D`. -/
theorem iIndepFun_vectorGaussianComponent {K : ℕ} {ι : Type*} [Fintype ι]
    (D : Fin (K + 1) → ι → ℝ) :
    ProbabilityTheory.iIndepFun (fun (i : ι) (ω : ι → Fin (K + 1) → ℝ) ↦ ω i)
      (vectorGaussianTestChannelMeasure D) := by
  rw [vectorGaussianTestChannelMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ (id : (Fin (K + 1) → ℝ) → Fin (K + 1) → ℝ))
    fun _ ↦ aemeasurable_id
/-- Each component trajectory `ω ↦ ω i` has law `gaussianTestChannelMeasure (fun k ↦ D k i)`
under `vectorGaussianTestChannelMeasure D`. -/
theorem hasLaw_vectorGaussianComponent {K : ℕ} {ι : Type*} [Fintype ι]
    (D : Fin (K + 1) → ι → ℝ) (i : ι) :
    ProbabilityTheory.HasLaw (fun ω : ι → Fin (K + 1) → ℝ ↦ ω i)
      (gaussianTestChannelMeasure (fun k ↦ D k i))
      (vectorGaussianTestChannelMeasure D) := by
  rw [vectorGaussianTestChannelMeasure_def]
  exact (MeasureTheory.measurePreserving_eval
    (fun j : ι ↦ gaussianTestChannelMeasure (fun k ↦ D k j)) i).hasLaw
/-- Exact Gaussian law of the `i`-th component stage-`k` residual error
`w_i - w_hat_i^{(k)} ~ N(0, D_i^{(k)})` under `vectorGaussianTestChannelMeasure D`. -/
theorem hasLaw_vectorGaussianStageError_apply {K : ℕ} {ι : Type*} [Fintype ι]
    {D : Fin (K + 1) → ι → ℝ} (hD : ∀ i, Antitone (fun k ↦ D k i))
    (hD_nonneg : ∀ i, 0 ≤ D (Fin.last K) i) (k : Fin (K + 1)) (i : ι) :
    ProbabilityTheory.HasLaw
      (fun ω ↦ vectorGaussianSourceRV ω i - vectorGaussianStageRecon k ω i)
      (ProbabilityTheory.gaussianReal 0 (D k i).toNNReal)
      (vectorGaussianTestChannelMeasure D) :=
  (hasLaw_gaussianStageError (hD i) (hD_nonneg i) k).comp (hasLaw_vectorGaussianComponent D i)
/-- Per-component stage-`k` mean squared error: `E[(w_i - w_hat_i^{(k)})²] = D k i`. -/
theorem integral_sq_vectorGaussianStageError_apply {K : ℕ} {ι : Type*} [Fintype ι]
    {D : Fin (K + 1) → ι → ℝ} (hD : ∀ i, Antitone (fun k ↦ D k i))
    (hD_nonneg : ∀ i, 0 ≤ D (Fin.last K) i) (k : Fin (K + 1)) (i : ι) :
    ∫ ω, (vectorGaussianSourceRV ω i - vectorGaussianStageRecon k ω i) ^ 2
      ∂(vectorGaussianTestChannelMeasure D) = D k i := by
  have hlaw := hasLaw_vectorGaussianStageError_apply hD hD_nonneg k i
  have hk_nonneg : 0 ≤ D k i := le_trans (hD_nonneg i) (hD i (Fin.le_last k))
  have hint := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  dsimp only [Function.comp_def] at hint
  rw [hint, TauCeti.Probability.integral_sq_gaussianReal, Real.coe_toNNReal _ hk_nonneg]; ring
private lemma integral_sum_univ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    ∫ ω, (∑ i : ι, f i ω) ∂μ = ∑ i : ι, ∫ ω, f i ω ∂μ := by
  classical
  have key : ∀ s : Finset ι, Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact ⟨(hf i).add ih.1, (integral_add (hf i) ih.1).trans (by rw [ih.2])⟩
  exact (key Finset.univ).2
/-- Total vector stage-`k` mean squared error: `E[∑ i, (w_i - w_hat_i^{(k)})²] = ∑ i, D k i`. -/
theorem integral_sum_sq_vectorGaussianStageError {K : ℕ} {ι : Type*} [Fintype ι]
    {D : Fin (K + 1) → ι → ℝ} (hD : ∀ i, Antitone (fun k ↦ D k i))
    (hD_nonneg : ∀ i, 0 ≤ D (Fin.last K) i) (k : Fin (K + 1)) :
    ∫ ω, (∑ i : ι, (vectorGaussianSourceRV ω i - vectorGaussianStageRecon k ω i) ^ 2)
      ∂(vectorGaussianTestChannelMeasure D) = ∑ i : ι, D k i := by
  have hint : ∀ i : ι,
      Integrable (fun ω ↦ (vectorGaussianSourceRV ω i - vectorGaussianStageRecon k ω i) ^ 2)
        (vectorGaussianTestChannelMeasure D) := fun i ↦
    (hasLaw_vectorGaussianStageError_apply hD hD_nonneg k i).integrable_comp
      ((ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq)
  rw [integral_sum_univ hint]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_sq_vectorGaussianStageError_apply hD hD_nonneg k i
private lemma iIndepFun_vectorCoordinate {K : ℕ} {ι : Type*} [Fintype ι]
    (D : Fin (K + 1) → ι → ℝ) :
    ProbabilityTheory.iIndepFun
      (fun (p : ι × Fin (K + 1)) (ω : ι → Fin (K + 1) → ℝ) ↦ ω p.1 p.2)
      (vectorGaussianTestChannelMeasure D) := by
  classical
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let B : ι → Finset (Fin (K + 1)) := fun i ↦ Finset.univ.filter (fun j ↦ (i, j) ∈ S)
  let E : ∀ i : ι, Set (Fin (K + 1) → ℝ) :=
    fun i ↦ ⋂ j ∈ B i, (fun x : Fin (K + 1) → ℝ ↦ x j) ⁻¹' sets (i, j)
  have hE_meas : ∀ i : ι, MeasurableSet (E i) := fun i ↦
    MeasurableSet.biInter (B i).countable_toSet fun j hj ↦
      (measurable_pi_apply j) (hsets (i, j) (Finset.mem_filter.mp hj).2)
  have hpre_eq : (⋂ p ∈ S, (fun ω : ι → Fin (K + 1) → ℝ ↦ ω p.1 p.2) ⁻¹' sets p) =
      ⋂ i ∈ (Finset.univ : Finset ι), (fun ω : ι → Fin (K + 1) → ℝ ↦ ω i) ⁻¹' E i := by
    ext ω; simp [E, B]
  rw [hpre_eq, ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp
    (iIndepFun_vectorGaussianComponent D) Finset.univ (sets := E) (fun i _ ↦ hE_meas i)]
  have hE_prob : ∀ i : ι, gaussianTestChannelMeasure (fun k ↦ D k i) (E i) =
      ∏ j ∈ B i, gaussianTestChannelMeasure (fun k ↦ D k i)
        ((fun x : Fin (K + 1) → ℝ ↦ x j) ⁻¹' sets (i, j)) := fun i ↦
    ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (iIndepFun_gaussianIncrement (fun k ↦ D k i)) (B i) (sets := fun j ↦ sets (i, j))
      (fun j hj ↦ hsets (i, j) (Finset.mem_filter.mp hj).2)
  have hfactor : ∀ i : ι,
      vectorGaussianTestChannelMeasure D ((fun ω : ι → Fin (K + 1) → ℝ ↦ ω i) ⁻¹' E i) =
        ∏ j ∈ B i, vectorGaussianTestChannelMeasure D
          ((fun ω : ι → Fin (K + 1) → ℝ ↦ ω i j) ⁻¹' sets (i, j)) := fun i ↦ by
    have hmp := hasLaw_vectorGaussianComponent D i
    rw [← Measure.map_apply (measurable_pi_apply i) (hE_meas i), hmp.map_eq, hE_prob i]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [← hmp.map_eq, Measure.map_apply (measurable_pi_apply i)
      ((measurable_pi_apply j) (hsets (i, j) (Finset.mem_filter.mp hj).2))]; rfl
  simp_rw [hfactor]
  have hS_eq : S = (Finset.univ.sigma B).map
      ⟨fun q ↦ (q.1, q.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩ := by
    ext ⟨i, j⟩
    simp only [B, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and,
      Sigma.exists]
    exact ⟨fun h ↦ ⟨i, j, h, rfl⟩, fun ⟨a, b, h, heq⟩ ↦ by cases heq; exact h⟩
  conv_rhs => rw [hS_eq, Finset.prod_map, Finset.prod_sigma]
  rfl
/-- Each vector refinement increment `vectorGaussianIncrement k.castSucc` is independent of the
previous vector reconstruction `vectorGaussianStageRecon k.castSucc`. -/
theorem indepFun_vectorGaussianIncrement_vectorGaussianStageRecon {K : ℕ} {ι : Type*} [Fintype ι]
    (D : Fin (K + 1) → ι → ℝ) (k : Fin K) :
    ProbabilityTheory.IndepFun
      (vectorGaussianIncrement k.castSucc)
      (vectorGaussianStageRecon k.castSucc)
      (vectorGaussianTestChannelMeasure D) := by
  classical
  let S_inc : Finset (ι × Fin (K + 1)) := Finset.univ.filter (fun p ↦ p.2 = k.castSucc)
  let S_rec : Finset (ι × Fin (K + 1)) := Finset.univ.filter (fun p ↦ p.2.val < k.castSucc.val)
  have hdisj : Disjoint S_inc S_rec := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
    simp only [S_inc, S_rec, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rw [hp₁] at hp₂; exact lt_irrefl _ hp₂
  have hcomp := ((iIndepFun_vectorCoordinate D).indepFun_finset S_inc S_rec hdisj
    fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)).comp
    (measurable_pi_iff.mpr fun i : ι ↦
      measurable_pi_apply (⟨(i, k.castSucc), by simp [S_inc]⟩ : S_inc))
    (measurable_pi_iff.mpr fun i : ι ↦
      Finset.measurable_sum (Finset.univ.filter fun p : S_rec ↦ p.1.1 = i)
        fun p _ ↦ measurable_pi_apply p)
  have h_eq_rec : ((fun (z : S_rec → ℝ) (i : ι) ↦
      ∑ p ∈ Finset.univ.filter (fun p : S_rec ↦ p.1.1 = i), z p) ∘
      fun (ω : ι → Fin (K + 1) → ℝ) (p : S_rec) ↦ ω p.1.1 p.1.2) =
      vectorGaussianStageRecon k.castSucc := by
    funext ω i
    dsimp only [Function.comp_def, vectorGaussianStageRecon, gaussianStageRecon_def]
    refine Finset.sum_bij (fun (p : S_rec) _ ↦ p.1.2) (fun p _ ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun p hp ↦ ?_)
    · have hpS := p.2; simp only [S_rec, Finset.mem_filter, Finset.mem_univ, true_and] at hpS ⊢
      exact hpS
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Subtype.ext (Prod.ext (hp₁.trans hp₂.symm) h)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hj
      exact ⟨⟨(i, j), by simp [S_rec, hj]⟩, by simp, rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; rw [hp]
  rwa [h_eq_rec] at hcomp
/-- Vector Markov-chain prefix error independence: the stage-`k` vector residual error
`w - w_hat^{(k)}` is jointly independent of the prefix `(w_hat^{(j)})_{j ≤ k}`. -/
theorem indepFun_vectorGaussianStageError_prefix {K : ℕ} {ι : Type*} [Fintype ι]
    (D : Fin (K + 1) → ι → ℝ) (k : Fin (K + 1)) :
    ProbabilityTheory.IndepFun
      (fun ω i ↦ vectorGaussianSourceRV ω i - vectorGaussianStageRecon k ω i)
      (fun ω (j : {j : Fin (K + 1) // j ≤ k}) i ↦ vectorGaussianStageRecon j.val ω i)
      (vectorGaussianTestChannelMeasure D) := by
  classical
  let S_tail : Finset (ι × Fin (K + 1)) := Finset.univ.filter (fun p ↦ k.val ≤ p.2.val)
  let S_head : Finset (ι × Fin (K + 1)) := Finset.univ.filter (fun p ↦ p.2.val < k.val)
  have hdisj : Disjoint S_tail S_head := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
    simp only [S_tail, S_head, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact not_lt_of_ge hp₁ hp₂
  have hcomp := ((iIndepFun_vectorCoordinate D).indepFun_finset S_tail S_head hdisj
    fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)).comp
    (measurable_pi_iff.mpr fun i : ι ↦
      Finset.measurable_sum (Finset.univ.filter fun p : S_tail ↦ p.1.1 = i)
        fun p _ ↦ measurable_pi_apply p)
    (measurable_pi_iff.mpr fun j : {j : Fin (K + 1) // j ≤ k} ↦ measurable_pi_iff.mpr fun i : ι ↦
      Finset.measurable_sum
        (Finset.univ.filter fun p : S_head ↦ p.1.1 = i ∧ p.1.2.val < j.1.val)
        fun p _ ↦ measurable_pi_apply p)
  have h_eq_tail : ((fun (y : S_tail → ℝ) (i : ι) ↦
      ∑ p ∈ Finset.univ.filter (fun p : S_tail ↦ p.1.1 = i), y p) ∘
      fun (ω : ι → Fin (K + 1) → ℝ) (p : S_tail) ↦ ω p.1.1 p.1.2) =
      fun ω i ↦ vectorGaussianSourceRV ω i - vectorGaussianStageRecon k ω i := by
    funext ω i
    dsimp only [Function.comp_def]
    rw [vectorGaussianSourceRV_apply, vectorGaussianStageRecon_apply,
      gaussianSourceRV_sub_gaussianStageRecon k (ω i)]
    refine Finset.sum_bij (fun (p : S_tail) _ ↦ p.1.2) (fun p _ ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun p hp ↦ ?_)
    · have hpS := p.2; simp only [S_tail, Finset.mem_filter, Finset.mem_univ, true_and] at hpS ⊢
      exact hpS
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Subtype.ext (Prod.ext (hp₁.trans hp₂.symm) h)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_fin_le] at hj
      exact ⟨⟨(i, j), by simp [S_tail, hj]⟩, by simp, rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; rw [hp]
  have h_eq_head : ((fun (z : S_head → ℝ) (j : {j : Fin (K + 1) // j ≤ k}) (i : ι) ↦
      ∑ p ∈ Finset.univ.filter (fun p : S_head ↦ p.1.1 = i ∧ p.1.2.val < j.1.val), z p) ∘
      fun (ω : ι → Fin (K + 1) → ℝ) (p : S_head) ↦ ω p.1.1 p.1.2) =
      fun ω (j : {j : Fin (K + 1) // j ≤ k}) i ↦ vectorGaussianStageRecon j.val ω i := by
    funext ω j i
    dsimp only [Function.comp_def]
    rw [vectorGaussianStageRecon_apply, gaussianStageRecon_def]
    refine Finset.sum_bij (fun (p : S_head) _ ↦ p.1.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun m hm ↦ ?_) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Subtype.ext (Prod.ext (hp₁.1.trans hp₂.1.symm) h)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_fin_lt] at hm
      exact ⟨⟨(i, m), by simp [S_head, lt_of_lt_of_le hm j.2]⟩, by simp [hm], rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; rw [hp.1]
  rwa [h_eq_tail, h_eq_head] at hcomp
/-- Non-vacuous intended-domain witness for the two-component, three-stage additive Gaussian test
channel (`ι = Fin 2`, `K = 3`), verifying strict positivity, strict stagewise distortion decrease
`D 0 i > D 1 i > D 2 i > D 3 i > 0`, exact per-stage vector MSE `∑ i, D k i`, telescopic
single-shot rate equivalence, and prefix error independence. -/
theorem exists_fin_two_threeStage_gaussianTestChannel_witness :
    ∃ D : Fin 4 → Fin 2 → ℝ,
      (∀ i, Antitone (fun k ↦ D k i)) ∧ (∀ k i, 0 < D k i) ∧
      (∀ (k : Fin 3) (i : Fin 2), D k.succ i < D k.castSucc i) ∧
      (∀ k : Fin 4,
        ∫ ω, (∑ i : Fin 2, (vectorGaussianSourceRV ω i - vectorGaussianStageRecon k ω i) ^ 2)
          ∂(vectorGaussianTestChannelMeasure D) = ∑ i : Fin 2, D k i) ∧
      (∑ j : Fin 3, vectorGaussianIncrementalRate D j =
        vectorGaussianStageRate (D 0) (D (Fin.last 3))) ∧
      (∀ k : Fin 4,
        ProbabilityTheory.IndepFun
          (fun ω i ↦ vectorGaussianSourceRV ω i - vectorGaussianStageRecon k ω i)
          (fun ω (j : {j : Fin 4 // j ≤ k}) i ↦ vectorGaussianStageRecon j.val ω i)
          (vectorGaussianTestChannelMeasure D)) := by
  let D : Fin 4 → Fin 2 → ℝ := fun k i ↦ ((4 - k.val : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ)
  have hD_anti : ∀ i : Fin 2, Antitone (fun k : Fin 4 ↦ D k i) := fun i k₁ k₂ hle ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left hle 4)) (Nat.cast_nonneg _)
  have hD_pos : ∀ (k : Fin 4) (i : Fin 2), 0 < D k i := fun k i ↦
    mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt k.isLt)) (Nat.cast_pos.mpr (Nat.succ_pos i.val))
  have hD_strict : ∀ (k : Fin 3) (i : Fin 2), D k.succ i < D k.castSucc i := fun k i ↦ by
    refine mul_lt_mul_of_pos_right ?_ (Nat.cast_pos.mpr (Nat.succ_pos i.val))
    rw [Nat.cast_lt, Fin.val_succ, Fin.val_castSucc]; omega
  refine ⟨D, hD_anti, hD_pos, hD_strict,
    fun k ↦ integral_sum_sq_vectorGaussianStageError hD_anti (fun i ↦ (hD_pos _ i).le) k,
    sum_univ_vectorGaussianIncrementalRate_eq_stageRate D hD_pos,
    fun k ↦ indepFun_vectorGaussianStageError_prefix D k⟩

end

end Papers.arxiv_2606_12876
