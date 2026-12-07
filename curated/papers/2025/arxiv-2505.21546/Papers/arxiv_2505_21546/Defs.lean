module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Chakroborty, Suddhasattwa Das, "Image
   denoising as a conditional expectation", arXiv:2505.21546 (v1),
   https://arxiv.org/abs/2505.21546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Foundational Definitions, Assumptions, and Non-Vacuity for `arXiv:2505.21546v1`

Defines the domain `[0, 1]²`, standing assumptions (`A:1`–`A:5`), noisy image random variable,
disintegrated joint probability measure (`μ = μ_X ⊗ₘ ν`), empirical noisy samples, and the
benchmark noise models and test image from Section 5 of Chakroborty and Das (2025), together
with a concrete joint non-vacuity witness on `[0, 1]²`.

## Main declarations

- `unitSquare`: the closed unit square `[0, 1]² ⊆ ℝ²` as a compact subset of
  `EuclideanSpace ℝ (Fin 2)`.
- `HasTrueImage`, `HasZeroMeanNoiseKernel`, `HasJointMarginal`, `IsContinuousSPD`,
  `StandingAssumptions`: faithful formulations of Assumptions 1–5 (`A:1`, `A:3`, `A:2`, `A:4`,
  `A:5`).
- `noisyImage`, `jointMeasure`, `noisySamples`: noisy observation map (`eqn:def:img_noise`),
  composition-product measure (`eqn:def:mu`), and sampled pixel pairs (`eqn:def:noisy_img`).
- `exampleSinusoid`, `uniformUnitSquare`, `gaussianNoiseKernel`, `uniformNoiseMeasure`:
  benchmark signal (`eqn:expt:1`), uniform Lebesgue measure on `[0, 1]²`, and Gaussian/uniform
  zero-mean noise models (`eqn:noise_normal`, `eqn:noise_uni`).
- `standingAssumptions_nonempty`: joint satisfiability witness of all standing hypotheses on
  `[0, 1]²`.

## Source correspondence

From `main.tex` (`arXiv:2505.21546v1`):
- `main.tex:76–80`: `unitSquare`, `HasTrueImage`.
- `main.tex:87–95`: `HasZeroMeanNoiseKernel`.
- `main.tex:128–155`: `noisyImage`, `jointMeasure`, `HasJointMarginal`, `noisySamples`.
- `main.tex:331–333`: `IsContinuousSPD`, `StandingAssumptions`.
- `main.tex:799–816`:
  `uniformNoiseMeasure`, `gaussianNoiseKernel`, `exampleSinusoid`.

## Formalization notes

- `main.tex:806` writes `\calN(0, \sigma)` while `main.tex:797` describes `\sigma` as an index
  of variance (standard variance-vs-std notation discrepancy); `gaussianNoiseKernel` takes
  explicit variance `v : ℝ≥0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_21546

/-! ### Compact planar domain `[0, 1]²` -/

/-- The closed unit square `[0, 1]²` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1}

/-- Unfolding identity for `unitSquare`. -/
theorem unitSquare_def :
    unitSquare = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1} := by
  rfl

/-- Membership characterization for `unitSquare`. -/
@[simp, grind =]
theorem mem_unitSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquare ↔ (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1) := by
  rfl

/-- Non-emptiness of `unitSquare` (witnessed by the origin). -/
theorem nonempty_unitSquare : unitSquare.Nonempty :=
  ⟨0, mem_unitSquare_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩

/-- Closedness of `unitSquare` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_unitSquare : IsClosed unitSquare := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)

/-- Compactness of `unitSquare` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_unitSquare : IsCompact unitSquare := by
  have hsub : unitSquare ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) √2 := by
    intro x hx
    rw [mem_unitSquare_iff] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) √2).of_isClosed_subset
    isClosed_unitSquare hsub

instance instCompactSpaceUnitSquare : CompactSpace unitSquare :=
  isCompact_iff_compactSpace.mp isCompact_unitSquare

instance instNonemptyUnitSquare : Nonempty unitSquare :=
  ⟨⟨0, mem_unitSquare_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩⟩

/-- Squared Euclidean distance between any two points of `unitSquare` is at most `2`. -/
theorem norm_sub_sq_unitSquare_le {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquare) (hy : y ∈ unitSquare) :
    ‖x - y‖ ^ 2 ≤ 2 := by
  rw [mem_unitSquare_iff] at hx hy
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have h0 : |x 0 - y 0| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have h1 : |x 1 - y 1| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have h0s : (x 0 - y 0) ^ 2 ≤ 1 := by
    nlinarith [sq_abs (x 0 - y 0), abs_nonneg (x 0 - y 0)]
  have h1s : (x 1 - y 1) ^ 2 ≤ 1 := by
    nlinarith [sq_abs (x 1 - y 1), abs_nonneg (x 1 - y 1)]
  linarith

/-! ### Standing Assumptions (`A:1`–`A:5`) -/

/-- Assumption 1 (`A:1`): `fbar : X → ℝ` is continuous and takes values in `[0, 1]`. -/
def HasTrueImage {X : Type*} [TopologicalSpace X] (fbar : X → ℝ) : Prop :=
  Continuous fbar ∧ ∀ x, fbar x ∈ Icc (0 : ℝ) 1

/-- Definitional unfolding of `HasTrueImage`. -/
theorem hasTrueImage_def {X : Type*} [TopologicalSpace X] (fbar : X → ℝ) :
    HasTrueImage fbar = (Continuous fbar ∧ ∀ x, fbar x ∈ Icc (0 : ℝ) 1) := by
  rfl

/-- Characterization of `HasTrueImage`. -/
@[simp, grind =]
theorem hasTrueImage_iff {X : Type*} [TopologicalSpace X] {fbar : X → ℝ} :
    HasTrueImage fbar ↔ Continuous fbar ∧ ∀ x, 0 ≤ fbar x ∧ fbar x ≤ 1 := by
  rfl

/-- Continuity extracted from `HasTrueImage`. -/
theorem HasTrueImage.continuous {X : Type*} [TopologicalSpace X] {fbar : X → ℝ}
    (hf : HasTrueImage fbar) : Continuous fbar :=
  hf.1

/-- Nonnegativity of a true grayscale image. -/
theorem HasTrueImage.nonneg {X : Type*} [TopologicalSpace X] {fbar : X → ℝ}
    (hf : HasTrueImage fbar) (x : X) : 0 ≤ fbar x :=
  (hf.2 x).1

/-- Unit upper bound of a true grayscale image. -/
theorem HasTrueImage.le_one {X : Type*} [TopologicalSpace X] {fbar : X → ℝ}
    (hf : HasTrueImage fbar) (x : X) : fbar x ≤ 1 :=
  (hf.2 x).2

/-- Pointwise norm bound `‖fbar x‖ ≤ 1` for a true grayscale image. -/
theorem HasTrueImage.norm_le_one {X : Type*} [TopologicalSpace X] {fbar : X → ℝ}
    (hf : HasTrueImage fbar) (x : X) : ‖fbar x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (hf.nonneg x)]
  exact hf.le_one x

/-- Integrability of `fbar` against any finite Borel measure. -/
theorem HasTrueImage.integrable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {fbar : X → ℝ} (hf : HasTrueImage fbar) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable fbar μ :=
  Integrable.of_bound hf.continuous.aestronglyMeasurable 1 (.of_forall hf.norm_le_one)

/-- Assumption 3 (`A:2`): for `μX`-almost every `x : X`, the noise law `ν x` is integrable with
zero mean `∫ y, y ∂(ν x) = 0`. Together with `[IsMarkovKernel ν]`, this models the Borel
probability noise kernel. -/
def HasZeroMeanNoiseKernel {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (ν : Kernel X ℝ) : Prop :=
  ∀ᵐ x ∂μX, Integrable id (ν x) ∧ ∫ y, y ∂(ν x) = 0

/-- Definitional unfolding of `HasZeroMeanNoiseKernel`. -/
theorem hasZeroMeanNoiseKernel_def {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (ν : Kernel X ℝ) :
    HasZeroMeanNoiseKernel μX ν = (∀ᵐ x ∂μX, Integrable id (ν x) ∧ ∫ y, y ∂(ν x) = 0) := by
  rfl

/-- Characterization of `HasZeroMeanNoiseKernel`. -/
@[simp, grind =]
theorem hasZeroMeanNoiseKernel_iff {X : Type*} [MeasurableSpace X]
    {μX : Measure X} {ν : Kernel X ℝ} :
    HasZeroMeanNoiseKernel μX ν ↔ ∀ᵐ x ∂μX, Integrable id (ν x) ∧ ∫ y, y ∂(ν x) = 0 := by
  rfl

/-- Assumption 4 (`A:4`): `μ` is a probability measure on `X × ℝ` whose projection to `X` is
`μX`. -/
def HasJointMarginal {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × ℝ)) (μX : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ μ.fst = μX

/-- Definitional unfolding of `HasJointMarginal`. -/
theorem hasJointMarginal_def {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × ℝ)) (μX : Measure X) :
    HasJointMarginal μ μX = (IsProbabilityMeasure μ ∧ μ.fst = μX) := by
  rfl

/-- Characterization of `HasJointMarginal`. -/
@[simp, grind =]
theorem hasJointMarginal_iff {X : Type*} [MeasurableSpace X]
    {μ : Measure (X × ℝ)} {μX : Measure X} :
    HasJointMarginal μ μX ↔ IsProbabilityMeasure μ ∧ μ.fst = μX := by
  rfl

/-- Assumption 5 (`A:5`): `k : X → X → ℝ` is a jointly continuous, strictly positive definite
kernel on `X`. -/
def IsContinuousSPD {X : Type*} [TopologicalSpace X] (k : X → X → ℝ) : Prop :=
  Continuous (Function.uncurry k) ∧ Matrix.IsStrictlyPosDef k

/-- Definitional unfolding of `IsContinuousSPD`. -/
theorem isContinuousSPD_def {X : Type*} [TopologicalSpace X] (k : X → X → ℝ) :
    IsContinuousSPD k = (Continuous (Function.uncurry k) ∧ Matrix.IsStrictlyPosDef k) := by
  rfl

/-- Characterization of `IsContinuousSPD`. -/
@[simp, grind =]
theorem isContinuousSPD_iff {X : Type*} [TopologicalSpace X] {k : X → X → ℝ} :
    IsContinuousSPD k ↔ Continuous (Function.uncurry k) ∧ Matrix.IsStrictlyPosDef k := by
  rfl

/-- Bundle of all five standing assumptions (`A:1`, `A:3`, `A:2`, `A:4`, `A:5`) on a topological
measurable space `X`. -/
structure StandingAssumptions (X : Type*) [TopologicalSpace X] [MeasurableSpace X]
    (fbar : X → ℝ) (μX : Measure X) (ν : Kernel X ℝ) (μ : Measure (X × ℝ))
    (k : X → X → ℝ) : Prop where
  /-- `A:1`: continuous `[0, 1]`-valued true image. -/
  trueImage : HasTrueImage fbar
  /-- `A:3`: probability measure on `X`. -/
  probBase : IsProbabilityMeasure μX
  /-- `A:2` (kernel part): Borel probability measure for every `x`. -/
  markovNoise : IsMarkovKernel ν
  /-- `A:2` (zero-mean part): `μX`-a.e. integrability and zero mean. -/
  zeroMeanNoise : HasZeroMeanNoiseKernel μX ν
  /-- `A:4`: joint probability measure projecting to `μX`. -/
  jointMarginal : HasJointMarginal μ μX
  /-- `A:5`: continuous strictly positive definite kernel. -/
  continuousSPD : IsContinuousSPD k

/-! ### Noisy Image, Composition-Product Measure, and Samples (`eqn:def:img_noise`, `eqn:def:mu`) -/

/-- Noisy image random variable `f(x, y) := fbar(x) + y` (`eqn:def:img_noise`). -/
def noisyImage {X : Type*} (fbar : X → ℝ) (p : X × ℝ) : ℝ :=
  fbar p.1 + p.2

/-- Definitional unfolding of `noisyImage`. -/
theorem noisyImage_def {X : Type*} (fbar : X → ℝ) (p : X × ℝ) :
    noisyImage fbar p = fbar p.1 + p.2 := by
  rfl

/-- Pointwise evaluation of `noisyImage`. -/
@[simp, grind =]
theorem noisyImage_apply {X : Type*} (fbar : X → ℝ) (x : X) (y : ℝ) :
    noisyImage fbar (x, y) = fbar x + y := by
  rfl

/-- Continuity of `noisyImage` when `fbar` is continuous. -/
theorem continuous_noisyImage {X : Type*} [TopologicalSpace X] {fbar : X → ℝ}
    (hf : Continuous fbar) : Continuous (noisyImage fbar) :=
  (hf.comp continuous_fst).add continuous_snd

/-- Measurability of `noisyImage` when `fbar` is measurable. -/
theorem measurable_noisyImage {X : Type*} [MeasurableSpace X] {fbar : X → ℝ}
    (hf : Measurable fbar) : Measurable (noisyImage fbar) :=
  (hf.comp measurable_fst).add measurable_snd

/-- Joint probability measure `μ := μX ⊗ₘ ν` on `X × ℝ` (`eqn:def:mu`). -/
def jointMeasure {X : Type*} [MeasurableSpace X] (μX : Measure X) (ν : Kernel X ℝ) :
    Measure (X × ℝ) :=
  μX ⊗ₘ ν

/-- Definitional unfolding of `jointMeasure`. -/
theorem jointMeasure_def {X : Type*} [MeasurableSpace X] (μX : Measure X) (ν : Kernel X ℝ) :
    jointMeasure μX ν = μX ⊗ₘ ν := by
  rfl

/-- `jointMeasure μX ν` is a finite measure whenever `μX` is finite and `ν` is a Markov kernel. -/
instance instIsFiniteMeasureJointMeasure {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (ν : Kernel X ℝ) [IsFiniteMeasure μX] [IsMarkovKernel ν] :
    IsFiniteMeasure (jointMeasure μX ν) := by
  rw [jointMeasure_def]
  infer_instance

/-- `jointMeasure μX ν` is a probability measure whenever `μX` is a probability measure and `ν` is
a Markov kernel. -/
instance instIsProbabilityMeasureJointMeasure {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (ν : Kernel X ℝ) [IsProbabilityMeasure μX] [IsMarkovKernel ν] :
    IsProbabilityMeasure (jointMeasure μX ν) := by
  rw [jointMeasure_def]
  infer_instance

/-- First marginal of `jointMeasure μX ν` equals `μX` (`A:4`, `main.tex:145–149`). -/
@[simp]
theorem jointMeasure_fst {X : Type*} [MeasurableSpace X] (μX : Measure X) (ν : Kernel X ℝ)
    [SFinite μX] [IsMarkovKernel ν] :
    (jointMeasure μX ν).fst = μX :=
  Measure.fst_compProd μX ν

/-- `jointMeasure μX ν` satisfies `HasJointMarginal` (`A:4`). -/
theorem hasJointMarginal_jointMeasure {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (ν : Kernel X ℝ) [IsProbabilityMeasure μX] [IsMarkovKernel ν] :
    HasJointMarginal (jointMeasure μX ν) μX :=
  ⟨inferInstance, jointMeasure_fst μX ν⟩

/-- Weak / disintegrated integration formula for `jointMeasure μX ν` (`main.tex:141–143`). -/
theorem integral_jointMeasure_of_integrable {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μX : Measure X) (ν : Kernel X ℝ) [SFinite μX] [IsSFiniteKernel ν]
    {φ : X × ℝ → E} (hφ : Integrable φ (jointMeasure μX ν)) :
    ∫ p, φ p ∂(jointMeasure μX ν) = ∫ x, (∫ y, φ (x, y) ∂(ν x)) ∂μX :=
  Measure.integral_compProd hφ

/-- Weak integration formula specialized to continuous compactly supported (or integrable) test
functions `φ : C_c(X × ℝ, ℝ)` (`main.tex:143`). -/
theorem integral_jointMeasure_hasCompactSupport {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (μX : Measure X) (ν : Kernel X ℝ) [IsFiniteMeasure μX] [IsMarkovKernel ν]
    {φ : X × ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    ∫ p, φ p ∂(jointMeasure μX ν) = ∫ x, (∫ y, φ (x, y) ∂(ν x)) ∂μX := by
  obtain ⟨C, hC⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  have hint : Integrable φ (jointMeasure μX ν) :=
    Integrable.of_bound hφ_cont.aestronglyMeasurable C (.of_forall fun p ↦ hC p)
  exact integral_jointMeasure_of_integrable μX ν hint

/-- Sampled noisy pixel pairs `(x_n, z_n = f(x_n, y_n))` (`eqn:def:noisy_img`). -/
def noisySamples {X ι : Type*} (fbar : X → ℝ) (x : ι → X) (y : ι → ℝ) (n : ι) : X × ℝ :=
  (x n, noisyImage fbar (x n, y n))

/-- Unfolding of `noisySamples`. -/
theorem noisySamples_def {X ι : Type*} (fbar : X → ℝ) (x : ι → X) (y : ι → ℝ) (n : ι) :
    noisySamples fbar x y n = (x n, noisyImage fbar (x n, y n)) := by
  rfl

/-- Evaluation of `noisySamples`. -/
@[simp, grind =]
theorem noisySamples_apply {X ι : Type*} (fbar : X → ℝ) (x : ι → X) (y : ι → ℝ) (n : ι) :
    noisySamples fbar x y n = (x n, fbar (x n) + y n) := by
  rfl

/-! ### Benchmark Models and Joint Non-Vacuity Witness on `[0, 1]²` -/

/-- Smooth test grayscale image `0.5 * (1 + cos (α * x₀) * cos (α * x₁))` (`eqn:expt:1`). -/
def exampleSinusoid (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 + Real.cos (α * x 0) * Real.cos (α * x 1)) / 2

/-- Unfolding of `exampleSinusoid`. -/
theorem exampleSinusoid_def (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    exampleSinusoid α x = (1 + Real.cos (α * x 0) * Real.cos (α * x 1)) / 2 := by
  rfl

/-- Pointwise evaluation of `exampleSinusoid`. -/
@[simp, grind =]
theorem exampleSinusoid_apply (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    exampleSinusoid α x = (1 + Real.cos (α * x 0) * Real.cos (α * x 1)) / 2 := by
  rfl

/-- `exampleSinusoid α` satisfies Assumption 1 (`HasTrueImage`). -/
theorem hasTrueImage_exampleSinusoid (α : ℝ) : HasTrueImage (exampleSinusoid α) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    exact (continuous_const.add
      ((Real.continuous_cos.comp (continuous_const.mul h0)).mul
        (Real.continuous_cos.comp (continuous_const.mul h1)))).div_const 2
  · have hc0 := Real.abs_cos_le_one (α * x 0)
    have hc1 := Real.abs_cos_le_one (α * x 1)
    have hmul : |Real.cos (α * x 0) * Real.cos (α * x 1)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul hc0 hc1 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    rcases abs_le.mp hmul with ⟨hlo, hhi⟩
    rw [exampleSinusoid_apply]
    exact ⟨by linarith, by linarith⟩

/-- Uniform Lebesgue probability measure on `[0, 1]`. -/
def unitIntervalMeasure : Measure (Icc (0 : ℝ) 1) :=
  (volume : Measure ℝ).comap Subtype.val

private theorem isProbabilityMeasure_unitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure := by
  refine ⟨?_⟩
  have hemb := MeasurableEmbedding.subtype_coe (s := Icc (0 : ℝ) 1) measurableSet_Icc
  rw [unitIntervalMeasure, Measure.comap_apply _ Subtype.val_injective
    (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
    image_univ, Subtype.range_coe, Real.volume_Icc]
  norm_num

instance instIsProbabilityMeasureUnitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure :=
  isProbabilityMeasure_unitIntervalMeasure

private theorem nullSingletonClass_unitIntervalMeasure :
    NullSingletonClass unitIntervalMeasure := by
  refine ⟨fun x ↦ ?_⟩
  have hemb := MeasurableEmbedding.subtype_coe (s := Icc (0 : ℝ) 1) measurableSet_Icc
  rw [unitIntervalMeasure, Measure.comap_apply _ Subtype.val_injective
    (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ (measurableSet_singleton x),
    image_singleton, Real.volume_singleton]

/-- Membership of `WithLp.toLp 2 ![a, b]` in `unitSquare` when `a, b ∈ [0, 1]`. -/
theorem toLp_fin2_mem_unitSquare {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : WithLp.toLp 2 ![a, b] ∈ unitSquare := by
  rw [mem_unitSquare_iff]
  exact ⟨ha, hb⟩

private noncomputable def unitIntervalProdToUnitSquare :
    Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → unitSquare :=
  fun p ↦ ⟨WithLp.toLp 2 ![p.1.1, p.2.1], toLp_fin2_mem_unitSquare p.1.2 p.2.2⟩

private theorem continuous_unitIntervalProdToUnitSquare :
    Continuous unitIntervalProdToUnitSquare := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_subtype_val.comp continuous_fst
  · exact continuous_subtype_val.comp continuous_snd

private theorem measurableEmbedding_unitIntervalProdToUnitSquare :
    MeasurableEmbedding unitIntervalProdToUnitSquare := by
  let inv : unitSquare → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 := fun x ↦
    (⟨x.1 0, (mem_unitSquare_iff.mp x.2).1⟩, ⟨x.1 1, (mem_unitSquare_iff.mp x.2).2⟩)
  have hinv_cont : Continuous inv := by
    have h0 : Continuous fun x : unitSquare ↦ x.1 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_subtype_val
    have h1 : Continuous fun x : unitSquare ↦ x.1 1 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_subtype_val
    exact (Continuous.subtype_mk h0 _).prodMk (Continuous.subtype_mk h1 _)
  let hhomeo : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ≃ₜ unitSquare :=
    { toFun := unitIntervalProdToUnitSquare
      invFun := inv
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        ext i
        fin_cases i <;> rfl
      continuous_toFun := continuous_unitIntervalProdToUnitSquare
      continuous_invFun := hinv_cont }
  simpa [hhomeo] using hhomeo.toMeasurableEquiv.measurableEmbedding

/-- Uniform Lebesgue probability measure on `unitSquare` (`[0, 1]²`). -/
def uniformUnitSquare : Measure unitSquare :=
  (unitIntervalMeasure.prod unitIntervalMeasure).map unitIntervalProdToUnitSquare

/-- `uniformUnitSquare` is a probability measure on `unitSquare`. -/
instance instIsProbabilityMeasureUniformUnitSquare :
    IsProbabilityMeasure uniformUnitSquare := by
  rw [uniformUnitSquare]
  infer_instance

/-- `uniformUnitSquare` assigns zero measure to every singleton. -/
instance instNullSingletonClassUniformUnitSquare :
    NullSingletonClass uniformUnitSquare := by
  have _ : NullSingletonClass (unitIntervalMeasure.prod unitIntervalMeasure) := by
    have := nullSingletonClass_unitIntervalMeasure
    infer_instance
  refine ⟨fun x ↦ ?_⟩
  rw [uniformUnitSquare, Measure.map_apply
    measurableEmbedding_unitIntervalProdToUnitSquare.measurable (measurableSet_singleton x)]
  have hpre : unitIntervalProdToUnitSquare ⁻¹' {x} ⊆
      {(⟨x.1 0, (mem_unitSquare_iff.mp x.2).1⟩, ⟨x.1 1, (mem_unitSquare_iff.mp x.2).2⟩)} := by
    rintro ⟨a, b⟩ hab
    have h0 : a.1 = x.1 0 := congrArg (fun u : unitSquare ↦ u.1 0) hab
    have h1 : b.1 = x.1 1 := congrArg (fun u : unitSquare ↦ u.1 1) hab
    ext <;> assumption
  exact measure_mono_null hpre (measure_singleton _)

/-- Integration against `uniformUnitSquare` reduces to iterated integration over `[0, 1]`
followed by `[0, 1]`. -/
theorem integral_uniformUnitSquare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : unitSquare → E} (hg : Integrable g uniformUnitSquare) :
    ∫ x, g x ∂uniformUnitSquare =
      ∫ t₀ : Icc (0 : ℝ) 1,
        (∫ t₁ : Icc (0 : ℝ) 1,
          g ⟨WithLp.toLp 2 ![t₀.1, t₁.1], toLp_fin2_mem_unitSquare t₀.2 t₁.2⟩
            ∂unitIntervalMeasure)
        ∂unitIntervalMeasure := by
  rw [uniformUnitSquare, integral_map
    measurableEmbedding_unitIntervalProdToUnitSquare.measurable.aemeasurable
    hg.aestronglyMeasurable]
  rw [integral_prod _ (by
    rw [uniformUnitSquare] at hg
    exact (integrable_map_measure hg.aestronglyMeasurable
      measurableEmbedding_unitIntervalProdToUnitSquare.measurable.aemeasurable).mp hg)]
  rfl

/-- Integration against `unitIntervalMeasure` equals the interval integral on `0..1`. -/
theorem integral_unitIntervalMeasure (φ : ℝ → ℝ) :
    ∫ t : Icc (0 : ℝ) 1, φ t.1 ∂unitIntervalMeasure = ∫ t in (0 : ℝ)..1, φ t := by
  rw [unitIntervalMeasure, integral_subtype_comap measurableSet_Icc φ,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by norm_num)]

/-- Constant Markov kernel of centered Gaussian noise `gaussianReal 0 v` (`eqn:noise_normal`). -/
def gaussianNoiseKernel {X : Type*} [MeasurableSpace X] (v : ℝ≥0) : Kernel X ℝ :=
  Kernel.const X (gaussianReal 0 v)

/-- Definitional unfolding of `gaussianNoiseKernel`. -/
theorem gaussianNoiseKernel_def {X : Type*} [MeasurableSpace X] (v : ℝ≥0) :
    gaussianNoiseKernel (X := X) v = Kernel.const X (gaussianReal 0 v) := by
  rfl

/-- Fiber evaluation of `gaussianNoiseKernel`. -/
@[simp, grind =]
theorem gaussianNoiseKernel_apply {X : Type*} [MeasurableSpace X] (v : ℝ≥0) (x : X) :
    gaussianNoiseKernel v x = gaussianReal 0 v := by
  rfl

instance instIsMarkovKernelGaussianNoiseKernel {X : Type*} [MeasurableSpace X] (v : ℝ≥0) :
    IsMarkovKernel (gaussianNoiseKernel (X := X) v) := by
  rw [gaussianNoiseKernel_def]
  infer_instance

/-- Centered Gaussian noise satisfies `HasZeroMeanNoiseKernel` (`A:2`). -/
theorem hasZeroMeanNoiseKernel_gaussian {X : Type*} [MeasurableSpace X] (μX : Measure X)
    (v : ℝ≥0) : HasZeroMeanNoiseKernel μX (gaussianNoiseKernel v) := by
  refine .of_forall fun x ↦ ⟨?_, ?_⟩
  · simpa [gaussianNoiseKernel] using (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  · simp [gaussianNoiseKernel]

/-- Uniform probability measure on `(-σ, σ)` for `σ > 0` (`eqn:noise_uni`). -/
def uniformNoiseMeasure {σ : ℝ} (_hσ : 0 < σ) : Measure ℝ :=
  (ENNReal.ofReal (2 * σ)⁻¹) • volume.restrict (Ioo (-σ) σ)

/-- `uniformNoiseMeasure hσ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_uniformNoiseMeasure {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (uniformNoiseMeasure hσ) := by
  refine ⟨?_⟩
  rw [uniformNoiseMeasure, FunLike.coe_smul, Pi.smul_apply,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo, sub_neg_eq_add,
    ← two_mul, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
    ENNReal.ofReal_one]

/-- `uniformNoiseMeasure hσ` has finite first moment and zero mean (`A:2`). -/
theorem integrable_and_zero_mean_uniformNoiseMeasure {σ : ℝ} (hσ : 0 < σ) :
    Integrable id (uniformNoiseMeasure hσ) ∧ ∫ y, y ∂(uniformNoiseMeasure hσ) = 0 := by
  have hint_vol : IntegrableOn id (Ioo (-σ) σ) volume :=
    continuous_id.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint : Integrable id (uniformNoiseMeasure hσ) := by
    rw [uniformNoiseMeasure]
    exact hint_vol.integrable.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hint, ?_⟩
  rw [uniformNoiseMeasure, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rw [show ∫ y in Ioo (-σ) σ, (y : ℝ) = ∫ y in (-σ)..σ, y from by
    rw [intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioo_ae_eq_Ioc]]
  simp

/-- Joint non-vacuity witness for `StandingAssumptions` (`A:1`–`A:5`) on the intended `[0, 1]²`
planar domain with uniform Lebesgue spatial measure, non-constant `exampleSinusoid`, centered
Gaussian noise, and unit Gaussian RBF kernel. -/
theorem standingAssumptions_nonempty :
    ∃ (fbar : unitSquare → ℝ) (μX : Measure unitSquare) (ν : Kernel unitSquare ℝ)
      (μ : Measure (unitSquare × ℝ)) (k : unitSquare → unitSquare → ℝ),
      StandingAssumptions unitSquare fbar μX ν μ k ∧
        μ = jointMeasure μX ν ∧
        Integrable (fun p : unitSquare × ℝ ↦ p.2) μ ∧
        ∃ x₀ x₁ : unitSquare, fbar x₀ ≠ fbar x₁ := by
  let fbar : unitSquare → ℝ := fun x ↦ exampleSinusoid Real.pi x.1
  let μX : Measure unitSquare := uniformUnitSquare
  let ν : Kernel unitSquare ℝ := gaussianNoiseKernel 1
  let μ : Measure (unitSquare × ℝ) := jointMeasure μX ν
  let k : unitSquare → unitSquare → ℝ :=
    fun x y ↦ Real.exp (-‖(x : EuclideanSpace ℝ (Fin 2)) - y‖ ^ 2)
  have hfbar : HasTrueImage fbar := by
    have hbase := hasTrueImage_exampleSinusoid Real.pi
    exact ⟨hbase.continuous.comp continuous_subtype_val, fun x ↦ hbase.2 x.1⟩
  have hk_cont : Continuous (Function.uncurry k) := by
    refine Real.continuous_exp.comp ?_
    exact (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm.pow 2).neg
  have hk_spd : Matrix.IsStrictlyPosDef k := by
    rw [Matrix.isStrictlyPosDef_iff]
    refine ⟨?_, fun n x hx ↦ ?_⟩
    · ext x y
      simp [k, norm_sub_rev]
    · have hinj : Function.Injective (fun i ↦ (x i : EuclideanSpace ℝ (Fin 2))) :=
        Subtype.val_injective.comp hx
      have hpd := (RadialBasis.isStrictlyPosDefKernel_gaussianKernel
        (V := EuclideanSpace ℝ (Fin 2)) one_pos).posDef_of_injective hinj
      have heq : (Matrix.of fun i j : Fin n ↦ k (x i) (x j)) =
          Matrix.of fun i j : Fin n ↦
            RadialBasis.gaussianKernel 1 (x i : EuclideanSpace ℝ (Fin 2)) (x j) := by
        ext i j
        simp [k, RadialBasis.gaussianKernel_def]
      exact heq ▸ hpd
  have hint_snd : Integrable (fun p : unitSquare × ℝ ↦ p.2) μ := by
    rw [show μ = jointMeasure μX ν from rfl, jointMeasure_def,
      Measure.integrable_compProd_iff continuous_snd.aestronglyMeasurable]
    refine ⟨.of_forall fun x ↦ ?_, ?_⟩
    · change Integrable id (ν x)
      simpa [ν, gaussianNoiseKernel] using
        (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
    · simp only [ν, gaussianNoiseKernel, Kernel.const_apply]
      exact integrable_const _
  let x₀ : unitSquare :=
    ⟨0, mem_unitSquare_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  let x₁ : unitSquare :=
    ⟨WithLp.toLp 2 ![1, 0], toLp_fin2_mem_unitSquare ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩⟩
  have hne : fbar x₀ ≠ fbar x₁ := by
    simp only [fbar, exampleSinusoid_apply, x₀, x₁, PiLp.zero_apply, mul_zero, Real.cos_zero,
      mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  exact ⟨fbar, μX, ν, μ, k,
    ⟨hfbar, inferInstance, inferInstance, hasZeroMeanNoiseKernel_gaussian μX 1,
      hasJointMarginal_jointMeasure μX ν, ⟨hk_cont, hk_spd⟩⟩,
    rfl, hint_snd, x₀, x₁, hne⟩

end Papers.arxiv_2505_21546
