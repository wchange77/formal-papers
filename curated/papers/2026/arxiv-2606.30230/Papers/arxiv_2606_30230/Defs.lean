/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted from Floor van Maarschalkerwaart et al. (https://arxiv.org/abs/2606.30230); copyright
   (c) 2026 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Constructions.BorelSpace.Prod
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map

/-!
# Structured Distributionally Robust Optimization: Core Definitions and Perturbation Families

This module formalizes the structured distributionally robust optimization (DRO) framework and the
inverse-problem perturbation families from Section 2
(`Sections/Model.tex`) of Floor van Maarschalkerwaart,
Subhadip Mukherjee, Christoph Brune, and Marcello Carioni,
*A Distributionally Robust Framework for Learned Reconstructions in Inverse Problems*
(`arXiv:2606.30230`).

## Main declarations

- **Kernel pushforward, admissible kernel family, and structured W-DRO primal**:
  - `OptimalTransport.kernelPushforward`, `OptimalTransport.kernelPushforward_def`,
    `OptimalTransport.isProbabilityMeasure_kernelPushforward`,
    `OptimalTransport.snd_compProd_eq_kernelPushforward`,
    `OptimalTransport.lintegral_kernelPushforward`, `OptimalTransport.integral_kernelPushforward`.
  - `OptimalTransport.IsKernelInFamily`, `OptimalTransport.isKernelInFamily_def`,
    `OptimalTransport.isKernelInFamily_iff`, `OptimalTransport.IsKernelInFamily.isMarkovKernel`,
    `OptimalTransport.IsKernelInFamily.ae_mem`,
    `OptimalTransport.isKernelInFamily_iff_of_isMarkovKernel`.
  - `OptimalTransport.structuredWdroBall`, `OptimalTransport.structuredWdroBall_def`,
    `OptimalTransport.mem_structuredWdroBall_iff`,
    `OptimalTransport.mem_structuredWdroBall_iff_of_continuous`.
  - `OptimalTransport.expectedKernelLoss`, `OptimalTransport.expectedKernelLoss_def`,
    `OptimalTransport.expectedKernelLoss_eq_integral_kernelPushforward`,
    `OptimalTransport.expectedKernelLoss_eq_integral_kernelPushforward_of_continuous`.
  - `OptimalTransport.structuredWdroPrimal`, `OptimalTransport.structuredWdroPrimal_def`,
    `OptimalTransport.le_structuredWdroPrimal`, `OptimalTransport.structuredWdroPrimal_le`,
    `OptimalTransport.structuredWdroPrimalReal`, `OptimalTransport.structuredWdroPrimalReal_def`,
    `OptimalTransport.le_structuredWdroPrimalReal`, `OptimalTransport.structuredWdroPrimalReal_le`,
    `OptimalTransport.structuredWdroPrimal_eq_coe_structuredWdroPrimalReal`,
    `OptimalTransport.bddAbove_expectedKernelLoss_of_continuous`.
- **Inverse-problem structured perturbation families and stochastic forward operator**:
  - `OptimalTransport.xPerturbFamily`, `OptimalTransport.yPerturbFamily`,
    `OptimalTransport.condYGivenXFamily`, `OptimalTransport.condXGivenYFamily`, together with
    `mem_*_iff`, `ProbabilityMeasure.convexComb` closure, and weak* compactness/closedness
    (`isCompact_*`, `isClosed_*`).
  - `OptimalTransport.condYGivenXKernel`, `OptimalTransport.condYGivenXKernel_def`,
    `OptimalTransport.condYGivenXKernel_apply`,
    `OptimalTransport.instIsMarkovKernelCondYGivenXKernel`,
    `OptimalTransport.isKernelInFamily_condYGivenXKernel`,
    `OptimalTransport.kernelPushforward_condYGivenXKernel`.
- **Noise models and non-convexity / non-closedness witnesses**:
  - `OptimalTransport.gaussianNoiseCondSet`, `OptimalTransport.gaussianNoiseCondSet_def`,
    `OptimalTransport.mem_gaussianNoiseCondSet_iff`,
    `OptimalTransport.gaussianNoiseCondSet_subset_condYGivenXFamily`,
    `OptimalTransport.gaussianNoiseCondSet_map_eval`,
    `OptimalTransport.not_convex_gaussianNoiseCondSet`,
    `OptimalTransport.tendsto_gaussianNoise_diracProba`,
    `OptimalTransport.not_isClosed_gaussianNoiseCondSet`.
  - `OptimalTransport.rescaledPoissonMeasure`, `OptimalTransport.rescaledPoissonMeasure_def`,
    `OptimalTransport.isProbabilityMeasure_rescaledPoissonMeasure`,
    `OptimalTransport.poissonNoiseCondSet`, `OptimalTransport.poissonNoiseCondSet_def`,
    `OptimalTransport.mem_poissonNoiseCondSet_iff`,
    `OptimalTransport.poissonNoiseCondSet_subset_condYGivenXFamily`,
    `OptimalTransport.not_convex_poissonNoiseCondSet`,
    `OptimalTransport.tendsto_rescaledPoisson_diracProba`,
    `OptimalTransport.not_isClosed_poissonNoiseCondSet`.

## Source correspondence

- `Sections/Model.tex`:
  - Kernel action `\pi[\mu^*]` and structured ambiguity ball `\Omega_{K,c,\varepsilon}`
    (`lines 3–18`): `OptimalTransport.kernelPushforward`, `OptimalTransport.IsKernelInFamily`,
    `OptimalTransport.structuredWdroBall`.
  - Structured W-DRO primal (`\label{def:padro}`, `\label{eq:d-padro}`, `lines 25–39`):
    `OptimalTransport.expectedKernelLoss`, `OptimalTransport.structuredWdroPrimal`,
    `OptimalTransport.structuredWdroPrimalReal`.
  - Four perturbation classes and stochastic forward-operator pushforward (`\label{sec:str}`,
    `lines 41–82`): `OptimalTransport.xPerturbFamily`, `OptimalTransport.yPerturbFamily`,
    `OptimalTransport.condYGivenXFamily`, `OptimalTransport.condXGivenYFamily`,
    `OptimalTransport.condYGivenXKernel`, `OptimalTransport.kernelPushforward_condYGivenXKernel`.
  - Additive Gaussian and Poisson noise models and non-convexity / non-weak*-closedness
    (`\label{ex:noise}`, `\label{ex:noise:gaussian}`, `\label{ex:noise:poisson}`, `lines 85–95`):
    `OptimalTransport.gaussianNoiseCondSet`, `OptimalTransport.not_convex_gaussianNoiseCondSet`,
    `OptimalTransport.not_isClosed_gaussianNoiseCondSet`, `OptimalTransport.rescaledPoissonMeasure`,
    `OptimalTransport.poissonNoiseCondSet`, `OptimalTransport.not_convex_poissonNoiseCondSet`,
    `OptimalTransport.not_isClosed_poissonNoiseCondSet`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Matrix
open scoped ENNReal NNReal Topology BoundedContinuousFunction
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2606_30230

namespace OptimalTransport

/-! ### Kernel action and structured W-DRO primal -/

section Primal

variable {S : Type*} [MeasurableSpace S]

/-- The pushforward measure $\pi[\mu_0] := \pi \circ_m \mu_0$ obtained by integrating a kernel
$\pi : S \leadsto S$ against a reference measure $\mu_0$ on $S$. -/
def kernelPushforward (π : Kernel S S) (μ₀ : Measure S) : Measure S := π ∘ₘ μ₀

/-- Defining identity for `OptimalTransport.kernelPushforward`. -/
theorem kernelPushforward_def (π : Kernel S S) (μ₀ : Measure S) :
    kernelPushforward π μ₀ = π ∘ₘ μ₀ := rfl

/-- The pushforward of a probability measure along a Markov kernel is a probability measure. -/
instance isProbabilityMeasure_kernelPushforward (π : Kernel S S) (μ₀ : Measure S)
    [IsMarkovKernel π] [IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (kernelPushforward π μ₀) := by rw [kernelPushforward_def]; infer_instance

/-- The kernel pushforward $\pi[\mu_0]$ coincides with the second marginal of the
composition-product $\mu_0 \otimes_m \pi$. -/
theorem snd_compProd_eq_kernelPushforward (π : Kernel S S) (μ₀ : Measure S)
    [SFinite μ₀] [IsSFiniteKernel π] :
    (μ₀ ⊗ₘ π).snd = kernelPushforward π μ₀ := by rw [kernelPushforward_def, Measure.snd_compProd]

/-- Lebesgue integration against `OptimalTransport.kernelPushforward` expands as the iterated
Lebesgue integral against $\pi(s)$ and $\mu_0$. -/
theorem lintegral_kernelPushforward (π : Kernel S S) (μ₀ : Measure S) {f : S → ℝ≥0∞}
    (hf : AEMeasurable f (kernelPushforward π μ₀)) :
    ∫⁻ r, f r ∂kernelPushforward π μ₀ = ∫⁻ s, ∫⁻ r, f r ∂(π s) ∂μ₀ := by
  rw [kernelPushforward_def] at hf ⊢
  exact Measure.lintegral_bind π.aemeasurable hf

/-- Bochner integration of an integrable function against `OptimalTransport.kernelPushforward`
expands as the iterated Bochner integral against $\pi(s)$ and $\mu_0$. -/
theorem integral_kernelPushforward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π : Kernel S S) (μ₀ : Measure S) {f : S → E}
    (hf : Integrable f (kernelPushforward π μ₀)) :
    ∫ r, f r ∂kernelPushforward π μ₀ = ∫ s, ∫ r, f r ∂(π s) ∂μ₀ := by
  rw [kernelPushforward_def] at hf ⊢
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  rw [ProbabilityTheory.Kernel.integral_comp hf, Kernel.const_apply]

/-- Predicate expressing that a kernel $\pi : S \leadsto S$ is a Markov kernel taking values in
$K(s)$ for $\mu_0$-almost every $s \in S$. -/
def IsKernelInFamily (K : S → Set (ProbabilityMeasure S)) (μ₀ : Measure S)
    (π : Kernel S S) : Prop :=
  ∃ hπ : IsMarkovKernel π, ∀ᵐ s ∂μ₀, (⟨π s, hπ.isProbabilityMeasure s⟩ : ProbabilityMeasure S) ∈ K s

/-- Defining equality for `OptimalTransport.IsKernelInFamily`. -/
theorem isKernelInFamily_def (K : S → Set (ProbabilityMeasure S)) (μ₀ : Measure S)
    (π : Kernel S S) :
    IsKernelInFamily K μ₀ π =
      (∃ hπ : IsMarkovKernel π,
        ∀ᵐ s ∂μ₀, (⟨π s, hπ.isProbabilityMeasure s⟩ : ProbabilityMeasure S) ∈ K s) :=
  rfl

/-- Characterization of `OptimalTransport.IsKernelInFamily` as being a Markov kernel whose fibers
lie in $K(s)$ almost everywhere under $\mu_0$. -/
@[simp, grind =]
theorem isKernelInFamily_iff {K : S → Set (ProbabilityMeasure S)} {μ₀ : Measure S}
    {π : Kernel S S} :
    IsKernelInFamily K μ₀ π ↔
      ∃ hπ : IsMarkovKernel π,
        ∀ᵐ s ∂μ₀, (⟨π s, hπ.isProbabilityMeasure s⟩ : ProbabilityMeasure S) ∈ K s :=
  Iff.rfl

/-- Extract the Markov kernel property from `OptimalTransport.IsKernelInFamily`. -/
theorem IsKernelInFamily.isMarkovKernel {K : S → Set (ProbabilityMeasure S)} {μ₀ : Measure S}
    {π : Kernel S S} (h : IsKernelInFamily K μ₀ π) : IsMarkovKernel π := h.1

/-- Extract the $\mu_0$-almost everywhere fiber membership from
`OptimalTransport.IsKernelInFamily`. -/
theorem IsKernelInFamily.ae_mem {K : S → Set (ProbabilityMeasure S)} {μ₀ : Measure S}
    {π : Kernel S S} (h : IsKernelInFamily K μ₀ π) :
    ∀ᵐ s ∂μ₀, (⟨π s, h.isMarkovKernel.isProbabilityMeasure s⟩ : ProbabilityMeasure S) ∈ K s := h.2

/-- Characterization of `OptimalTransport.IsKernelInFamily` when `IsMarkovKernel π` is already
available in the typeclass context. -/
theorem isKernelInFamily_iff_of_isMarkovKernel {K : S → Set (ProbabilityMeasure S)}
    {μ₀ : Measure S} {π : Kernel S S} [hπ : IsMarkovKernel π] :
    IsKernelInFamily K μ₀ π ↔
      ∀ᵐ s ∂μ₀, (⟨π s, hπ.isProbabilityMeasure s⟩ : ProbabilityMeasure S) ∈ K s :=
  ⟨fun h ↦ h.ae_mem, fun h ↦ ⟨hπ, h⟩⟩

/-- The structured Wasserstein-DRO ambiguity ball $\Omega_{K,c,\varepsilon}$ around $\mu_0$:
Markov kernels $\pi$ whose fibers belong $\mu_0$-almost everywhere to $K(s)$, with
$\mu_0$-almost-every fiber integrability and outer integrability of the transport cost $c$, and
total expected transport cost at most $\varepsilon$. -/
def structuredWdroBall (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ) (ε : ℝ)
    (μ₀ : Measure S) : Set (Kernel S S) :=
  {π | IsKernelInFamily K μ₀ π ∧
    (∀ᵐ s ∂μ₀, Integrable (fun r ↦ c (s, r)) (π s)) ∧
    Integrable (fun s ↦ ∫ r, c (s, r) ∂(π s)) μ₀ ∧
    ∫ s, ∫ r, c (s, r) ∂(π s) ∂μ₀ ≤ ε}

/-- Defining equality for `OptimalTransport.structuredWdroBall`. -/
theorem structuredWdroBall_def (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ) (ε : ℝ)
    (μ₀ : Measure S) :
    structuredWdroBall K c ε μ₀ =
      {π | IsKernelInFamily K μ₀ π ∧
        (∀ᵐ s ∂μ₀, Integrable (fun r ↦ c (s, r)) (π s)) ∧
        Integrable (fun s ↦ ∫ r, c (s, r) ∂(π s)) μ₀ ∧
        ∫ s, ∫ r, c (s, r) ∂(π s) ∂μ₀ ≤ ε} :=
  rfl

/-- Membership characterization for `OptimalTransport.structuredWdroBall`. -/
@[simp]
theorem mem_structuredWdroBall_iff {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ}
    {ε : ℝ} {μ₀ : Measure S} {π : Kernel S S} :
    π ∈ structuredWdroBall K c ε μ₀ ↔
      IsKernelInFamily K μ₀ π ∧
        (∀ᵐ s ∂μ₀, Integrable (fun r ↦ c (s, r)) (π s)) ∧
        Integrable (fun s ↦ ∫ r, c (s, r) ∂(π s)) μ₀ ∧
        ∫ s, ∫ r, c (s, r) ∂(π s) ∂μ₀ ≤ ε :=
  Iff.rfl

/-- On a compact space with measurable open sets and a finite reference measure $\mu_0$, any
continuous cost $c : S \times S \to \mathbb{R}$ automatically satisfies both fiber and outer
integrability for every kernel in `K`, simplifying membership in
`OptimalTransport.structuredWdroBall`. -/
theorem mem_structuredWdroBall_iff_of_continuous [TopologicalSpace S] [CompactSpace S]
    [OpensMeasurableSpace S] {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {ε : ℝ}
    {μ₀ : Measure S} [IsFiniteMeasure μ₀] (hc : Continuous c) {π : Kernel S S} :
    π ∈ structuredWdroBall K c ε μ₀ ↔
      IsKernelInFamily K μ₀ π ∧ ∫ s, ∫ r, c (s, r) ∂(π s) ∂μ₀ ≤ ε := by
  constructor
  · rintro ⟨hK, -, -, hle⟩
    exact ⟨hK, hle⟩
  · rintro ⟨hK, hle⟩
    have hπ : IsMarkovKernel π := hK.isMarkovKernel
    have hfiber : ∀ s : S, Integrable (fun r ↦ c (s, r)) (π s) := fun s ↦
      (hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hc_meas : Measurable c :=
      hc.measurable_prod_of_sigmaCompact_of_compact
    have houter_sm : StronglyMeasurable (fun s ↦ ∫ r, c (s, r) ∂(π s)) :=
      hc_meas.stronglyMeasurable.integral_kernel_prod_right'
    let cMap : C(S × S, ℝ) := ⟨c, hc⟩
    have houter : Integrable (fun s ↦ ∫ r, c (s, r) ∂(π s)) μ₀ := by
      refine (integrable_const ‖cMap‖).mono' houter_sm.aestronglyMeasurable (.of_forall fun s ↦ ?_)
      calc ‖∫ r, c (s, r) ∂(π s)‖
        _ ≤ ∫ r, ‖c (s, r)‖ ∂(π s) := norm_integral_le_integral_norm _
        _ ≤ ∫ _, ‖cMap‖ ∂(π s) :=
          integral_mono (hfiber s).norm (integrable_const _) fun r ↦ cMap.norm_coe_le_norm (s, r)
        _ = ‖cMap‖ := by simp
    exact ⟨hK, .of_forall hfiber, houter, hle⟩

/-- Expected loss of a scalar loss `loss : S → ℝ` under the kernel perturbation $\pi$ applied to
$\mu_0$. -/
def expectedKernelLoss (π : Kernel S S) (μ₀ : Measure S) (loss : S → ℝ) : ℝ :=
  ∫ s, ∫ r, loss r ∂(π s) ∂μ₀

/-- Defining identity for `OptimalTransport.expectedKernelLoss`. -/
theorem expectedKernelLoss_def (π : Kernel S S) (μ₀ : Measure S) (loss : S → ℝ) :
    expectedKernelLoss π μ₀ loss = ∫ s, ∫ r, loss r ∂(π s) ∂μ₀ :=
  rfl

/-- When `loss` is integrable with respect to the kernel pushforward $\pi[\mu_0]$,
`OptimalTransport.expectedKernelLoss` equals the Bochner integral of `loss` against
`OptimalTransport.kernelPushforward`. -/
theorem expectedKernelLoss_eq_integral_kernelPushforward (π : Kernel S S) (μ₀ : Measure S)
    {loss : S → ℝ} (hloss : Integrable loss (kernelPushforward π μ₀)) :
    expectedKernelLoss π μ₀ loss = ∫ r, loss r ∂kernelPushforward π μ₀ := by
  rw [expectedKernelLoss_def, integral_kernelPushforward π μ₀ hloss]

/-- On a compact space with measurable open sets, for a Markov kernel $\pi$ and finite reference
measure $\mu_0$, `OptimalTransport.expectedKernelLoss` of any continuous `loss` equals its integral
against `OptimalTransport.kernelPushforward`. -/
theorem expectedKernelLoss_eq_integral_kernelPushforward_of_continuous [TopologicalSpace S]
    [CompactSpace S] [OpensMeasurableSpace S] (π : Kernel S S) [IsMarkovKernel π]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] {loss : S → ℝ} (hloss : Continuous loss) :
    expectedKernelLoss π μ₀ loss = ∫ r, loss r ∂kernelPushforward π μ₀ := by
  have hfin : IsFiniteMeasure (kernelPushforward π μ₀) := by
    rw [kernelPushforward_def]
    infer_instance
  exact expectedKernelLoss_eq_integral_kernelPushforward π μ₀
    (hloss.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- The structured W-DRO inner supremum problem (in $\overline{\mathbb{R}} = [-\infty, +\infty]$)
over the ambiguity ball `OptimalTransport.structuredWdroBall`. -/
def structuredWdroPrimal (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ) (ε : ℝ)
    (μ₀ : Measure S) (loss : S → ℝ) : EReal :=
  ⨆ (π ∈ structuredWdroBall K c ε μ₀), (expectedKernelLoss π μ₀ loss : EReal)

/-- Defining formula for `OptimalTransport.structuredWdroPrimal`. -/
theorem structuredWdroPrimal_def (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ) (ε : ℝ)
    (μ₀ : Measure S) (loss : S → ℝ) :
    structuredWdroPrimal K c ε μ₀ loss =
      ⨆ (π ∈ structuredWdroBall K c ε μ₀), (expectedKernelLoss π μ₀ loss : EReal) :=
  rfl

/-- Every feasible kernel in `OptimalTransport.structuredWdroBall` bounds
`OptimalTransport.structuredWdroPrimal` from below. -/
theorem le_structuredWdroPrimal {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {ε : ℝ}
    {μ₀ : Measure S} {loss : S → ℝ} {π : Kernel S S} (hπ : π ∈ structuredWdroBall K c ε μ₀) :
    (expectedKernelLoss π μ₀ loss : EReal) ≤ structuredWdroPrimal K c ε μ₀ loss :=
  le_iSup₂ (f := fun π _ ↦ (expectedKernelLoss π μ₀ loss : EReal)) π hπ

/-- Any uniform upper bound on `OptimalTransport.expectedKernelLoss` over
`OptimalTransport.structuredWdroBall` bounds `OptimalTransport.structuredWdroPrimal` from above. -/
theorem structuredWdroPrimal_le {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {ε : ℝ}
    {μ₀ : Measure S} {loss : S → ℝ} {a : EReal}
    (h : ∀ π ∈ structuredWdroBall K c ε μ₀, (expectedKernelLoss π μ₀ loss : EReal) ≤ a) :
    structuredWdroPrimal K c ε μ₀ loss ≤ a :=
  iSup₂_le h

/-- Real-valued supremum formulation of the structured W-DRO inner primal problem. -/
def structuredWdroPrimalReal (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ) (ε : ℝ)
    (μ₀ : Measure S) (loss : S → ℝ) : ℝ :=
  sSup ((fun π ↦ expectedKernelLoss π μ₀ loss) '' structuredWdroBall K c ε μ₀)

/-- Defining formula for `OptimalTransport.structuredWdroPrimalReal`. -/
theorem structuredWdroPrimalReal_def (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ) (ε : ℝ)
    (μ₀ : Measure S) (loss : S → ℝ) :
    structuredWdroPrimalReal K c ε μ₀ loss =
      sSup ((fun π ↦ expectedKernelLoss π μ₀ loss) '' structuredWdroBall K c ε μ₀) :=
  rfl

/-- Every feasible kernel bounds `OptimalTransport.structuredWdroPrimalReal` from below when the
objective image is bounded above. -/
theorem le_structuredWdroPrimalReal {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {ε : ℝ}
    {μ₀ : Measure S} {loss : S → ℝ}
    (hbdd : BddAbove ((fun π ↦ expectedKernelLoss π μ₀ loss) '' structuredWdroBall K c ε μ₀))
    {π : Kernel S S} (hπ : π ∈ structuredWdroBall K c ε μ₀) :
    expectedKernelLoss π μ₀ loss ≤ structuredWdroPrimalReal K c ε μ₀ loss :=
  le_csSup hbdd ⟨π, hπ, rfl⟩

/-- Any uniform real upper bound over a nonempty `OptimalTransport.structuredWdroBall` bounds
`OptimalTransport.structuredWdroPrimalReal` from above. -/
theorem structuredWdroPrimalReal_le {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {ε : ℝ}
    {μ₀ : Measure S} {loss : S → ℝ} (hnon : (structuredWdroBall K c ε μ₀).Nonempty) {a : ℝ}
    (h : ∀ π ∈ structuredWdroBall K c ε μ₀, expectedKernelLoss π μ₀ loss ≤ a) :
    structuredWdroPrimalReal K c ε μ₀ loss ≤ a := by
  refine csSup_le (hnon.image _) ?_
  rintro - ⟨π, hπ, rfl⟩
  exact h π hπ

/-- When `OptimalTransport.structuredWdroBall` is nonempty and the expected loss image is bounded
above, `OptimalTransport.structuredWdroPrimal` equals the coercion of
`OptimalTransport.structuredWdroPrimalReal`. -/
theorem structuredWdroPrimal_eq_coe_structuredWdroPrimalReal
    {K : S → Set (ProbabilityMeasure S)} {c : S × S → ℝ} {ε : ℝ} {μ₀ : Measure S}
    {loss : S → ℝ} (hnon : (structuredWdroBall K c ε μ₀).Nonempty)
    (hbdd : BddAbove ((fun π ↦ expectedKernelLoss π μ₀ loss) '' structuredWdroBall K c ε μ₀)) :
    structuredWdroPrimal K c ε μ₀ loss = (structuredWdroPrimalReal K c ε μ₀ loss : EReal) := by
  refine le_antisymm ?_ ?_
  · refine structuredWdroPrimal_le fun π hπ ↦ ?_
    exact EReal.coe_le_coe_iff.2 (le_structuredWdroPrimalReal hbdd hπ)
  · have ⟨π₀, hπ₀⟩ := hnon
    have hbot : ⊥ < structuredWdroPrimal K c ε μ₀ loss :=
      lt_of_lt_of_le (EReal.bot_lt_coe _) (le_structuredWdroPrimal hπ₀)
    obtain ⟨M, hM⟩ := hbdd
    have htop : structuredWdroPrimal K c ε μ₀ loss < ⊤ :=
      lt_of_le_of_lt
        (structuredWdroPrimal_le fun π hπ ↦ EReal.coe_le_coe_iff.2 (hM ⟨π, hπ, rfl⟩))
        (EReal.coe_lt_top M)
    have hcoe : structuredWdroPrimal K c ε μ₀ loss =
        ((structuredWdroPrimal K c ε μ₀ loss).toReal : EReal) :=
      (EReal.coe_toReal htop.ne hbot.ne').symm
    rw [hcoe, EReal.coe_le_coe_iff]
    refine structuredWdroPrimalReal_le hnon fun π hπ ↦ ?_
    rw [← EReal.coe_le_coe_iff, ← hcoe]
    exact le_structuredWdroPrimal hπ

/-- On a compact space with measurable open sets and a finite reference measure $\mu_0$, the image
of `OptimalTransport.expectedKernelLoss` for a continuous loss over
`OptimalTransport.structuredWdroBall` is bounded above. -/
theorem bddAbove_expectedKernelLoss_of_continuous [TopologicalSpace S] [CompactSpace S]
    [OpensMeasurableSpace S] (K : S → Set (ProbabilityMeasure S)) (c : S × S → ℝ) (ε : ℝ)
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] {loss : S → ℝ} (hloss : Continuous loss) :
    BddAbove ((fun π ↦ expectedKernelLoss π μ₀ loss) '' structuredWdroBall K c ε μ₀) := by
  let lossMap : C(S, ℝ) := ⟨loss, hloss⟩
  refine ⟨μ₀.real Set.univ * ‖lossMap‖, ?_⟩
  rintro - ⟨π, hπ, rfl⟩
  dsimp only
  have hmk : IsMarkovKernel π := (mem_structuredWdroBall_iff.1 hπ).1.isMarkovKernel
  have hfin : IsFiniteMeasure (kernelPushforward π μ₀) := by
    rw [kernelPushforward_def]
    infer_instance
  rw [expectedKernelLoss_eq_integral_kernelPushforward_of_continuous π μ₀ hloss]
  have hint : Integrable loss (kernelPushforward π μ₀) :=
    hloss.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ r, loss r ∂kernelPushforward π μ₀
    _ ≤ ∫ _, ‖lossMap‖ ∂kernelPushforward π μ₀ :=
      integral_mono hint (integrable_const _) fun r ↦ lossMap.apply_le_norm r
    _ = (kernelPushforward π μ₀).real Set.univ * ‖lossMap‖ := by simp
    _ = μ₀.real Set.univ * ‖lossMap‖ := by simp [kernelPushforward_def, Measure.real]

end Primal

/-! ### Structured perturbation families on `X × Y` -/

section Families

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The $X$-perturbation family associated with a fixed Markov conditional kernel
$\mu_{Y|X} : X \leadsto Y$: joint probability laws of the form $\nu_X \otimes_m \mu_{Y|X}$ for
$\nu_X \in P(X)$, independent of the base point $s \in X \times Y$. -/
def xPerturbFamily (μYX : Kernel X Y) :
    X × Y → Set (ProbabilityMeasure (X × Y)) :=
  fun _ ↦ {P : ProbabilityMeasure (X × Y) |
    ∃ νX : ProbabilityMeasure X, (P : Measure (X × Y)) = (νX : Measure X) ⊗ₘ μYX}

/-- Defining equality for `OptimalTransport.xPerturbFamily`. -/
theorem xPerturbFamily_def (μYX : Kernel X Y) (s : X × Y) :
    xPerturbFamily μYX s = {P : ProbabilityMeasure (X × Y) |
      ∃ νX : ProbabilityMeasure X, (P : Measure (X × Y)) = (νX : Measure X) ⊗ₘ μYX} :=
  rfl

/-- Membership characterization for `OptimalTransport.xPerturbFamily`. -/
@[simp]
theorem mem_xPerturbFamily_iff {μYX : Kernel X Y} {s : X × Y}
    {P : ProbabilityMeasure (X × Y)} :
    P ∈ xPerturbFamily μYX s ↔
      ∃ νX : ProbabilityMeasure X, (P : Measure (X × Y)) = (νX : Measure X) ⊗ₘ μYX :=
  Iff.rfl

/-- The $X$-perturbation family is closed under `ProbabilityMeasure.convexComb`. -/
theorem convexComb_mem_xPerturbFamily {μYX : Kernel X Y} [IsMarkovKernel μYX]
    {a b : ℝ≥0∞} (hab : a + b = 1) {s : X × Y} {P Q : ProbabilityMeasure (X × Y)}
    (hP : P ∈ xPerturbFamily μYX s) (hQ : Q ∈ xPerturbFamily μYX s) :
    ProbabilityMeasure.convexComb hab P Q ∈ xPerturbFamily μYX s := by
  rcases hP with ⟨ν₁, hν₁⟩
  rcases hQ with ⟨ν₂, hν₂⟩
  refine ⟨ProbabilityMeasure.convexComb hab ν₁ ν₂, ?_⟩
  have ha : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hb : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  have ha_fin : IsFiniteMeasure (a • (ν₁ : Measure X)) := ⟨by simp [ha.lt_top]⟩
  have hb_fin : IsFiniteMeasure (b • (ν₂ : Measure X)) := ⟨by simp [hb.lt_top]⟩
  rw [ProbabilityMeasure.toMeasure_convexComb, hν₁, hν₂,
    ProbabilityMeasure.toMeasure_convexComb, Measure.compProd_add_left,
    Measure.compProd_smul_left, Measure.compProd_smul_left]

/-- The $Y$-perturbation family associated with a fixed Markov conditional kernel
$\mu_{X|Y} : Y \leadsto X$: joint probability laws $P$ on $X \times Y$ whose coordinate swap
$P.\mathrm{map}\,\mathrm{Prod.swap}$ equals $\nu_Y \otimes_m \mu_{X|Y}$ for some
$\nu_Y \in P(Y)$, independent of $s \in X \times Y$. -/
def yPerturbFamily (μXY : Kernel Y X) :
    X × Y → Set (ProbabilityMeasure (X × Y)) :=
  fun _ ↦ {P : ProbabilityMeasure (X × Y) |
    ∃ νY : ProbabilityMeasure Y, (P.map Prod.swap : Measure (Y × X)) = (νY : Measure Y) ⊗ₘ μXY}

/-- Defining equality for `OptimalTransport.yPerturbFamily`. -/
theorem yPerturbFamily_def (μXY : Kernel Y X) (s : X × Y) :
    yPerturbFamily μXY s = {P : ProbabilityMeasure (X × Y) | ∃ νY : ProbabilityMeasure Y,
      (P.map Prod.swap : Measure (Y × X)) = (νY : Measure Y) ⊗ₘ μXY} :=
  rfl

/-- Membership characterization for `OptimalTransport.yPerturbFamily`. -/
@[simp]
theorem mem_yPerturbFamily_iff {μXY : Kernel Y X} {s : X × Y}
    {P : ProbabilityMeasure (X × Y)} :
    P ∈ yPerturbFamily μXY s ↔
      ∃ νY : ProbabilityMeasure Y,
        (P.map Prod.swap : Measure (Y × X)) = (νY : Measure Y) ⊗ₘ μXY :=
  Iff.rfl

/-- Equivalent membership characterization for `OptimalTransport.yPerturbFamily` expressing $P$
directly as the swap pushforward of $\nu_Y \otimes_m \mu_{X|Y}$. -/
theorem mem_yPerturbFamily_iff_eq_map_swap {μXY : Kernel Y X} {s : X × Y}
    {P : ProbabilityMeasure (X × Y)} :
    P ∈ yPerturbFamily μXY s ↔
      ∃ νY : ProbabilityMeasure Y,
        (P : Measure (X × Y)) = ((νY : Measure Y) ⊗ₘ μXY).map Prod.swap := by
  rw [mem_yPerturbFamily_iff]
  refine exists_congr fun νY ↦ ?_
  constructor
  · intro h
    calc (P : Measure (X × Y))
      _ = ((P : Measure (X × Y)).map Prod.swap).map Prod.swap := by
        rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
      _ = ((νY : Measure Y) ⊗ₘ μXY).map Prod.swap := by
        simpa [ProbabilityMeasure.toMeasure_map] using congrArg (Measure.map Prod.swap) h
  · intro h
    rw [ProbabilityMeasure.toMeasure_map, h, Measure.map_map measurable_swap measurable_swap,
      Prod.swap_swap_eq, Measure.map_id]

/-- The $Y$-perturbation family is closed under `ProbabilityMeasure.convexComb`. -/
theorem convexComb_mem_yPerturbFamily {μXY : Kernel Y X} [IsMarkovKernel μXY]
    {a b : ℝ≥0∞} (hab : a + b = 1) {s : X × Y} {P Q : ProbabilityMeasure (X × Y)}
    (hP : P ∈ yPerturbFamily μXY s) (hQ : Q ∈ yPerturbFamily μXY s) :
    ProbabilityMeasure.convexComb hab P Q ∈ yPerturbFamily μXY s := by
  rcases hP with ⟨ν₁, hν₁⟩
  rcases hQ with ⟨ν₂, hν₂⟩
  refine ⟨ProbabilityMeasure.convexComb hab ν₁ ν₂, ?_⟩
  have ha : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hb : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  have ha_fin : IsFiniteMeasure (a • (ν₁ : Measure Y)) := ⟨by simp [ha.lt_top]⟩
  have hb_fin : IsFiniteMeasure (b • (ν₂ : Measure Y)) := ⟨by simp [hb.lt_top]⟩
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_convexComb,
    Measure.map_add _ _ measurable_swap, Measure.map_smul _ measurable_swap.aemeasurable,
    Measure.map_smul _ measurable_swap.aemeasurable]
  rw [ProbabilityMeasure.toMeasure_map] at hν₁ hν₂
  rw [hν₁, hν₂, ProbabilityMeasure.toMeasure_convexComb, Measure.compProd_add_left,
    Measure.compProd_smul_left, Measure.compProd_smul_left]

/-- The $Y|X$-perturbation family at $s = (x, y)$: joint laws on $X \times Y$ of the form
$\delta_x \otimes \nu$ for $\nu \in P(Y)$. -/
def condYGivenXFamily : X × Y → Set (ProbabilityMeasure (X × Y)) :=
  fun s ↦ {P : ProbabilityMeasure (X × Y) |
    ∃ ν : ProbabilityMeasure Y, (P : Measure (X × Y)) = (Measure.dirac s.1).prod (ν : Measure Y)}

/-- Defining equality for `OptimalTransport.condYGivenXFamily`. -/
theorem condYGivenXFamily_def (s : X × Y) :
    condYGivenXFamily s = {P : ProbabilityMeasure (X × Y) | ∃ ν : ProbabilityMeasure Y,
      (P : Measure (X × Y)) = (Measure.dirac s.1).prod (ν : Measure Y)} :=
  rfl

/-- Membership characterization for `OptimalTransport.condYGivenXFamily`. -/
@[simp]
theorem mem_condYGivenXFamily_iff {s : X × Y} {P : ProbabilityMeasure (X × Y)} :
    P ∈ condYGivenXFamily s ↔
      ∃ ν : ProbabilityMeasure Y,
        (P : Measure (X × Y)) = (Measure.dirac s.1).prod (ν : Measure Y) :=
  Iff.rfl

/-- A probability measure on $X \times Y$ lies in `OptimalTransport.condYGivenXFamily` at $s$ if
and only if its first marginal is the Dirac mass at $s.1$. -/
theorem mem_condYGivenXFamily_iff_map_fst {s : X × Y} {P : ProbabilityMeasure (X × Y)} :
    P ∈ condYGivenXFamily s ↔ P.map Prod.fst = diracProba s.1 := by
  constructor
  · rintro ⟨ν, hν⟩
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, hν]
    simp [diracProba]
  · intro h
    refine ⟨P.map Prod.snd, ?_⟩
    symm
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    have hfst : (P : Measure (X × Y)) (Prod.fst ⁻¹' A) = Measure.dirac s.1 A := by
      have := congrArg (fun Q : ProbabilityMeasure X ↦ (Q : Measure X) A) h
      simpa [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_fst hA,
        diracProba] using this
    by_cases hsA : s.1 ∈ A
    · have hfstc : (P : Measure (X × Y)) (Aᶜ ×ˢ Set.univ) = 0 := by
        have := congrArg (fun Q : ProbabilityMeasure X ↦ (Q : Measure X) Aᶜ) h
        have hdir : Measure.dirac s.1 Aᶜ = 0 := by
          rw [Measure.dirac_apply' _ hA.compl,
            Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hsA)]
        simpa [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_fst hA.compl,
          diracProba, hdir, Set.prod_univ] using this
      have hAcB : (P : Measure (X × Y)) (Aᶜ ×ˢ B) = 0 :=
        measure_mono_null (Set.prod_mono_right (Set.subset_univ B)) hfstc
      have huniv : Set.univ ×ˢ B = A ×ˢ B ∪ Aᶜ ×ˢ B := by
        ext ⟨x, y⟩
        simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union, Set.mem_compl_iff]
        tauto
      have hdisj : Disjoint (A ×ˢ B) (Aᶜ ×ˢ B) :=
        Set.disjoint_left.2 fun ⟨_, _⟩ hx1 hx2 ↦ hx2.1 hx1.1
      have hmeas : (P : Measure (X × Y)) (Set.univ ×ˢ B) = (P : Measure (X × Y)) (A ×ˢ B) := by
        rw [huniv, measure_union hdisj (hA.compl.prod hB), hAcB, add_zero]
      have hsnd : (P.map Prod.snd : Measure Y) B = (P : Measure (X × Y)) (Set.univ ×ˢ B) := by
        rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_snd hB, Set.univ_prod]
      rw [← hmeas, ← hsnd, Measure.dirac_apply_of_mem hsA, one_mul]
    · have hAB_le : (P : Measure (X × Y)) (A ×ˢ B) ≤ (P : Measure (X × Y)) (Prod.fst ⁻¹' A) :=
        measure_mono fun ⟨_, _⟩ hx ↦ hx.1
      have hAB_zero : (P : Measure (X × Y)) (A ×ˢ B) = 0 := by
        rw [hfst, Measure.dirac_apply' _ hA, Set.indicator_of_notMem hsA] at hAB_le
        exact le_antisymm hAB_le bot_le
      rw [hAB_zero, Measure.dirac_apply' _ hA, Set.indicator_of_notMem hsA, zero_mul]

/-- The $Y|X$-perturbation family is closed under `ProbabilityMeasure.convexComb`. -/
theorem convexComb_mem_condYGivenXFamily {a b : ℝ≥0∞} (hab : a + b = 1) {s : X × Y}
    {P Q : ProbabilityMeasure (X × Y)} (hP : P ∈ condYGivenXFamily s)
    (hQ : Q ∈ condYGivenXFamily s) :
    ProbabilityMeasure.convexComb hab P Q ∈ condYGivenXFamily s := by
  rw [mem_condYGivenXFamily_iff_map_fst] at hP hQ ⊢
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_convexComb,
    Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_fst.aemeasurable]
  rw [← ProbabilityMeasure.toMeasure_map, hP, ← ProbabilityMeasure.toMeasure_map, hQ]
  rw [← add_smul, hab, one_smul]

/-- The $X|Y$-perturbation family at $s = (x, y)$: joint laws on $X \times Y$ of the form
$\nu \otimes \delta_y$ for $\nu \in P(X)$. -/
def condXGivenYFamily : X × Y → Set (ProbabilityMeasure (X × Y)) :=
  fun s ↦ {P : ProbabilityMeasure (X × Y) |
    ∃ ν : ProbabilityMeasure X, (P : Measure (X × Y)) = (ν : Measure X).prod (Measure.dirac s.2)}

/-- Defining equality for `OptimalTransport.condXGivenYFamily`. -/
theorem condXGivenYFamily_def (s : X × Y) :
    condXGivenYFamily s = {P : ProbabilityMeasure (X × Y) | ∃ ν : ProbabilityMeasure X,
      (P : Measure (X × Y)) = (ν : Measure X).prod (Measure.dirac s.2)} :=
  rfl

/-- Membership characterization for `OptimalTransport.condXGivenYFamily`. -/
@[simp]
theorem mem_condXGivenYFamily_iff {s : X × Y} {P : ProbabilityMeasure (X × Y)} :
    P ∈ condXGivenYFamily s ↔
      ∃ ν : ProbabilityMeasure X,
        (P : Measure (X × Y)) = (ν : Measure X).prod (Measure.dirac s.2) :=
  Iff.rfl

/-- A probability measure on $X \times Y$ lies in `OptimalTransport.condXGivenYFamily` at $s$ if
and only if its second marginal is the Dirac mass at $s.2$. -/
theorem mem_condXGivenYFamily_iff_map_snd {s : X × Y} {P : ProbabilityMeasure (X × Y)} :
    P ∈ condXGivenYFamily s ↔ P.map Prod.snd = diracProba s.2 := by
  have hswap : P ∈ condXGivenYFamily s ↔ P.map Prod.swap ∈ condYGivenXFamily s.swap := by
    simp only [mem_condXGivenYFamily_iff, mem_condYGivenXFamily_iff, Prod.fst_swap]
    refine exists_congr fun ν ↦ ?_
    constructor
    · intro h
      rw [ProbabilityMeasure.toMeasure_map, h, Measure.prod_swap]
    · intro h
      have h' := congrArg (Measure.map Prod.swap) h
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_swap measurable_swap,
        Prod.swap_swap_eq, Measure.map_id, Measure.prod_swap] at h'
      exact h'
  have hmarg : (P.map Prod.swap).map Prod.fst = P.map Prod.snd := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  rw [hswap, mem_condYGivenXFamily_iff_map_fst, hmarg, Prod.fst_swap]

/-- The $X|Y$-perturbation family is closed under `ProbabilityMeasure.convexComb`. -/
theorem convexComb_mem_condXGivenYFamily {a b : ℝ≥0∞} (hab : a + b = 1) {s : X × Y}
    {P Q : ProbabilityMeasure (X × Y)} (hP : P ∈ condXGivenYFamily s)
    (hQ : Q ∈ condXGivenYFamily s) :
    ProbabilityMeasure.convexComb hab P Q ∈ condXGivenYFamily s := by
  rw [mem_condXGivenYFamily_iff_map_snd] at hP hQ ⊢
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_convexComb,
    Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_smul _ measurable_snd.aemeasurable]
  rw [← ProbabilityMeasure.toMeasure_map, hP, ← ProbabilityMeasure.toMeasure_map, hQ]
  rw [← add_smul, hab, one_smul]

end Families

section FamilyTopology

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]

private theorem continuous_diracProba_prod_left
    [OpensMeasurableSpace Y] [OpensMeasurableSpace (X × Y)] (x : X) :
    Continuous (fun ν : ProbabilityMeasure Y ↦ (diracProba x).prod ν) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  let f₀ : Y →ᵇ ℝ := f.compContinuous ⟨Prod.mk x, continuous_const.prodMk continuous_id⟩
  have heq : ∀ ν : ProbabilityMeasure Y,
      (∫ p, f p ∂((diracProba x).prod ν : Measure (X × Y))) = ∫ y, f₀ y ∂(ν : Measure Y) := by
    intro ν
    have hf_int : Integrable f ((Measure.dirac x).prod (ν : Measure Y)) := f.integrable _
    have hf_sm : StronglyMeasurable fun x' ↦ ∫ y, f (x', y) ∂(ν : Measure Y) :=
      f.continuous.measurable.stronglyMeasurable.integral_prod_right'
    rw [ProbabilityMeasure.toMeasure_prod]
    change (∫ p, f p ∂((Measure.dirac x).prod (ν : Measure Y))) = ∫ y, f₀ y ∂(ν : Measure Y)
    rw [integral_prod _ hf_int, integral_dirac' _ _ hf_sm]
    rfl
  simpa only [heq] using ProbabilityMeasure.continuous_integral_boundedContinuousFunction f₀

private theorem continuous_diracProba_prod_right [OpensMeasurableSpace X]
    [OpensMeasurableSpace (X × Y)] (y : Y) :
    Continuous (fun ν : ProbabilityMeasure X ↦ ν.prod (diracProba y)) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  let f₀ : X →ᵇ ℝ := f.compContinuous ⟨(·, y), continuous_id.prodMk continuous_const⟩
  have heq : ∀ ν : ProbabilityMeasure X,
      (∫ p, f p ∂(ν.prod (diracProba y) : Measure (X × Y))) = ∫ x, f₀ x ∂(ν : Measure X) := by
    intro ν
    have hf_int : Integrable f ((ν : Measure X).prod (Measure.dirac y)) := f.integrable _
    have hf_sm : StronglyMeasurable fun y' ↦ ∫ x, f (x, y') ∂(ν : Measure X) :=
      f.continuous.measurable.stronglyMeasurable.integral_prod_left'
    rw [ProbabilityMeasure.toMeasure_prod]
    change (∫ p, f p ∂((ν : Measure X).prod (Measure.dirac y))) = ∫ x, f₀ x ∂(ν : Measure X)
    rw [integral_prod_symm _ hf_int, integral_dirac' _ _ hf_sm]
    rfl
  simpa only [heq] using ProbabilityMeasure.continuous_integral_boundedContinuousFunction f₀

/-- When `ProbabilityMeasure X` is $T_1$ and the product opens are measurable,
`OptimalTransport.condYGivenXFamily` is weakly* closed at every point $s$. -/
theorem isClosed_condYGivenXFamily [OpensMeasurableSpace X] [T1Space (ProbabilityMeasure X)]
    [OpensMeasurableSpace (X × Y)] (s : X × Y) :
    IsClosed (condYGivenXFamily s) := by
  have heq : condYGivenXFamily s =
      (fun P : ProbabilityMeasure (X × Y) ↦ P.map Prod.fst) ⁻¹' {diracProba s.1} := by
    ext P
    rw [Set.mem_preimage, Set.mem_singleton_iff, mem_condYGivenXFamily_iff_map_fst]
  rw [heq]
  exact isClosed_singleton.preimage
    (ProbabilityMeasure.continuous_map_of_measurable continuous_fst measurable_fst)

/-- On a compact Hausdorff Borel target space `Y`, `OptimalTransport.condYGivenXFamily` is
weakly* compact at every point $s$. -/
theorem isCompact_condYGivenXFamily [T2Space Y] [CompactSpace Y]
    [BorelSpace Y] [OpensMeasurableSpace (X × Y)] (s : X × Y) :
    IsCompact (condYGivenXFamily s) := by
  have hrange : condYGivenXFamily s =
      Set.range (fun ν : ProbabilityMeasure Y ↦ (diracProba s.1).prod ν) := by
    ext P
    simp only [mem_condYGivenXFamily_iff, Set.mem_range,
      ← ProbabilityMeasure.toMeasure_injective.eq_iff, ProbabilityMeasure.toMeasure_prod]
    exact ⟨fun ⟨ν, h⟩ ↦ ⟨ν, h.symm⟩, fun ⟨ν, h⟩ ↦ ⟨ν, h.symm⟩⟩
  rw [hrange, ← Set.image_univ]
  exact isCompact_univ.image (continuous_diracProba_prod_left s.1)

/-- Compact Hausdorff Borel specialization of weak* closedness for
`OptimalTransport.condYGivenXFamily`. -/
theorem isClosed_condYGivenXFamily_of_compact [T2Space Y]
    [CompactSpace Y] [BorelSpace Y] [OpensMeasurableSpace (X × Y)]
    [T2Space (ProbabilityMeasure (X × Y))] (s : X × Y) :
    IsClosed (condYGivenXFamily s) :=
  (isCompact_condYGivenXFamily s).isClosed

/-- When `ProbabilityMeasure Y` is $T_1$ and the product opens are measurable,
`OptimalTransport.condXGivenYFamily` is weakly* closed at every point $s$. -/
theorem isClosed_condXGivenYFamily [OpensMeasurableSpace Y] [T1Space (ProbabilityMeasure Y)]
    [OpensMeasurableSpace (X × Y)] (s : X × Y) :
    IsClosed (condXGivenYFamily s) := by
  have heq : condXGivenYFamily s =
      (fun P : ProbabilityMeasure (X × Y) ↦ P.map Prod.snd) ⁻¹' {diracProba s.2} := by
    ext P
    rw [Set.mem_preimage, Set.mem_singleton_iff, mem_condXGivenYFamily_iff_map_snd]
  rw [heq]
  exact isClosed_singleton.preimage
    (ProbabilityMeasure.continuous_map_of_measurable continuous_snd measurable_snd)

/-- On a compact Hausdorff Borel source space `X`, `OptimalTransport.condXGivenYFamily` is
weakly* compact at every point $s$. -/
theorem isCompact_condXGivenYFamily [T2Space X] [CompactSpace X] [BorelSpace X]
    [OpensMeasurableSpace (X × Y)] (s : X × Y) :
    IsCompact (condXGivenYFamily s) := by
  have hrange : condXGivenYFamily s =
      Set.range (fun ν : ProbabilityMeasure X ↦ ν.prod (diracProba s.2)) := by
    ext P
    simp only [mem_condXGivenYFamily_iff, Set.mem_range,
      ← ProbabilityMeasure.toMeasure_injective.eq_iff, ProbabilityMeasure.toMeasure_prod]
    exact ⟨fun ⟨ν, h⟩ ↦ ⟨ν, h.symm⟩, fun ⟨ν, h⟩ ↦ ⟨ν, h.symm⟩⟩
  rw [hrange, ← Set.image_univ]
  exact isCompact_univ.image (continuous_diracProba_prod_right s.2)

/-- Compact Hausdorff Borel specialization of weak* closedness for
`OptimalTransport.condXGivenYFamily`. -/
theorem isClosed_condXGivenYFamily_of_compact [T2Space X] [CompactSpace X] [BorelSpace X]
    [OpensMeasurableSpace (X × Y)]
    [T2Space (ProbabilityMeasure (X × Y))] (s : X × Y) :
    IsClosed (condXGivenYFamily s) :=
  (isCompact_condXGivenYFamily s).isClosed

/-- Helper: when $Y$ is compact with measurable opens and $x \mapsto \mu_{Y|X=x}$ is weakly*
continuous, integrating a bounded continuous function $f \in C_b(X \times Y, \mathbb{R})$ against
$\mu_{Y|X=x}$ yields a continuous function of $x \in X$. -/
private theorem continuous_integral_kernel_of_continuous [CompactSpace Y]
    [OpensMeasurableSpace Y] (μYX : Kernel X Y) [IsMarkovKernel μYX]
    (hμ : Continuous (fun x ↦ (μYX x).toProbabilityMeasure))
    (f : (X × Y) →ᵇ ℝ) :
    Continuous (fun x ↦ ∫ y, f (x, y) ∂(μYX x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let Fc : C(X, C(Y, ℝ)) := f.toContinuousMap.curry
  have hU := Metric.tendsto_nhds.1 (Fc.continuous.continuousAt (x := x₀)) (ε / 2) (half_pos hε)
  let f₀ : Y →ᵇ ℝ := f.compContinuous ⟨Prod.mk x₀, continuous_const.prodMk continuous_id⟩
  have hcont₀ : Continuous (fun x ↦ ∫ y, f₀ y ∂(μYX x)) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f₀).comp hμ
  have hV := Metric.tendsto_nhds.1 (hcont₀.continuousAt (x := x₀)) (ε / 2) (half_pos hε)
  filter_upwards [hU, hV] with x hxU hxV
  have hfx_int : Integrable (fun y ↦ f (x, y)) (μYX x) :=
    (f.compContinuous ⟨Prod.mk x, continuous_const.prodMk continuous_id⟩).integrable _
  have hf₀_int : Integrable f₀ (μYX x) := f₀.integrable _
  have hdiff : dist (∫ y, f (x, y) ∂(μYX x)) (∫ y, f₀ y ∂(μYX x)) < ε / 2 := by
    rw [Real.dist_eq, ← integral_sub hfx_int hf₀_int]
    calc |∫ y, f (x, y) - f₀ y ∂(μYX x)|
      _ ≤ ∫ y, |f (x, y) - f₀ y| ∂(μYX x) := abs_integral_le_integral_abs
      _ ≤ ∫ _, dist (Fc x) (Fc x₀) ∂(μYX x) := by
        refine integral_mono (hfx_int.sub hf₀_int).abs (integrable_const _) fun y ↦ ?_
        simpa [Fc, f₀, Real.dist_eq] using (Fc x).dist_apply_le_dist (g := Fc x₀) y
      _ = dist (Fc x) (Fc x₀) := by simp
      _ < ε / 2 := hxU
  exact (dist_triangle _ _ _).trans_lt (add_lt_add hdiff hxV |>.trans_eq (add_halves ε))

/-- On compact spaces where the fixed Markov kernel $\mu_{Y|X}$ depends weakly* continuously on
$x \in X$, the $X$-perturbation family `OptimalTransport.xPerturbFamily` is weakly* compact. -/
theorem isCompact_xPerturbFamily [T2Space X] [CompactSpace X] [BorelSpace X]
    [CompactSpace Y] [OpensMeasurableSpace Y] [OpensMeasurableSpace (X × Y)]
    (μYX : Kernel X Y) [IsMarkovKernel μYX]
    (hμ : Continuous (fun x ↦ (μYX x).toProbabilityMeasure)) (s : X × Y) :
    IsCompact (xPerturbFamily μYX s) := by
  let Φ : ProbabilityMeasure X → ProbabilityMeasure (X × Y) :=
    fun νX ↦ ((νX : Measure X) ⊗ₘ μYX).toProbabilityMeasure
  have hrange : xPerturbFamily μYX s = Set.range Φ := by
    ext P
    simp only [mem_xPerturbFamily_iff, Set.mem_range,
      ← ProbabilityMeasure.toMeasure_injective.eq_iff]
    exact ⟨fun ⟨ν, h⟩ ↦ ⟨ν, h.symm⟩, fun ⟨ν, h⟩ ↦ ⟨ν, h.symm⟩⟩
  have hΦ : Continuous Φ := by
    rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
    intro f
    let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun x ↦ ∫ y, f (x, y) ∂(μYX x), continuous_integral_kernel_of_continuous μYX hμ f⟩
    have heq : ∀ νX : ProbabilityMeasure X,
        (∫ p, f p ∂(Φ νX : Measure (X × Y))) = ∫ x, g x ∂(νX : Measure X) := by
      intro νX
      have hf_int : Integrable f ((νX : Measure X) ⊗ₘ μYX) := f.integrable _
      exact Measure.integral_compProd hf_int
    simpa only [heq] using ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
  rw [hrange, ← Set.image_univ]
  exact isCompact_univ.image hΦ

/-- On compact spaces where `ProbabilityMeasure (X × Y)` is Hausdorff and the fixed Markov kernel
$\mu_{Y|X}$ depends weakly* continuously on $x \in X$, `OptimalTransport.xPerturbFamily` is weakly*
closed. -/
theorem isClosed_xPerturbFamily [T2Space X] [CompactSpace X] [BorelSpace X]
    [CompactSpace Y] [OpensMeasurableSpace Y] [OpensMeasurableSpace (X × Y)]
    [T2Space (ProbabilityMeasure (X × Y))]
    (μYX : Kernel X Y) [IsMarkovKernel μYX]
    (hμ : Continuous (fun x ↦ (μYX x).toProbabilityMeasure)) (s : X × Y) :
    IsClosed (xPerturbFamily μYX s) :=
  (isCompact_xPerturbFamily μYX hμ s).isClosed

/-- On compact spaces where `ProbabilityMeasure (Y × X)` is Hausdorff and the fixed Markov kernel
$\mu_{X|Y}$ depends weakly* continuously on $y \in Y$, `OptimalTransport.yPerturbFamily` is weakly*
closed. -/
theorem isClosed_yPerturbFamily [CompactSpace X] [OpensMeasurableSpace X]
    [T2Space Y] [CompactSpace Y] [BorelSpace Y]
    [OpensMeasurableSpace (X × Y)] [OpensMeasurableSpace (Y × X)]
    [T2Space (ProbabilityMeasure (Y × X))]
    (μXY : Kernel Y X) [IsMarkovKernel μXY]
    (hμ : Continuous (fun y ↦ (μXY y).toProbabilityMeasure)) (s : X × Y) :
    IsClosed (yPerturbFamily μXY s) := by
  have heq : yPerturbFamily μXY s =
      (fun P : ProbabilityMeasure (X × Y) ↦ P.map Prod.swap) ⁻¹' xPerturbFamily μXY s.swap := by
    ext P
    simp
  rw [heq]
  exact (isClosed_xPerturbFamily μXY hμ s.swap).preimage
    (ProbabilityMeasure.continuous_map_of_measurable continuous_swap measurable_swap)

end FamilyTopology

/-! ### Stochastic forward-operator kernel and pushforward identity -/

section ForwardOperator

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The $Y|X$-perturbation kernel associated with a conditional measurement kernel
$H_\kappa : X \leadsto Y$, mapping $(x, y) \in X \times Y$ to $\delta_x \otimes H_\kappa(x)$. -/
def condYGivenXKernel (Hκ : Kernel X Y) : Kernel (X × Y) (X × Y) :=
  (Kernel.id ×ₖ Hκ).comap Prod.fst measurable_fst

/-- Defining equality for `OptimalTransport.condYGivenXKernel`. -/
theorem condYGivenXKernel_def (Hκ : Kernel X Y) :
    condYGivenXKernel Hκ = (Kernel.id ×ₖ Hκ).comap Prod.fst measurable_fst :=
  rfl

/-- Evaluation of `OptimalTransport.condYGivenXKernel` at $(x, y)$ as a product measure
$\delta_x \otimes H_\kappa(x)$. -/
@[simp]
theorem condYGivenXKernel_apply (Hκ : Kernel X Y) [IsSFiniteKernel Hκ] (s : X × Y) :
    condYGivenXKernel Hκ s = (Measure.dirac s.1).prod (Hκ s.1) := by
  rw [condYGivenXKernel_def, Kernel.comap_apply, Kernel.prod_apply, Kernel.id_apply]

/-- `OptimalTransport.condYGivenXKernel` is a Markov kernel whenever $H_\kappa$ is a Markov
kernel. -/
instance instIsMarkovKernelCondYGivenXKernel (Hκ : Kernel X Y) [IsMarkovKernel Hκ] :
    IsMarkovKernel (condYGivenXKernel Hκ) := by
  rw [condYGivenXKernel_def]
  infer_instance

/-- For any Markov kernel $H_\kappa : X \leadsto Y$ and any reference measure $\mu_0$ on
$X \times Y$, `OptimalTransport.condYGivenXKernel` belongs to `OptimalTransport.condYGivenXFamily`
everywhere (hence $\mu_0$-almost everywhere). -/
theorem isKernelInFamily_condYGivenXKernel (Hκ : Kernel X Y) [IsMarkovKernel Hκ]
    (μ₀ : Measure (X × Y)) :
    IsKernelInFamily condYGivenXFamily μ₀ (condYGivenXKernel Hκ) := by
  refine ⟨inferInstance, .of_forall fun s ↦ ?_⟩
  refine ⟨⟨Hκ s.1, inferInstance⟩, ?_⟩
  simp

/-- Pushing forward a finite measure $\mu_0$ on $X \times Y$ by
`OptimalTransport.condYGivenXKernel` preserves its $X$-marginal $\mu_0.\mathrm{map}\,\mathrm{fst}$
and replaces its conditional distribution with $H_\kappa$:
$\pi_{H_\kappa}[\mu_0] = (\mu_0)_X \otimes_m H_\kappa$. -/
theorem kernelPushforward_condYGivenXKernel (Hκ : Kernel X Y) [IsMarkovKernel Hκ]
    (μ₀ : Measure (X × Y)) [IsFiniteMeasure μ₀] :
    kernelPushforward (condYGivenXKernel Hκ) μ₀ = (μ₀.map Prod.fst) ⊗ₘ Hκ := by
  rw [kernelPushforward_def, Measure.compProd_eq_comp_prod]
  ext A hA
  rw [Measure.bind_apply hA (condYGivenXKernel Hκ).aemeasurable,
    Measure.bind_apply hA (Kernel.id ×ₖ Hκ).aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hA) measurable_fst]
  refine lintegral_congr fun s ↦ ?_
  rw [condYGivenXKernel_def, Kernel.comap_apply]

end ForwardOperator

/-! ### Noise models and non-convexity / non-closedness witnesses -/

section NoiseModels

/-- Additive Gaussian noise $Y|X$-perturbation set at $s = (x, y) \in X \times \mathbb{R}^d$
for forward operator $H : X \to \mathbb{R}^d$ and covariance upper bound
$M_1 \in \mathbb{R}^{d \times d}$: all laws $\delta_x \otimes \mathcal{N}(Hx, \Sigma)$ with
$\Sigma \succ 0$ and $M_1 - \Sigma \succeq 0$. -/
def gaussianNoiseCondSet {X : Type*} [MeasurableSpace X] {d : ℕ}
    (H : X → EuclideanSpace ℝ (Fin d)) (M₁ : Matrix (Fin d) (Fin d) ℝ) :
    X × EuclideanSpace ℝ (Fin d) → Set (ProbabilityMeasure (X × EuclideanSpace ℝ (Fin d))) :=
  fun s ↦ {P : ProbabilityMeasure (X × EuclideanSpace ℝ (Fin d)) |
    ∃ cov : Matrix (Fin d) (Fin d) ℝ, cov.PosDef ∧ (M₁ - cov).PosSemidef ∧
      (P : Measure (X × EuclideanSpace ℝ (Fin d))) =
        (Measure.dirac s.1).prod (ProbabilityTheory.multivariateGaussian (H s.1) cov)}

/-- Defining equality for `OptimalTransport.gaussianNoiseCondSet`. -/
theorem gaussianNoiseCondSet_def {X : Type*} [MeasurableSpace X] {d : ℕ}
    (H : X → EuclideanSpace ℝ (Fin d)) (M₁ : Matrix (Fin d) (Fin d) ℝ)
    (s : X × EuclideanSpace ℝ (Fin d)) :
    gaussianNoiseCondSet H M₁ s =
      {P : ProbabilityMeasure (X × EuclideanSpace ℝ (Fin d)) |
        ∃ cov : Matrix (Fin d) (Fin d) ℝ, cov.PosDef ∧ (M₁ - cov).PosSemidef ∧
          (P : Measure (X × EuclideanSpace ℝ (Fin d))) =
            (Measure.dirac s.1).prod (ProbabilityTheory.multivariateGaussian (H s.1) cov)} :=
  rfl

/-- Membership characterization for `OptimalTransport.gaussianNoiseCondSet`. -/
@[simp]
theorem mem_gaussianNoiseCondSet_iff {X : Type*} [MeasurableSpace X] {d : ℕ}
    {H : X → EuclideanSpace ℝ (Fin d)} {M₁ : Matrix (Fin d) (Fin d) ℝ}
    {s : X × EuclideanSpace ℝ (Fin d)} {P : ProbabilityMeasure (X × EuclideanSpace ℝ (Fin d))} :
    P ∈ gaussianNoiseCondSet H M₁ s ↔
      ∃ cov : Matrix (Fin d) (Fin d) ℝ, cov.PosDef ∧ (M₁ - cov).PosSemidef ∧
        (P : Measure (X × EuclideanSpace ℝ (Fin d))) =
          (Measure.dirac s.1).prod (ProbabilityTheory.multivariateGaussian (H s.1) cov) :=
  Iff.rfl

/-- Every law in `OptimalTransport.gaussianNoiseCondSet` belongs to
`OptimalTransport.condYGivenXFamily`. -/
theorem gaussianNoiseCondSet_subset_condYGivenXFamily {X : Type*} [MeasurableSpace X] {d : ℕ}
    (H : X → EuclideanSpace ℝ (Fin d)) (M₁ : Matrix (Fin d) (Fin d) ℝ)
    (s : X × EuclideanSpace ℝ (Fin d)) :
    gaussianNoiseCondSet H M₁ s ⊆ condYGivenXFamily s := by
  rintro P ⟨cov, -, -, hP⟩
  exact ⟨⟨ProbabilityTheory.multivariateGaussian (H s.1) cov, inferInstance⟩, hP⟩

/-- For any law in `OptimalTransport.gaussianNoiseCondSet`, pushing its second marginal onto the
$i$-th coordinate yields a one-dimensional Gaussian law `ProbabilityTheory.gaussianReal`. -/
theorem gaussianNoiseCondSet_map_eval {X : Type*} [MeasurableSpace X] {d : ℕ}
    {H : X → EuclideanSpace ℝ (Fin d)} {M₁ : Matrix (Fin d) (Fin d) ℝ}
    {s : X × EuclideanSpace ℝ (Fin d)} {P : ProbabilityMeasure (X × EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ gaussianNoiseCondSet H M₁ s) (i : Fin d) :
    ∃ cov : Matrix (Fin d) (Fin d) ℝ, cov.PosDef ∧ (M₁ - cov).PosSemidef ∧
      ((P : Measure (X × EuclideanSpace ℝ (Fin d))).map (fun p ↦ p.2 i)) =
        ProbabilityTheory.gaussianReal (H s.1 i) (cov i i).toNNReal := by
  rcases hP with ⟨cov, hcov_pd, hcov_le, hP_eq⟩
  refine ⟨cov, hcov_pd, hcov_le, ?_⟩
  have heq : (fun p : X × EuclideanSpace ℝ (Fin d) ↦ p.2 i) =
      (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ∘ Prod.snd := rfl
  rw [heq, ← Measure.map_map (by fun_prop) measurable_snd, hP_eq, Measure.map_snd_prod]
  simp only [measure_univ, one_smul]
  exact (ProbabilityTheory.measurePreserving_eval_multivariateGaussian hcov_pd.posSemidef).map_eq

/-- For any dimension $d \ge 1$, forward map $H$, positive definite upper bound $M_1 \succ 0$, and
base point $s$, `OptimalTransport.gaussianNoiseCondSet` is not closed under
`ProbabilityMeasure.convexComb`. -/
theorem not_convex_gaussianNoiseCondSet {X : Type*} [MeasurableSpace X] {d : ℕ} [NeZero d]
    (H : X → EuclideanSpace ℝ (Fin d)) {M₁ : Matrix (Fin d) (Fin d) ℝ} (hM₁ : M₁.PosDef)
    (s : X × EuclideanSpace ℝ (Fin d)) :
    ¬ ∀ (a b : ℝ≥0∞) (hab : a + b = 1)
        (P Q : ProbabilityMeasure (X × EuclideanSpace ℝ (Fin d))),
        P ∈ gaussianNoiseCondSet H M₁ s → Q ∈ gaussianNoiseCondSet H M₁ s →
          ProbabilityMeasure.convexComb hab P Q ∈ gaussianNoiseCondSet H M₁ s := by
  intro hconv
  let S₁ : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) • M₁
  let S₂ : Matrix (Fin d) (Fin d) ℝ := M₁
  have hS₁_pd : S₁.PosDef := hM₁.smul (by norm_num)
  have hS₁_le : (M₁ - S₁).PosSemidef := by
    have hsub : M₁ - S₁ = (1 / 2 : ℝ) • M₁ := by
      ext i j
      simp [S₁]
      ring
    rw [hsub]
    exact hM₁.posSemidef.smul (by norm_num)
  have hS₂_le : (M₁ - S₂).PosSemidef := by
    simpa [S₂] using Matrix.PosSemidef.zero (n := Fin d) (R := ℝ)
  let P₁ : ProbabilityMeasure (X × EuclideanSpace ℝ (Fin d)) :=
    ⟨(Measure.dirac s.1).prod (ProbabilityTheory.multivariateGaussian (H s.1) S₁), inferInstance⟩
  let P₂ : ProbabilityMeasure (X × EuclideanSpace ℝ (Fin d)) :=
    ⟨(Measure.dirac s.1).prod (ProbabilityTheory.multivariateGaussian (H s.1) S₂), inferInstance⟩
  have hP₁ : P₁ ∈ gaussianNoiseCondSet H M₁ s := ⟨S₁, hS₁_pd, hS₁_le, rfl⟩
  have hP₂ : P₂ ∈ gaussianNoiseCondSet H M₁ s := ⟨S₂, hM₁, hS₂_le, rfl⟩
  have hab : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := ENNReal.add_halves 1
  obtain ⟨cov, hcov_pd, -, hQ_eq⟩ := hconv (1 / 2) (1 / 2) hab P₁ P₂ hP₁ hP₂
  have hmix : ProbabilityTheory.multivariateGaussian (H s.1) cov =
      (1 / 2 : ℝ≥0∞) • ProbabilityTheory.multivariateGaussian (H s.1) S₁ +
        (1 / 2 : ℝ≥0∞) • ProbabilityTheory.multivariateGaussian (H s.1) S₂ := by
    have h1 := congrArg (Measure.map Prod.snd) hQ_eq
    rw [ProbabilityMeasure.toMeasure_convexComb, Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable] at h1
    simpa [P₁, P₂] using h1.symm
  let t : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have ht_ne : t.ofLp ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [t] at this
  have hchar : ∀ w : EuclideanSpace ℝ (Fin d),
      charFun (ProbabilityTheory.multivariateGaussian (H s.1) cov) w =
        (1 / 2 : ℂ) * charFun (ProbabilityTheory.multivariateGaussian (H s.1) S₁) w +
          (1 / 2 : ℂ) * charFun (ProbabilityTheory.multivariateGaussian (H s.1) S₂) w := by
    intro w
    let g := BoundedContinuousFunction.innerProbChar w
    have hg₁ : Integrable g (ProbabilityTheory.multivariateGaussian (H s.1) S₁) := g.integrable _
    have hg₂ : Integrable g (ProbabilityTheory.multivariateGaussian (H s.1) S₂) := g.integrable _
    have hg₁' :
        Integrable g ((1 / 2 : ℝ≥0∞) • ProbabilityTheory.multivariateGaussian (H s.1) S₁) :=
      hg₁.smul_measure (by norm_num)
    have hg₂' :
        Integrable g ((1 / 2 : ℝ≥0∞) • ProbabilityTheory.multivariateGaussian (H s.1) S₂) :=
      hg₂.smul_measure (by norm_num)
    simp_rw [charFun_eq_integral_innerProbChar]
    change ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian (H s.1) cov) =
      (1 / 2 : ℂ) * ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian (H s.1) S₁) +
        (1 / 2 : ℂ) * ∫ v, g v ∂(ProbabilityTheory.multivariateGaussian (H s.1) S₂)
    rw [hmix, integral_add_measure hg₁' hg₂', integral_smul_measure, integral_smul_measure]
    simp [Complex.real_smul]
  have hchar_val : ∀ (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef)
      (w : EuclideanSpace ℝ (Fin d)),
      charFun (ProbabilityTheory.multivariateGaussian (H s.1) S) w =
        Complex.exp (⟪w, H s.1⟫ * Complex.I) *
          Complex.exp (-((w.ofLp ⬝ᵥ (S *ᵥ w.ofLp) : ℝ) / 2 : ℂ)) := by
    intro S hS w
    rw [ProbabilityTheory.charFun_multivariateGaussian hS, sub_eq_add_neg, Complex.exp_add]
  have hre : ∀ (w : EuclideanSpace ℝ (Fin d)),
      Real.exp (-(w.ofLp ⬝ᵥ (cov *ᵥ w.ofLp) / 2)) =
        (1 / 2 : ℝ) * Real.exp (-(w.ofLp ⬝ᵥ (S₁ *ᵥ w.ofLp) / 2)) +
          (1 / 2 : ℝ) * Real.exp (-(w.ofLp ⬝ᵥ (S₂ *ᵥ w.ofLp) / 2)) := by
    intro w
    have hw := hchar w
    rw [hchar_val cov hcov_pd.posSemidef w, hchar_val S₁ hS₁_pd.posSemidef w,
      hchar_val S₂ hM₁.posSemidef w] at hw
    have hw' : Complex.exp ((-(w.ofLp ⬝ᵥ (cov *ᵥ w.ofLp) / 2) : ℝ) : ℂ) =
        (1 / 2 : ℂ) * Complex.exp ((-(w.ofLp ⬝ᵥ (S₁ *ᵥ w.ofLp) / 2) : ℝ) : ℂ) +
          (1 / 2 : ℂ) * Complex.exp ((-(w.ofLp ⬝ᵥ (S₂ *ᵥ w.ofLp) / 2) : ℝ) : ℂ) := by
      apply mul_left_cancel₀ (Complex.exp_ne_zero ((⟪w, H s.1⟫ : ℂ) * Complex.I))
      simpa only [mul_add, mul_left_comm, Complex.ofReal_neg, Complex.ofReal_div,
        Complex.ofReal_ofNat] using hw
    have hre' := congrArg Complex.re hw'
    simpa [Complex.exp_re, Complex.add_re, Complex.mul_re] using hre'
  have h1_real := hre t
  have h2_real := hre ((2 : ℝ) • t)
  have hquad : ∀ S : Matrix (Fin d) (Fin d) ℝ,
      Real.exp (-(((2 : ℝ) • t).ofLp ⬝ᵥ (S *ᵥ ((2 : ℝ) • t).ofLp) / 2)) =
        (Real.exp (-(t.ofLp ⬝ᵥ (S *ᵥ t.ofLp) / 2))) ^ 4 := by
    intro S
    have hq : ((2 : ℝ) • t).ofLp ⬝ᵥ (S *ᵥ ((2 : ℝ) • t).ofLp) / 2 =
        4 * (t.ofLp ⬝ᵥ (S *ᵥ t.ofLp) / 2) := by
      rw [WithLp.ofLp_smul]
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [hq, ← mul_neg]
    exact Real.exp_nat_mul (-(t.ofLp ⬝ᵥ (S *ᵥ t.ofLp) / 2)) 4
  rw [hquad cov, hquad S₁, hquad S₂, h1_real] at h2_real
  set u₁ : ℝ := Real.exp (-(t.ofLp ⬝ᵥ (S₁ *ᵥ t.ofLp) / 2))
  set u₂ : ℝ := Real.exp (-(t.ofLp ⬝ᵥ (S₂ *ᵥ t.ofLp) / 2))
  have hpos : 0 < t.ofLp ⬝ᵥ (M₁ *ᵥ t.ofLp) := hM₁.dotProduct_mulVec_pos ht_ne
  have hne : u₁ ≠ u₂ := by
    intro hu
    have hex : -(t.ofLp ⬝ᵥ (S₁ *ᵥ t.ofLp) / 2) = -(t.ofLp ⬝ᵥ (S₂ *ᵥ t.ofLp) / 2) :=
      Real.exp_injective hu
    have hlin : t.ofLp ⬝ᵥ (S₁ *ᵥ t.ofLp) = t.ofLp ⬝ᵥ (S₂ *ᵥ t.ofLp) := by linarith
    have hhalf : t.ofLp ⬝ᵥ (S₁ *ᵥ t.ofLp) = (1 / 2 : ℝ) * (t.ofLp ⬝ᵥ (M₁ *ᵥ t.ofLp)) := by
      simp [S₁, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hhalf] at hlin
    linarith
  have hu₁ : 0 < u₁ := Real.exp_pos _
  have hu₂ : 0 < u₂ := Real.exp_pos _
  have hgap :
      ((1 / 2 : ℝ) * u₁ ^ 4 + (1 / 2 : ℝ) * u₂ ^ 4) -
        ((1 / 2 : ℝ) * u₁ + (1 / 2 : ℝ) * u₂) ^ 4 =
      (u₁ - u₂) ^ 2 * (7 * u₁ ^ 2 + 10 * u₁ * u₂ + 7 * u₂ ^ 2) / 16 := by ring
  have hsq : 0 < (u₁ - u₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hnum_pos : 0 < (u₁ - u₂) ^ 2 * (7 * u₁ ^ 2 + 10 * u₁ * u₂ + 7 * u₂ ^ 2) / 16 := by positivity
  linarith

/-- Convergence of shrinking-covariance additive Gaussian noise perturbations to the Dirac mass
$\delta_x \otimes \delta_{Hx}$. -/
theorem tendsto_gaussianNoise_diracProba {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {d : ℕ} (H : X → EuclideanSpace ℝ (Fin d))
    (M₁ : Matrix (Fin d) (Fin d) ℝ) (s : X × EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ (diracProba s.1).prod
        ((ProbabilityTheory.multivariateGaussian (H s.1)
          (((n + 1 : ℝ)⁻¹) • M₁)).toProbabilityMeasure))
      atTop (𝓝 ((diracProba s.1).prod (diracProba (H s.1)))) := by
  have h_marg :
      Tendsto (fun n : ℕ ↦
          (ProbabilityTheory.multivariateGaussian (H s.1)
            (((n + 1 : ℝ)⁻¹) • M₁)).toProbabilityMeasure)
        atTop (𝓝 (diracProba (H s.1))) := by
    by_cases hM : M₁.PosSemidef
    · rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
      intro t
      have hchar_dirac : charFun (diracProba (H s.1) : Measure (EuclideanSpace ℝ (Fin d))) t =
          Complex.exp (⟪t, H s.1⟫ * Complex.I) := by
        simp [diracProba, charFun_dirac, real_inner_comm]
      rw [hchar_dirac]
      have hchar_seq : ∀ n : ℕ,
          charFun (ProbabilityTheory.multivariateGaussian (H s.1) (((n + 1 : ℝ)⁻¹) • M₁)) t =
            Complex.exp (⟪t, H s.1⟫ * Complex.I -
              (((n + 1 : ℝ)⁻¹ : ℂ) * ((t.ofLp ⬝ᵥ (M₁ *ᵥ t.ofLp) : ℝ) : ℂ) / 2)) := by
        intro n
        have hMn : (((n + 1 : ℝ)⁻¹) • M₁).PosSemidef := hM.smul (by positivity)
        rw [ProbabilityTheory.charFun_multivariateGaussian hMn]
        congr 2
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        push_cast
        rfl
      simp_rw [Measure.coe_toProbabilityMeasure, hchar_seq]
      have h_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h_arg :
          Tendsto (fun n : ℕ ↦
              (⟪t, H s.1⟫ : ℂ) * Complex.I -
                (((n + 1 : ℝ)⁻¹ : ℂ) * ((t.ofLp ⬝ᵥ (M₁ *ᵥ t.ofLp) : ℝ) : ℂ) / 2))
            atTop (𝓝 ((⟪t, H s.1⟫ : ℂ) * Complex.I)) := by
        have h_inv_c : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
          simpa [Function.comp_def, Complex.ofReal_inv] using
            (Complex.continuous_ofReal.continuousAt.tendsto).comp h_inv
        have h_sub := (tendsto_const_nhds (x := (⟪t, H s.1⟫ : ℂ) * Complex.I)).sub
          ((h_inv_c.mul_const ((t.ofLp ⬝ᵥ (M₁ *ᵥ t.ofLp) : ℝ) : ℂ)).div_const 2)
        simpa using h_sub
      exact (Complex.continuous_exp.continuousAt.tendsto).comp h_arg
    · have hnot : ∀ n : ℕ, ¬ (((n + 1 : ℝ)⁻¹) • M₁).PosSemidef := by
        intro n hm
        apply hM
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have : M₁ = ((n : ℝ) + 1) • (((n + 1 : ℝ)⁻¹) • M₁) := by
          rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        rw [this]
        exact hm.smul hpos.le
      have hconst : ∀ n : ℕ,
          (ProbabilityTheory.multivariateGaussian (H s.1)
            (((n + 1 : ℝ)⁻¹) • M₁)).toProbabilityMeasure = diracProba (H s.1) := by
        intro n
        apply ProbabilityMeasure.toMeasure_injective
        simp [ProbabilityTheory.multivariateGaussian_of_not_posSemidef _ (hnot n), diracProba]
      simp_rw [hconst]
      exact tendsto_const_nhds
  exact ((continuous_diracProba_prod_left s.1).continuousAt.tendsto).comp h_marg

/-- For any dimension $d \ge 1$, forward map $H$, positive definite upper bound $M_1 \succ 0$, and
base point $s$, `OptimalTransport.gaussianNoiseCondSet` is not weakly* closed. -/
theorem not_isClosed_gaussianNoiseCondSet {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {d : ℕ} [NeZero d] (H : X → EuclideanSpace ℝ (Fin d))
    {M₁ : Matrix (Fin d) (Fin d) ℝ} (hM₁ : M₁.PosDef) (s : X × EuclideanSpace ℝ (Fin d)) :
    ¬ IsClosed (gaussianNoiseCondSet H M₁ s) := by
  intro hclosed
  let seq : ℕ → ProbabilityMeasure (X × EuclideanSpace ℝ (Fin d)) := fun n ↦
    (diracProba s.1).prod
      ((ProbabilityTheory.multivariateGaussian (H s.1)
        (((n + 1 : ℝ)⁻¹) • M₁)).toProbabilityMeasure)
  have hmem : ∀ n, seq n ∈ gaussianNoiseCondSet H M₁ s := by
    intro n
    have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    have hle1 : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨((n + 1 : ℝ)⁻¹) • M₁, hM₁.smul hpos, ?_, ?_⟩
    · have hsub : M₁ - ((n + 1 : ℝ)⁻¹) • M₁ = (1 - (n + 1 : ℝ)⁻¹) • M₁ := by
        ext i j
        simp [sub_mul]
      rw [hsub]
      exact hM₁.posSemidef.smul (sub_nonneg.mpr hle1)
    · rw [ProbabilityMeasure.toMeasure_prod]
      rfl
  have hlim : (diracProba s.1).prod (diracProba (H s.1)) ∈ gaussianNoiseCondSet H M₁ s :=
    hclosed.mem_of_tendsto (tendsto_gaussianNoise_diracProba H M₁ s) (.of_forall hmem)
  rcases hlim with ⟨cov, hcov_pd, -, h_eq⟩
  have hsnd : Measure.dirac (H s.1) = ProbabilityTheory.multivariateGaussian (H s.1) cov := by
    have := congrArg (Measure.map Prod.snd) h_eq
    rw [ProbabilityMeasure.toMeasure_prod] at this
    simpa [diracProba] using this
  let t : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have ht_ne : t.ofLp ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [t] at this
  have hchar := congrArg (fun μ ↦ ‖charFun μ t‖) hsnd
  rw [charFun_dirac, ProbabilityTheory.charFun_multivariateGaussian hcov_pd.posSemidef] at hchar
  have hre_dir : ‖Complex.exp (⟪H s.1, t⟫ * Complex.I)‖ = 1 := by rw [Complex.norm_exp]; simp
  have hre_g :
      ‖Complex.exp (⟪t, H s.1⟫ * Complex.I -
          (((t.ofLp ⬝ᵥ (cov *ᵥ t.ofLp) : ℝ) : ℂ) / 2))‖ =
        Real.exp (-(t.ofLp ⬝ᵥ (cov *ᵥ t.ofLp) / 2)) := by
    rw [Complex.norm_exp]; simp [sub_eq_add_neg]
  rw [hre_dir, hre_g] at hchar
  have hpos : 0 < t.ofLp ⬝ᵥ (cov *ᵥ t.ofLp) := hcov_pd.dotProduct_mulVec_pos ht_ne
  have hlt : Real.exp (-(t.ofLp ⬝ᵥ (cov *ᵥ t.ofLp) / 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- Rescaled Poisson distribution $\frac{1}{I_0}\mathrm{Pois}(I_0 r)$ on $\mathbb{R}$, defined as
the pushforward of `ProbabilityTheory.poissonMeasure (I₀ * r)` along $n \mapsto I_0^{-1} n$. -/
def rescaledPoissonMeasure (I₀ r : ℝ≥0) : Measure ℝ :=
  (ProbabilityTheory.poissonMeasure (I₀ * r)).map (fun n : ℕ ↦ (I₀ : ℝ)⁻¹ * (n : ℝ))

/-- Defining equality for `OptimalTransport.rescaledPoissonMeasure`. -/
theorem rescaledPoissonMeasure_def (I₀ r : ℝ≥0) :
    rescaledPoissonMeasure I₀ r =
      (ProbabilityTheory.poissonMeasure (I₀ * r)).map (fun n : ℕ ↦ (I₀ : ℝ)⁻¹ * (n : ℝ)) :=
  rfl

/-- `OptimalTransport.rescaledPoissonMeasure` is a probability measure. -/
instance isProbabilityMeasure_rescaledPoissonMeasure (I₀ r : ℝ≥0) :
    IsProbabilityMeasure (rescaledPoissonMeasure I₀ r) := by
  rw [rescaledPoissonMeasure_def]
  infer_instance

/-- Poisson noise $Y|X$-perturbation set at $s = (x, y) \in X \times \mathbb{R}$ for nonnegative
forward operator $H : X \to \mathbb{R}_{\ge 0}$ and photon-count bound
$M_2 \in \mathbb{R}_{\ge 0}$: all laws $\delta_x \otimes \frac{1}{I_0}\mathrm{Pois}(I_0 H x)$
with $0 < I_0 \le M_2$. -/
def poissonNoiseCondSet {X : Type*} [MeasurableSpace X] (H : X → ℝ≥0) (M₂ : ℝ≥0) :
    X × ℝ → Set (ProbabilityMeasure (X × ℝ)) :=
  fun s ↦ {P : ProbabilityMeasure (X × ℝ) | ∃ I₀ : ℝ≥0, 0 < I₀ ∧ I₀ ≤ M₂ ∧
    (P : Measure (X × ℝ)) = (Measure.dirac s.1).prod (rescaledPoissonMeasure I₀ (H s.1))}

/-- Defining equality for `OptimalTransport.poissonNoiseCondSet`. -/
theorem poissonNoiseCondSet_def {X : Type*} [MeasurableSpace X] (H : X → ℝ≥0) (M₂ : ℝ≥0)
    (s : X × ℝ) :
    poissonNoiseCondSet H M₂ s =
      {P : ProbabilityMeasure (X × ℝ) | ∃ I₀ : ℝ≥0, 0 < I₀ ∧ I₀ ≤ M₂ ∧
        (P : Measure (X × ℝ)) = (Measure.dirac s.1).prod (rescaledPoissonMeasure I₀ (H s.1))} :=
  rfl

/-- Membership characterization for `OptimalTransport.poissonNoiseCondSet`. -/
@[simp]
theorem mem_poissonNoiseCondSet_iff {X : Type*} [MeasurableSpace X] {H : X → ℝ≥0} {M₂ : ℝ≥0}
    {s : X × ℝ} {P : ProbabilityMeasure (X × ℝ)} :
    P ∈ poissonNoiseCondSet H M₂ s ↔
      ∃ I₀ : ℝ≥0, 0 < I₀ ∧ I₀ ≤ M₂ ∧
        (P : Measure (X × ℝ)) = (Measure.dirac s.1).prod (rescaledPoissonMeasure I₀ (H s.1)) :=
  Iff.rfl

/-- Every law in `OptimalTransport.poissonNoiseCondSet` belongs to
`OptimalTransport.condYGivenXFamily`. -/
theorem poissonNoiseCondSet_subset_condYGivenXFamily {X : Type*} [MeasurableSpace X] (H : X → ℝ≥0)
    (M₂ : ℝ≥0) (s : X × ℝ) :
    poissonNoiseCondSet H M₂ s ⊆ condYGivenXFamily s := by
  rintro P ⟨I₀, -, -, hP⟩
  exact ⟨⟨rescaledPoissonMeasure I₀ (H s.1), inferInstance⟩, hP⟩

private theorem rescaledPoissonMeasure_singleton_pos {I₀ r : ℝ≥0} (hI₀ : 0 < I₀) (hr : 0 < r)
    (n : ℕ) :
    0 < rescaledPoissonMeasure I₀ r {(I₀ : ℝ)⁻¹ * (n : ℝ)} := by
  rw [rescaledPoissonMeasure_def, Measure.map_apply .of_discrete (measurableSet_singleton _)]
  have hsub : ({n} : Set ℕ) ⊆ (fun k : ℕ ↦ (I₀ : ℝ)⁻¹ * (k : ℝ)) ⁻¹' {(I₀ : ℝ)⁻¹ * (n : ℝ)} := by
    simp
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  have hmul_pos : 0 < I₀ * r := mul_pos hI₀ hr
  rw [ProbabilityTheory.poissonMeasure_singleton]
  exact ENNReal.ofReal_pos.mpr (by positivity)

private theorem exists_nat_of_rescaledPoissonMeasure_singleton_pos {I₀ r : ℝ≥0} {y : ℝ}
    (hy : 0 < rescaledPoissonMeasure I₀ r {y}) :
    ∃ n : ℕ, (I₀ : ℝ)⁻¹ * (n : ℝ) = y := by
  rw [rescaledPoissonMeasure_def, Measure.map_apply .of_discrete (measurableSet_singleton _)] at hy
  by_contra! hne
  have hemp : (fun k : ℕ ↦ (I₀ : ℝ)⁻¹ * (k : ℝ)) ⁻¹' {y} = ∅ := by
    ext k
    simp [hne k]
  rw [hemp, measure_empty] at hy
  exact lt_irrefl _ hy

private theorem inv_le_of_rescaledPoisson_atom {I₀ I₁ r : ℝ≥0} (hI₁ : 0 < I₁)
    (h_atom : 0 < rescaledPoissonMeasure I₀ r {(I₁ : ℝ)⁻¹}) :
    (I₀ : ℝ)⁻¹ ≤ (I₁ : ℝ)⁻¹ := by
  obtain ⟨k, hk⟩ := exists_nat_of_rescaledPoissonMeasure_singleton_pos h_atom
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · exfalso
      simp only [Nat.cast_zero, mul_zero] at hk
      exact (inv_pos.mpr (show (0 : ℝ) < I₁ from hI₁)).ne' hk.symm
    · exact hk'
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  calc (I₀ : ℝ)⁻¹ = (I₀ : ℝ)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (I₀ : ℝ)⁻¹ * (k : ℝ) := mul_le_mul_of_nonneg_left hk_ge (by positivity)
    _ = (I₁ : ℝ)⁻¹ := hk

/-- For any positive photon-count bound $M_2 > 0$ and base point $s$ with $H(s.1) > 0$,
`OptimalTransport.poissonNoiseCondSet` is not closed under `ProbabilityMeasure.convexComb`. -/
theorem not_convex_poissonNoiseCondSet {X : Type*} [MeasurableSpace X] (H : X → ℝ≥0) {M₂ : ℝ≥0}
    (hM₂ : 0 < M₂) (s : X × ℝ) (hHs : 0 < H s.1) :
    ¬ ∀ (a b : ℝ≥0∞) (hab : a + b = 1)
        (P Q : ProbabilityMeasure (X × ℝ)),
        P ∈ poissonNoiseCondSet H M₂ s → Q ∈ poissonNoiseCondSet H M₂ s →
          ProbabilityMeasure.convexComb hab P Q ∈ poissonNoiseCondSet H M₂ s := by
  intro hconv
  let I₁ : ℝ≥0 := M₂
  let I₂ : ℝ≥0 := (2 / 3 : ℝ≥0) * M₂
  have hI₁_pos : 0 < I₁ := hM₂
  have hI₂_pos : 0 < I₂ := mul_pos (by norm_num) hM₂
  have hI₂_le : I₂ ≤ M₂ := by
    calc (2 / 3 : ℝ≥0) * M₂ ≤ 1 * M₂ :=
        mul_le_mul_of_nonneg_right (by rw [← NNReal.coe_le_coe]; norm_num) zero_le
      _ = M₂ := one_mul M₂
  let P₁ : ProbabilityMeasure (X × ℝ) :=
    ⟨(Measure.dirac s.1).prod (rescaledPoissonMeasure I₁ (H s.1)), inferInstance⟩
  let P₂ : ProbabilityMeasure (X × ℝ) :=
    ⟨(Measure.dirac s.1).prod (rescaledPoissonMeasure I₂ (H s.1)), inferInstance⟩
  have hP₁ : P₁ ∈ poissonNoiseCondSet H M₂ s := ⟨I₁, hI₁_pos, le_rfl, rfl⟩
  have hP₂ : P₂ ∈ poissonNoiseCondSet H M₂ s := ⟨I₂, hI₂_pos, hI₂_le, rfl⟩
  have hab : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := ENNReal.add_halves 1
  obtain ⟨I₀, hI₀_pos, -, hQ_eq⟩ := hconv (1 / 2) (1 / 2) hab P₁ P₂ hP₁ hP₂
  have hmix : rescaledPoissonMeasure I₀ (H s.1) =
      (1 / 2 : ℝ≥0∞) • rescaledPoissonMeasure I₁ (H s.1) +
        (1 / 2 : ℝ≥0∞) • rescaledPoissonMeasure I₂ (H s.1) := by
    have h1 := congrArg (Measure.map Prod.snd) hQ_eq
    rw [ProbabilityMeasure.toMeasure_convexComb, Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable] at h1
    simpa [P₁, P₂] using h1.symm
  have hhalf_pos : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
  have h_atom₁ : 0 < rescaledPoissonMeasure I₀ (H s.1) {(I₁ : ℝ)⁻¹} := by
    rw [hmix, add_apply, smul_apply, smul_eq_mul]
    have hpos1 : 0 < rescaledPoissonMeasure I₁ (H s.1) {(I₁ : ℝ)⁻¹} := by
      simpa using rescaledPoissonMeasure_singleton_pos hI₁_pos hHs 1
    exact lt_of_lt_of_le (ENNReal.mul_pos hhalf_pos.ne' hpos1.ne') le_self_add
  have hI₀_inv_le : (I₀ : ℝ)⁻¹ ≤ (I₁ : ℝ)⁻¹ :=
    inv_le_of_rescaledPoisson_atom hI₁_pos h_atom₁
  have h_atom₀ : 0 < rescaledPoissonMeasure I₀ (H s.1) {(I₀ : ℝ)⁻¹} := by
    simpa using rescaledPoissonMeasure_singleton_pos hI₀_pos hHs 1
  rw [hmix, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at h_atom₀
  have hI₀_eq_I₁ : I₀ = I₁ := by
    rcases lt_or_ge 0 ((1 / 2 : ℝ≥0∞) * rescaledPoissonMeasure I₁ (H s.1) {(I₀ : ℝ)⁻¹}) with
        h1 | h1
    · have hpos' : 0 < rescaledPoissonMeasure I₁ (H s.1) {(I₀ : ℝ)⁻¹} :=
        pos_of_mul_pos_right h1 (by positivity)
      have h_ge : (I₁ : ℝ)⁻¹ ≤ (I₀ : ℝ)⁻¹ := inv_le_of_rescaledPoisson_atom hI₀_pos hpos'
      exact NNReal.coe_injective (inv_injective (le_antisymm hI₀_inv_le h_ge))
    · have hzero1 : (1 / 2 : ℝ≥0∞) * rescaledPoissonMeasure I₁ (H s.1) {(I₀ : ℝ)⁻¹} = 0 :=
        le_zero_iff.mp h1
      rw [hzero1, zero_add] at h_atom₀
      have hpos' : 0 < rescaledPoissonMeasure I₂ (H s.1) {(I₀ : ℝ)⁻¹} :=
        pos_of_mul_pos_right h_atom₀ (by positivity)
      have h_ge : (I₂ : ℝ)⁻¹ ≤ (I₀ : ℝ)⁻¹ := inv_le_of_rescaledPoisson_atom hI₀_pos hpos'
      have hI₂_gt : (I₁ : ℝ)⁻¹ < (I₂ : ℝ)⁻¹ := by
        have hlt : (I₂ : ℝ) < (I₁ : ℝ) := by
          have : (2 / 3 : ℝ) * M₂ < M₂ := by linarith [show (0 : ℝ) < M₂ from hM₂]
          exact_mod_cast this
        exact inv_strictAnti₀ hI₂_pos hlt
      exact absurd (hI₂_gt.trans_le h_ge) (not_lt.mpr hI₀_inv_le)
  have h_atom₂ : 0 < rescaledPoissonMeasure I₀ (H s.1) {(I₂ : ℝ)⁻¹} := by
    rw [hmix, add_apply, smul_apply, smul_eq_mul, add_comm]
    have hpos2 : 0 < rescaledPoissonMeasure I₂ (H s.1) {(I₂ : ℝ)⁻¹} := by
      simpa using rescaledPoissonMeasure_singleton_pos hI₂_pos hHs 1
    exact lt_of_lt_of_le (ENNReal.mul_pos hhalf_pos.ne' hpos2.ne') le_self_add
  rw [hI₀_eq_I₁] at h_atom₂
  obtain ⟨n, hn⟩ := exists_nat_of_rescaledPoissonMeasure_singleton_pos h_atom₂
  have hM₂_ne : (M₂ : ℝ) ≠ 0 := (show (0 : ℝ) < M₂ from hM₂).ne'
  have hI₂_coe : (I₂ : ℝ) = (2 / 3 : ℝ) * (M₂ : ℝ) := by simp [I₂]
  rw [hI₂_coe] at hn
  have hnat_real : (n : ℝ) = 3 / 2 := by
    have hn' : (M₂ : ℝ)⁻¹ * (n : ℝ) = (M₂ : ℝ)⁻¹ * (3 / 2 : ℝ) := by
      calc (M₂ : ℝ)⁻¹ * (n : ℝ) = (I₁ : ℝ)⁻¹ * (n : ℝ) := rfl
        _ = ((2 / 3 : ℝ) * (M₂ : ℝ))⁻¹ := hn
        _ = (M₂ : ℝ)⁻¹ * (3 / 2 : ℝ) := by ring
    exact mul_left_cancel₀ (inv_ne_zero hM₂_ne) hn'
  have htwo_n : 2 * n = 3 := by
    have : ((2 * n : ℕ) : ℝ) = (3 : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  omega

/-- Convergence of shrinking-rate rescaled Poisson measures $\frac{1}{I_n}\mathrm{Pois}(I_n r)$
with $I_n = M_2 / (n + 1) \to 0^+$ to the Dirac mass $\delta_0$ in `ProbabilityMeasure ℝ`. -/
theorem tendsto_rescaledPoisson_diracProba {r M₂ : ℝ≥0} (hM₂ : 0 < M₂) :
    Tendsto (fun n : ℕ ↦ (rescaledPoissonMeasure (M₂ / (n + 1 : ℝ≥0)) r).toProbabilityMeasure)
      atTop (𝓝 (diracProba (0 : ℝ))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have h_zero : ∀ n : ℕ,
      rescaledPoissonMeasure (M₂ / (n + 1 : ℝ≥0)) r {(0 : ℝ)} =
        ENNReal.ofReal (Real.exp (-((M₂ / (n + 1 : ℝ≥0) * r : ℝ≥0) : ℝ))) := by
    intro n
    have hIn_pos : 0 < M₂ / (n + 1 : ℝ≥0) := div_pos hM₂ (by positivity)
    rw [rescaledPoissonMeasure_def, Measure.map_apply .of_discrete (measurableSet_singleton _)]
    have hpre :
        (fun k : ℕ ↦ ((M₂ / (n + 1 : ℝ≥0) : ℝ≥0) : ℝ)⁻¹ * (k : ℝ)) ⁻¹' {(0 : ℝ)} = {0} := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff, mul_eq_zero, inv_eq_zero,
        NNReal.coe_eq_zero, Nat.cast_eq_zero]
      exact ⟨fun h ↦ h.resolve_left hIn_pos.ne', fun h ↦ Or.inr h⟩
    rw [hpre, ProbabilityTheory.poissonMeasure_singleton]
    simp
  have h_bound : ∀ n : ℕ,
      ‖∫ y, f y ∂rescaledPoissonMeasure (M₂ / (n + 1 : ℝ≥0)) r -
          ∫ y, f y ∂(diracProba (0 : ℝ) : Measure ℝ)‖ ≤
        (2 * ‖f‖) * (1 - Real.exp (-((M₂ / (n + 1 : ℝ≥0) * r : ℝ≥0) : ℝ))) := by
    intro n
    let μ := rescaledPoissonMeasure (M₂ / (n + 1 : ℝ≥0)) r
    have hint_f : Integrable f μ := f.integrable _
    have hint_const : Integrable (fun _ : ℝ ↦ f 0) μ := integrable_const _
    have hsub :
        ∫ y, f y ∂μ - ∫ y, f y ∂(diracProba (0 : ℝ) : Measure ℝ) = ∫ y, (f y - f 0) ∂μ := by
      calc ∫ y, f y ∂μ - ∫ y, f y ∂(diracProba (0 : ℝ) : Measure ℝ)
        _ = ∫ y, f y ∂μ - ∫ _, f 0 ∂μ := by simp [diracProba]
        _ = ∫ y, (f y - f 0) ∂μ := (integral_sub hint_f hint_const).symm
    rw [hsub]
    let g : ℝ → ℝ := Set.indicator ({(0 : ℝ)}ᶜ) (fun _ ↦ 2 * ‖f‖)
    have hg_int : Integrable g μ :=
      (integrable_const _).indicator (measurableSet_singleton (0 : ℝ)).compl
    calc ‖∫ y, (f y - f 0) ∂μ‖
      _ ≤ ∫ y, ‖f y - f 0‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, g y ∂μ := by
        refine integral_mono (hint_f.sub hint_const).norm hg_int fun y ↦ ?_
        by_cases hy : y = 0
        · subst hy
          simp [g]
        · have hyc : y ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := Set.mem_compl_singleton_iff.mpr hy
          rw [show g y = 2 * ‖f‖ from Set.indicator_of_mem hyc _]
          exact (norm_sub_le _ _).trans (by
            linarith [f.norm_coe_le_norm y, f.norm_coe_le_norm 0])
      _ = μ.real {(0 : ℝ)}ᶜ * (2 * ‖f‖) := by
        simp [g, integral_indicator (measurableSet_singleton (0 : ℝ)).compl, smul_eq_mul]
      _ = (2 * ‖f‖) * (1 - Real.exp (-((M₂ / (n + 1 : ℝ≥0) * r : ℝ≥0) : ℝ))) := by
        rw [mul_comm, measureReal_compl (measurableSet_singleton (0 : ℝ)), probReal_univ,
          measureReal_def, h_zero n, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have h_rate : Tendsto (fun n : ℕ ↦ ((M₂ / (n + 1 : ℝ≥0) * r : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    have h_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmul := (h_inv.const_mul (M₂ : ℝ)).mul_const (r : ℝ)
    simpa [div_eq_mul_inv, mul_assoc] using hmul
  have h_rhs :
      Tendsto (fun n : ℕ ↦
          (2 * ‖f‖) * (1 - Real.exp (-((M₂ / (n + 1 : ℝ≥0) * r : ℝ≥0) : ℝ))))
        atTop (𝓝 0) := by
    have hexp :
        Tendsto (fun n : ℕ ↦ Real.exp (-((M₂ / (n + 1 : ℝ≥0) * r : ℝ≥0) : ℝ)))
          atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        ((Real.continuous_exp.comp continuous_neg).tendsto 0).comp h_rate
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul (2 * ‖f‖))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) h_bound h_rhs

/-- For any positive photon-count bound $M_2 > 0$ and base point $s$ with $H(s.1) > 0$,
`OptimalTransport.poissonNoiseCondSet` is not weakly* closed. -/
theorem not_isClosed_poissonNoiseCondSet {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (H : X → ℝ≥0) {M₂ : ℝ≥0} (hM₂ : 0 < M₂) (s : X × ℝ)
    (hHs : 0 < H s.1) :
    ¬ IsClosed (poissonNoiseCondSet H M₂ s) := by
  intro hclosed
  let seq : ℕ → ProbabilityMeasure (X × ℝ) := fun n ↦
    (diracProba s.1).prod
      ((rescaledPoissonMeasure (M₂ / (n + 1 : ℝ≥0)) (H s.1)).toProbabilityMeasure)
  have hmem : ∀ n, seq n ∈ poissonNoiseCondSet H M₂ s := by
    intro n
    have hIn_pos : 0 < M₂ / (n + 1 : ℝ≥0) := div_pos hM₂ (by positivity)
    have hIn_le : M₂ / (n + 1 : ℝ≥0) ≤ M₂ :=
      div_le_self zero_le (by norm_cast; omega)
    refine ⟨M₂ / (n + 1 : ℝ≥0), hIn_pos, hIn_le, ?_⟩
    rw [ProbabilityMeasure.toMeasure_prod]
    rfl
  have htend : Tendsto seq atTop (𝓝 ((diracProba s.1).prod (diracProba (0 : ℝ)))) :=
    ((continuous_diracProba_prod_left s.1).continuousAt.tendsto).comp
      (tendsto_rescaledPoisson_diracProba hM₂)
  have hlim : (diracProba s.1).prod (diracProba (0 : ℝ)) ∈ poissonNoiseCondSet H M₂ s :=
    hclosed.mem_of_tendsto htend (.of_forall hmem)
  rcases hlim with ⟨I₀, hI₀_pos, -, h_eq⟩
  have hsnd : Measure.dirac (0 : ℝ) = rescaledPoissonMeasure I₀ (H s.1) := by
    have := congrArg (Measure.map Prod.snd) h_eq
    rw [ProbabilityMeasure.toMeasure_prod] at this
    simpa [diracProba] using this
  have h_at_one : (0 : ℝ≥0∞) < rescaledPoissonMeasure I₀ (H s.1) {(I₀ : ℝ)⁻¹} := by
    simpa using rescaledPoissonMeasure_singleton_pos hI₀_pos hHs 1
  rw [← hsnd, Measure.dirac_apply' _ (measurableSet_singleton _)] at h_at_one
  have hne : (0 : ℝ) ≠ (I₀ : ℝ)⁻¹ := (inv_pos.mpr (show (0 : ℝ) < I₀ from hI₀_pos)).ne
  simp [hne] at h_at_one

end NoiseModels

end OptimalTransport

end Papers.arxiv_2606_30230
