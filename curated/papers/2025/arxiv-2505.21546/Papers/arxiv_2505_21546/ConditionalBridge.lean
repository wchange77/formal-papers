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

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2505_21546.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Conditional Expectation Identity and Kernel Integral Operator Bridge (`arXiv:2505.21546v1`)

Formalizes the foundational probabilistic and operator-theoretic identities of Section 1 and
Section 2 of Chakroborty and Das (2025):
- Trivial extensions `trivExt` (`\tilde{\phi}(x, y) := \phi(x)`) and `kernelTrivExt`
  (`\tilde{p}(x_0, x, y) := p(x_0, x)`).
- Kernel integral operators `kernelIntegralOp` (`K^\nu \phi`), continuity on compact spaces
  (`main.tex:218, 386`), weighted empirical Dirac measures (`main.tex:337–341`), and
  Markov-extended operators `markovExtendedOp` (`\tilde{\mathbb{P}}^\mu g`).
- Fiberwise conditional expectation identity `fiberIntegral_noisyImage_ae` and its Mathlib
  `MeasureTheory.condExp` formulation `condExp_noisyImage_ae` (`eqn:scheme:1`).
- Pairing identity `integral_trivExt_mul_noisyImage` (`eqn:odo89`) and kernel integral operator
  bridge `markovExtendedOp_noisyImage_eq` (`eqn:scheme:2`).
- Empirical sampling formulas `markovExtendedOp_empirical` and
  `markovExtendedOp_empirical_samples` for finite pixel-noise clouds (`eqn:def:noisy_img`).

## Source correspondence

From `main.tex` (`arXiv:2505.21546v1`):
- `main.tex:166–168`: `fiberIntegral_noisyImage_ae`,
  `condExp_noisyImage_ae`.
- `main.tex:218, 386–390`: `kernelIntegralOp`,
  `continuous_kernelIntegralOp`.
- `main.tex:254–264`: `trivExt`, `integral_trivExt_mul_noisyImage`.
- `main.tex:268–278`: `kernelTrivExt`, `markovExtendedOp`,
  `markovExtendedOp_noisyImage_eq`.
- `main.tex:337–341, 400`: `weightedDiracMeasure`, `ae_eq_weightedDiracMeasure_iff`,
  `range_kernelIntegralOp_weightedDiracMeasure`, `isProbabilityMeasure_empiricalMeasure`,
  `markovExtendedOp_empirical`, `markovExtendedOp_empirical_samples`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_21546

/-! ### Trivial Extensions (`main.tex:254, 268`) -/

/-- Trivial extension `\tilde{\phi}(x, y) := \phi(x)` of a spatial function to `X × ℝ`
(`main.tex:254`). -/
def trivExt {X : Type*} (φ : X → ℝ) : X × ℝ → ℝ :=
  fun p ↦ φ p.1

/-- Definitional unfolding of `trivExt`. -/
theorem trivExt_def {X : Type*} (φ : X → ℝ) :
    trivExt φ = fun p ↦ φ p.1 := by
  rfl

/-- Pointwise evaluation of `trivExt`. -/
@[simp, grind =]
theorem trivExt_apply {X : Type*} (φ : X → ℝ) (x : X) (y : ℝ) :
    trivExt φ (x, y) = φ x := by
  rfl

/-- Continuity of `trivExt φ` when `φ` is continuous. -/
theorem continuous_trivExt {X : Type*} [TopologicalSpace X] {φ : X → ℝ}
    (hφ : Continuous φ) : Continuous (trivExt φ) :=
  hφ.comp continuous_fst

/-- Measurability of `trivExt φ` when `φ` is measurable. -/
theorem measurable_trivExt {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : Measurable φ) : Measurable (trivExt φ) :=
  hφ.comp measurable_fst

/-- Trivial extension `\tilde{p}(x₀, (x, y)) := p(x₀, x)` of a spatial kernel to `X × (X × ℝ)`
(`main.tex:268`). -/
def kernelTrivExt {X : Type*} (p : X → X → ℝ) : X → X × ℝ → ℝ :=
  fun x₀ q ↦ p x₀ q.1

/-- Definitional unfolding of `kernelTrivExt`. -/
theorem kernelTrivExt_def {X : Type*} (p : X → X → ℝ) :
    kernelTrivExt p = fun x₀ q ↦ p x₀ q.1 := by
  rfl

/-- Pointwise evaluation of `kernelTrivExt`. -/
@[simp, grind =]
theorem kernelTrivExt_apply {X : Type*} (p : X → X → ℝ) (x₀ x : X) (y : ℝ) :
    kernelTrivExt p x₀ (x, y) = p x₀ x := by
  rfl

/-- Each section `kernelTrivExt p x₀` is the trivial extension of `p x₀` (`main.tex:270`). -/
theorem kernelTrivExt_section_eq_trivExt {X : Type*} (p : X → X → ℝ) (x₀ : X) :
    kernelTrivExt p x₀ = trivExt (p x₀) := by
  rfl

/-- Continuity of each section `kernelTrivExt p x₀` when `p` is jointly continuous. -/
theorem continuous_kernelTrivExt_section {X : Type*} [TopologicalSpace X] {p : X → X → ℝ}
    (hp : Continuous (Function.uncurry p)) (x₀ : X) :
    Continuous (kernelTrivExt p x₀) :=
  (hp.comp (continuous_const.prodMk continuous_id)).comp continuous_fst

/-- Measurability of each section `kernelTrivExt p x₀` when `p` is jointly measurable. -/
theorem measurable_kernelTrivExt_section {X : Type*} [MeasurableSpace X] {p : X → X → ℝ}
    (hp : Measurable (Function.uncurry p)) (x₀ : X) :
    Measurable (kernelTrivExt p x₀) :=
  (hp.comp (measurable_const.prodMk measurable_id)).comp measurable_fst

/-! ### Kernel Integral Operators (`main.tex:218, 272, 277, 389`) -/

/-- Kernel integral operator `(K^α φ)(x) := ∫ y, k x y * φ y ∂α` (`main.tex:218, 389`). -/
def kernelIntegralOp {X Y : Type*} [MeasurableSpace Y]
    (k : X → Y → ℝ) (α : Measure Y) (φ : Y → ℝ) (x : X) : ℝ :=
  ∫ y, k x y * φ y ∂α

/-- Definitional unfolding of `kernelIntegralOp`. -/
theorem kernelIntegralOp_def {X Y : Type*} [MeasurableSpace Y]
    (k : X → Y → ℝ) (α : Measure Y) (φ : Y → ℝ) :
    kernelIntegralOp k α φ = fun x ↦ ∫ y, k x y * φ y ∂α := by
  rfl

/-- Pointwise evaluation of `kernelIntegralOp`. -/
@[simp, grind =]
theorem kernelIntegralOp_apply {X Y : Type*} [MeasurableSpace Y]
    (k : X → Y → ℝ) (α : Measure Y) (φ : Y → ℝ) (x : X) :
    kernelIntegralOp k α φ x = ∫ y, k x y * φ y ∂α := by
  rfl

/-- `kernelIntegralOp` sends the zero function to zero. -/
theorem kernelIntegralOp_zero_fn {X Y : Type*} [MeasurableSpace Y]
    (k : X → Y → ℝ) (α : Measure Y) (x : X) :
    kernelIntegralOp k α 0 x = 0 := by
  simp [kernelIntegralOp]

/-- Linearity of `kernelIntegralOp` under addition of integrable products. -/
theorem kernelIntegralOp_add {X Y : Type*} [MeasurableSpace Y]
    (k : X → Y → ℝ) (α : Measure Y) {φ ψ : Y → ℝ} {x : X}
    (hφ : Integrable (fun y ↦ k x y * φ y) α)
    (hψ : Integrable (fun y ↦ k x y * ψ y) α) :
    kernelIntegralOp k α (φ + ψ) x = kernelIntegralOp k α φ x + kernelIntegralOp k α ψ x := by
  simp only [kernelIntegralOp_apply, Pi.add_apply, mul_add]
  exact integral_add hφ hψ

/-- Homogeneity of `kernelIntegralOp` under scalar multiplication. -/
theorem kernelIntegralOp_smul {X Y : Type*} [MeasurableSpace Y]
    (k : X → Y → ℝ) (α : Measure Y) (c : ℝ) (φ : Y → ℝ) (x : X) :
    kernelIntegralOp k α (c • φ) x = c * kernelIntegralOp k α φ x := by
  simp only [kernelIntegralOp_apply, Pi.smul_apply, smul_eq_mul]
  have hmul : (fun y ↦ k x y * (c * φ y)) = fun y ↦ c * (k x y * φ y) := by
    ext y
    ring
  rw [hmul, integral_const_mul]

/-- Nonnegativity of `kernelIntegralOp` for nonnegative kernels and nonnegative functions. -/
theorem kernelIntegralOp_nonneg {X Y : Type*} [MeasurableSpace Y]
    {k : X → Y → ℝ} (α : Measure Y) {φ : Y → ℝ} {x : X}
    (hk : ∀ y, 0 ≤ k x y) (hφ : ∀ y, 0 ≤ φ y) :
    0 ≤ kernelIntegralOp k α φ x :=
  integral_nonneg fun y ↦ mul_nonneg (hk y) (hφ y)

/-- Continuity of `kernelIntegralOp k α φ` on compact first-countable spaces `X`, `Y` when `k`
is jointly continuous and `φ` is `α`-integrable (`main.tex:218, 386`). -/
theorem continuous_kernelIntegralOp {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {k : X → Y → ℝ} (hk : Continuous (Function.uncurry k))
    (α : Measure Y) {φ : Y → ℝ} (hφ : Integrable φ α) :
    Continuous (kernelIntegralOp k α φ) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  rw [kernelIntegralOp_def]
  refine MeasureTheory.continuous_of_dominated (bound := fun y ↦ C * ‖φ y‖) ?_ ?_
    (hφ.norm.const_mul C) ?_
  · intro x
    have hk_cont : Continuous fun y ↦ k x y := hk.comp (continuous_const.prodMk continuous_id)
    exact (hφ.bdd_mul hk_cont.aestronglyMeasurable (c := C)
      (.of_forall fun y ↦ hC (x, y) (mem_univ _))).aestronglyMeasurable
  · intro x
    refine .of_forall fun y ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (x, y) (mem_univ _)) (norm_nonneg _)
  · refine .of_forall fun y ↦ ?_
    exact (hk.comp (continuous_id.prodMk continuous_const)).mul continuous_const

/-- Extended kernel integral operator
`(\tilde{\mathbb{P}}^μ g)(x₀) := ∫ q, \tilde{p}(x₀, q) g(q) dμ(q)` acting on joint functions
`g : X × ℝ → ℝ` (`main.tex:272, 277`). -/
def markovExtendedOp {X : Type*} [MeasurableSpace X]
    (p : X → X → ℝ) (μ : Measure (X × ℝ)) (g : X × ℝ → ℝ) (x₀ : X) : ℝ :=
  ∫ q, kernelTrivExt p x₀ q * g q ∂μ

/-- Definitional unfolding of `markovExtendedOp`. -/
theorem markovExtendedOp_def {X : Type*} [MeasurableSpace X]
    (p : X → X → ℝ) (μ : Measure (X × ℝ)) (g : X × ℝ → ℝ) :
    markovExtendedOp p μ g = fun x₀ ↦ ∫ q, kernelTrivExt p x₀ q * g q ∂μ := by
  rfl

/-- Pointwise evaluation of `markovExtendedOp`. -/
@[simp, grind =]
theorem markovExtendedOp_apply {X : Type*} [MeasurableSpace X]
    (p : X → X → ℝ) (μ : Measure (X × ℝ)) (g : X × ℝ → ℝ) (x₀ : X) :
    markovExtendedOp p μ g x₀ = ∫ q, kernelTrivExt p x₀ q * g q ∂μ := by
  rfl

/-- `markovExtendedOp p μ` is the `kernelIntegralOp` associated with `kernelTrivExt p` and `μ`. -/
theorem markovExtendedOp_eq_kernelIntegralOp {X : Type*} [MeasurableSpace X]
    (p : X → X → ℝ) (μ : Measure (X × ℝ)) (g : X × ℝ → ℝ) :
    markovExtendedOp p μ g = kernelIntegralOp (kernelTrivExt p) μ g := by
  rfl

/-! ### Conditional Expectation Identity (`eqn:scheme:1`, `main.tex:166–168`) -/

/-- For `μX`-almost every `x : X`, the noisy image fiber `y ↦ noisyImage fbar (x, y)` is
`ν x`-integrable. -/
theorem integrable_noisyImage_fiber {X : Type*} [MeasurableSpace X]
    (fbar : X → ℝ) (μX : Measure X) (ν : Kernel X ℝ) [IsMarkovKernel ν]
    (h0 : HasZeroMeanNoiseKernel μX ν) :
    ∀ᵐ x ∂μX, Integrable (fun y ↦ noisyImage fbar (x, y)) (ν x) := by
  refine (hasZeroMeanNoiseKernel_iff.mp h0).mono fun x hx ↦ ?_
  simp only [noisyImage_apply]
  exact (integrable_const (fbar x)).add hx.1

/-- Fiberwise conditional expectation identity (`eqn:scheme:1`, `main.tex:166–168`):
for `μX`-almost every `x : X`, `∫ y, noisyImage fbar (x, y) ∂(ν x) = fbar x`. -/
theorem fiberIntegral_noisyImage_ae {X : Type*} [MeasurableSpace X]
    (fbar : X → ℝ) (μX : Measure X) (ν : Kernel X ℝ) [IsMarkovKernel ν]
    (h0 : HasZeroMeanNoiseKernel μX ν) :
    ∀ᵐ x ∂μX, ∫ y, noisyImage fbar (x, y) ∂(ν x) = fbar x := by
  refine (hasZeroMeanNoiseKernel_iff.mp h0).mono fun x hx ↦ ?_
  have hint : Integrable (fun y : ℝ ↦ y) (ν x) := hx.1
  simp only [noisyImage_apply]
  rw [integral_add (integrable_const (fbar x)) hint, integral_const, probReal_univ, one_smul,
    hx.2, add_zero]

/-- Characterization of joint integrability of the noise coordinate `(x, y) ↦ y` under
`jointMeasure μX ν` via `Measure.integrable_compProd_iff`. -/
theorem integrable_snd_jointMeasure_iff {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [SFinite μX] (ν : Kernel X ℝ) [IsSFiniteKernel ν] :
    Integrable (fun p : X × ℝ ↦ p.2) (jointMeasure μX ν) ↔
      (∀ᵐ x ∂μX, Integrable id (ν x)) ∧ Integrable (fun x ↦ ∫ y, ‖y‖ ∂(ν x)) μX := by
  rw [jointMeasure_def]
  exact Measure.integrable_compProd_iff measurable_snd.aestronglyMeasurable

/-- Joint integrability of `noisyImage fbar` under `jointMeasure μX ν` whenever `fbar` is a
bounded continuous true image and the noise coordinate is jointly integrable. -/
theorem integrable_noisyImage_jointMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {fbar : X → ℝ} (hf : HasTrueImage fbar)
    (μX : Measure X) [IsFiniteMeasure μX] (ν : Kernel X ℝ) [IsMarkovKernel ν]
    (hnoise : Integrable (fun p : X × ℝ ↦ p.2) (jointMeasure μX ν)) :
    Integrable (noisyImage fbar) (jointMeasure μX ν) := by
  have hfst : Integrable (fun p : X × ℝ ↦ fbar p.1) (jointMeasure μX ν) :=
    Integrable.of_bound (hf.continuous.comp continuous_fst).aestronglyMeasurable 1
      (.of_forall fun p ↦ hf.norm_le_one p.1)
  have heq : noisyImage fbar = fun p ↦ fbar p.1 + p.2 := by
    funext p
    exact noisyImage_def fbar p
  rw [heq]
  exact hfst.add hnoise

/-- Joint integrability of `noisyImage fbar` under `jointMeasure μX ν` deduced from
`HasZeroMeanNoiseKernel` and `μX`-integrability of the fiber first absolute moments via
`Measure.integrable_compProd_iff`. -/
theorem integrable_noisyImage_jointMeasure_of_moment {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {fbar : X → ℝ} (hf : HasTrueImage fbar)
    (μX : Measure X) [IsFiniteMeasure μX] (ν : Kernel X ℝ) [IsMarkovKernel ν]
    (h0 : HasZeroMeanNoiseKernel μX ν)
    (hmom : Integrable (fun x ↦ ∫ y, ‖y‖ ∂(ν x)) μX) :
    Integrable (noisyImage fbar) (jointMeasure μX ν) := by
  have hnoise : Integrable (fun p : X × ℝ ↦ p.2) (jointMeasure μX ν) :=
    (integrable_snd_jointMeasure_iff μX ν).mpr
      ⟨(hasZeroMeanNoiseKernel_iff.mp h0).mono fun _ hx ↦ hx.1, hmom⟩
  exact integrable_noisyImage_jointMeasure hf μX ν hnoise

/-- Conditional expectation identity (`eqn:scheme:1`, `main.tex:166–168`) in Mathlib's
`MeasureTheory.condExp`: conditioning `noisyImage fbar` on the spatial σ-algebra
`MeasurableSpace.comap Prod.fst mX` under `jointMeasure μX ν` recovers `fun p ↦ fbar p.1`
almost everywhere. -/
theorem condExp_noisyImage_ae {X : Type*} [TopologicalSpace X] [mX : MeasurableSpace X]
    [OpensMeasurableSpace X] {fbar : X → ℝ} (hf : HasTrueImage fbar)
    (μX : Measure X) [IsFiniteMeasure μX] (ν : Kernel X ℝ) [IsMarkovKernel ν]
    (h0 : HasZeroMeanNoiseKernel μX ν)
    (hnoise : Integrable (fun p : X × ℝ ↦ p.2) (jointMeasure μX ν)) :
    (jointMeasure μX ν)[noisyImage fbar | MeasurableSpace.comap Prod.fst mX]
      =ᵐ[jointMeasure μX ν] fun p ↦ fbar p.1 := by
  set m : MeasurableSpace (X × ℝ) := MeasurableSpace.comap Prod.fst mX
  have hm : m ≤ Prod.instMeasurableSpace := measurable_fst.comap_le
  have hf_int : Integrable (noisyImage fbar) (μX ⊗ₘ ν) := by
    rw [← jointMeasure_def]
    exact integrable_noisyImage_jointMeasure hf μX ν hnoise
  have hg_int : Integrable (fun p : X × ℝ ↦ fbar p.1) (μX ⊗ₘ ν) :=
    Integrable.of_bound (hf.continuous.comp continuous_fst).aestronglyMeasurable 1
      (.of_forall fun p ↦ hf.norm_le_one p.1)
  have hgm_meas : Measurable[m] (fun p : X × ℝ ↦ fbar p.1) :=
    hf.continuous.measurable.comp (Measurable.of_comap_le le_rfl)
  rw [jointMeasure_def]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_)
    hgm_meas.stronglyMeasurable.aestronglyMeasurable).symm
  rcases hs with ⟨A, hA, rfl⟩
  have hpre : Prod.fst ⁻¹' A = A ×ˢ (univ : Set ℝ) := by
    ext p
    simp
  rw [hpre, Measure.setIntegral_compProd hA MeasurableSet.univ hg_int.integrableOn,
    Measure.setIntegral_compProd hA MeasurableSet.univ hf_int.integrableOn]
  refine setIntegral_congr_ae hA ?_
  filter_upwards [fiberIntegral_noisyImage_ae fbar μX ν h0] with x hx _
  simp only [setIntegral_univ]
  rw [integral_const, probReal_univ, one_smul]
  exact hx.symm

/-! ### Pairing Identity (`eqn:odo89`) and Operator Bridge (`eqn:scheme:2`) -/

/-- Integrability of `trivExt φ * noisyImage fbar` under `jointMeasure μX ν` for bounded
measurable `φ : X → ℝ`. -/
theorem integrable_trivExt_mul_noisyImage {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {fbar : X → ℝ} (hf : HasTrueImage fbar)
    (μX : Measure X) [IsFiniteMeasure μX] (ν : Kernel X ℝ) [IsMarkovKernel ν]
    (hnoise : Integrable (fun p : X × ℝ ↦ p.2) (jointMeasure μX ν))
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∃ C, ∀ x, |φ x| ≤ C) :
    Integrable (fun p ↦ trivExt φ p * noisyImage fbar p) (jointMeasure μX ν) := by
  obtain ⟨C, hC⟩ := hφ_bdd
  have hf_int := integrable_noisyImage_jointMeasure hf μX ν hnoise
  refine hf_int.bdd_mul (c := C) (measurable_trivExt hφ_meas).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hC p.1

/-- Pairing identity (`eqn:odo89`, `main.tex:258–264`): integrating the trivial extension
`trivExt φ` against `noisyImage fbar` under `jointMeasure μX ν` equals integrating `φ * fbar`
under the spatial marginal `μX`. -/
theorem integral_trivExt_mul_noisyImage {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {fbar : X → ℝ} (hf : HasTrueImage fbar)
    (μX : Measure X) [IsFiniteMeasure μX] (ν : Kernel X ℝ) [IsMarkovKernel ν]
    (h0 : HasZeroMeanNoiseKernel μX ν)
    (hnoise : Integrable (fun p : X × ℝ ↦ p.2) (jointMeasure μX ν))
    {φ : X → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∃ C, ∀ x, |φ x| ≤ C) :
    ∫ p, trivExt φ p * noisyImage fbar p ∂(jointMeasure μX ν) = ∫ x, φ x * fbar x ∂μX := by
  have hint := integrable_trivExt_mul_noisyImage hf μX ν hnoise hφ_meas hφ_bdd
  rw [integral_jointMeasure_of_integrable μX ν hint]
  refine integral_congr_ae ?_
  filter_upwards [fiberIntegral_noisyImage_ae fbar μX ν h0] with x hx
  simp only [trivExt_apply, integral_const_mul, hx]

/-- Kernel integral operator bridge (`eqn:scheme:2`, `main.tex:276–278`):
`\tilde{\mathbb{P}}^\mu f = \mathbb{P}^{\mu_X} \bar{f}` for any bounded jointly measurable
Markov transition kernel `p : X → X → ℝ`. -/
theorem markovExtendedOp_noisyImage_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {fbar : X → ℝ} (hf : HasTrueImage fbar)
    (μX : Measure X) [IsFiniteMeasure μX] (ν : Kernel X ℝ) [IsMarkovKernel ν]
    (h0 : HasZeroMeanNoiseKernel μX ν)
    (hnoise : Integrable (fun p : X × ℝ ↦ p.2) (jointMeasure μX ν))
    {p : X → X → ℝ} (hp_meas : Measurable (Function.uncurry p))
    (hp_bdd : ∃ C, ∀ x y, |p x y| ≤ C) :
    markovExtendedOp p (jointMeasure μX ν) (noisyImage fbar) = kernelIntegralOp p μX fbar := by
  obtain ⟨C, hC⟩ := hp_bdd
  ext x₀
  simp only [markovExtendedOp_apply, kernelIntegralOp_apply, kernelTrivExt_section_eq_trivExt]
  have hp0_meas : Measurable (p x₀) :=
    hp_meas.comp (measurable_const.prodMk measurable_id)
  exact integral_trivExt_mul_noisyImage hf μX ν h0 hnoise hp0_meas ⟨C, fun x ↦ hC x₀ x⟩

/-! ### Weighted Discrete Sampling Measures and Empirical Representation
(`main.tex:291, 337–341, 400`) -/

/-- Weighted empirical Dirac measure `ν := ∑ n, w_n • δ_{x_n}` (`main.tex:337–341`). -/
def weightedDiracMeasure {X : Type*} [MeasurableSpace X] {N : ℕ}
    (w : Fin N → ℝ) (x : Fin N → X) : Measure X :=
  ∑ n : Fin N, ENNReal.ofReal (w n) • Measure.dirac (x n)

/-- Definitional unfolding of `weightedDiracMeasure`. -/
theorem weightedDiracMeasure_def {X : Type*} [MeasurableSpace X] {N : ℕ}
    (w : Fin N → ℝ) (x : Fin N → X) :
    weightedDiracMeasure w x = ∑ n : Fin N, ENNReal.ofReal (w n) • Measure.dirac (x n) := by
  rfl

/-- `weightedDiracMeasure w x` is a probability measure when `w ≥ 0` and `∑ w = 1`. -/
theorem isProbabilityMeasure_weightedDiracMeasure {X : Type*} [MeasurableSpace X] {N : ℕ}
    {w : Fin N → ℝ} (hw_nonneg : ∀ n, 0 ≤ w n) (hw_sum : ∑ n : Fin N, w n = 1)
    (x : Fin N → X) :
    IsProbabilityMeasure (weightedDiracMeasure w x) := by
  refine ⟨?_⟩
  simp only [weightedDiracMeasure, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hw_nonneg n), hw_sum, ENNReal.ofReal_one]

/-- Two functions are `a.e.` equal with respect to a strictly positively weighted Dirac measure
iff they agree at every sample point `x n` (`main.tex:340–341`). -/
theorem ae_eq_weightedDiracMeasure_iff {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {N : ℕ} {w : Fin N → ℝ} (hw_pos : ∀ n, 0 < w n)
    (x : Fin N → X) (f g : X → ℝ) :
    f =ᵐ[weightedDiracMeasure w x] g ↔ ∀ n : Fin N, f (x n) = g (x n) := by
  constructor
  · intro hae n
    have hnull : (weightedDiracMeasure w x) {y | f y ≠ g y} = 0 := hae
    by_contra hne
    have hmem : x n ∈ {y | f y ≠ g y} := hne
    have hpos : 0 < (weightedDiracMeasure w x) {y | f y ≠ g y} := by
      have hle : ENNReal.ofReal (w n) ≤ (weightedDiracMeasure w x) {y | f y ≠ g y} := by
        calc ENNReal.ofReal (w n) =
          (ENNReal.ofReal (w n) • Measure.dirac (x n)) {y | f y ≠ g y} := by
              simp [hmem]
          _ ≤ (∑ m : Fin N, ENNReal.ofReal (w m) • Measure.dirac (x m)) {y | f y ≠ g y} := by
              rw [FunLike.coe_sum, Finset.sum_apply]
              exact Finset.single_le_sum (f := fun m ↦ (ENNReal.ofReal (w m) • Measure.dirac (x m))
                {y | f y ≠ g y}) (fun _ _ ↦ by positivity) (Finset.mem_univ n)
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (hw_pos n)) hle
    exact hpos.ne' hnull
  · intro hpt
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy ↦ hy) ?_
    simp only [weightedDiracMeasure, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    simp [hpt n]

/-- Evaluation of `kernelIntegralOp k` against `weightedDiracMeasure w x` as a finite linear
combination of kernel sections `∑ n, w n * a (x n) * k · (x n)` (`main.tex:340–341`). -/
theorem kernelIntegralOp_weightedDiracMeasure {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {N : ℕ} (k : X → X → ℝ) {w : Fin N → ℝ}
    (hw : ∀ n, 0 ≤ w n) (x : Fin N → X) (a : X → ℝ) (z : X) :
    kernelIntegralOp k (weightedDiracMeasure w x) a z =
      ∑ n : Fin N, (w n * a (x n)) * k z (x n) := by
  rw [kernelIntegralOp_apply, weightedDiracMeasure_def]
  rw [integral_finsetSum_measure (fun n _ ↦ (integrable_dirac eNorm_lt_top).smul_measure
    ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw n)]
  ring

/-- For distinct sample points `x` and strictly positive weights `w`, the range `ℋ_ν` of
`kernelIntegralOp k (weightedDiracMeasure w x)` equals `Submodule.span ℝ {k · (x n)}`
(`main.tex:340–341`). -/
theorem range_kernelIntegralOp_weightedDiracMeasure {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {N : ℕ} (k : X → X → ℝ) {w : Fin N → ℝ}
    (hw : ∀ n, 0 < w n) {x : Fin N → X} (hx : Function.Injective x) :
    Set.range (kernelIntegralOp k (weightedDiracMeasure w x)) =
      (Submodule.span ℝ (Set.range fun n : Fin N ↦ fun z : X ↦ k z (x n)) : Set (X → ℝ)) := by
  classical
  ext g
  simp only [Set.mem_range, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun n ↦ w n * a (x n), funext fun z ↦ ?_⟩
    rw [kernelIntegralOp_weightedDiracMeasure k (fun n ↦ (hw n).le) x a z]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · rintro ⟨c, rfl⟩
    refine ⟨fun y ↦ if h : ∃ n : Fin N, x n = y then c h.choose / w h.choose else 0,
      funext fun z ↦ ?_⟩
    rw [kernelIntegralOp_weightedDiracMeasure k (fun n ↦ (hw n).le) x _ z]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hex : ∃ m : Fin N, x m = x n := ⟨n, rfl⟩
    have hch : hex.choose = n := hx hex.choose_spec
    rw [dite_eq_left_of_eq_true (eq_true hex), hch, mul_div_cancel₀ _ (hw n).ne']

/-- For `0 < N`, the uniform empirical measure `N⁻¹ • ∑ n : Fin N, δ_{z n}` is a probability
measure. -/
theorem isProbabilityMeasure_empiricalMeasure {α : Type*} [MeasurableSpace α]
    {N : ℕ} (hN : 0 < N) (z : Fin N → α) :
    IsProbabilityMeasure ((ENNReal.ofReal (N : ℝ)⁻¹) • ∑ n : Fin N, Measure.dirac (z n)) := by
  refine ⟨?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ n : Fin N, Measure.dirac (z n)) univ = (N : ℝ≥0∞) := by
    simp
  rw [hsum, show (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) from (ENNReal.ofReal_natCast N).symm,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg N)), inv_mul_cancel₀ hN_pos.ne',
    ENNReal.ofReal_one]

/-- Uniform empirical probability measure `(N + 1)⁻¹ • ∑ n : Fin (N + 1), δ_{z n}` as a
`ProbabilityMeasure Z` (`main.tex:337`). -/
def empiricalProbMeasure {Z : Type*} [MeasurableSpace Z] (N : ℕ) (z : Fin (N + 1) → Z) :
    ProbabilityMeasure Z :=
  ⟨(ENNReal.ofReal ((N + 1 : ℕ) : ℝ)⁻¹) • ∑ n : Fin (N + 1), Measure.dirac (z n),
    isProbabilityMeasure_empiricalMeasure (Nat.succ_pos N) z⟩

/-- Underlying `Measure` of `empiricalProbMeasure`. -/
@[simp]
theorem empiricalProbMeasure_coe {Z : Type*} [MeasurableSpace Z] (N : ℕ)
    (z : Fin (N + 1) → Z) :
    (empiricalProbMeasure N z : Measure Z) =
      (ENNReal.ofReal ((N + 1 : ℕ) : ℝ)⁻¹) • ∑ n : Fin (N + 1), Measure.dirac (z n) := by
  rfl

/-- Equidistribution (`main.tex:337`): a sequence `z : ℕ → Z` is equidistributed with respect to
`α : ProbabilityMeasure Z` when the uniform empirical probability measures converge weakly to `α`.
-/
def IsEquidistributed {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (α : ProbabilityMeasure Z) (z : ℕ → Z) : Prop :=
  Filter.Tendsto (fun N : ℕ ↦ empiricalProbMeasure N (fun n : Fin (N + 1) ↦ z n.1))
    Filter.atTop (𝓝 α)

/-- Definitional unfolding of `IsEquidistributed`. -/
theorem isEquidistributed_def {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (α : ProbabilityMeasure Z) (z : ℕ → Z) :
    IsEquidistributed α z =
      Filter.Tendsto (fun N : ℕ ↦ empiricalProbMeasure N (fun n : Fin (N + 1) ↦ z n.1))
        Filter.atTop (𝓝 α) := by
  rfl

/-- Characterization of equidistribution via weak convergence of integrals against bounded
continuous test functions. -/
theorem isEquidistributed_iff_forall_integral_tendsto {Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] {α : ProbabilityMeasure Z} {z : ℕ → Z} :
    IsEquidistributed α z ↔
      ∀ f : BoundedContinuousFunction Z ℝ,
        Filter.Tendsto
          (fun N : ℕ ↦
            ∫ x, f x ∂(empiricalProbMeasure N (fun n : Fin (N + 1) ↦ z n.1) : Measure Z))
          Filter.atTop (𝓝 (∫ x, f x ∂(α : Measure Z))) := by
  rw [isEquidistributed_def, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]

/-- Non-vacuity witness: every constant sequence is equidistributed with respect to the Dirac
probability measure at its value. -/
theorem isEquidistributed_const {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (x₀ : Z) :
    IsEquidistributed (Measure.dirac x₀).toProbabilityMeasure (fun _ ↦ x₀) := by
  rw [isEquidistributed_def]
  have hconst : (fun N : ℕ ↦ empiricalProbMeasure N (fun _ : Fin (N + 1) ↦ x₀)) =
      fun _ ↦ (Measure.dirac x₀).toProbabilityMeasure := by
    funext N
    apply Subtype.ext
    change (empiricalProbMeasure N (fun _ : Fin (N + 1) ↦ x₀) : Measure Z) = Measure.dirac x₀
    rw [empiricalProbMeasure_coe]
    have hsum : (∑ _ : Fin (N + 1), Measure.dirac x₀) =
        ((N + 1 : ℕ) : ℝ≥0∞) • Measure.dirac x₀ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
    rw [hsum, smul_smul, ← ENNReal.ofReal_natCast (N + 1),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
      inv_mul_cancel₀ (Nat.cast_pos.mpr (Nat.succ_pos N)).ne', ENNReal.ofReal_one, one_smul]
  rw [hconst]
  exact tendsto_const_nhds

/-- Evaluation of `markovExtendedOp p` against an empirical sample measure
`β := N⁻¹ • ∑ n : Fin N, δ_{(x n, y n)}` (`main.tex:339–340, 400`). -/
theorem markovExtendedOp_empirical {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : X → X → ℝ) (fbar : X → ℝ) {N : ℕ} (x : Fin N → X) (y : Fin N → ℝ) (x₀ : X) :
    markovExtendedOp p ((ENNReal.ofReal (N : ℝ)⁻¹) • ∑ n : Fin N, Measure.dirac (x n, y n))
      (noisyImage fbar) x₀ =
      (N : ℝ)⁻¹ * ∑ n : Fin N, p x₀ (x n) * (fbar (x n) + y n) := by
  simp only [markovExtendedOp_apply]
  rw [integral_smul_measure,
    integral_finsetSum_measure (fun n _ ↦ integrable_dirac eNorm_lt_top)]
  simp only [integral_dirac, kernelTrivExt_apply, noisyImage_apply, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg N))]

/-- Evaluation of `markovExtendedOp p` on the observed coordinate `q ↦ q.2` against the
empirical measure of `noisySamples fbar x y` (`eqn:def:noisy_img`, Step 2 of `main.tex:291`). -/
theorem markovExtendedOp_empirical_samples {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X]
    (p : X → X → ℝ) (fbar : X → ℝ) {N : ℕ} (x : Fin N → X) (y : Fin N → ℝ) (x₀ : X) :
    markovExtendedOp p
      ((ENNReal.ofReal (N : ℝ)⁻¹) • ∑ n : Fin N, Measure.dirac (noisySamples fbar x y n))
      (fun q ↦ q.2) x₀ =
      (N : ℝ)⁻¹ * ∑ n : Fin N, p x₀ (x n) * (noisySamples fbar x y n).2 := by
  simp only [markovExtendedOp_apply]
  rw [integral_smul_measure,
    integral_finsetSum_measure (fun n _ ↦ integrable_dirac eNorm_lt_top)]
  simp only [integral_dirac, noisySamples_apply, kernelTrivExt_apply, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg N))]

end Papers.arxiv_2505_21546
