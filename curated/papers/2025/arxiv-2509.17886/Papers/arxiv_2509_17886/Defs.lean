module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sunder Ram Krishnan,
"Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective",
arXiv:2509.17886, https://arxiv.org/abs/2509.17886.
Original paper copyright (c) 2026 Sunder Ram Krishnan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.ExponentialBellExt
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Function.WeightL2Isometry

import PaperLib.Analysis.Calculus.FaaDiBrunoExt
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Square-Root Embedding, $L^2(\mu)$ Fréchet-Jet Regularity, and Dominated Differentiation

Foundational pointwise and $L^2$ vector definitions, $L^2(\mu)$ Fréchet-jet regularity, unbiased
estimator regularity, dominated $L^2(\mu)$ differentiation criteria, and the square-root
multiplication isometry from Section 2.1, Section 2.2, and Section 2.4 of Sunder Ram Krishnan,
*Improving Cramér--Rao Bound And Its Variants: An Extrinsic Geometry Perspective*
(`CRB.tex`, `arXiv:2509.17886`).

## Main declarations

- `Papers.arxiv_2509_17886.densityMeasure`, `Papers.arxiv_2509_17886.sqrtDensity`,
  `Papers.arxiv_2509_17886.rawScore`, `Papers.arxiv_2509_17886.pointwiseJet`,
  `Papers.arxiv_2509_17886.scoreImageFun`, `Papers.arxiv_2509_17886.rawFisherInfo`,
  `Papers.arxiv_2509_17886.centeredError`, `Papers.arxiv_2509_17886.ambientErrorFun`,
  `Papers.arxiv_2509_17886.bellRemFun`.
- `Papers.arxiv_2509_17886.sqrtEmbedLp`, `Papers.arxiv_2509_17886.jetLp`,
  `Papers.arxiv_2509_17886.scoreLp`, `Papers.arxiv_2509_17886.scoreImageLp`,
  `Papers.arxiv_2509_17886.centeredErrorLp`, `Papers.arxiv_2509_17886.ambientErrorLp`.
- `Papers.arxiv_2509_17886.IsRegularStatisticalModel`,
  `Papers.arxiv_2509_17886.IsUnbiasedRegularEstimator`,
  `Papers.arxiv_2509_17886.isProbabilityMeasure_densityMeasure`,
  `Papers.arxiv_2509_17886.hasDerivAt_toLpOrZero_of_dominated`,
  `Papers.arxiv_2509_17886.eventually_hasDerivAt_jetLp_of_dominated`,
  `Papers.arxiv_2509_17886.isUnbiasedRegularEstimator_of_dominated`,
  `Papers.arxiv_2509_17886.IsRegularStatisticalModel.weightIsometry`,
  `Papers.arxiv_2509_17886.IsRegularStatisticalModel.coeFn_weightIsometry`.
- `Papers.arxiv_2509_17886.IsRegularStatisticalModel.hasDerivAt_jetLp_at`,
  `Papers.arxiv_2509_17886.IsRegularStatisticalModel.hasFDerivAt_jetLp_at`,
  `Papers.arxiv_2509_17886.IsRegularStatisticalModel.hasDerivAt_sqrtEmbedLp`,
  `Papers.arxiv_2509_17886.IsRegularStatisticalModel.hasFDerivAt_sqrtEmbedLp`,
  `Papers.arxiv_2509_17886.IsRegularStatisticalModel.iteratedDeriv_sqrtEmbedLp_eq_jetLp`,
  `Papers.arxiv_2509_17886.IsRegularStatisticalModel.hasDerivAt_inner_jetLp`.

## Source correspondence

Source file: `CRB.tex` (`arXiv:2509.17886`):
- Section 2.1: `densityMeasure`, `IsRegularStatisticalModel`,
  `IsUnbiasedRegularEstimator`, `IsRegularStatisticalModel.hasFDerivAt_jetLp_at`,
  `IsRegularStatisticalModel.iteratedDeriv_sqrtEmbedLp_eq_jetLp`.
- Section 2.2 (`CRB.tex:293–304`): `IsRegularStatisticalModel.hasDerivAt_jetLp_at`,
  `IsRegularStatisticalModel.hasDerivAt_inner_jetLp`.
- Section 2.4 & Section 4.1:
  `IsRegularStatisticalModel.weightIsometry`, `IsRegularStatisticalModel.coeFn_weightIsometry`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17886

open MeasureTheory ProbabilityTheory Combinatorics Filter
open scoped InnerProductSpace Matrix Topology ENNReal

/-! ### 1. Pointwise densities, raw scores, jets, and centered errors -/

section PointwiseDefs
variable {Ω : Type*}

/-- Pointwise square-root density $s_\theta(x) = \sqrt{f(\theta, x)}$. -/
def sqrtDensity (f : ℝ → Ω → ℝ) (θ : ℝ) (x : Ω) : ℝ := √(f θ x)

theorem sqrtDensity_def (f : ℝ → Ω → ℝ) (θ : ℝ) : sqrtDensity f θ = fun x ↦ √(f θ x) := by rfl

@[simp, grind =] theorem sqrtDensity_apply (f : ℝ → Ω → ℝ) (θ : ℝ) (x : Ω) :
    sqrtDensity f θ x = √(f θ x) := by rfl

/-- The $k$-th raw score $Y_k(x; \theta) = \partial_\theta^k \log f(\theta, x)$. -/
def rawScore (f : ℝ → Ω → ℝ) (k : ℕ) (θ : ℝ) (x : Ω) : ℝ :=
  iteratedDeriv k (fun t ↦ Real.log (f t x)) θ

theorem rawScore_def (f : ℝ → Ω → ℝ) (k : ℕ) (θ : ℝ) :
    rawScore f k θ = fun x ↦ iteratedDeriv k (fun t ↦ Real.log (f t x)) θ := by rfl

@[simp, grind =] theorem rawScore_apply (f : ℝ → Ω → ℝ) (k : ℕ) (θ : ℝ) (x : Ω) :
    rawScore f k θ x = iteratedDeriv k (fun t ↦ Real.log (f t x)) θ := by rfl

/-- The $k$-th pointwise jet $\eta_k(x; \theta) = \partial_\theta^k \sqrt{f(\theta, x)}$. -/
def pointwiseJet (f : ℝ → Ω → ℝ) (k : ℕ) (θ : ℝ) (x : Ω) : ℝ :=
  iteratedDeriv k (fun t ↦ √(f t x)) θ

theorem pointwiseJet_def (f : ℝ → Ω → ℝ) (k : ℕ) (θ : ℝ) :
    pointwiseJet f k θ = fun x ↦ iteratedDeriv k (fun t ↦ √(f t x)) θ := by rfl

@[simp, grind =] theorem pointwiseJet_apply (f : ℝ → Ω → ℝ) (k : ℕ) (θ : ℝ) (x : Ω) :
    pointwiseJet f k θ x = iteratedDeriv k (fun t ↦ √(f t x)) θ := by rfl

/-- At order `0`, `pointwiseJet` equals `sqrtDensity`. -/
theorem pointwiseJet_zero (f : ℝ → Ω → ℝ) (θ : ℝ) (x : Ω) :
    pointwiseJet f 0 θ x = sqrtDensity f θ x := by
  simp [pointwiseJet_apply, sqrtDensity_apply]

/-- The $k$-th score-image function $\widetilde{Y}_k(x; \theta) = Y_k(x; \theta) s_\theta(x)$. -/
def scoreImageFun (f : ℝ → Ω → ℝ) (k : ℕ) (θ : ℝ) (x : Ω) : ℝ :=
  rawScore f k θ x * sqrtDensity f θ x

theorem scoreImageFun_def (f : ℝ → Ω → ℝ) (k : ℕ) (θ : ℝ) :
    scoreImageFun f k θ = fun x ↦ rawScore f k θ x * sqrtDensity f θ x := by rfl

@[simp, grind =] theorem scoreImageFun_apply (f : ℝ → Ω → ℝ) (k : ℕ) (θ : ℝ) (x : Ω) :
    scoreImageFun f k θ x = rawScore f k θ x * sqrtDensity f θ x := by rfl

/-- The centered estimation error $Z_0(x) = T(x) - \theta$. -/
def centeredError (T : Ω → ℝ) (θ : ℝ) (x : Ω) : ℝ := T x - θ

theorem centeredError_def (T : Ω → ℝ) (θ : ℝ) : centeredError T θ = fun x ↦ T x - θ := by rfl

@[simp, grind =] theorem centeredError_apply (T : Ω → ℝ) (θ : ℝ) (x : Ω) :
    centeredError T θ x = T x - θ := by rfl

/-- The ambient estimation error $\widetilde{Z}_0(x) = (T(x) - \theta) s_\theta(x)$. -/
def ambientErrorFun (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (θ : ℝ) (x : Ω) : ℝ :=
  (T x - θ) * sqrtDensity f θ x

theorem ambientErrorFun_def (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (θ : ℝ) :
    ambientErrorFun f T θ = fun x ↦ (T x - θ) * sqrtDensity f θ x := by rfl

@[simp, grind =] theorem ambientErrorFun_apply (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (θ : ℝ) (x : Ω) :
    ambientErrorFun f T θ x = (T x - θ) * sqrtDensity f θ x := by rfl

/-- The pointwise Bell remainder
$W_j(x; \theta) = s_\theta(x) B_j^{\mathrm{rem}}(\frac{1}{2} Y_1, \dots, \frac{1}{2} Y_{j-1})$. -/
def bellRemFun (f : ℝ → Ω → ℝ) (j : ℕ) (θ : ℝ) (x : Ω) : ℝ :=
  sqrtDensity f θ x *
    completeExpBellRem j (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x)

theorem bellRemFun_def (f : ℝ → Ω → ℝ) (j : ℕ) (θ : ℝ) :
    bellRemFun f j θ = fun x ↦ sqrtDensity f θ x *
      completeExpBellRem j (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x) := by rfl

@[simp, grind =] theorem bellRemFun_apply (f : ℝ → Ω → ℝ) (j : ℕ) (θ : ℝ) (x : Ω) :
    bellRemFun f j θ x = sqrtDensity f θ x *
      completeExpBellRem j (fun r ↦ (1 / 2 : ℝ) * rawScore f r θ x) := by rfl

end PointwiseDefs

/-! ### 2. Parametric measures, Fisher information, and `L^2` vector lifts -/

section MeasureAndLpVectors
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The measure $P_\theta$ with real-valued density `f θ` relative to a base measure `μ`. -/
def densityMeasure (μ : Measure Ω) (f : ℝ → Ω → ℝ) (θ : ℝ) : Measure Ω :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (f θ x))

theorem densityMeasure_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (θ : ℝ) :
    densityMeasure μ f θ = μ.withDensity (fun x ↦ ENNReal.ofReal (f θ x)) := by rfl

/-- The Fisher information $\mathcal{I}(\theta) = \mathbb{E}_\theta[Y_1^2]$. -/
def rawFisherInfo (μ : Measure Ω) (f : ℝ → Ω → ℝ) (θ : ℝ) : ℝ :=
  ∫ x, rawScore f 1 θ x ^ 2 ∂(densityMeasure μ f θ)

theorem rawFisherInfo_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (θ : ℝ) :
    rawFisherInfo μ f θ = ∫ x, rawScore f 1 θ x ^ 2 ∂(densityMeasure μ f θ) := by rfl

/-- Totalized $L^2(\mu)$ lift of a real-valued function: returns `h.toLp g` if `g ∈ L^2(μ)` and `0`
otherwise. -/
def toLpOrZero (μ : Measure Ω) (g : Ω → ℝ) : Lp ℝ 2 μ := by
  classical exact if h : MemLp g 2 μ then h.toLp g else 0

/-- Definitional equation for `toLpOrZero` when `g ∈ L^2(μ)`. -/
theorem toLpOrZero_eq_toLp {μ : Measure Ω} {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    toLpOrZero μ g = hg.toLp g := by classical simp [toLpOrZero, hg]

/-- Almost-everywhere representative of `toLpOrZero μ g` when `g ∈ L^2(μ)`. -/
theorem coeFn_toLpOrZero {μ : Measure Ω} {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    (toLpOrZero μ g : Ω → ℝ) =ᵐ[μ] g := by rw [toLpOrZero_eq_toLp hg]; exact hg.coeFn_toLp

/-- Inner product of two `toLpOrZero` lifts in $L^2(\mu)$. -/
theorem inner_toLpOrZero {μ : Measure Ω} {g h : Ω → ℝ}
    (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    ⟪toLpOrZero μ g, toLpOrZero μ h⟫_ℝ = ∫ x, g x * h x ∂μ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_toLpOrZero hg, coeFn_toLpOrZero hh] with x hxg hxh
  simp [hxg, hxh, mul_comm]

/-- The square-root embedding vector $s_\theta \in L^2(\mu)$ (zero if not in $L^2(\mu)$). -/
def sqrtEmbedLp (μ : Measure Ω) (f : ℝ → Ω → ℝ) (θ : ℝ) : Lp ℝ 2 μ :=
  toLpOrZero μ (sqrtDensity f θ)

theorem sqrtEmbedLp_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (θ : ℝ) :
    sqrtEmbedLp μ f θ = toLpOrZero μ (sqrtDensity f θ) := by rfl

/-- Almost-everywhere representative of `sqrtEmbedLp` when `sqrtDensity f θ ∈ L^2(μ)`. -/
theorem coeFn_sqrtEmbedLp {μ : Measure Ω} {f : ℝ → Ω → ℝ} {θ : ℝ}
    (h : MemLp (sqrtDensity f θ) 2 μ) :
    (sqrtEmbedLp μ f θ : Ω → ℝ) =ᵐ[μ] sqrtDensity f θ := coeFn_toLpOrZero h

/-- The $k$-th jet vector $\eta_k(\theta) \in L^2(\mu)$ (zero if not in $L^2(\mu)$). -/
def jetLp (μ : Measure Ω) (f : ℝ → Ω → ℝ) (k : ℕ) (θ : ℝ) : Lp ℝ 2 μ :=
  toLpOrZero μ (pointwiseJet f k θ)

theorem jetLp_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (k : ℕ) (θ : ℝ) :
    jetLp μ f k θ = toLpOrZero μ (pointwiseJet f k θ) := by rfl

/-- Almost-everywhere representative of `jetLp` when `pointwiseJet f k θ ∈ L^2(μ)`. -/
theorem coeFn_jetLp {μ : Measure Ω} {f : ℝ → Ω → ℝ} {k : ℕ} {θ : ℝ}
    (h : MemLp (pointwiseJet f k θ) 2 μ) :
    (jetLp μ f k θ : Ω → ℝ) =ᵐ[μ] pointwiseJet f k θ := coeFn_toLpOrZero h

/-- At order `0`, `jetLp` coincides with `sqrtEmbedLp`. -/
@[simp] theorem jetLp_zero (μ : Measure Ω) (f : ℝ → Ω → ℝ) (θ : ℝ) :
    jetLp μ f 0 θ = sqrtEmbedLp μ f θ := by
  have heq : pointwiseJet f 0 θ = sqrtDensity f θ := funext (pointwiseJet_zero f θ)
  rw [jetLp_def, sqrtEmbedLp_def, heq]

/-- Function-level identity `jetLp μ f 0 = sqrtEmbedLp μ f`. -/
theorem jetLp_zero_eq_sqrtEmbedLp (μ : Measure Ω) (f : ℝ → Ω → ℝ) :
    jetLp μ f 0 = sqrtEmbedLp μ f :=
  funext (jetLp_zero μ f)

/-- The $k$-th raw score vector $Y_k(\theta) \in L^2(P_\theta)$ (zero if not in $L^2(P_\theta)$). -/
def scoreLp (μ : Measure Ω) (f : ℝ → Ω → ℝ) (k : ℕ) (θ : ℝ) : Lp ℝ 2 (densityMeasure μ f θ) :=
  toLpOrZero (densityMeasure μ f θ) (rawScore f k θ)

theorem scoreLp_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (k : ℕ) (θ : ℝ) :
    scoreLp μ f k θ = toLpOrZero (densityMeasure μ f θ) (rawScore f k θ) := by rfl

/-- Almost-everywhere representative of `scoreLp` when `rawScore f k θ ∈ L^2(P_θ)`. -/
theorem coeFn_scoreLp {μ : Measure Ω} {f : ℝ → Ω → ℝ} {k : ℕ} {θ : ℝ}
    (h : MemLp (rawScore f k θ) 2 (densityMeasure μ f θ)) :
    (scoreLp μ f k θ : Ω → ℝ) =ᵐ[densityMeasure μ f θ] rawScore f k θ := coeFn_toLpOrZero h

/-- The $k$-th score-image vector $\widetilde{Y}_k(\theta) \in L^2(\mu)$. -/
def scoreImageLp (μ : Measure Ω) (f : ℝ → Ω → ℝ) (k : ℕ) (θ : ℝ) : Lp ℝ 2 μ :=
  toLpOrZero μ (scoreImageFun f k θ)

theorem scoreImageLp_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (k : ℕ) (θ : ℝ) :
    scoreImageLp μ f k θ = toLpOrZero μ (scoreImageFun f k θ) := by rfl

/-- Almost-everywhere representative of `scoreImageLp` when `scoreImageFun f k θ ∈ L^2(μ)`. -/
theorem coeFn_scoreImageLp {μ : Measure Ω} {f : ℝ → Ω → ℝ} {k : ℕ} {θ : ℝ}
    (h : MemLp (scoreImageFun f k θ) 2 μ) :
    (scoreImageLp μ f k θ : Ω → ℝ) =ᵐ[μ] scoreImageFun f k θ := coeFn_toLpOrZero h

/-- The centered estimation error vector $Z_0 \in L^2(P_\theta)$. -/
def centeredErrorLp (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (θ : ℝ) :
    Lp ℝ 2 (densityMeasure μ f θ) := toLpOrZero (densityMeasure μ f θ) (centeredError T θ)

theorem centeredErrorLp_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (θ : ℝ) :
    centeredErrorLp μ f T θ = toLpOrZero (densityMeasure μ f θ) (centeredError T θ) := by rfl

/-- Almost-everywhere representative of `centeredErrorLp` when `centeredError T θ ∈ L^2(P_θ)`. -/
theorem coeFn_centeredErrorLp {μ : Measure Ω} {f : ℝ → Ω → ℝ} {T : Ω → ℝ} {θ : ℝ}
    (h : MemLp (centeredError T θ) 2 (densityMeasure μ f θ)) :
    (centeredErrorLp μ f T θ : Ω → ℝ) =ᵐ[densityMeasure μ f θ] centeredError T θ :=
  coeFn_toLpOrZero h

/-- The ambient estimation error vector $\widetilde{Z}_0 \in L^2(\mu)$. -/
def ambientErrorLp (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (θ : ℝ) : Lp ℝ 2 μ :=
  toLpOrZero μ (ambientErrorFun f T θ)

theorem ambientErrorLp_def (μ : Measure Ω) (f : ℝ → Ω → ℝ) (T : Ω → ℝ) (θ : ℝ) :
    ambientErrorLp μ f T θ = toLpOrZero μ (ambientErrorFun f T θ) := by rfl

/-- Almost-everywhere representative of `ambientErrorLp` when `ambientErrorFun f T θ ∈ L^2(μ)`. -/
theorem coeFn_ambientErrorLp {μ : Measure Ω} {f : ℝ → Ω → ℝ} {T : Ω → ℝ} {θ : ℝ}
    (h : MemLp (ambientErrorFun f T θ) 2 μ) :
    (ambientErrorLp μ f T θ : Ω → ℝ) =ᵐ[μ] ambientErrorFun f T θ := coeFn_toLpOrZero h

end MeasureAndLpVectors

/-! ### 3. Regularity hypotheses, Fréchet jets in `L^2(μ)`, and dominated differentiation -/

section Regularity
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Regularity hypotheses for a one-parameter family of densities `f : ℝ → Ω → ℝ` relative to `μ`
up to differentiation order `N` at parameter value `θ`: positivity, measurability, unit total mass,
$C^N$ smoothness at `θ` `μ`-a.e., $L^2(\mu)$ membership of jets up to order `N`, Fréchet
differentiability of the jet curve `jetLp μ f k` in $L^2(\mu)$ on a neighborhood of `θ` for every
`k < N`, $L^2(P_\theta)$ membership of raw scores up to order `N`, and
differentiation of the unit-mass normalization under the integral sign when `1 ≤ N`. -/
structure IsRegularStatisticalModel (μ : Measure Ω) (f : ℝ → Ω → ℝ) (N : ℕ) (θ : ℝ) : Prop where
  /-- The density `f θ` is strictly positive `μ`-almost everywhere. -/
  ae_pos : ∀ᵐ x ∂μ, 0 < f θ x
  /-- The density `f θ` is `μ`-a.e. measurable. -/
  aemeasurable_density : AEMeasurable (f θ) μ
  /-- The density `f θ` integrates to `1` against `μ`. -/
  integral_density : ∫ x, f θ x ∂μ = 1
  /-- For `μ`-a.e. `x`, `t ↦ f t x` is $N$-times continuously differentiable at `θ`. -/
  contDiffAt_density : ∀ᵐ x ∂μ, ContDiffAt ℝ N (fun t ↦ f t x) θ
  /-- Every pointwise jet of order `k ≤ N` lies in $L^2(\mu)$. -/
  memLp_jet : ∀ k, k ≤ N → MemLp (pointwiseJet f k θ) 2 μ
  /-- Every jet curve `jetLp μ f k` (`k < N`) is Fréchet differentiable in $L^2(\mu)$ on a
  neighborhood of `θ` with ambient derivative `jetLp μ f (k + 1)`. -/
  hasDerivAt_jetLp : ∀ k, k < N → ∀ᶠ t in 𝓝 θ, HasDerivAt (jetLp μ f k) (jetLp μ f (k + 1) t) t
  /-- Every raw score of order `1 ≤ k ≤ N` lies in $L^2(P_\theta)$. -/
  memLp_rawScore : ∀ k, 1 ≤ k → k ≤ N → MemLp (rawScore f k θ) 2 (densityMeasure μ f θ)
  /-- When `1 ≤ N`, the integral of $\partial_\theta f(\theta, x)$ against `μ` vanishes. -/
  integral_deriv_density_eq_zero : 1 ≤ N → ∫ x, deriv (fun t ↦ f t x) θ ∂μ = 0

/-- Locally unbiased estimator regularity at `θ`: `T` has finite second moment under $P_\theta$,
is unbiased in a neighborhood of `θ` ($\int T(x) f(t, x)\,d\mu(x) = t$), and permits
differentiation of $t \mapsto \int T(x) f(t, x)\,d\mu(x)$ under the integral sign at `θ`. -/
structure IsUnbiasedRegularEstimator (μ : Measure Ω) (f : ℝ → Ω → ℝ) (θ : ℝ) (T : Ω → ℝ) :
    Prop where
  /-- The estimator lies in $L^2(P_\theta)$. -/
  memLp_two : MemLp T 2 (densityMeasure μ f θ)
  /-- The estimator is unbiased for all parameters in a neighborhood of `θ`. -/
  eventually_unbiased : ∀ᶠ t in 𝓝 θ, ∫ x, T x * f t x ∂μ = t
  /-- Differentiation under the integral sign holds for `t ↦ ∫ x, T x * f t x ∂μ` at `θ`. -/
  hasDerivAt_integral :
    HasDerivAt (fun t ↦ ∫ x, T x * f t x ∂μ) (∫ x, T x * deriv (fun t ↦ f t x) θ ∂μ) θ

/-- Under `IsRegularStatisticalModel`, the density `f θ` is `μ`-a.e. nonnegative. -/
theorem IsRegularStatisticalModel.ae_nonneg {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) : 0 ≤ᵐ[μ] f θ :=
  hM.ae_pos.mono fun _ hx ↦ le_of_lt hx

/-- Under `IsRegularStatisticalModel`, the square-root density `sqrtDensity f θ` lies in
$L^2(\mu)$. -/
theorem IsRegularStatisticalModel.memLp_sqrtDensity {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ}
    {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) : MemLp (sqrtDensity f θ) 2 μ :=
  (hM.memLp_jet 0 (Nat.zero_le N)).ae_eq
    (Eventually.of_forall fun x ↦ pointwiseJet_zero f θ x)

/-- Under `IsRegularStatisticalModel`, the density `f θ` is `μ`-integrable. -/
theorem IsRegularStatisticalModel.integrable_density {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ}
    {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) : Integrable (f θ) μ := by
  refine hM.memLp_sqrtDensity.integrable_sq.congr ?_
  filter_upwards [hM.ae_nonneg] with x hx; simp [sqrtDensity_apply, Real.sq_sqrt hx]

/-- Under `IsRegularStatisticalModel`, `densityMeasure μ f θ` is a probability measure. -/
theorem isProbabilityMeasure_densityMeasure {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) : IsProbabilityMeasure (densityMeasure μ f θ) := by
  refine ⟨?_⟩
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hM.integrable_density hM.ae_nonneg,
    hM.integral_density, ENNReal.ofReal_one]

/-- Ambient $L^2(\mu)$ derivative of the $k$-th jet at `θ` (`\nabla_{\partial_\theta}\eta_k =
\eta_{k+1}`). -/
theorem IsRegularStatisticalModel.hasDerivAt_jetLp_at {μ : Measure Ω} {f : ℝ → Ω → ℝ}
    {N k : ℕ} {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hk : k < N) :
    HasDerivAt (jetLp μ f k) (jetLp μ f (k + 1) θ) θ :=
  (hM.hasDerivAt_jetLp k hk).self_of_nhds

/-- Fréchet derivative in $L^2(\mu)$ of the $k$-th jet curve at `θ`. -/
theorem IsRegularStatisticalModel.hasFDerivAt_jetLp_at {μ : Measure Ω} {f : ℝ → Ω → ℝ}
    {N k : ℕ} {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hk : k < N) :
    HasFDerivAt (jetLp μ f k)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (jetLp μ f (k + 1) θ)) θ :=
  (hM.hasDerivAt_jetLp_at hk).hasFDerivAt

/-- First-order $L^2(\mu)$ derivative of the square-root embedding `sqrtEmbedLp` at `θ`. -/
theorem IsRegularStatisticalModel.hasDerivAt_sqrtEmbedLp {μ : Measure Ω} {f : ℝ → Ω → ℝ}
    {N : ℕ} {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) :
    HasDerivAt (sqrtEmbedLp μ f) (jetLp μ f 1 θ) θ := by
  rw [← jetLp_zero_eq_sqrtEmbedLp]
  exact hM.hasDerivAt_jetLp_at (by omega)

/-- First-order Fréchet derivative in $L^2(\mu)$ of `sqrtEmbedLp` at `θ`. -/
theorem IsRegularStatisticalModel.hasFDerivAt_sqrtEmbedLp {μ : Measure Ω} {f : ℝ → Ω → ℝ}
    {N : ℕ} {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hN : 1 ≤ N) :
    HasFDerivAt (sqrtEmbedLp μ f)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (jetLp μ f 1 θ)) θ :=
  (hM.hasDerivAt_sqrtEmbedLp hN).hasFDerivAt

/-- For every `k ≤ N`, the $k$-th iterated derivative of `sqrtEmbedLp μ f : ℝ → Lp ℝ 2 μ` in the
Hilbert space $L^2(\mu)$ equals `jetLp μ f k θ` (`\eta_k(\theta) = \partial_\theta^k s_\theta`). -/
theorem IsRegularStatisticalModel.iteratedDeriv_sqrtEmbedLp_eq_jetLp {μ : Measure Ω}
    {f : ℝ → Ω → ℝ} {N k : ℕ} {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hk : k ≤ N) :
    iteratedDeriv k (sqrtEmbedLp μ f) θ = jetLp μ f k θ := by
  suffices ∀ m ≤ N, iteratedDeriv m (sqrtEmbedLp μ f) =ᶠ[𝓝 θ] jetLp μ f m from
    (this k hk).self_of_nhds
  intro m hm
  induction m with
  | zero =>
    filter_upwards with t
    simp
  | succ m ih =>
    have hm_le : m ≤ N := Nat.le_of_succ_le hm
    have hprev : iteratedDeriv m (sqrtEmbedLp μ f) =ᶠ[𝓝 θ] jetLp μ f m := ih hm_le
    have hprev_nhds : ∀ᶠ t in 𝓝 θ, iteratedDeriv m (sqrtEmbedLp μ f) =ᶠ[𝓝 t] jetLp μ f m :=
      eventually_eventuallyEq_nhds.mpr hprev
    filter_upwards [hprev_nhds, hM.hasDerivAt_jetLp m (by omega)] with t hdt hhd
    rw [iteratedDeriv_succ, hdt.deriv_eq, hhd.deriv]

/-- Metric compatibility of the flat ambient connection in $L^2(\mu)$ along the jet curves:
$\partial_\theta \langle \eta_i, \eta_j \rangle = \langle \eta_{i+1}, \eta_j \rangle +
\langle \eta_i, \eta_{j+1} \rangle$. -/
theorem IsRegularStatisticalModel.hasDerivAt_inner_jetLp {μ : Measure Ω} {f : ℝ → Ω → ℝ}
    {N i j : ℕ} {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) (hi : i < N) (hj : j < N) :
    HasDerivAt (fun t ↦ ⟪jetLp μ f i t, jetLp μ f j t⟫_ℝ)
      (⟪jetLp μ f (i + 1) θ, jetLp μ f j θ⟫_ℝ + ⟪jetLp μ f i θ, jetLp μ f (j + 1) θ⟫_ℝ) θ :=
  add_comm (⟪jetLp μ f i θ, jetLp μ f (j + 1) θ⟫_ℝ) _ ▸
    (hM.hasDerivAt_jetLp_at hi).inner ℝ (hM.hasDerivAt_jetLp_at hj)

/-- Integration against `densityMeasure μ f θ` reduces to `f θ`-weighted integration against `μ`. -/
theorem integral_densityMeasure {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (g : Ω → ℝ) :
    ∫ x, g x ∂(densityMeasure μ f θ) = ∫ x, f θ x * g x ∂μ := by
  simpa [densityMeasure_def, smul_eq_mul] using
    TauCeti.Probability.integral_withDensity_ofReal hM.aemeasurable_density hM.ae_nonneg g

/-- Integrability against `densityMeasure μ f θ` is equivalent to integrability of `f θ * g`
against `μ`. -/
theorem integrable_densityMeasure_iff {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (g : Ω → ℝ) :
    Integrable g (densityMeasure μ f θ) ↔ Integrable (fun x ↦ f θ x * g x) μ := by
  simpa [densityMeasure_def, smul_eq_mul] using
    TauCeti.Probability.integrable_withDensity_ofReal_iff (g := g)
      hM.aemeasurable_density hM.ae_nonneg

/-- For a regular model, `g` lies in $L^2(P_\theta)$ if and only if `g * s_\theta` lies in
$L^2(\mu)$. -/
theorem memLp_two_densityMeasure_iff_mul_sqrtDensity {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ}
    {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) {g : Ω → ℝ} :
    MemLp g 2 (densityMeasure μ f θ) ↔ MemLp (fun x ↦ g x * sqrtDensity f θ x) 2 μ := by
  have hac_to : μ ≪ densityMeasure μ f θ :=
    absolutelyContinuous_withDensity_ofReal hM.aemeasurable_density hM.ae_pos
  constructor
  · intro hg
    have hg_meas : AEStronglyMeasurable g μ := hg.aestronglyMeasurable.mono_ac hac_to
    have hsmul : MemLp (fun x ↦ √(f θ x) • g x) 2 μ := by
      rw [memLp_iff, TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity μ (f θ)
        hM.aemeasurable_density hg_meas]
      exact hg.eLpNorm_lt_top
    exact hsmul.ae_eq (Eventually.of_forall fun x ↦ by simp [sqrtDensity_apply, mul_comm])
  · intro hgs
    have hsqrt_pos : ∀ᵐ x ∂μ, √(f θ x) ≠ 0 :=
      hM.ae_pos.mono fun _ hx ↦ (Real.sqrt_pos.mpr hx).ne'
    have hg_meas : AEStronglyMeasurable g μ := by
      have hprod : AEStronglyMeasurable (fun x ↦ (g x * sqrtDensity f θ x) * (√(f θ x))⁻¹) μ :=
        hgs.aestronglyMeasurable.mul hM.aemeasurable_density.sqrt.inv.aestronglyMeasurable
      refine hprod.congr ?_
      filter_upwards [hsqrt_pos] with x hx
      simp [sqrtDensity_apply, mul_assoc, mul_inv_cancel₀ hx]
    rw [memLp_iff, densityMeasure_def, ← TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity μ (f θ)
      hM.aemeasurable_density hg_meas]
    have heq : (fun x ↦ √(f θ x) • g x) = fun x ↦ g x * sqrtDensity f θ x := by
      ext x; simp [sqrtDensity_apply, mul_comm]
    rw [heq]; exact hgs.eLpNorm_lt_top

/-- Under `IsRegularStatisticalModel`, every score image `scoreImageFun f k θ` for `1 ≤ k ≤ N`
lies in $L^2(\mu)$. -/
theorem IsRegularStatisticalModel.memLp_scoreImageFun {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ}
    {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    MemLp (scoreImageFun f k θ) 2 μ :=
  (memLp_two_densityMeasure_iff_mul_sqrtDensity hM).mp (hM.memLp_rawScore k hk1 hkN)

/-- Monotonicity of `IsRegularStatisticalModel` in the regularity order `M ≤ N`. -/
theorem IsRegularStatisticalModel.of_le {μ : Measure Ω} {f : ℝ → Ω → ℝ} {M N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) (hMN : M ≤ N) : IsRegularStatisticalModel μ f M θ where
  ae_pos := hM.ae_pos
  aemeasurable_density := hM.aemeasurable_density
  integral_density := hM.integral_density
  contDiffAt_density := hM.contDiffAt_density.mono fun _ hx ↦ hx.of_le (by exact_mod_cast hMN)
  memLp_jet k hk := hM.memLp_jet k (hk.trans hMN)
  hasDerivAt_jetLp k hk := hM.hasDerivAt_jetLp k (lt_of_lt_of_le hk hMN)
  memLp_rawScore k hk1 hkM := hM.memLp_rawScore k hk1 (hkM.trans hMN)
  integral_deriv_density_eq_zero h1 := hM.integral_deriv_density_eq_zero (h1.trans hMN)

/-- Dominated $L^2(\mu)$ Fréchet-differentiation criterion for `toLpOrZero`: if `g t ∈ L^2(μ)` for
`t ∈ Metric.ball θ δ` (`0 < δ`), `g' ∈ L^2(μ)`, `B ∈ L^2(μ)`, and `μ`-a.e. `x` satisfies
`HasDerivAt (fun u ↦ g u x) · t` with derivative norm bounded by `B x` on `Metric.ball θ δ` and
`HasDerivAt (fun u ↦ g u x) (g' x) θ` at `θ`, then `t ↦ toLpOrZero μ (g t)` has $L^2(\mu)$
derivative `toLpOrZero μ g'` at `θ`. -/
theorem hasDerivAt_toLpOrZero_of_dominated {μ : Measure Ω} {g : ℝ → Ω → ℝ} {g' B : Ω → ℝ}
    {θ δ : ℝ} (hδ : 0 < δ) (hg_mem : ∀ t ∈ Metric.ball θ δ, MemLp (g t) 2 μ)
    (hg'_mem : MemLp g' 2 μ) (hB_mem : MemLp B 2 μ)
    (hderiv : ∀ᵐ x ∂μ,
      (∀ t ∈ Metric.ball θ δ, ∃ d, HasDerivAt (fun u ↦ g u x) d t ∧ ‖d‖ ≤ B x) ∧
        HasDerivAt (fun u ↦ g u x) (g' x) θ) :
    HasDerivAt (fun t ↦ toLpOrZero μ (g t)) (toLpOrZero μ g') θ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let D : ℝ → Lp ℝ 2 μ := fun h ↦
    h⁻¹ • (toLpOrZero μ (g (θ + h)) - toLpOrZero μ (g θ)) - toLpOrZero μ g'
  suffices hnorm : Tendsto (fun h ↦ ‖D h‖) (𝓝[≠] 0) (𝓝 0) by
    rwa [tendsto_iff_norm_sub_tendsto_zero]
  let F : ℝ → Ω → ℝ := fun h x ↦ (h⁻¹ * (g (θ + h) x - g θ x) - g' x) ^ 2
  let bound : Ω → ℝ := fun x ↦ (‖B x‖ + ‖g' x‖) ^ 2
  have hbound_int : Integrable bound μ := (hB_mem.norm.add hg'_mem.norm).integrable_sq
  have hball_ev : ∀ᶠ h : ℝ in 𝓝[≠] 0, θ + h ∈ Metric.ball θ δ ∧ h ≠ 0 := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds 0 hδ),
      self_mem_nhdsWithin] with h hh hne
    refine ⟨?_, hne⟩
    simpa [Metric.mem_ball, dist_self_add_left] using hh
  have hnorm_sq_eq : ∀ᶠ h : ℝ in 𝓝[≠] 0, ‖D h‖ ^ 2 = ∫ x, F h x ∂μ := by
    filter_upwards [hball_ev] with h ⟨hth, _⟩
    have hθ_mem : θ ∈ Metric.ball θ δ := Metric.mem_ball_self hδ
    let d_fun : Ω → ℝ := fun x ↦ h⁻¹ * (g (θ + h) x - g θ x) - g' x
    have hD_ae : (D h : Ω → ℝ) =ᵐ[μ] d_fun := by
      filter_upwards [Lp.coeFn_sub (h⁻¹ • (toLpOrZero μ (g (θ + h)) - toLpOrZero μ (g θ)))
          (toLpOrZero μ g'),
        Lp.coeFn_smul h⁻¹ (toLpOrZero μ (g (θ + h)) - toLpOrZero μ (g θ)),
        Lp.coeFn_sub (toLpOrZero μ (g (θ + h))) (toLpOrZero μ (g θ)),
        coeFn_toLpOrZero (hg_mem (θ + h) hth),
        coeFn_toLpOrZero (hg_mem θ hθ_mem),
        coeFn_toLpOrZero hg'_mem] with x h1 h2 h3 h4 h5 h6
      change ((h⁻¹ • (toLpOrZero μ (g (θ + h)) - toLpOrZero μ (g θ)) - toLpOrZero μ g' :
        Lp ℝ 2 μ) : Ω → ℝ) x = d_fun x
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6]
      simp [d_fun, smul_eq_mul]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hD_ae] with x hx
    simp [F, d_fun, hx, sq]
  have hF_meas : ∀ᶠ h : ℝ in 𝓝[≠] 0, AEStronglyMeasurable (F h) μ := by
    filter_upwards [hball_ev] with h ⟨hth, _⟩
    have hθ_mem : θ ∈ Metric.ball θ δ := Metric.mem_ball_self hδ
    have hd_mem : MemLp (fun x ↦ h⁻¹ * (g (θ + h) x - g θ x) - g' x) 2 μ :=
      (((hg_mem (θ + h) hth).sub (hg_mem θ hθ_mem)).const_smul h⁻¹).sub hg'_mem
    exact hd_mem.integrable_sq.aestronglyMeasurable
  have hF_bound : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ x ∂μ, ‖F h x‖ ≤ bound x := by
    filter_upwards [hball_ev] with h ⟨hth, hne⟩
    filter_upwards [hderiv] with x ⟨hball_x, _⟩
    have hθ_mem : θ ∈ Metric.ball θ δ := Metric.mem_ball_self hδ
    have hseg : segment ℝ θ (θ + h) ⊆ Metric.ball θ δ :=
      (convex_ball θ δ).segment_subset hθ_mem hth
    have hdiff_seg : ∀ u ∈ segment ℝ θ (θ + h),
        HasDerivWithinAt (fun s ↦ g s x) (deriv (fun s ↦ g s x) u) (segment ℝ θ (θ + h)) u := by
      intro u hu
      obtain ⟨d, hd, _⟩ := hball_x u (hseg hu)
      exact hd.hasDerivWithinAt.congr_deriv hd.deriv.symm
    have hnorm_seg : ∀ u ∈ segment ℝ θ (θ + h), ‖deriv (fun s ↦ g s x) u‖ ≤ ‖B x‖ := by
      intro u hu
      obtain ⟨d, hd, hdB⟩ := hball_x u (hseg hu)
      rw [hd.deriv]
      exact hdB.trans ((le_abs_self (B x)).trans_eq (Real.norm_eq_abs (B x)).symm)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hdiff_seg hnorm_seg (convex_segment θ (θ + h)) (left_mem_segment ℝ θ (θ + h))
      (right_mem_segment ℝ θ (θ + h))
    have hquot : ‖h⁻¹ * (g (θ + h) x - g θ x)‖ ≤ ‖B x‖ := by
      rw [norm_mul, norm_inv]
      have hnh : ‖(θ + h) - θ‖ = ‖h‖ := by simp
      rw [hnh] at hmvt
      have hpos_h : 0 < ‖h‖ := norm_pos_iff.mpr hne
      calc
        ‖h‖⁻¹ * ‖g (θ + h) x - g θ x‖ ≤ ‖h‖⁻¹ * (‖B x‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hpos_h.le)
        _ = ‖B x‖ := by field_simp [hpos_h.ne']
    have hdiff_le : |h⁻¹ * (g (θ + h) x - g θ x) - g' x| ≤ ‖B x‖ + ‖g' x‖ := by
      calc
        |h⁻¹ * (g (θ + h) x - g θ x) - g' x| = ‖h⁻¹ * (g (θ + h) x - g θ x) - g' x‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ ‖h⁻¹ * (g (θ + h) x - g θ x)‖ + ‖g' x‖ := norm_sub_le _ _
        _ ≤ ‖B x‖ + ‖g' x‖ := add_le_add hquot le_rfl
    dsimp only [F, bound]
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun h ↦ F h x) (𝓝[≠] 0) (𝓝 0) := by
    filter_upwards [hderiv] with x ⟨_, hθ_x⟩
    have hsl : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (θ + h) x - g θ x)) (𝓝[≠] 0) (𝓝 (g' x)) := by
      simpa [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hθ_x
    have hsub : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (θ + h) x - g θ x) - g' x) (𝓝[≠] 0) (𝓝 0) := by
      simpa [sub_self] using hsl.sub (tendsto_const_nhds (x := g' x))
    simpa [F] using hsub.pow 2
  have hint_lim : Tendsto (fun h ↦ ∫ x, F h x ∂μ) (𝓝[≠] 0) (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int hF_lim
  rw [integral_zero] at hint_lim
  have hsq_lim : Tendsto (fun h ↦ ‖D h‖ ^ 2) (𝓝[≠] 0) (𝓝 0) :=
    hint_lim.congr' (hnorm_sq_eq.mono fun _ hh ↦ hh.symm)
  have hsqrt_lim : Tendsto (fun h ↦ √(‖D h‖ ^ 2)) (𝓝[≠] 0) (𝓝 (√0)) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt_lim
  exact hsqrt_lim.congr fun h ↦ Real.sqrt_sq (norm_nonneg (D h))

/-- Uniform local domination criterion for `hasDerivAt_jetLp`: if on `Metric.ball θ δ` (`0 < δ`)
both `pointwiseJet f k t` and `pointwiseJet f (k + 1) t` lie in $L^2(\mu)$, `B ∈ L^2(μ)`, and for
`μ`-a.e. `x` the map `u ↦ pointwiseJet f k u x` has derivative `pointwiseJet f (k + 1) u x` bounded
in norm by `B x` for every `u ∈ Metric.ball θ δ`, then `HasDerivAt (jetLp μ f k)
(jetLp μ f (k + 1) t) t` holds for all `t` in a neighborhood of `θ`. -/
theorem eventually_hasDerivAt_jetLp_of_dominated {μ : Measure Ω} {f : ℝ → Ω → ℝ} {B : Ω → ℝ}
    {k : ℕ} {θ δ : ℝ} (hδ : 0 < δ)
    (hmem_k : ∀ t ∈ Metric.ball θ δ, MemLp (pointwiseJet f k t) 2 μ)
    (hmem_succ : ∀ t ∈ Metric.ball θ δ, MemLp (pointwiseJet f (k + 1) t) 2 μ)
    (hB : MemLp B 2 μ)
    (hderiv : ∀ᵐ x ∂μ, ∀ u ∈ Metric.ball θ δ,
      HasDerivAt (fun s ↦ pointwiseJet f k s x) (pointwiseJet f (k + 1) u x) u ∧
        ‖pointwiseJet f (k + 1) u x‖ ≤ B x) :
    ∀ᶠ t in 𝓝 θ, HasDerivAt (jetLp μ f k) (jetLp μ f (k + 1) t) t := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with t ht
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds ht)
  refine hasDerivAt_toLpOrZero_of_dominated hε
    (fun u hu ↦ hmem_k u (hsub hu)) (hmem_succ t ht) hB ?_
  filter_upwards [hderiv] with x hx
  exact ⟨fun u hu ↦ ⟨pointwiseJet f (k + 1) u x, (hx u (hsub hu)).1, (hx u (hsub hu)).2⟩,
    (hx t ht).1⟩

/-- Dominated-differentiation criterion for `IsUnbiasedRegularEstimator`: if `T ∈ L^2(P_θ)` is
locally unbiased around `θ` and `t ↦ T x * f t x` has an integrable dominating bound on `s ∈ 𝓝 θ`,
then `IsUnbiasedRegularEstimator` holds. -/
theorem isUnbiasedRegularEstimator_of_dominated {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ}
    {θ : ℝ} {T bound : Ω → ℝ} {s : Set ℝ} (hM : IsRegularStatisticalModel μ f N θ)
    (hT_memLp : MemLp T 2 (densityMeasure μ f θ))
    (hT_unb : ∀ᶠ t in 𝓝 θ, ∫ x, T x * f t x ∂μ = t) (hs : s ∈ 𝓝 θ)
    (hmeas : ∀ᶠ t in 𝓝 θ, AEStronglyMeasurable (fun x ↦ T x * f t x) μ)
    (hmeas_deriv : AEStronglyMeasurable (fun x ↦ T x * deriv (fun t ↦ f t x) θ) μ)
    (hbound : ∀ᵐ x ∂μ, ∀ t ∈ s, ‖T x * deriv (fun u ↦ f u x) t‖ ≤ bound x)
    (hbound_int : Integrable bound μ)
    (hdiff : ∀ᵐ x ∂μ, ∀ t ∈ s, DifferentiableAt ℝ (fun u ↦ f u x) t) :
    IsUnbiasedRegularEstimator μ f θ T := by
  have : IsProbabilityMeasure (densityMeasure μ f θ) := isProbabilityMeasure_densityMeasure hM
  have hT_int : Integrable (fun x ↦ T x * f θ x) μ :=
    ((integrable_densityMeasure_iff hM T).mp (hT_memLp.integrable one_le_two)).congr
      (Eventually.of_forall fun x ↦ mul_comm (f θ x) (T x))
  have hhas : ∀ᵐ x ∂μ, ∀ t ∈ s,
      HasDerivAt (fun u ↦ T x * f u x) (T x * deriv (fun u ↦ f u x) t) t :=
    hdiff.mono fun x hx t ht ↦ (hx t ht).hasDerivAt.const_mul (T x)
  exact ⟨hT_memLp, hT_unb, (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas hT_int
    hmeas_deriv hbound hbound_int hhas).2⟩

/-- The measure `densityMeasure μ f θ` is always absolutely continuous with respect to `μ`. -/
theorem densityMeasure_absolutelyContinuous (μ : Measure Ω) (f : ℝ → Ω → ℝ) (θ : ℝ) :
    densityMeasure μ f θ ≪ μ :=
  withDensity_absolutelyContinuous μ _

/-- Under `IsRegularStatisticalModel`, the base measure `μ` is absolutely continuous with respect to
`densityMeasure μ f θ`. -/
theorem IsRegularStatisticalModel.absolutelyContinuous_densityMeasure {μ : Measure Ω}
    {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) :
    μ ≪ densityMeasure μ f θ :=
  absolutelyContinuous_withDensity_ofReal hM.aemeasurable_density hM.ae_pos

/-- The square-root multiplication linear isometry $\mathcal{J} : L^2(P_\theta) \simeq_{\ell_i}
L^2(\mu)$ associated to a regular statistical model. -/
def IsRegularStatisticalModel.weightIsometry {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ} {θ : ℝ}
    (hM : IsRegularStatisticalModel μ f N θ) :
    Lp ℝ 2 (densityMeasure μ f θ) ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
  TauCeti.weightL2Isometry ℝ μ (f θ) hM.ae_pos hM.aemeasurable_density

/-- Pointwise `μ`-a.e. action of `hM.weightIsometry`: multiplication by `sqrtDensity f θ`. -/
theorem IsRegularStatisticalModel.coeFn_weightIsometry {μ : Measure Ω} {f : ℝ → Ω → ℝ} {N : ℕ}
    {θ : ℝ} (hM : IsRegularStatisticalModel μ f N θ) (g : Lp ℝ 2 (densityMeasure μ f θ)) :
    (hM.weightIsometry g : Ω → ℝ) =ᵐ[μ] fun x ↦ sqrtDensity f θ x * (g : Ω → ℝ) x :=
  TauCeti.coeFn_weightL2Isometry ℝ μ (f θ) hM.ae_pos hM.aemeasurable_density g

end Regularity

end Papers.arxiv_2509_17886
