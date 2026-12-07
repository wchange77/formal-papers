module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Yi, Leyan Fang, Romeo Ortega, "On the
   solvability of parameter estimation-based observers for nonlinear systems",
   arXiv:2603.09076 (v2), https://arxiv.org/abs/2603.09076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Compactness.Compact
import TauCeti.Dynamics.Flow.Variational

/-!
# Core Definitions and Flow Regularity for PEBO Solvability

Core definitions for nonautonomous nonlinear dynamical systems, parameter estimation-based
observers (PEBO), backward distinguishability, dynamic extensions, invariant foliations, and
local/global parameter identifiability, together with `C^(k+1)` regularity and cocycle/variational
identities for local and complete nonautonomous ODE flows on finite-dimensional real inner product
spaces.

## Main declarations

- `IsCompleteFlow`: complete forward and backward ODE flow `X(x, t; s)` for `ẋ = f(x, t)`.
- `IsFlowOn`: local ODE flow `X(x, t; s)` on `U × J × J` for `ẋ = f(x, t)` (matching
  Assumptions 1 and 3), with `IsCompleteFlow` as the `(Set.univ, Set.univ)` specialization
  (`IsCompleteFlow.isFlowOn`).
- `outputEvolution`: output flow `Y(x, t; s) = h(X(x, t; s))`.
- `IsForwardBoundedIn`: forward trajectory boundedness in an open state set `𝒳` (Assumption 1).
- `IsBackwardDistinguishable`: backward distinguishability on `𝒳` over `[t - t⋆, t]` (Assumption 2).
- `SolvesPeboPDE`: first-order linear transport PDE `∂φ/∂t + (∂φ/∂x) f = β(h(x), t)` (Eq. (3)).
- `IsLeftInverseOn`: time-indexed left inverse `φL(φ(x, t), t) = x` (Section 2.1.1).
- `IsDynamicExtension`, `IsDynamicExtensionFrom`: PEBO dynamic extension `ζ̇ = β(y, t)` for
  `t ≥ 0` and for arbitrary initial time `t ≥ t₀` (Eq. (4)).
- `peboRegressor`: induced nonlinearly parameterized regression map `h(φL(ζ(t) + θ, t))` (Eq. (13)).
- `IsLocallyIdentifiableAt`, `IsLocallyIdentifiableOnAt`, `IsGloballyIdentifiableAt`,
  `IsGloballyIdentifiableOnAt`: local and global parameter identifiability (unrestricted and
  subset-restricted) over a time interval (Definition 1, Eq. (14)).
- `invariant_foliation`, `invariant_foliation_from`: constancy of `φ(x(t), t) - ζ(t)` along
  trajectories starting at `t = 0` or at arbitrary `t₀ ≥ 0` (Eq. (5)).
- `IsFlowOn.contDiffOn`, `IsCompleteFlow.contDiff`: joint `C^(k+1)` regularity on `U × J × J`
  (and globally) for flows of `C^(k+1)` vector fields, via smooth compact-support cutoffs.
- `IsFlowOn.deriv_init_add_fderiv_eq_zero`, `IsCompleteFlow.deriv_init_add_fderiv_eq_zero`: flow
  transport identity `∂X/∂t(x, t; s) + (∂X/∂x)(x, t; s) f(x, t) = 0`.
- `IsFlowOn.hasDerivAt_fderiv`, `IsCompleteFlow.hasDerivAt_fderiv`: variational ODE for
  `s ↦ ∂X/∂x(x, t; s)`.
- `IsFlowOn.fderiv_injective`, `IsFlowOn.fderiv_comp_inv`, `IsCompleteFlow.fderiv_injective`:
  injectivity and invertibility of the spatial Jacobian `∂X/∂x(x, t; s)`.

## Source correspondence

Corresponds to Section 2 (`sec:2`, Eqs. (1)–(8), Assumptions `assm:1`, `assm:2`, `assm:back`),
Section 3.2 (Eq. (13)), and Section 4 (Definition 1, Eq. (14)) of `arXiv:2603.09076` (v2).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_09076

open Set Filter Topology

section PureDefinitions

variable {E F G : Type*}

/-- Output evolution `Y(x, t; s) = h(X(x, t; s))` along the flow initialized at `(x, t)`. -/
def outputEvolution (h : E → F) (X : E → ℝ → ℝ → E) (x : E) (t s : ℝ) : F :=
  h (X x t s)

theorem outputEvolution_def (h : E → F) (X : E → ℝ → ℝ → E) (x : E) (t s : ℝ) :
    outputEvolution h X x t s = h (X x t s) := by rfl

@[simp]
theorem outputEvolution_apply (h : E → F) (X : E → ℝ → ℝ → E) (x : E) (t s : ℝ) :
    outputEvolution h X x t s = h (X x t s) := by rfl

/-- Backward distinguishability on `𝒳` over `[0, tStar]`: for every `t ≥ tStar` and any pair
`xₐ, x_b ∈ 𝒳`, identical outputs over `[t - tStar, t]` force `xₐ = x_b`. -/
def IsBackwardDistinguishable (h : E → F) (X : E → ℝ → ℝ → E) (𝒳 : Set E)
    (tStar : ℝ) : Prop :=
  ∀ t ≥ tStar, ∀ xₐ ∈ 𝒳, ∀ x_b ∈ 𝒳,
    (∀ s ∈ Icc (t - tStar) t, outputEvolution h X xₐ t s = outputEvolution h X x_b t s) →
    xₐ = x_b

theorem isBackwardDistinguishable_def (h : E → F) (X : E → ℝ → ℝ → E) (𝒳 : Set E)
    (tStar : ℝ) :
    IsBackwardDistinguishable h X 𝒳 tStar =
      (∀ t ≥ tStar, ∀ xₐ ∈ 𝒳, ∀ x_b ∈ 𝒳,
        (∀ s ∈ Icc (t - tStar) t,
          outputEvolution h X xₐ t s = outputEvolution h X x_b t s) → xₐ = x_b) := by rfl

@[simp]
theorem isBackwardDistinguishable_iff {h : E → F} {X : E → ℝ → ℝ → E} {𝒳 : Set E}
    {tStar : ℝ} :
    IsBackwardDistinguishable h X 𝒳 tStar ↔
      ∀ t ≥ tStar, ∀ xₐ ∈ 𝒳, ∀ x_b ∈ 𝒳,
        (∀ s ∈ Icc (t - tStar) t,
          outputEvolution h X xₐ t s = outputEvolution h X x_b t s) → xₐ = x_b := by rfl

/-- Left invertibility of `φ(·, t)` on `𝒳` over a time set `I` via `φL`. -/
def IsLeftInverseOn (φ : E → ℝ → G) (φL : G → ℝ → E) (𝒳 : Set E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ 𝒳, φL (φ x t) t = x

theorem isLeftInverseOn_def (φ : E → ℝ → G) (φL : G → ℝ → E) (𝒳 : Set E) (I : Set ℝ) :
    IsLeftInverseOn φ φL 𝒳 I = (∀ t ∈ I, ∀ x ∈ 𝒳, φL (φ x t) t = x) := by rfl

@[simp]
theorem isLeftInverseOn_iff {φ : E → ℝ → G} {φL : G → ℝ → E} {𝒳 : Set E} {I : Set ℝ} :
    IsLeftInverseOn φ φL 𝒳 I ↔ ∀ t ∈ I, ∀ x ∈ 𝒳, φL (φ x t) t = x := by rfl

/-- The nonlinearly parameterized PEBO regressor `Φ(θ, t) = h(φL(ζ(t) + θ, t))`. -/
def peboRegressor [Add G] (h : E → F) (φL : G → ℝ → E) (ζ : ℝ → G) (θ : G) (t : ℝ) : F :=
  h (φL (ζ t + θ) t)

theorem peboRegressor_def [Add G] (h : E → F) (φL : G → ℝ → E) (ζ : ℝ → G) (θ : G) (t : ℝ) :
    peboRegressor h φL ζ θ t = h (φL (ζ t + θ) t) := by rfl

@[simp]
theorem peboRegressor_apply [Add G] (h : E → F) (φL : G → ℝ → E) (ζ : ℝ → G) (θ : G) (t : ℝ) :
    peboRegressor h φL ζ θ t = h (φL (ζ t + θ) t) := by rfl

/-- Global identifiability of a regressor `Φ(θ, t)` at `θ₁` over a time set `I` (`δ = +∞`). -/
def IsGloballyIdentifiableAt (Φ : G → ℝ → F) (θ₁ : G) (I : Set ℝ) : Prop :=
  ∀ θ : G, (∀ t ∈ I, Φ θ t = Φ θ₁ t) → θ₁ = θ

theorem isGloballyIdentifiableAt_def (Φ : G → ℝ → F) (θ₁ : G) (I : Set ℝ) :
    IsGloballyIdentifiableAt Φ θ₁ I =
      (∀ θ : G, (∀ t ∈ I, Φ θ t = Φ θ₁ t) → θ₁ = θ) := by rfl

@[simp]
theorem isGloballyIdentifiableAt_iff {Φ : G → ℝ → F} {θ₁ : G} {I : Set ℝ} :
    IsGloballyIdentifiableAt Φ θ₁ I ↔ ∀ θ : G, (∀ t ∈ I, Φ θ t = Φ θ₁ t) → θ₁ = θ := by rfl

/-- Global identifiability of a regressor `Φ(θ, t)` restricted to a parameter subset `S` at `θ₁`
over a time set `I`. -/
def IsGloballyIdentifiableOnAt (Φ : G → ℝ → F) (S : Set G) (θ₁ : G) (I : Set ℝ) : Prop :=
  ∀ θ ∈ S, (∀ t ∈ I, Φ θ t = Φ θ₁ t) → θ₁ = θ

theorem isGloballyIdentifiableOnAt_def (Φ : G → ℝ → F) (S : Set G) (θ₁ : G) (I : Set ℝ) :
    IsGloballyIdentifiableOnAt Φ S θ₁ I =
      (∀ θ ∈ S, (∀ t ∈ I, Φ θ t = Φ θ₁ t) → θ₁ = θ) := by rfl

@[simp]
theorem isGloballyIdentifiableOnAt_iff {Φ : G → ℝ → F} {S : Set G} {θ₁ : G} {I : Set ℝ} :
    IsGloballyIdentifiableOnAt Φ S θ₁ I ↔
      ∀ θ ∈ S, (∀ t ∈ I, Φ θ t = Φ θ₁ t) → θ₁ = θ := by rfl

end PureDefinitions

section MetricDefinitions

/-- Forward boundedness and invariance in an open state region `𝒳`: the trajectory starting at
`x₀` at `t = 0` is uniformly bounded and remains in `𝒳` for all `t ≥ 0`. -/
def IsForwardBoundedIn {E : Type*} [PseudoMetricSpace E] (X : E → ℝ → ℝ → E) (𝒳 : Set E)
    (x₀ : E) : Prop :=
  Bornology.IsBounded (X x₀ 0 '' Ici (0 : ℝ)) ∧ ∀ t ≥ (0 : ℝ), X x₀ 0 t ∈ 𝒳

theorem isForwardBoundedIn_def {E : Type*} [PseudoMetricSpace E] (X : E → ℝ → ℝ → E)
    (𝒳 : Set E) (x₀ : E) :
    IsForwardBoundedIn X 𝒳 x₀ =
      (Bornology.IsBounded (X x₀ 0 '' Ici (0 : ℝ)) ∧ ∀ t ≥ (0 : ℝ), X x₀ 0 t ∈ 𝒳) := by rfl

@[simp]
theorem isForwardBoundedIn_iff {E : Type*} [PseudoMetricSpace E] {X : E → ℝ → ℝ → E}
    {𝒳 : Set E} {x₀ : E} :
    IsForwardBoundedIn X 𝒳 x₀ ↔
      Bornology.IsBounded (X x₀ 0 '' Ici (0 : ℝ)) ∧ ∀ t ≥ (0 : ℝ), X x₀ 0 t ∈ 𝒳 := by rfl

/-- Local identifiability of a regressor `Φ(θ, t)` at `θ₁` over a time set `I`: there exists
`δ > 0` such that any `θ ∈ B(θ₁, δ)` matching `Φ(θ₁, ·)` on `I` equals `θ₁`. -/
def IsLocallyIdentifiableAt {G F : Type*} [PseudoMetricSpace G] (Φ : G → ℝ → F) (θ₁ : G)
    (I : Set ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ θ ∈ Metric.ball θ₁ δ, (∀ t ∈ I, Φ θ t = Φ θ₁ t) → θ₁ = θ

theorem isLocallyIdentifiableAt_def {G F : Type*} [PseudoMetricSpace G] (Φ : G → ℝ → F)
    (θ₁ : G) (I : Set ℝ) :
    IsLocallyIdentifiableAt Φ θ₁ I =
      (∃ δ > (0 : ℝ), ∀ θ ∈ Metric.ball θ₁ δ, (∀ t ∈ I, Φ θ t = Φ θ₁ t) → θ₁ = θ) := by rfl

@[simp]
theorem isLocallyIdentifiableAt_iff {G F : Type*} [PseudoMetricSpace G] {Φ : G → ℝ → F}
    {θ₁ : G} {I : Set ℝ} :
    IsLocallyIdentifiableAt Φ θ₁ I ↔
      ∃ δ > (0 : ℝ), ∀ θ ∈ Metric.ball θ₁ δ, (∀ t ∈ I, Φ θ t = Φ θ₁ t) → θ₁ = θ := by rfl

theorem IsGloballyIdentifiableAt.isLocallyIdentifiableAt {G F : Type*} [PseudoMetricSpace G]
    {Φ : G → ℝ → F} {θ₁ : G} {I : Set ℝ} (h : IsGloballyIdentifiableAt Φ θ₁ I) :
    IsLocallyIdentifiableAt Φ θ₁ I :=
  ⟨1, zero_lt_one, fun θ _ hEq ↦ h θ hEq⟩

/-- Local identifiability of a regressor `Φ(θ, t)` restricted to a parameter subset `S` at `θ₁`
over a time set `I`: there exists `δ > 0` such that any `θ ∈ B(θ₁, δ) ∩ S` matching `Φ(θ₁, ·)`
on `I` equals `θ₁`. -/
def IsLocallyIdentifiableOnAt {G F : Type*} [PseudoMetricSpace G] (Φ : G → ℝ → F) (S : Set G)
    (θ₁ : G) (I : Set ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ θ ∈ Metric.ball θ₁ δ ∩ S, (∀ t ∈ I, Φ θ t = Φ θ₁ t) → θ₁ = θ

theorem isLocallyIdentifiableOnAt_def {G F : Type*} [PseudoMetricSpace G] (Φ : G → ℝ → F)
    (S : Set G) (θ₁ : G) (I : Set ℝ) :
    IsLocallyIdentifiableOnAt Φ S θ₁ I =
      (∃ δ > (0 : ℝ), ∀ θ ∈ Metric.ball θ₁ δ ∩ S, (∀ t ∈ I, Φ θ t = Φ θ₁ t) → θ₁ = θ) := by rfl

@[simp]
theorem isLocallyIdentifiableOnAt_iff {G F : Type*} [PseudoMetricSpace G] {Φ : G → ℝ → F}
    {S : Set G} {θ₁ : G} {I : Set ℝ} :
    IsLocallyIdentifiableOnAt Φ S θ₁ I ↔
      ∃ δ > (0 : ℝ), ∀ θ ∈ Metric.ball θ₁ δ ∩ S, (∀ t ∈ I, Φ θ t = Φ θ₁ t) → θ₁ = θ := by rfl

theorem IsGloballyIdentifiableOnAt.isLocallyIdentifiableOnAt {G F : Type*} [PseudoMetricSpace G]
    {Φ : G → ℝ → F} {S : Set G} {θ₁ : G} {I : Set ℝ}
    (h : IsGloballyIdentifiableOnAt Φ S θ₁ I) :
    IsLocallyIdentifiableOnAt Φ S θ₁ I :=
  ⟨1, zero_lt_one, fun θ hθ hEq ↦ h θ hθ.2 hEq⟩

theorem isLocallyIdentifiableOnAt_univ_iff {G F : Type*} [PseudoMetricSpace G]
    {Φ : G → ℝ → F} {θ₁ : G} {I : Set ℝ} :
    IsLocallyIdentifiableOnAt Φ Set.univ θ₁ I ↔ IsLocallyIdentifiableAt Φ θ₁ I := by
  simp

theorem IsLocallyIdentifiableAt.isLocallyIdentifiableOnAt {G F : Type*} [PseudoMetricSpace G]
    {Φ : G → ℝ → F} {θ₁ : G} {I : Set ℝ}
    (h : IsLocallyIdentifiableAt Φ θ₁ I) (S : Set G) :
    IsLocallyIdentifiableOnAt Φ S θ₁ I := by
  obtain ⟨δ, hδ, hident⟩ := h
  exact ⟨δ, hδ, fun θ hθ hEq ↦ hident θ hθ.1 hEq⟩

end MetricDefinitions

section NormedDefinitions

/-- A flow `X x t s` (denoted `X(x, t; s)` in the source) is a complete solution map for the
nonautonomous ODE `ẋ = f(x, t)` if it satisfies the initial condition `X(x, t; t) = x` and
`∂/∂s X(x, t; s) = f(X(x, t; s), s)` for all `x, t, s`. -/
def IsCompleteFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ → E) (X : E → ℝ → ℝ → E) : Prop :=
  (∀ x t, X x t t = x) ∧
  (∀ x t s, HasDerivAt (fun u ↦ X x t u) (f (X x t s) s) s)

theorem isCompleteFlow_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ → E) (X : E → ℝ → ℝ → E) :
    IsCompleteFlow f X =
      ((∀ x t, X x t t = x) ∧
        (∀ x t s, HasDerivAt (fun u ↦ X x t u) (f (X x t s) s) s)) := by rfl

@[simp]
theorem isCompleteFlow_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → E} {X : E → ℝ → ℝ → E} :
    IsCompleteFlow f X ↔
      (∀ x t, X x t t = x) ∧
      (∀ x t s, HasDerivAt (fun u ↦ X x t u) (f (X x t s) s) s) := by rfl

theorem IsCompleteFlow.init {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → E} {X : E → ℝ → ℝ → E} (hX : IsCompleteFlow f X) (x : E) (t : ℝ) :
    X x t t = x :=
  hX.1 x t

theorem IsCompleteFlow.hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → E} {X : E → ℝ → ℝ → E} (hX : IsCompleteFlow f X) (x : E) (t s : ℝ) :
    HasDerivAt (fun u ↦ X x t u) (f (X x t s) s) s :=
  hX.2 x t s

theorem IsCompleteFlow.continuous_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → E} {X : E → ℝ → ℝ → E} (hX : IsCompleteFlow f X) (x : E) (t : ℝ) :
    Continuous (fun s ↦ X x t s) :=
  continuous_iff_continuousAt.2 fun s ↦ (hX.hasDerivAt x t s).continuousAt

/-- A flow `X x t s` (denoted `X(x, t; s)` in the source) is a local solution map on `U × J × J`
for the nonautonomous ODE `ẋ = f(x, t)` if it satisfies the initial condition `X(x, t; t) = x` and
`∂/∂s X(x, t; s) = f(X(x, t; s), s)` for all `x ∈ U` and `t, s ∈ J`. -/
def IsFlowOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ → E) (X : E → ℝ → ℝ → E) (U : Set E) (J : Set ℝ) : Prop :=
  (∀ x ∈ U, ∀ t ∈ J, X x t t = x) ∧
  (∀ x ∈ U, ∀ t ∈ J, ∀ s ∈ J, HasDerivAt (fun u ↦ X x t u) (f (X x t s) s) s)

theorem isFlowOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ → E) (X : E → ℝ → ℝ → E) (U : Set E) (J : Set ℝ) :
    IsFlowOn f X U J =
      ((∀ x ∈ U, ∀ t ∈ J, X x t t = x) ∧
        (∀ x ∈ U, ∀ t ∈ J, ∀ s ∈ J,
          HasDerivAt (fun u ↦ X x t u) (f (X x t s) s) s)) := by rfl

@[simp]
theorem isFlowOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → E} {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ} :
    IsFlowOn f X U J ↔
      (∀ x ∈ U, ∀ t ∈ J, X x t t = x) ∧
      (∀ x ∈ U, ∀ t ∈ J, ∀ s ∈ J, HasDerivAt (fun u ↦ X x t u) (f (X x t s) s) s) := by rfl

theorem IsFlowOn.init {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → E} {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ}
    (hX : IsFlowOn f X U J) {x : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ J) :
    X x t t = x :=
  hX.1 x hx t ht

theorem IsFlowOn.hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → E} {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ}
    (hX : IsFlowOn f X U J) {x : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ J)
    {s : ℝ} (hs : s ∈ J) :
    HasDerivAt (fun u ↦ X x t u) (f (X x t s) s) s :=
  hX.2 x hx t ht s hs

theorem IsFlowOn.continuousOn_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → E} {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ}
    (hX : IsFlowOn f X U J) {x : E} (hx : x ∈ U) {t : ℝ} (ht : t ∈ J) :
    ContinuousOn (fun s ↦ X x t s) J :=
  fun _ hs ↦ (hX.hasDerivAt hx ht hs).continuousAt.continuousWithinAt

theorem IsFlowOn.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → E} {X : E → ℝ → ℝ → E} {U U' : Set E} {J J' : Set ℝ}
    (hX : IsFlowOn f X U J) (hU : U' ⊆ U) (hJ : J' ⊆ J) :
    IsFlowOn f X U' J' :=
  ⟨fun _ hx _ ht ↦ hX.init (hU hx) (hJ ht),
   fun _ hx _ ht _ hs ↦ hX.hasDerivAt (hU hx) (hJ ht) (hJ hs)⟩

theorem IsCompleteFlow.isFlowOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → E} {X : E → ℝ → ℝ → E} (hX : IsCompleteFlow f X) (U : Set E) (J : Set ℝ) :
    IsFlowOn f X U J :=
  ⟨fun x _ t _ ↦ hX.init x t, fun x _ t _ s _ ↦ hX.hasDerivAt x t s⟩

theorem isFlowOn_univ_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → E} {X : E → ℝ → ℝ → E} :
    IsFlowOn f X Set.univ Set.univ ↔ IsCompleteFlow f X := by
  simp

/-- Dynamic extension `ζ̇(t) = β(y(t), t)` for `t ≥ 0`. -/
def IsDynamicExtension {F G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (β : F → ℝ → G) (y : ℝ → F) (ζ : ℝ → G) : Prop :=
  ∀ t ≥ (0 : ℝ), HasDerivAt ζ (β (y t) t) t

theorem isDynamicExtension_def {F G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (β : F → ℝ → G) (y : ℝ → F) (ζ : ℝ → G) :
    IsDynamicExtension β y ζ = (∀ t ≥ (0 : ℝ), HasDerivAt ζ (β (y t) t) t) := by rfl

@[simp]
theorem isDynamicExtension_iff {F G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {β : F → ℝ → G} {y : ℝ → F} {ζ : ℝ → G} :
    IsDynamicExtension β y ζ ↔ ∀ t ≥ (0 : ℝ), HasDerivAt ζ (β (y t) t) t := by rfl

/-- Dynamic extension `ζ̇(t) = β(y(t), t)` initialized at arbitrary time `t₀`, holding for all
`t ≥ t₀`. -/
def IsDynamicExtensionFrom {F G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (β : F → ℝ → G) (y : ℝ → F) (ζ : ℝ → G) (t₀ : ℝ) : Prop :=
  ∀ t ≥ t₀, HasDerivAt ζ (β (y t) t) t

theorem isDynamicExtensionFrom_def {F G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (β : F → ℝ → G) (y : ℝ → F) (ζ : ℝ → G) (t₀ : ℝ) :
    IsDynamicExtensionFrom β y ζ t₀ = (∀ t ≥ t₀, HasDerivAt ζ (β (y t) t) t) := by rfl

@[simp]
theorem isDynamicExtensionFrom_iff {F G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {β : F → ℝ → G} {y : ℝ → F} {ζ : ℝ → G} {t₀ : ℝ} :
    IsDynamicExtensionFrom β y ζ t₀ ↔ ∀ t ≥ t₀, HasDerivAt ζ (β (y t) t) t := by rfl

theorem isDynamicExtensionFrom_zero_iff {F G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {β : F → ℝ → G} {y : ℝ → F} {ζ : ℝ → G} :
    IsDynamicExtensionFrom β y ζ 0 ↔ IsDynamicExtension β y ζ := by
  simp

theorem IsDynamicExtension.to_from {F G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {β : F → ℝ → G} {y : ℝ → F} {ζ : ℝ → G}
    (hζ : IsDynamicExtension β y ζ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsDynamicExtensionFrom β y ζ t₀ :=
  fun t ht ↦ hζ t (le_trans ht₀ ht)

theorem IsDynamicExtensionFrom.mono {F G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {β : F → ℝ → G} {y : ℝ → F} {ζ : ℝ → G} {t₀ t₁ : ℝ}
    (hζ : IsDynamicExtensionFrom β y ζ t₀) (hle : t₀ ≤ t₁) :
    IsDynamicExtensionFrom β y ζ t₁ :=
  fun t ht ↦ hζ t (le_trans hle ht)

/-- The first-order PEBO PDE `∂φ/∂t(x, t) + (∂φ/∂x)(x, t) f(x, t) = β(h(x), t)` on
`𝒳 × [0, ∞)` for a `C¹`-differentiable mapping `φ`. -/
def SolvesPeboPDE {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → ℝ → E) (h : E → F) (β : F → ℝ → G) (φ : E → ℝ → G) (𝒳 : Set E) : Prop :=
  ∀ x ∈ 𝒳, ∀ t ≥ (0 : ℝ),
    DifferentiableAt ℝ (fun p : E × ℝ ↦ φ p.1 p.2) (x, t) ∧
    deriv (fun τ ↦ φ x τ) t + fderiv ℝ (fun y ↦ φ y t) x (f x t) = β (h x) t

theorem solvesPeboPDE_def {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → ℝ → E) (h : E → F) (β : F → ℝ → G) (φ : E → ℝ → G) (𝒳 : Set E) :
    SolvesPeboPDE f h β φ 𝒳 =
      (∀ x ∈ 𝒳, ∀ t ≥ (0 : ℝ),
        DifferentiableAt ℝ (fun p : E × ℝ ↦ φ p.1 p.2) (x, t) ∧
        deriv (fun τ ↦ φ x τ) t + fderiv ℝ (fun y ↦ φ y t) x (f x t) = β (h x) t) := by rfl

@[simp]
theorem solvesPeboPDE_iff {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → ℝ → E} {h : E → F} {β : F → ℝ → G} {φ : E → ℝ → G} {𝒳 : Set E} :
    SolvesPeboPDE f h β φ 𝒳 ↔
      ∀ x ∈ 𝒳, ∀ t ≥ (0 : ℝ),
        DifferentiableAt ℝ (fun p : E × ℝ ↦ φ p.1 p.2) (x, t) ∧
        deriv (fun τ ↦ φ x τ) t + fderiv ℝ (fun y ↦ φ y t) x (f x t) = β (h x) t := by rfl

/-- Along a trajectory `x(t)` of `ẋ = f(x, t)` staying in `𝒳`, a solution `φ` to the PEBO PDE
transforms the dynamics into `d/dt φ(x(t), t) = β(h(x(t)), t)`. -/
theorem SolvesPeboPDE.hasDerivAt_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → ℝ → E} {h : E → F} {β : F → ℝ → G} {φ : E → ℝ → G} {𝒳 : Set E}
    (hφ : SolvesPeboPDE f h β φ 𝒳) {x : ℝ → E} {t : ℝ}
    (ht : 0 ≤ t) (hx_mem : x t ∈ 𝒳) (hx_deriv : HasDerivAt x (f (x t) t) t) :
    HasDerivAt (fun τ ↦ φ (x τ) τ) (β (h (x t)) t) t := by
  obtain ⟨hdiff, hpde⟩ := hφ (x t) hx_mem t ht
  have hcomp : HasDerivAt (fun τ ↦ φ (x τ) τ)
      (fderiv ℝ (fun p : E × ℝ ↦ φ p.1 p.2) (x t, t) (f (x t) t, (1 : ℝ))) t := by
    have hprod : HasDerivAt (fun τ ↦ (x τ, τ)) (f (x t) t, (1 : ℝ)) t :=
      hx_deriv.prodMk (hasDerivAt_id t)
    exact HasFDerivAt.comp_hasDerivAt (l := fun p : E × ℝ ↦ φ p.1 p.2)
      (f := fun τ ↦ (x τ, τ)) t hdiff.hasFDerivAt hprod
  have hsplit : fderiv ℝ (fun p : E × ℝ ↦ φ p.1 p.2) (x t, t) (f (x t) t, (1 : ℝ)) =
      deriv (fun τ ↦ φ (x t) τ) t + fderiv ℝ (fun y ↦ φ y t) (x t) (f (x t) t) := by
    have hpair : (f (x t) t, (1 : ℝ)) = (0, (1 : ℝ)) + (f (x t) t, (0 : ℝ)) := by simp
    rw [hpair, map_add]
    congr 1
    · have ht' : HasDerivAt (fun τ ↦ φ (x t) τ)
          (fderiv ℝ (fun p : E × ℝ ↦ φ p.1 p.2) (x t, t) (0, (1 : ℝ))) t :=
        HasFDerivAt.comp_hasDerivAt (l := fun p : E × ℝ ↦ φ p.1 p.2)
          (f := fun τ ↦ (x t, τ)) t hdiff.hasFDerivAt
          ((hasDerivAt_const t (x t)).prodMk (hasDerivAt_id t))
      exact ht'.deriv.symm
    · have hx' : HasFDerivAt (fun y ↦ φ y t)
          ((fderiv ℝ (fun p : E × ℝ ↦ φ p.1 p.2) (x t, t)).comp
            (ContinuousLinearMap.inl ℝ E ℝ)) (x t) :=
        HasFDerivAt.comp (g := fun p : E × ℝ ↦ φ p.1 p.2) (f := fun y : E ↦ (y, t)) (x t)
          hdiff.hasFDerivAt ((hasFDerivAt_id (x t)).prodMk (hasFDerivAt_const t (x t)))
      rw [hx'.fderiv]
      rfl
  rw [hsplit, hpde] at hcomp
  exact hcomp

/-- Invariant foliation of PEBO (Eq. (5)): along any trajectory `x(t)` in `𝒳` and dynamic extension
`ζ̇ = β(h(x(t)), t)`, there is a constant vector `θ = φ(x(0), 0) - ζ(0)` such that
`φ(x(t), t) = ζ(t) + θ` for all `t ≥ 0`. -/
theorem invariant_foliation {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → ℝ → E} {h : E → F} {β : F → ℝ → G} {φ : E → ℝ → G} {𝒳 : Set E}
    (hφ : SolvesPeboPDE f h β φ 𝒳) {x : ℝ → E} {ζ : ℝ → G}
    (hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ 𝒳)
    (hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x (f (x t) t) t)
    (hζ : IsDynamicExtension β (fun t ↦ h (x t)) ζ) :
    ∀ t ≥ (0 : ℝ), φ (x t) t = ζ t + (φ (x 0) 0 - ζ 0) := by
  intro t ht
  have hdiff : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun τ ↦ φ (x τ) τ - ζ τ) 0 s := by
    intro s hs
    have h1 := hφ.hasDerivAt_comp hs (hx_mem s hs) (hx_deriv s hs)
    have h2 := hζ s hs
    exact (h1.sub h2).congr_deriv (sub_self _)
  have hconst : φ (x t) t - ζ t = φ (x 0) 0 - ζ 0 := by
    refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun τ ↦ φ (x τ) τ - ζ τ)
      (convex_Ici (0 : ℝ)) ?_ ?_ ht (le_refl (0 : ℝ))
    · exact fun s hs ↦ (hdiff s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      have hfd := (hdiff s hs).hasFDerivAt.hasFDerivWithinAt (s := Ici (0 : ℝ))
      rw [hfd.fderivWithin (uniqueDiffOn_Ici 0 s hs)]
      ext
      simp
  exact eq_add_of_sub_eq' hconst

/-- Invariant foliation of PEBO initialized at `t₀ ≥ 0`: along any trajectory `x(t)` in `𝒳` and
dynamic extension `ζ̇ = β(h(x(t)), t)` for `t ≥ t₀`, there is a constant vector
`θ = φ(x(t₀), t₀) - ζ(t₀)` such that `φ(x(t), t) = ζ(t) + θ` for all `t ≥ t₀`. -/
theorem invariant_foliation_from {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → ℝ → E} {h : E → F} {β : F → ℝ → G} {φ : E → ℝ → G} {𝒳 : Set E}
    (hφ : SolvesPeboPDE f h β φ 𝒳) {x : ℝ → E} {ζ : ℝ → G} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hx_mem : ∀ t ≥ t₀, x t ∈ 𝒳)
    (hx_deriv : ∀ t ≥ t₀, HasDerivAt x (f (x t) t) t)
    (hζ : IsDynamicExtensionFrom β (fun t ↦ h (x t)) ζ t₀) :
    ∀ t ≥ t₀, φ (x t) t = ζ t + (φ (x t₀) t₀ - ζ t₀) := by
  intro t ht
  have hdiff : ∀ s ∈ Ici t₀, HasDerivAt (fun τ ↦ φ (x τ) τ - ζ τ) 0 s := by
    intro s hs
    have h1 := hφ.hasDerivAt_comp (le_trans ht₀ hs) (hx_mem s hs) (hx_deriv s hs)
    have h2 := hζ s hs
    exact (h1.sub h2).congr_deriv (sub_self _)
  have hconst : φ (x t) t - ζ t = φ (x t₀) t₀ - ζ t₀ := by
    refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun τ ↦ φ (x τ) τ - ζ τ)
      (convex_Ici t₀) ?_ ?_ ht (le_refl t₀)
    · exact fun s hs ↦ (hdiff s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      have hfd := (hdiff s hs).hasFDerivAt.hasFDerivWithinAt (s := Ici t₀)
      rw [hfd.fderivWithin (uniqueDiffOn_Ici t₀ s hs)]
      ext
      simp
  exact eq_add_of_sub_eq' hconst

end NormedDefinitions

section FlowRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniqueness of ODE solutions on a compact interval `[a, b]` for a `C¹` nonautonomous vector
field on a finite-dimensional space (without global Lipschitz hypotheses). -/
private lemma ode_unique_Icc_of_contDiff {f : E → ℝ → E}
    (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2))
    {γ₁ γ₂ : ℝ → E} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hγ₁ : ∀ s ∈ Icc a b, HasDerivAt γ₁ (f (γ₁ s) s) s)
    (hγ₂ : ∀ s ∈ Icc a b, HasDerivAt γ₂ (f (γ₂ s) s) s)
    (heq : γ₁ t₀ = γ₂ t₀) :
    ∀ s ∈ Icc a b, γ₁ s = γ₂ s := by
  have hcont₁ : ContinuousOn γ₁ (Icc a b) := fun s hs ↦ (hγ₁ s hs).continuousAt.continuousWithinAt
  have hcont₂ : ContinuousOn γ₂ (Icc a b) := fun s hs ↦ (hγ₂ s hs).continuousAt.continuousWithinAt
  have hbdd₁ : Bornology.IsBounded (γ₁ '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hcont₁).isBounded
  have hbdd₂ : Bornology.IsBounded (γ₂ '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hcont₂).isBounded
  obtain ⟨R₁, hR₁⟩ := hbdd₁.subset_closedBall (0 : E)
  obtain ⟨R₂, hR₂⟩ := hbdd₂.subset_closedBall (0 : E)
  set R : ℝ := max (max R₁ R₂) 1
  have hmem₁ : ∀ s ∈ Icc a b, γ₁ s ∈ Metric.closedBall (0 : E) R := fun s hs ↦
    Metric.closedBall_subset_closedBall (le_trans (le_max_left _ _) (le_max_left _ _))
      (hR₁ ⟨s, hs, rfl⟩)
  have hmem₂ : ∀ s ∈ Icc a b, γ₂ s ∈ Metric.closedBall (0 : E) R := fun s hs ↦
    Metric.closedBall_subset_closedBall (le_trans (le_max_right _ _) (le_max_left _ _))
      (hR₂ ⟨s, hs, rfl⟩)
  have hK_compact : IsCompact (Metric.closedBall (0 : E) R ×ˢ Icc a b) :=
    (isCompact_closedBall (0 : E) R).prod isCompact_Icc
  have hderiv_cont : Continuous (fun p : E × ℝ ↦ ‖fderiv ℝ (fun q : E × ℝ ↦ f q.1 q.2) p‖) :=
    (hf.continuous_fderiv one_ne_zero).norm
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hderiv_cont.continuousOn
  set K : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hlip : ∀ s ∈ Icc a b, LipschitzOnWith K (fun x ↦ f x s) (Metric.closedBall (0 : E) R) := by
    intro s hs
    refine (convex_closedBall (0 : E) R).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) ?_ ?_
    · intro x _
      have hdiff := (hf.differentiable one_ne_zero (x, s)).hasFDerivAt
      exact (HasFDerivAt.comp (g := fun q : E × ℝ ↦ f q.1 q.2) (f := fun y : E ↦ (y, s)) x
        hdiff ((hasFDerivAt_id x).prodMk (hasFDerivAt_const s x))).differentiableAt
    · intro x hx
      have hdiff := (hf.differentiable one_ne_zero (x, s)).hasFDerivAt
      have hx' : HasFDerivAt (fun y ↦ f y s)
          ((fderiv ℝ (fun q : E × ℝ ↦ f q.1 q.2) (x, s)).comp
            (ContinuousLinearMap.inl ℝ E ℝ)) x :=
        HasFDerivAt.comp (g := fun q : E × ℝ ↦ f q.1 q.2) (f := fun y : E ↦ (y, s)) x
          hdiff ((hasFDerivAt_id x).prodMk (hasFDerivAt_const s x))
      rw [hx'.fderiv]
      have hle1 : ‖(fderiv ℝ (fun q : E × ℝ ↦ f q.1 q.2) (x, s)).comp
          (ContinuousLinearMap.inl ℝ E ℝ)‖ ≤
          ‖fderiv ℝ (fun q : E × ℝ ↦ f q.1 q.2) (x, s)‖ * ‖ContinuousLinearMap.inl ℝ E ℝ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      have hinl : ‖ContinuousLinearMap.inl ℝ E ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Prod.norm_def]
      have hle2 : ‖fderiv ℝ (fun q : E × ℝ ↦ f q.1 q.2) (x, s)‖ ≤ C := by
        have hb := hC (x, s) ⟨hx, hs⟩
        simpa only [norm_norm] using hb
      have hle3 : ‖(fderiv ℝ (fun q : E × ℝ ↦ f q.1 q.2) (x, s)).comp
          (ContinuousLinearMap.inl ℝ E ℝ)‖ ≤ (K : ℝ) := by
        calc ‖(fderiv ℝ (fun q : E × ℝ ↦ f q.1 q.2) (x, s)).comp
              (ContinuousLinearMap.inl ℝ E ℝ)‖
            ≤ ‖fderiv ℝ (fun q : E × ℝ ↦ f q.1 q.2) (x, s)‖ * 1 := by
              nlinarith [norm_nonneg (fderiv ℝ (fun q : E × ℝ ↦ f q.1 q.2) (x, s))]
          _ = ‖fderiv ℝ (fun q : E × ℝ ↦ f q.1 q.2) (x, s)‖ := mul_one _
          _ ≤ C := hle2
          _ ≤ max C 0 := le_max_left _ _
      exact_mod_cast hle3
  intro s hs
  rcases le_total t₀ s with hts | hst
  · have hsub : Icc t₀ s ⊆ Icc a b := Icc_subset_Icc ht₀.1 hs.2
    have huniq := ODE_solution_unique_of_mem_Icc_right
      (v := fun τ x ↦ f x τ) (s := fun _ ↦ Metric.closedBall (0 : E) R) (K := K)
      (a := t₀) (b := s) (f := γ₁) (g := γ₂)
      (fun τ hτ ↦ hlip τ (hsub ⟨hτ.1, le_of_lt hτ.2⟩))
      (hcont₁.mono hsub)
      (fun τ hτ ↦ (hγ₁ τ (hsub ⟨hτ.1, le_of_lt hτ.2⟩)).hasDerivWithinAt)
      (fun τ hτ ↦ hmem₁ τ (hsub ⟨hτ.1, le_of_lt hτ.2⟩))
      (hcont₂.mono hsub)
      (fun τ hτ ↦ (hγ₂ τ (hsub ⟨hτ.1, le_of_lt hτ.2⟩)).hasDerivWithinAt)
      (fun τ hτ ↦ hmem₂ τ (hsub ⟨hτ.1, le_of_lt hτ.2⟩))
      heq
    exact huniq ⟨hts, le_rfl⟩
  · have hsub : Icc s t₀ ⊆ Icc a b := Icc_subset_Icc hs.1 ht₀.2
    have huniq := ODE_solution_unique_of_mem_Icc_left
      (v := fun τ x ↦ f x τ) (s := fun _ ↦ Metric.closedBall (0 : E) R) (K := K)
      (a := s) (b := t₀) (f := γ₁) (g := γ₂)
      (fun τ hτ ↦ hlip τ (hsub ⟨le_of_lt hτ.1, hτ.2⟩))
      (hcont₁.mono hsub)
      (fun τ hτ ↦ (hγ₁ τ (hsub ⟨le_of_lt hτ.1, hτ.2⟩)).hasDerivWithinAt)
      (fun τ hτ ↦ hmem₁ τ (hsub ⟨le_of_lt hτ.1, hτ.2⟩))
      (hcont₂.mono hsub)
      (fun τ hτ ↦ (hγ₂ τ (hsub ⟨le_of_lt hτ.1, hτ.2⟩)).hasDerivWithinAt)
      (fun τ hτ ↦ hmem₂ τ (hsub ⟨le_of_lt hτ.1, hτ.2⟩))
      heq
    exact huniq ⟨le_rfl, hst⟩

/-- Local cocycle property `X(X(x, t; r), r; s) = X(x, t; s)` of a `C¹` ODE flow on `U × J × J`
when `J` is convex and the intermediate state `X(x, t; r)` lies in `U`. -/
theorem IsFlowOn.cocycle {f : E → ℝ → E} {X : E → ℝ → ℝ → E} {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsFlowOn f X U J)
    (hJ_conv : Convex ℝ J) {x : E} (hx : x ∈ U) {t r s : ℝ}
    (ht : t ∈ J) (hr : r ∈ J) (hs : s ∈ J) (hXr : X x t r ∈ U) :
    X (X x t r) r s = X x t s := by
  have hIcc_J : Icc (min r s) (max r s) ⊆ J :=
    hJ_conv.ordConnected.uIcc_subset hr hs
  exact ode_unique_Icc_of_contDiff hf (a := min r s) (b := max r s) (t₀ := r)
    ⟨min_le_left r s, le_max_left r s⟩
    (fun u hu ↦ hX.hasDerivAt hXr hr (hIcc_J hu))
    (fun u hu ↦ hX.hasDerivAt hx ht (hIcc_J hu))
    (hX.init hXr hr) s ⟨min_le_right r s, le_max_right r s⟩

/-- Uniqueness of trajectories against a local `C¹` flow on `U × J × J`: any solution `γ` of
`γ̇ = f(γ, u)` on a convex interval `J` with `γ(t) ∈ U` satisfies `γ(s) = X(γ(t), t; s)`. -/
theorem IsFlowOn.eq_flow_of_hasDerivAt {f : E → ℝ → E} {X : E → ℝ → ℝ → E}
    {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsFlowOn f X U J)
    (hJ_conv : Convex ℝ J) {γ : ℝ → E}
    (hγ : ∀ u ∈ J, HasDerivAt γ (f (γ u) u) u) {t s : ℝ}
    (hγt : γ t ∈ U) (ht : t ∈ J) (hs : s ∈ J) :
    γ s = X (γ t) t s := by
  have hIcc_J : Icc (min t s) (max t s) ⊆ J :=
    hJ_conv.ordConnected.uIcc_subset ht hs
  exact ode_unique_Icc_of_contDiff hf (a := min t s) (b := max t s) (t₀ := t)
    ⟨min_le_left t s, le_max_left t s⟩
    (fun u hu ↦ hγ u (hIcc_J hu))
    (fun u hu ↦ hX.hasDerivAt hγt ht (hIcc_J hu))
    (hX.init hγt ht).symm s ⟨min_le_right t s, le_max_right t s⟩

/-- A local `C^(k+1)` flow on an open product `U × J × J` (with `J` convex) is locally equal
around any `(x₀, t₀, s₀) ∈ U × J × J` to a globally Lipschitz compactly supported cutoff flow
`TauCeti.timeDependentFlow`. -/
private lemma exists_local_cutoff_flow_on {k : ℕ} {f : E → ℝ → E} {X : E → ℝ → ℝ → E}
    {U : Set E} {J : Set ℝ}
    (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J)
    (hf : ContDiff ℝ (k + 1) (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsFlowOn f X U J)
    {x₀ : E} {t₀ s₀ : ℝ} (hx₀ : x₀ ∈ U) (ht₀ : t₀ ∈ J) (hs₀ : s₀ ∈ J) :
    ∃ (v : ℝ → E → E) (K : NNReal) (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)),
      ContDiff ℝ (k + 1) (fun p : ℝ × E ↦ v p.1 p.2) ∧
      (∀ᶠ p : E × ℝ × ℝ in 𝓝 (x₀, t₀, s₀),
        X p.1 p.2.1 p.2.2 = TauCeti.timeDependentFlow v hv p.2.1 p.2.2 p.1) ∧
      (∀ᶠ u : ℝ in 𝓝 s₀, v u (X x₀ t₀ u) = f (X x₀ t₀ u) u ∧
        fderiv ℝ (v u) (X x₀ t₀ u) = fderiv ℝ (fun y ↦ f y u) (X x₀ t₀ u)) := by
  have hf1 : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2) :=
    hf.of_le (by exact_mod_cast Nat.succ_pos k)
  have hmin_mem : min t₀ s₀ ∈ J := by cases le_total t₀ s₀ <;> simp [*]
  have hmax_mem : max t₀ s₀ ∈ J := by cases le_total t₀ s₀ <;> simp [*]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.isOpen_iff.1 hJ (min t₀ s₀) hmin_mem
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.1 hJ (max t₀ s₀) hmax_mem
  set δ : ℝ := min (min δ₁ δ₂) 1 / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_def : δ = min (min δ₁ δ₂) 1 / 2 := rfl
  set a : ℝ := min t₀ s₀ - δ
  set b : ℝ := max t₀ s₀ + δ
  have ha_J : a ∈ J := by
    refine hδ₁ ?_
    rw [Metric.mem_ball, Real.dist_eq, show a - min t₀ s₀ = -δ from by ring, abs_neg,
      abs_of_pos hδ_pos]
    linarith [hδ_def, min_le_left (min δ₁ δ₂) 1, min_le_left δ₁ δ₂]
  have hb_J : b ∈ J := by
    refine hδ₂ ?_
    rw [Metric.mem_ball, Real.dist_eq, show b - max t₀ s₀ = δ from by ring, abs_of_pos hδ_pos]
    linarith [hδ_def, min_le_left (min δ₁ δ₂) 1, min_le_right δ₁ δ₂]
  have hIcc_J : Icc a b ⊆ J := hJ_conv.ordConnected.out ha_J hb_J
  have hcomp_img : IsCompact ((fun u ↦ X x₀ t₀ u) '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn ((hX.continuousOn_time hx₀ ht₀).mono hIcc_J)
  obtain ⟨R₀, hR₀⟩ := hcomp_img.isBounded.subset_closedBall (0 : E)
  set R : ℝ := max R₀ 1 + 1
  set M : ℝ := max (|a|) (|b|) + 1
  have hR_pos : 0 < R := by positivity
  have hM_pos : 0 < M := by positivity
  let χE : ContDiffBump (0 : E) :=
    ⟨R, R + 1, hR_pos, by linarith⟩
  let χR : ContDiffBump (0 : ℝ) :=
    ⟨M, M + 1, hM_pos, by linarith⟩
  let v : ℝ → E → E := fun t x ↦ (χR t * χE x) • f x t
  have hv_cd : ContDiff ℝ (k + 1) (fun p : ℝ × E ↦ v p.1 p.2) := by
    have hχR : ContDiff ℝ (k + 1) (fun p : ℝ × E ↦ χR p.1) :=
      ((χR.contDiff (n := ((k + 1 : ℕ) : ℕ∞))).of_le (by simp)).comp contDiff_fst
    have hχE : ContDiff ℝ (k + 1) (fun p : ℝ × E ↦ χE p.2) :=
      ((χE.contDiff (n := ((k + 1 : ℕ) : ℕ∞))).of_le (by simp)).comp contDiff_snd
    have hf' : ContDiff ℝ (k + 1) (fun p : ℝ × E ↦ f p.2 p.1) :=
      hf.comp (contDiff_snd.prodMk contDiff_fst)
    exact (hχR.mul hχE).smul hf'
  have hv_cd1 : ContDiff ℝ 1 (fun p : ℝ × E ↦ v p.1 p.2) :=
    hv_cd.of_le (by exact_mod_cast Nat.succ_pos k)
  have hS_cd1 : ContDiff ℝ 1 (TauCeti.timeDependentSuspension v) := by
    have hEq : TauCeti.timeDependentSuspension v = fun p : ℝ × E ↦ (1, v p.1 p.2) :=
      funext fun p ↦ TauCeti.timeDependentSuspension_apply v p.1 p.2
    rw [hEq]
    exact contDiff_const.prodMk hv_cd1
  have hsupp : ∀ p : ℝ × E, p ∉ Metric.closedBall (0 : ℝ) (M + 1) ×ˢ
      Metric.closedBall (0 : E) (R + 1) →
      fderiv ℝ (TauCeti.timeDependentSuspension v) p = 0 := by
    intro p hp
    have hopen : IsOpen (Metric.closedBall (0 : ℝ) (M + 1) ×ˢ
        Metric.closedBall (0 : E) (R + 1))ᶜ :=
      (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).isOpen_compl
    have hev : TauCeti.timeDependentSuspension v =ᶠ[𝓝 p] fun _ ↦ ((1 : ℝ), (0 : E)) := by
      filter_upwards [hopen.mem_nhds hp] with q hq
      rw [mem_compl_iff, mem_prod, not_and_or] at hq
      have hzero : v q.1 q.2 = 0 := by
        rcases hq with h1 | h2
        · have hnot : q.1 ∉ Metric.ball (0 : ℝ) (M + 1) :=
            fun hm ↦ h1 (Metric.ball_subset_closedBall hm)
          have hχ0 : χR q.1 = 0 := by
            by_contra hne
            exact hnot (χR.support_eq ▸ Function.mem_support.2 hne)
          simp [v, hχ0]
        · have hnot : q.2 ∉ Metric.ball (0 : E) (R + 1) :=
            fun hm ↦ h2 (Metric.ball_subset_closedBall hm)
          have hχ0 : χE q.2 = 0 := by
            by_contra hne
            exact hnot (χE.support_eq ▸ Function.mem_support.2 hne)
          simp [v, hχ0]
      rw [TauCeti.timeDependentSuspension_apply, hzero]
    rw [hev.fderiv_eq]
    exact fderiv_const_apply ((1 : ℝ), (0 : E))
  have hK_cpt : IsCompact (Metric.closedBall (0 : ℝ) (M + 1) ×ˢ
      Metric.closedBall (0 : E) (R + 1)) :=
    (isCompact_closedBall (0 : ℝ) (M + 1)).prod (isCompact_closedBall (0 : E) (R + 1))
  obtain ⟨C, hC⟩ := hK_cpt.exists_bound_of_continuousOn
    (f := fun p : ℝ × E ↦ ‖fderiv ℝ (TauCeti.timeDependentSuspension v) p‖)
    (hS_cd1.continuous_fderiv one_ne_zero).norm.continuousOn
  set K : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hv_lip : LipschitzWith K (TauCeti.timeDependentSuspension v) := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hS_cd1.differentiable one_ne_zero) fun p ↦ ?_
    by_cases hp : p ∈ Metric.closedBall (0 : ℝ) (M + 1) ×ˢ Metric.closedBall (0 : E) (R + 1)
    · have hb := hC p hp
      rw [norm_norm] at hb
      exact_mod_cast le_trans hb (le_max_left C 0)
    · rw [hsupp p hp]
      simp
  have hv_eq_f : ∀ t x, t ∈ Metric.closedBall (0 : ℝ) M → x ∈ Metric.closedBall (0 : E) R →
      v t x = f x t := by
    intro t x ht hx
    have h1 : χR t = 1 := χR.one_of_mem_closedBall ht
    have h2 : χE x = 1 := χE.one_of_mem_closedBall hx
    simp [v, h1, h2]
  have hagree₀ : ∀ u ∈ Icc a b,
      X x₀ t₀ u = TauCeti.timeDependentFlow v hv_lip t₀ u x₀ := by
    have ht₀_ab : t₀ ∈ Icc a b :=
      ⟨by linarith [min_le_left t₀ s₀], by linarith [le_max_left t₀ s₀]⟩
    refine ode_unique_Icc_of_contDiff (f := fun x t ↦ v t x)
      (hv_cd1.comp (contDiff_snd.prodMk contDiff_fst)) ht₀_ab ?_ ?_ ?_
    · intro u hu
      have huM : u ∈ Metric.closedBall (0 : ℝ) M := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        have h1 : |u| ≤ max (|a|) (|b|) := by
          rw [abs_le]
          constructor
          · linarith [hu.1, neg_abs_le a, le_max_left (|a|) (|b|)]
          · linarith [hu.2, le_abs_self b, le_max_right (|a|) (|b|)]
        linarith
      have hxR : X x₀ t₀ u ∈ Metric.closedBall (0 : E) R :=
        Metric.closedBall_subset_closedBall (by linarith [le_max_left R₀ 1])
          (hR₀ ⟨u, hu, rfl⟩)
      rw [hv_eq_f u (X x₀ t₀ u) huM hxR]
      exact hX.hasDerivAt hx₀ ht₀ (hIcc_J hu)
    · intro u _
      exact TauCeti.hasDerivAt_timeDependentFlow v hv_lip t₀ u x₀
    · rw [hX.init hx₀ ht₀, TauCeti.timeDependentFlow_self]
  let Φ : E × ℝ × ℝ → E := fun p ↦ TauCeti.timeDependentFlow v hv_lip p.2.1 p.2.2 p.1
  have hΦ_cont : Continuous Φ := by
    have h1 := TauCeti.continuous_timeDependentFlow v hv_lip
    exact h1.comp (((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_snd)).prodMk continuous_fst)
  have hmem_stay : ∀ u ∈ Icc a b,
      TauCeti.timeDependentFlow v hv_lip t₀ u x₀ ∈ Metric.ball (0 : E) R := by
    intro u hu
    rw [← hagree₀ u hu]
    have hle : dist (X x₀ t₀ u) 0 ≤ R₀ := by simpa using hR₀ ⟨u, hu, rfl⟩
    rw [Metric.mem_ball]
    linarith [le_max_left R₀ 1]
  have hev_stay : ∀ᶠ q : E × ℝ in 𝓝 (x₀, t₀), ∀ u ∈ Icc a b,
      TauCeti.timeDependentFlow v hv_lip q.2 u q.1 ∈ Metric.ball (0 : E) R := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu ↦ ?_
    have hcont_prod : Continuous (fun z : (E × ℝ) × ℝ ↦
        TauCeti.timeDependentFlow v hv_lip z.1.2 z.2 z.1.1) :=
      hΦ_cont.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    exact hcont_prod.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (hmem_stay u hu))
  have hnhds_stay : ∀ᶠ p : E × ℝ × ℝ in 𝓝 (x₀, t₀, s₀), ∀ u ∈ Icc a b,
      TauCeti.timeDependentFlow v hv_lip p.2.1 u p.1 ∈ Metric.ball (0 : E) R := by
    have hproj : Continuous (fun p : E × ℝ × ℝ ↦ (p.1, p.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    exact (hproj.continuousAt (x := (x₀, t₀, s₀))).eventually hev_stay
  have hnhds_x : ∀ᶠ p : E × ℝ × ℝ in 𝓝 (x₀, t₀, s₀), p.1 ∈ U :=
    (continuous_fst.continuousAt (x := (x₀, t₀, s₀))).eventually (hU.mem_nhds hx₀)
  have ht₀_Ioo : t₀ ∈ Ioo a b :=
    ⟨by linarith [min_le_left t₀ s₀, hδ_pos], by linarith [le_max_left t₀ s₀, hδ_pos]⟩
  have hs₀_Ioo_mem : s₀ ∈ Ioo a b :=
    ⟨by linarith [min_le_right t₀ s₀, hδ_pos], by linarith [le_max_right t₀ s₀, hδ_pos]⟩
  have hnhds_t : ∀ᶠ p : E × ℝ × ℝ in 𝓝 (x₀, t₀, s₀), p.2.1 ∈ Ioo a b :=
    ((continuous_fst.comp continuous_snd).continuousAt (x := (x₀, t₀, s₀))).eventually
      (isOpen_Ioo.mem_nhds ht₀_Ioo)
  have hnhds_s : ∀ᶠ p : E × ℝ × ℝ in 𝓝 (x₀, t₀, s₀), p.2.2 ∈ Ioo a b :=
    ((continuous_snd.comp continuous_snd).continuousAt (x := (x₀, t₀, s₀))).eventually
      (isOpen_Ioo.mem_nhds hs₀_Ioo_mem)
  refine ⟨v, K, hv_lip, hv_cd, ?_, ?_⟩
  · filter_upwards [hnhds_stay, hnhds_x, hnhds_t, hnhds_s] with p hstay hx_U ht_Ioo hs_Ioo
    have ht_J : p.2.1 ∈ J := hIcc_J ⟨le_of_lt ht_Ioo.1, le_of_lt ht_Ioo.2⟩
    refine ode_unique_Icc_of_contDiff hf1 (γ₁ := X p.1 p.2.1)
      (γ₂ := fun u ↦ TauCeti.timeDependentFlow v hv_lip p.2.1 u p.1)
      (a := a) (b := b) (t₀ := p.2.1)
      ⟨le_of_lt ht_Ioo.1, le_of_lt ht_Ioo.2⟩
      (fun u hu ↦ hX.hasDerivAt hx_U ht_J (hIcc_J hu))
      (fun u hu ↦ ?_)
      (by rw [hX.init hx_U ht_J, TauCeti.timeDependentFlow_self])
      p.2.2 ⟨le_of_lt hs_Ioo.1, le_of_lt hs_Ioo.2⟩
    have huM : u ∈ Metric.closedBall (0 : ℝ) M := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have h1 : |u| ≤ max (|a|) (|b|) := by
        rw [abs_le]
        exact ⟨by linarith [hu.1, neg_abs_le a, le_max_left (|a|) (|b|)],
          by linarith [hu.2, le_abs_self b, le_max_right (|a|) (|b|)]⟩
      linarith
    have hxR : TauCeti.timeDependentFlow v hv_lip p.2.1 u p.1 ∈ Metric.closedBall (0 : E) R :=
      Metric.ball_subset_closedBall (hstay u hu)
    rw [← hv_eq_f u _ huM hxR]
    exact TauCeti.hasDerivAt_timeDependentFlow v hv_lip p.2.1 u p.1
  · have hs₀_Ioo : Ioo a b ∈ 𝓝 s₀ := isOpen_Ioo.mem_nhds hs₀_Ioo_mem
    filter_upwards [hs₀_Ioo] with u hu
    have huM : u ∈ Metric.closedBall (0 : ℝ) M := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have h1 : |u| ≤ max (|a|) (|b|) := by
        rw [abs_le]
        exact ⟨by linarith [hu.1, neg_abs_le a, le_max_left (|a|) (|b|)],
          by linarith [hu.2, le_abs_self b, le_max_right (|a|) (|b|)]⟩
      linarith
    have hx_ball : X x₀ t₀ u ∈ Metric.ball (0 : E) R := by
      rw [hagree₀ u ⟨le_of_lt hu.1, le_of_lt hu.2⟩]
      exact hmem_stay u ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    refine ⟨hv_eq_f u (X x₀ t₀ u) huM (Metric.ball_subset_closedBall hx_ball), ?_⟩
    have hev : v u =ᶠ[𝓝 (X x₀ t₀ u)] fun y ↦ f y u := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with y hy
      exact hv_eq_f u y huM (Metric.ball_subset_closedBall hy)
    exact hev.fderiv_eq

/-- Joint `C^(k+1)` regularity on `U × J × J` of a local flow `X(x, t; s)` of a `C^(k+1)`
nonautonomous vector field `f(x, t)` when `U` and `J` are open and `J` is convex. -/
theorem IsFlowOn.contDiffOn {k : ℕ} {f : E → ℝ → E} {X : E → ℝ → ℝ → E}
    {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ (k + 1) (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsFlowOn f X U J)
    (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J) :
    ContDiffOn ℝ (k + 1) (fun p : E × ℝ × ℝ ↦ X p.1 p.2.1 p.2.2) (U ×ˢ J ×ˢ J) := by
  intro ⟨x₀, t₀, s₀⟩ ⟨hx₀, ht₀, hs₀⟩
  obtain ⟨v, K, hv, hv_cd, hev, _⟩ :=
    exists_local_cutoff_flow_on hU hJ hJ_conv hf hX hx₀ ht₀ hs₀
  have hΦ := (TauCeti.contDiff_timeDependentFlow hv k hv_cd).comp
    (((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd)).prodMk
      contDiff_fst)
  exact (hΦ.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Joint `C^∞` regularity on `U × J × J` of a local flow of a `C^∞` nonautonomous vector
field when `U` and `J` are open and `J` is convex. -/
theorem IsFlowOn.contDiffOn_infty {f : E → ℝ → E} {X : E → ℝ → ℝ → E}
    {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsFlowOn f X U J)
    (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × ℝ × ℝ ↦ X p.1 p.2.1 p.2.2) (U ×ˢ J ×ˢ J) := by
  rw [_root_.contDiffOn_infty]
  intro n
  have h := hX.contDiffOn (k := n) (hf.of_le (by simp)) hU hJ hJ_conv
  exact h.of_le (by exact_mod_cast Nat.le_succ n)

/-- Local flow transport identity: `∂X/∂t(x, t; s) + (∂X/∂x)(x, t; s) f(x, t) = 0` for
`x ∈ U` and `t, s ∈ J`, when `U` and `J` are open and `J` is convex. -/
theorem IsFlowOn.deriv_init_add_fderiv_eq_zero {f : E → ℝ → E} {X : E → ℝ → ℝ → E}
    {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsFlowOn f X U J)
    (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J)
    {x : E} (hx : x ∈ U) {t s : ℝ} (ht : t ∈ J) (hs : s ∈ J) :
    deriv (fun τ ↦ X x τ s) t + fderiv ℝ (fun y ↦ X y t s) x (f x t) = 0 := by
  have hX_cd : ContDiffOn ℝ 1 (fun p : E × ℝ × ℝ ↦ X p.1 p.2.1 p.2.2) (U ×ˢ J ×ˢ J) :=
    hX.contDiffOn (k := 0) hf hU hJ hJ_conv
  have hX_at : ContDiffAt ℝ 1 (fun p : E × ℝ × ℝ ↦ X p.1 p.2.1 p.2.2) (x, t, s) :=
    hX_cd.contDiffAt ((hU.prod (hJ.prod hJ)).mem_nhds ⟨hx, ht, hs⟩)
  have hdiff : DifferentiableAt ℝ (fun p : E × ℝ ↦ X p.1 p.2 s) (x, t) := by
    have hcomp_at : ContDiffAt ℝ 1 (fun p : E × ℝ ↦ X p.1 p.2 s) (x, t) :=
      hX_at.comp (x, t)
        (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffAt
    exact hcomp_at.differentiableAt one_ne_zero
  have hconst : (fun r : ℝ ↦ X (X x t r) r s) =ᶠ[𝓝 t] fun _ ↦ X x t s := by
    have hJ_nhds : ∀ᶠ r in 𝓝 t, r ∈ J := hJ.mem_nhds ht
    have hU_nhds : ∀ᶠ r in 𝓝 t, X x t r ∈ U := by
      have hcont : ContinuousAt (fun r ↦ X x t r) t := (hX.hasDerivAt hx ht ht).continuousAt
      exact hcont.eventually (hU.mem_nhds (by dsimp only; rw [hX.init hx ht]; exact hx))
    filter_upwards [hJ_nhds, hU_nhds] with r hr hXr
    exact hX.cocycle hf hJ_conv hx ht hr hs hXr
  have h0 : HasDerivAt (fun r : ℝ ↦ X (X x t r) r s) 0 t :=
    (hasDerivAt_const t (X x t s)).congr_of_eventuallyEq hconst
  have hcurve : HasDerivAt (fun r ↦ (X x t r, r)) (f x t, (1 : ℝ)) t := by
    have h1 := hX.hasDerivAt hx ht ht
    rw [hX.init hx ht] at h1
    exact h1.prodMk (hasDerivAt_id t)
  have hdiff' : HasFDerivAt (fun p : E × ℝ ↦ X p.1 p.2 s)
      (fderiv ℝ (fun p : E × ℝ ↦ X p.1 p.2 s) (x, t)) (X x t t, t) := by
    rw [hX.init hx ht]
    exact hdiff.hasFDerivAt
  have hcomp : HasDerivAt (fun r ↦ X (X x t r) r s)
      (fderiv ℝ (fun p : E × ℝ ↦ X p.1 p.2 s) (x, t) (f x t, (1 : ℝ))) t :=
    HasFDerivAt.comp_hasDerivAt (l := fun p : E × ℝ ↦ X p.1 p.2 s)
      (f := fun r ↦ (X x t r, r)) t hdiff' hcurve
  have hval : fderiv ℝ (fun p : E × ℝ ↦ X p.1 p.2 s) (x, t) (f x t, (1 : ℝ)) = 0 :=
    hcomp.unique h0
  have hsplit : fderiv ℝ (fun p : E × ℝ ↦ X p.1 p.2 s) (x, t) (f x t, (1 : ℝ)) =
      deriv (fun τ ↦ X x τ s) t + fderiv ℝ (fun y ↦ X y t s) x (f x t) := by
    have hpair : (f x t, (1 : ℝ)) = (0, (1 : ℝ)) + (f x t, (0 : ℝ)) := by simp
    rw [hpair, map_add]
    congr 1
    · have ht' : HasDerivAt (fun τ ↦ X x τ s)
          (fderiv ℝ (fun p : E × ℝ ↦ X p.1 p.2 s) (x, t) (0, (1 : ℝ))) t :=
        HasFDerivAt.comp_hasDerivAt (l := fun p : E × ℝ ↦ X p.1 p.2 s)
          (f := fun τ ↦ (x, τ)) t hdiff.hasFDerivAt
          ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
      exact ht'.deriv.symm
    · have hx' : HasFDerivAt (fun y ↦ X y t s)
          ((fderiv ℝ (fun p : E × ℝ ↦ X p.1 p.2 s) (x, t)).comp
            (ContinuousLinearMap.inl ℝ E ℝ)) x :=
        HasFDerivAt.comp (g := fun p : E × ℝ ↦ X p.1 p.2 s) (f := fun y : E ↦ (y, t)) x
          hdiff.hasFDerivAt ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
      rw [hx'.fderiv]
      rfl
  rw [← hsplit]
  exact hval

/-- Variational ODE for the spatial Jacobian of a local `C¹` flow on `U × J × J`:
`d/ds [∂X/∂x(x, t; s)] = (∂f/∂x)(X(x, t; s), s) ∘ (∂X/∂x)(x, t; s)`. -/
theorem IsFlowOn.hasDerivAt_fderiv {f : E → ℝ → E} {X : E → ℝ → ℝ → E}
    {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsFlowOn f X U J)
    (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J)
    {x : E} (hx : x ∈ U) {t s : ℝ} (ht : t ∈ J) (hs : s ∈ J) :
    HasDerivAt (fun u ↦ fderiv ℝ (fun y ↦ X y t u) x)
      ((fderiv ℝ (fun y ↦ f y s) (X x t s)).comp (fderiv ℝ (fun y ↦ X y t s) x)) s := by
  obtain ⟨v, K, hv, hv_cd, hev, hev_v⟩ :=
    exists_local_cutoff_flow_on hU hJ hJ_conv (k := 0) hf hX hx ht hs
  have hvar := TauCeti.hasDerivAt_fderiv_timeDependentFlow hv hv_cd t s x
  have hev_nhds : ∀ᶠ u in 𝓝 s, (fun y ↦ X y t u) =ᶠ[𝓝 x]
      fun y ↦ TauCeti.timeDependentFlow v hv t u y := by
    rw [nhds_prod_eq, nhds_prod_eq] at hev
    have hmem := (Filter.eventually_prod_iff.1 hev)
    obtain ⟨p, hp, q, hq, hpq⟩ := hmem
    rw [Filter.eventually_prod_iff] at hq
    obtain ⟨q₁, hq₁, q₂, hq₂, hq₁₂⟩ := hq
    have ht_mem : q₁ t := hq₁.self_of_nhds
    filter_upwards [hq₂] with u hu
    filter_upwards [hp] with y hy
    exact hpq hy (hq₁₂ ht_mem hu)
  have hev_fd : (fun u ↦ fderiv ℝ (fun y ↦ X y t u) x) =ᶠ[𝓝 s]
      fun u ↦ fderiv ℝ (TauCeti.timeDependentFlow v hv t u) x := by
    filter_upwards [hev_nhds] with u hu
    exact Filter.EventuallyEq.fderiv_eq hu
  have hself_X : X x t s = TauCeti.timeDependentFlow v hv t s x := hev.self_of_nhds
  have hself_fd : fderiv ℝ (fun y ↦ X y t s) x =
      fderiv ℝ (TauCeti.timeDependentFlow v hv t s) x := hev_fd.self_of_nhds
  have hself_fv : fderiv ℝ (v s) (X x t s) = fderiv ℝ (fun y ↦ f y s) (X x t s) :=
    (hev_v.self_of_nhds).2
  refine (hvar.congr_of_eventuallyEq hev_fd).congr_deriv ?_
  rw [← hself_X, hself_fv, ← hself_fd]

/-- Invertibility of the spatial Jacobian `∂X/∂x(x, t; s)` of a local `C¹` flow on `U × J × J`
when `X(x, t; s) ∈ U`. -/
theorem IsFlowOn.fderiv_comp_inv {f : E → ℝ → E} {X : E → ℝ → ℝ → E}
    {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsFlowOn f X U J)
    (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J)
    {x : E} (hx : x ∈ U) {t s : ℝ} (ht : t ∈ J) (hs : s ∈ J) (hXs : X x t s ∈ U) :
    (fderiv ℝ (fun y ↦ X y s t) (X x t s)).comp (fderiv ℝ (fun y ↦ X y t s) x) =
      ContinuousLinearMap.id ℝ E := by
  have hX_cd := hX.contDiffOn (k := 0) hf hU hJ hJ_conv
  have hd1 : DifferentiableAt ℝ (fun y ↦ X y t s) x := by
    have h_at : ContDiffAt ℝ 1 (fun p : E × ℝ × ℝ ↦ X p.1 p.2.1 p.2.2) (x, t, s) :=
      hX_cd.contDiffAt ((hU.prod (hJ.prod hJ)).mem_nhds ⟨hx, ht, hs⟩)
    exact (h_at.comp x
      (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)).contDiffAt).differentiableAt
      one_ne_zero
  have hd2 : DifferentiableAt ℝ (fun y ↦ X y s t) (X x t s) := by
    have h_at : ContDiffAt ℝ 1 (fun p : E × ℝ × ℝ ↦ X p.1 p.2.1 p.2.2) (X x t s, s, t) :=
      hX_cd.contDiffAt ((hU.prod (hJ.prod hJ)).mem_nhds ⟨hXs, hs, ht⟩)
    exact (h_at.comp (X x t s)
      (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)).contDiffAt).differentiableAt
      one_ne_zero
  have hcomp : HasFDerivAt (fun y ↦ X (X y t s) s t)
      ((fderiv ℝ (fun y ↦ X y s t) (X x t s)).comp (fderiv ℝ (fun y ↦ X y t s) x)) x :=
    HasFDerivAt.comp (g := fun y ↦ X y s t) (f := fun y ↦ X y t s) x
      hd2.hasFDerivAt hd1.hasFDerivAt
  have hid : (fun y ↦ X (X y t s) s t) =ᶠ[𝓝 x] id := by
    filter_upwards [hU.mem_nhds hx, hd1.continuousAt.eventually (hU.mem_nhds hXs)]
      with y hy hXy
    rw [hX.cocycle hf hJ_conv hy ht hs ht hXy, hX.init hy ht]
    rfl
  exact hcomp.unique ((hasFDerivAt_id x).congr_of_eventuallyEq hid)

/-- Injectivity of the spatial Jacobian `∂X/∂x(x, t; s)` of a local `C¹` flow on `U × J × J`
without requiring `X(x, t; s) ∈ U`. -/
theorem IsFlowOn.fderiv_injective {f : E → ℝ → E} {X : E → ℝ → ℝ → E}
    {U : Set E} {J : Set ℝ}
    (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsFlowOn f X U J)
    (hU : IsOpen U) (hJ : IsOpen J) (hJ_conv : Convex ℝ J)
    {x : E} (hx : x ∈ U) {t s : ℝ} (ht : t ∈ J) (hs : s ∈ J) :
    Function.Injective (fderiv ℝ (fun y ↦ X y t s) x) := by
  obtain ⟨v, K, hv, hv_cd, hev, _⟩ :=
    exists_local_cutoff_flow_on hU hJ hJ_conv (k := 0) hf hX hx ht hs
  have hv_cd1 : ContDiff ℝ 1 (fun p : ℝ × E ↦ v p.1 p.2) := hv_cd.of_le le_rfl
  have hd1 : DifferentiableAt ℝ (TauCeti.timeDependentFlow v hv t s) x :=
    TauCeti.differentiable_timeDependentFlow hv hv_cd1 t s x
  have hd2 : DifferentiableAt ℝ (TauCeti.timeDependentFlow v hv s t)
      (TauCeti.timeDependentFlow v hv t s x) :=
    TauCeti.differentiable_timeDependentFlow hv hv_cd1 s t _
  have hcomp : HasFDerivAt
      (fun y ↦ TauCeti.timeDependentFlow v hv s t (TauCeti.timeDependentFlow v hv t s y))
      ((fderiv ℝ (TauCeti.timeDependentFlow v hv s t)
          (TauCeti.timeDependentFlow v hv t s x)).comp
        (fderiv ℝ (TauCeti.timeDependentFlow v hv t s) x)) x :=
    hd2.hasFDerivAt.comp x hd1.hasFDerivAt
  have hid : (fun y ↦ TauCeti.timeDependentFlow v hv s t
      (TauCeti.timeDependentFlow v hv t s y)) = id :=
    funext (TauCeti.leftInverse_timeDependentFlow v hv t s)
  rw [hid] at hcomp
  have hinv := hcomp.unique (hasFDerivAt_id x)
  have hev_x : (fun y ↦ X y t s) =ᶠ[𝓝 x] fun y ↦ TauCeti.timeDependentFlow v hv t s y :=
    ((continuous_id.prodMk continuous_const).continuousAt (x := x)).eventually hev
  rw [hev_x.fderiv_eq]
  intro w₁ w₂ hw
  have h₁ := congrArg (fun L : E →L[ℝ] E ↦ L w₁) hinv
  have h₂ := congrArg (fun L : E →L[ℝ] E ↦ L w₂) hinv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h₁ h₂
  rw [← h₁, ← h₂, hw]

/-- Cocycle property `X(X(x, t; r), r; s) = X(x, t; s)` of a complete `C¹` ODE flow. -/
theorem IsCompleteFlow.cocycle {f : E → ℝ → E} {X : E → ℝ → ℝ → E}
    (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsCompleteFlow f X)
    (x : E) (t r s : ℝ) :
    X (X x t r) r s = X x t s :=
  (hX.isFlowOn univ univ).cocycle hf convex_univ (mem_univ x) (mem_univ t) (mem_univ r)
    (mem_univ s) (mem_univ _)

/-- Uniqueness of trajectories against a complete `C¹` flow: any solution `γ` of `γ̇ = f(γ, t)`
satisfies `γ(s) = X(γ(t), t; s)`. -/
theorem IsCompleteFlow.eq_flow_of_hasDerivAt {f : E → ℝ → E} {X : E → ℝ → ℝ → E}
    (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsCompleteFlow f X)
    {γ : ℝ → E} (hγ : ∀ s, HasDerivAt γ (f (γ s) s) s) (t s : ℝ) :
    γ s = X (γ t) t s :=
  (hX.isFlowOn univ univ).eq_flow_of_hasDerivAt hf convex_univ (fun u _ ↦ hγ u)
    (mem_univ _) (mem_univ t) (mem_univ s)

/-- Joint `C^(k+1)` regularity of a complete flow `X(x, t; s)` of a `C^(k+1)` nonautonomous
vector field `f(x, t)` on a finite-dimensional real inner product space. -/
theorem IsCompleteFlow.contDiff {k : ℕ} {f : E → ℝ → E} {X : E → ℝ → ℝ → E}
    (hf : ContDiff ℝ (k + 1) (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsCompleteFlow f X) :
    ContDiff ℝ (k + 1) (fun p : E × ℝ × ℝ ↦ X p.1 p.2.1 p.2.2) := by
  simpa only [univ_prod_univ, contDiffOn_univ] using
    (hX.isFlowOn univ univ).contDiffOn hf isOpen_univ isOpen_univ convex_univ

/-- Joint `C^∞` regularity of a complete flow of a `C^∞` nonautonomous vector field. -/
theorem IsCompleteFlow.contDiff_infty {f : E → ℝ → E} {X : E → ℝ → ℝ → E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsCompleteFlow f X) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : E × ℝ × ℝ ↦ X p.1 p.2.1 p.2.2) := by
  simpa only [univ_prod_univ, contDiffOn_univ] using
    (hX.isFlowOn univ univ).contDiffOn_infty hf isOpen_univ isOpen_univ convex_univ

/-- Flow transport identity: `∂X/∂t(x, t; s) + (∂X/∂x)(x, t; s) f(x, t) = 0`. -/
theorem IsCompleteFlow.deriv_init_add_fderiv_eq_zero {f : E → ℝ → E} {X : E → ℝ → ℝ → E}
    (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsCompleteFlow f X)
    (x : E) (t s : ℝ) :
    deriv (fun τ ↦ X x τ s) t + fderiv ℝ (fun y ↦ X y t s) x (f x t) = 0 :=
  (hX.isFlowOn univ univ).deriv_init_add_fderiv_eq_zero hf isOpen_univ isOpen_univ convex_univ
    (mem_univ x) (mem_univ t) (mem_univ s)

/-- Variational ODE for the spatial Jacobian of any complete `C¹` flow:
`d/ds [∂X/∂x(x, t; s)] = (∂f/∂x)(X(x, t; s), s) ∘ (∂X/∂x)(x, t; s)`. -/
theorem IsCompleteFlow.hasDerivAt_fderiv {f : E → ℝ → E} {X : E → ℝ → ℝ → E}
    (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsCompleteFlow f X)
    (x : E) (t s : ℝ) :
    HasDerivAt (fun u ↦ fderiv ℝ (fun y ↦ X y t u) x)
      ((fderiv ℝ (fun y ↦ f y s) (X x t s)).comp (fderiv ℝ (fun y ↦ X y t s) x)) s :=
  (hX.isFlowOn univ univ).hasDerivAt_fderiv hf isOpen_univ isOpen_univ convex_univ
    (mem_univ x) (mem_univ t) (mem_univ s)

/-- Invertibility of the spatial Jacobian `∂X/∂x(x, t; s)` of a complete `C¹` flow. -/
theorem IsCompleteFlow.fderiv_comp_inv {f : E → ℝ → E} {X : E → ℝ → ℝ → E}
    (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsCompleteFlow f X)
    (x : E) (t s : ℝ) :
    (fderiv ℝ (fun y ↦ X y s t) (X x t s)).comp (fderiv ℝ (fun y ↦ X y t s) x) =
      ContinuousLinearMap.id ℝ E :=
  (hX.isFlowOn univ univ).fderiv_comp_inv hf isOpen_univ isOpen_univ convex_univ
    (mem_univ x) (mem_univ t) (mem_univ s) (mem_univ _)

theorem IsCompleteFlow.fderiv_injective {f : E → ℝ → E} {X : E → ℝ → ℝ → E}
    (hf : ContDiff ℝ 1 (fun p : E × ℝ ↦ f p.1 p.2)) (hX : IsCompleteFlow f X)
    (x : E) (t s : ℝ) :
    Function.Injective (fderiv ℝ (fun y ↦ X y t s) x) :=
  (hX.isFlowOn univ univ).fderiv_injective hf isOpen_univ isOpen_univ convex_univ
    (mem_univ x) (mem_univ t) (mem_univ s)

end FlowRegularity

end Papers.arxiv_2603_09076

end
