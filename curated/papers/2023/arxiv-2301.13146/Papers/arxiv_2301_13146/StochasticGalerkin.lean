module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew J. H. Wright, "Enhancing Neural Network Differential Equation Solvers", arXiv:2301.13146
(v1), https://arxiv.org/abs/2301.13146. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# Stochastic Deep Galerkin Method for Dirichlet Poisson Problems

Formalization under standard Lean axioms of the Dirichlet Poisson boundary-value problem,
uniqueness of classical solutions on compact domains in positive dimension, the Deep Galerkin
population objective $\mathcal{J}(\mathcal{N})$ and zero-objective uniqueness, the empirical
minibatch loss $\mathcal{L}(\theta)$ and gradient step, and unbiasedness of the stochastic
minibatch gradient in both deterministic expectation and measure-theoretic conditional expectation
given an independent parameter iterate $\theta_t$, instantiated concretely on single-hidden-layer
Euclidean ridge networks.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2301.13146»`:

* `IsDirichletPoissonSolution`, `isDirichletPoissonSolution_iff`,
  `IsDirichletPoissonSolution.of_contDiff`: classical Dirichlet Poisson solution predicate on a
  domain `Ω ⊆ ℝ^d`.
* `eqOn_of_isDirichletPoissonSolution`, `not_unique_isDirichletPoissonSolution_dim_zero`,
  `isDirichletPoissonSolution_norm_sq_unitBall_dim_two`: uniqueness on compact domains in dimension
  `d ≥ 1` via the weak maximum and minimum principles, a dimension-zero sharpness counterexample,
  and a concrete two-dimensional unit-ball benchmark witness.
* `dgmObjective`, `dgmObjective_nonneg`, `dgmObjective_eq_zero_of_exact`,
  `dgmObjective_eq_integral_of_compl_zero`, `eqOn_of_dgmObjective_eq_zero`: Deep Galerkin
  population objective and zero-objective uniqueness under full interior and boundary support.
* `dgmEmpiricalLoss`, `dgmEmpiricalLoss_nonneg`, `dgmGradStep`, `dgmGradStep_zero_lr`: minibatch
  empirical loss and gradient-descent update step.
* `laplacian_net_eq_sum_iteratedFDeriv`, `contDiff_laplacian_uncurry`, `gradient_dgmObjective_eq`:
  joint `C¹` regularity of the spatial Laplacian of a `C³` parameterized family and differentiation
  of the population objective under the integral sign.
* `integral_dgmEmpiricalLoss_eq_dgmObjective`, `integral_gradient_dgmEmpiricalLoss_eq`,
  `condExp_gradient_dgmEmpiricalLoss_ae_eq`, `condExp_gradient_dgmEmpiricalLoss_ae_eq_of_bdd`:
  unbiased minibatch loss and unbiased stochastic gradient in expectation and conditional
  expectation.
* `shallowEuclidNet`, `contDiff_uncurry_shallowEuclidNet`,
  `integral_dgmEmpiricalLoss_shallowEuclidNet_eq_dgmObjective`,
  `integral_gradient_dgmEmpiricalLoss_shallowEuclidNet_eq`,
  `condExp_gradient_dgmEmpiricalLoss_shallowEuclidNet_ae_eq`,
  `condExp_gradient_dgmEmpiricalLoss_shallowEuclidNet_ae_eq_of_bdd`: concrete shallow-network
  realization on `EuclideanSpace ℝ (Fin (n * d + (n + n)))`.
* `witness_eqOn_of_dgmObjective_eq_zero`,
  `witness_condExp_gradient_dgmEmpiricalLoss_shallowEuclidNet`: unconditional non-degenerate
  joint-hypothesis witnesses for zero-objective uniqueness and stochastic gradient unbiasedness.

## Source correspondence

* `main.tex` (arXiv:2301.13146v1, Section 2.2):
  - `\label{Poisson}` (lines 84–89): `IsDirichletPoissonSolution`,
    `isDirichletPoissonSolution_iff`, `IsDirichletPoissonSolution.of_contDiff`.
  - Uniqueness lemma for Poisson's equation (lines 91–103):
    `eqOn_of_isDirichletPoissonSolution`, `not_unique_isDirichletPoissonSolution_dim_zero`.
  - Population objective $\mathcal{J}(\mathcal{N})$ and $\mathcal{J}(\mathcal{N}) = 0 \implies
    \mathcal{N} = \phi$ (lines 105–112, 188): `dgmObjective`, `dgmObjective_nonneg`,
    `dgmObjective_eq_zero_of_exact`, `dgmObjective_eq_integral_of_compl_zero`,
    `eqOn_of_dgmObjective_eq_zero`.
  - Deep Galerkin minibatch loss $\mathcal{L}(\theta)$ and update rule (lines 113–125):
    `dgmEmpiricalLoss`, `dgmEmpiricalLoss_nonneg`, `dgmGradStep`.
  - Unbiased gradient lemma $\mathbb{E}[\nabla_\theta \mathcal{L}(\theta_t) \mid \theta_t] =
    \nabla_\theta \mathcal{J}(\mathcal{N}(\cdot; \theta_t))$ (lines 127–141):
    `integral_dgmEmpiricalLoss_eq_dgmObjective`, `integral_gradient_dgmEmpiricalLoss_eq`,
    `condExp_gradient_dgmEmpiricalLoss_ae_eq`, `condExp_gradient_dgmEmpiricalLoss_ae_eq_of_bdd`,
    and shallow-network corollaries `shallowEuclidNet`, `contDiff_uncurry_shallowEuclidNet`,
    `integral_dgmEmpiricalLoss_shallowEuclidNet_eq_dgmObjective`,
    `integral_gradient_dgmEmpiricalLoss_shallowEuclidNet_eq`,
    `condExp_gradient_dgmEmpiricalLoss_shallowEuclidNet_ae_eq`,
    `condExp_gradient_dgmEmpiricalLoss_shallowEuclidNet_ae_eq_of_bdd`.
-/

public section
noncomputable section

namespace Papers.arxiv_2301_13146

open scoped ContDiff Laplacian Gradient InnerProductSpace MeasureTheory ProbabilityTheory
open MeasureTheory

/-! ### Dirichlet Poisson boundary-value problem and uniqueness -/

section PoissonUniqueness

/-- Classical solution predicate for the Dirichlet Poisson boundary-value problem on
`Ω ⊆ EuclideanSpace ℝ (Fin d)`: `φ` is continuous on `Ω`, `C²` on `interior Ω`, satisfies
`Δ φ = f` on `interior Ω`, and equals `g` on `frontier Ω`. -/
def IsDirichletPoissonSolution {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f g φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn φ Ω ∧ (∀ x ∈ interior Ω, ContDiffAt ℝ 2 φ x) ∧
    (∀ x ∈ interior Ω, Δ φ x = f x) ∧ (∀ x ∈ frontier Ω, φ x = g x)

/-- Characterization of `IsDirichletPoissonSolution` by continuity on `Ω`, interior `C²` regularity,
interior Laplacian equation `Δ φ = f`, and frontier boundary condition `φ = g`. -/
@[simp, grind =] theorem isDirichletPoissonSolution_iff {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {f g φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsDirichletPoissonSolution Ω f g φ ↔
      ContinuousOn φ Ω ∧ (∀ x ∈ interior Ω, ContDiffAt ℝ 2 φ x) ∧
        (∀ x ∈ interior Ω, Δ φ x = f x) ∧ (∀ x ∈ frontier Ω, φ x = g x) := by rfl

/-- Constructor for `IsDirichletPoissonSolution` from a globally `C²` function `φ` satisfying the
interior Poisson equation and frontier boundary condition. -/
theorem IsDirichletPoissonSolution.of_contDiff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f g φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hlap : ∀ x ∈ interior Ω, Δ φ x = f x) (hbdry : ∀ x ∈ frontier Ω, φ x = g x) :
    IsDirichletPoissonSolution Ω f g φ :=
  ⟨hφ.continuous.continuousOn, fun _ _ ↦ hφ.contDiffAt, hlap, hbdry⟩

/-- Uniqueness of classical solutions to the Dirichlet Poisson problem on a compact domain
`Ω ⊆ EuclideanSpace ℝ (Fin d)` in positive ambient dimension `[NeZero d]`. -/
theorem eqOn_of_isDirichletPoissonSolution {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {f g φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsDirichletPoissonSolution Ω f g φ₁) (h₂ : IsDirichletPoissonSolution Ω f g φ₂) :
    Set.EqOn φ₁ φ₂ Ω := by
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨0, EuclideanSpace.single i₀ 1, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i₀) h
      simp at h0⟩
  rcases h₁ with ⟨hc₁, hd₁, hl₁, hb₁⟩
  rcases h₂ with ⟨hc₂, hd₂, hl₂, hb₂⟩
  have hcont : ContinuousOn (φ₁ - φ₂) Ω := hc₁.sub hc₂
  have hcd : ∀ ⦃x⦄, x ∈ interior Ω → ContDiffAt ℝ 2 (φ₁ - φ₂) x :=
    fun x hx ↦ (hd₁ x hx).sub (hd₂ x hx)
  have hlap : ∀ x ∈ interior Ω, Δ (φ₁ - φ₂) x = 0 := fun x hx ↦ by
    rw [(hd₁ x hx).laplacian_sub (hd₂ x hx), hl₁ x hx, hl₂ x hx, sub_self]
  have hbdry : ∀ x ∈ frontier Ω, (φ₁ - φ₂) x = 0 := fun x hx ↦ by simp [hb₁ x hx, hb₂ x hx]
  intro x hx
  have hle : (φ₁ - φ₂) x ≤ 0 :=
    TauCeti.le_of_laplacian_nonneg_le_frontier hΩ hcont hcd
      (fun y hy ↦ (hlap y hy).ge) (fun y hy ↦ (hbdry y hy).le) hx
  have hge : 0 ≤ (φ₁ - φ₂) x :=
    TauCeti.ge_of_laplacian_nonpos_ge_frontier hΩ hcont hcd
      (fun y hy ↦ (hlap y hy).le) (fun y hy ↦ (hbdry y hy).ge) hx
  simp only [Pi.sub_apply] at hle hge
  linarith

/-- Sharpness of `[NeZero d]` in `eqOn_of_isDirichletPoissonSolution`: on the compact domain
`Set.univ ⊆ EuclideanSpace ℝ (Fin 0)`, the constant functions `0` and `1` both solve the
homogeneous Dirichlet Poisson problem while disagreeing on `Set.univ`. -/
theorem not_unique_isDirichletPoissonSolution_dim_zero :
    IsDirichletPoissonSolution (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) 0 0
      (fun _ ↦ (0 : ℝ)) ∧
    IsDirichletPoissonSolution (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) 0 0
      (fun _ ↦ (1 : ℝ)) ∧
    ¬ Set.EqOn (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) Set.univ := by
  refine ⟨IsDirichletPoissonSolution.of_contDiff contDiff_const (by simp) (by simp),
    IsDirichletPoissonSolution.of_contDiff contDiff_const (by simp) (by simp), ?_⟩
  intro h
  have h01 : (0 : ℝ) = 1 := h (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 0)))
  norm_num at h01

end PoissonUniqueness

/-! ### Deep Galerkin population objective and zero-objective uniqueness -/

section Objective

/-- Deep Galerkin population objective `J(N) = ∫_{x ∈ Ω} (Δ N x - f x)² dν₁ +
∫_{y ∈ frontier Ω} (N y - g y)² dν₂` for interior measure `ν₁` and boundary measure `ν₂`. -/
def dgmObjective {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d)))
    (N : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in Ω, (Δ N x - f x) ^ 2 ∂ν₁) + ∫ y in frontier Ω, (N y - g y) ^ 2 ∂ν₂

/-- Definitional equation for `dgmObjective`. -/
theorem dgmObjective_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d)))
    (N : EuclideanSpace ℝ (Fin d) → ℝ) :
    dgmObjective Ω f g ν₁ ν₂ N =
      (∫ x in Ω, (Δ N x - f x) ^ 2 ∂ν₁) + ∫ y in frontier Ω, (N y - g y) ^ 2 ∂ν₂ := by rfl

/-- The Deep Galerkin population objective is always nonnegative. -/
theorem dgmObjective_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d)))
    (N : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ dgmObjective Ω f g ν₁ ν₂ N := by
  rw [dgmObjective_def]
  exact add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- If `Δ N = f` pointwise on `Ω` and `N = g` pointwise on `frontier Ω`, then the population
objective vanishes. -/
theorem dgmObjective_eq_zero_of_exact {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d)))
    {N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΔ : ∀ x ∈ Ω, Δ N x = f x) (hg : ∀ y ∈ frontier Ω, N y = g y) :
    dgmObjective Ω f g ν₁ ν₂ N = 0 := by
  rw [dgmObjective_def,
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hΔ x hx],
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [hg y hy], add_zero]

/-- When `ν₁` is concentrated on `Ω` (`ν₁ Ωᶜ = 0`) and `ν₂` is concentrated on `frontier Ω`
(`ν₂ (frontier Ω)ᶜ = 0`), `dgmObjective` equals the sum of unrestricted integrals against `ν₁`
and `ν₂`. -/
theorem dgmObjective_eq_integral_of_compl_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν₁ : ν₁ Ωᶜ = 0) (hν₂ : ν₂ (frontier Ω)ᶜ = 0) (N : EuclideanSpace ℝ (Fin d) → ℝ) :
    dgmObjective Ω f g ν₁ ν₂ N =
      (∫ x, (Δ N x - f x) ^ 2 ∂ν₁) + ∫ y, (N y - g y) ^ 2 ∂ν₂ := by
  rw [dgmObjective_def, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hν₁),
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hν₂)]

private lemma eq_zero_of_ae_eq_zero_on_support {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {s : Set X} {q : X → ℝ}
    (hμs : μ sᶜ = 0) (hq_cont : ContinuousOn q s) (hq_ae : q =ᵐ[μ] 0)
    {x : X} (hxs : x ∈ s) (hxsupp : x ∈ μ.support) :
    q x = 0 := by
  by_contra hne
  have hnhds : q ⁻¹' {(0 : ℝ)}ᶜ ∈ nhdsWithin x s :=
    (hq_cont x hxs).preimage_mem_nhdsWithin (isClosed_singleton.isOpen_compl.mem_nhds hne)
  rw [mem_nhdsWithin] at hnhds
  rcases hnhds with ⟨U, hUopen, hxU, hUsub⟩
  have hUpos : 0 < μ U := (Measure.mem_support_iff_forall x).mp hxsupp U (hUopen.mem_nhds hxU)
  have hUnull : μ U = 0 := by
    refine measure_mono_null (t := {z | q z ≠ 0} ∪ sᶜ) (fun z hz ↦ ?_)
      (measure_union_null (ae_iff.mp hq_ae) hμs)
    by_cases hzs : z ∈ s
    · exact Or.inl (hUsub ⟨hz, hzs⟩)
    · exact Or.inr hzs
  exact hUpos.ne' hUnull

/-- Zero-objective uniqueness: on a compact domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` with `[NeZero d]`,
if finite measures `ν₁`, `ν₂` concentrate on `Ω` and `frontier Ω` with `interior Ω ⊆ ν₁.support`
and `frontier Ω ⊆ ν₂.support`, then any `C²` function `N` with `dgmObjective Ω f g ν₁ ν₂ N = 0`
agrees on `Ω` with the classical Dirichlet Poisson solution `φ`. -/
theorem eqOn_of_dgmObjective_eq_zero {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hν₁ : ν₁ Ωᶜ = 0) (hsupp₁ : interior Ω ⊆ ν₁.support)
    (hν₂ : ν₂ (frontier Ω)ᶜ = 0) (hsupp₂ : frontier Ω ⊆ ν₂.support)
    {f g N φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hN : ContDiff ℝ 2 N) (hf : ContinuousOn f Ω) (hg : ContinuousOn g (frontier Ω))
    (hφ : IsDirichletPoissonSolution Ω f g φ) (hJ : dgmObjective Ω f g ν₁ ν₂ N = 0) :
    Set.EqOn N φ Ω := by
  rw [dgmObjective_eq_integral_of_compl_zero hν₁ hν₂ N] at hJ
  have hnonneg₁ : 0 ≤ ∫ x, (Δ N x - f x) ^ 2 ∂ν₁ := integral_nonneg fun _ ↦ sq_nonneg _
  have hnonneg₂ : 0 ≤ ∫ y, (N y - g y) ^ 2 ∂ν₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hint_zero₁ : ∫ x, (Δ N x - f x) ^ 2 ∂ν₁ = 0 := by linarith
  have hint_zero₂ : ∫ y, (N y - g y) ^ 2 ∂ν₂ = 0 := by linarith
  have hcont₁ : ContinuousOn (fun x ↦ (Δ N x - f x) ^ 2) Ω :=
    (hN.continuous_laplacian.continuousOn.sub hf).pow 2
  have hΩ_fr : IsCompact (frontier Ω) :=
    hΩ.of_isClosed_subset isClosed_frontier hΩ.isClosed.frontier_subset
  have hcont₂ : ContinuousOn (fun y ↦ (N y - g y) ^ 2) (frontier Ω) :=
    (hN.continuous.continuousOn.sub hg).pow 2
  have hres₁ : ν₁.restrict Ω = ν₁ := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hν₁)
  have hres₂ : ν₂.restrict (frontier Ω) = ν₂ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hν₂)
  have hint₁ : Integrable (fun x ↦ (Δ N x - f x) ^ 2) ν₁ := by
    rw [← hres₁]; exact hcont₁.integrableOn_compact hΩ
  have hint₂ : Integrable (fun y ↦ (N y - g y) ^ 2) ν₂ := by
    rw [← hres₂]; exact hcont₂.integrableOn_compact hΩ_fr
  have hae₁ : (fun x ↦ (Δ N x - f x) ^ 2) =ᵐ[ν₁] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint₁).mp hint_zero₁
  have hae₂ : (fun y ↦ (N y - g y) ^ 2) =ᵐ[ν₂] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint₂).mp hint_zero₂
  have hN_sol : IsDirichletPoissonSolution Ω f g N := by
    refine IsDirichletPoissonSolution.of_contDiff hN (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (eq_zero_of_ae_eq_zero_on_support hν₁ hcont₁ hae₁
        (interior_subset hx) (hsupp₁ hx)))
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (eq_zero_of_ae_eq_zero_on_support hν₂ hcont₂ hae₂
        hy (hsupp₂ hy)))
  exact eqOn_of_isDirichletPoissonSolution hΩ hN_sol hφ

/-- Concrete two-dimensional benchmark on the closed unit disk `Metric.closedBall 0 1 ⊆ ℝ²`:
`φ(x) = ‖x‖²` solves `Δ φ = 4` in the interior with `φ = 1` on the unit circle and achieves zero
Deep Galerkin population objective for arbitrary measures `ν₁`, `ν₂`. -/
theorem isDirichletPoissonSolution_norm_sq_unitBall_dim_two
    (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin 2))) :
    IsDirichletPoissonSolution (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun _ ↦ 4) (fun _ ↦ 1) (fun x ↦ ‖x‖ ^ 2) ∧
    dgmObjective (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun _ ↦ 4) (fun _ ↦ 1) ν₁ ν₂ (fun x ↦ ‖x‖ ^ 2) = 0 := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, EuclideanSpace.single 0 1, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      simp at h0⟩
  have hlap : ∀ x : EuclideanSpace ℝ (Fin 2),
      Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = 4 := fun x ↦ by
    rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
    norm_num
  have hbdry : ∀ y ∈ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1), ‖y‖ ^ 2 = 1 :=
    fun y hy ↦ by
      rw [frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
        Metric.mem_sphere, dist_zero_right] at hy
      simp [hy]
  exact ⟨IsDirichletPoissonSolution.of_contDiff (contDiff_norm_sq ℝ)
      (fun x _ ↦ hlap x) hbdry,
    dgmObjective_eq_zero_of_exact ν₁ ν₂ (fun x _ ↦ hlap x) hbdry⟩

end Objective

/-! ### Empirical Deep Galerkin minibatch loss and gradient-descent step -/

section EmpiricalLoss

/-- Empirical minibatch Deep Galerkin loss
`L(θ) = (1 / M) ∑ i, (Δ (net θ) (x i) - f (x i))² + (1 / K) ∑ j, (net θ (y j) - g (y j))²`. -/
def dgmEmpiricalLoss {d M K : ℕ} {Θ : Type*} (net : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin d)) (y : Fin K → EuclideanSpace ℝ (Fin d)) (θ : Θ) : ℝ :=
  (1 / (M : ℝ)) * (∑ i : Fin M, (Δ (net θ) (x i) - f (x i)) ^ 2) +
    (1 / (K : ℝ)) * ∑ j : Fin K, (net θ (y j) - g (y j)) ^ 2

/-- Definitional equation for `dgmEmpiricalLoss`. -/
theorem dgmEmpiricalLoss_def {d M K : ℕ} {Θ : Type*} (net : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin d)) (y : Fin K → EuclideanSpace ℝ (Fin d)) (θ : Θ) :
    dgmEmpiricalLoss net f g x y θ =
      (1 / (M : ℝ)) * (∑ i : Fin M, (Δ (net θ) (x i) - f (x i)) ^ 2) +
        (1 / (K : ℝ)) * ∑ j : Fin K, (net θ (y j) - g (y j)) ^ 2 := by rfl

/-- The empirical Deep Galerkin loss is always nonnegative. -/
theorem dgmEmpiricalLoss_nonneg {d M K : ℕ} {Θ : Type*} (net : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin d)) (y : Fin K → EuclideanSpace ℝ (Fin d)) (θ : Θ) :
    0 ≤ dgmEmpiricalLoss net f g x y θ := by
  rw [dgmEmpiricalLoss_def]; positivity

/-- Single Deep Galerkin gradient-descent parameter update `θ ↦ θ - η • ∇ L θ` on a real Hilbert
parameter space `Θ`. -/
def dgmGradStep {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (L : Θ → ℝ) (η : ℝ) (θ : Θ) : Θ := θ - η • ∇ L θ

/-- Definitional equation for `dgmGradStep`. -/
theorem dgmGradStep_def {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [CompleteSpace Θ] (L : Θ → ℝ) (η : ℝ) (θ : Θ) : dgmGradStep L η θ = θ - η • ∇ L θ := by rfl

@[simp, grind =] theorem dgmGradStep_zero_lr {Θ : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [CompleteSpace Θ] (L : Θ → ℝ) (θ : Θ) : dgmGradStep L 0 θ = θ := by
  simp [dgmGradStep_def]

end EmpiricalLoss

/-! ### Unbiased stochastic gradient of the Deep Galerkin loss -/

section UnbiasedGradient

/-- For a jointly `C²` parameterized family `net : ℝ^p → ℝ^d → ℝ`, the spatial Laplacian
`Δ (net θ) x` equals the sum of second directional derivatives of `Function.uncurry net` along
the spatial standard basis `(0, e_r)`. -/
theorem laplacian_net_eq_sum_iteratedFDeriv {d p : ℕ}
    {net : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hnet : ContDiff ℝ 2 (Function.uncurry net))
    (θ : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (net θ) x =
      ∑ r : Fin d, iteratedFDeriv ℝ 2 (Function.uncurry net) (θ, x)
        ![(0, EuclideanSpace.single r 1), (0, EuclideanSpace.single r 1)] := by
  let ι₂ := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin d))
  let Fθ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ Function.uncurry net (z + (θ, 0))
  have hcomp : net θ = Fθ ∘ ι₂ := by funext y; simp [Fθ, ι₂, Function.uncurry]
  have hFθ : ContDiff ℝ 2 Fθ := hnet.comp (contDiff_id.add contDiff_const)
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (net θ)
    (EuclideanSpace.basisFun (Fin d) ℝ)) x]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hder := congrArg
    (fun M ↦ M ![EuclideanSpace.basisFun (Fin d) ℝ r, EuclideanSpace.basisFun (Fin d) ℝ r])
    (ι₂.iteratedFDeriv_comp_right hFθ x (i := 2) le_rfl)
  rw [← hcomp] at hder
  rw [hder, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hshift : iteratedFDeriv ℝ 2 Fθ (ι₂ x) =
      iteratedFDeriv ℝ 2 (Function.uncurry net) (ι₂ x + (θ, 0)) := by
    simpa [Fθ] using congrFun
      (iteratedFDeriv_comp_add_right' (𝕜 := ℝ) (f := Function.uncurry net) 2 (θ, 0)) (ι₂ x)
  have hpt : ι₂ x + (θ, 0) = (θ, x) := by simp [ι₂]
  rw [hshift, hpt]
  congr 1
  funext k
  fin_cases k <;> simp [ι₂, EuclideanSpace.basisFun_apply]

/-- If `Function.uncurry net` is `C³`, then `(θ, x) ↦ Δ (net θ) x` is jointly `C¹` on
`EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_laplacian_uncurry {d p : ℕ}
    {net : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hnet : ContDiff ℝ 3 (Function.uncurry net)) :
    ContDiff ℝ 1
      (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ↦ Δ (net z.1) z.2) := by
  have hnet2 : ContDiff ℝ 2 (Function.uncurry net) := hnet.of_le (by norm_num)
  have heq : (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ↦ Δ (net z.1) z.2) =
      fun z ↦ ∑ r : Fin d,
        (ContinuousMultilinearMap.apply ℝ
          (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) ℝ
          ![(0, EuclideanSpace.single r 1), (0, EuclideanSpace.single r 1)])
          (iteratedFDeriv ℝ 2 (Function.uncurry net) z) := by
    funext ⟨θ, x⟩
    simpa using laplacian_net_eq_sum_iteratedFDeriv hnet2 θ x
  rw [heq]
  have hiter : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 (Function.uncurry net)) :=
    hnet.iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)
  exact ContDiff.sum fun r _ ↦ (ContinuousLinearMap.contDiff _).comp hiter

private lemma continuous_fderiv_fst_of_contDiff_one {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H : E₁ × E₂ → ℝ} (hH : ContDiff ℝ 1 H) :
    Continuous (fun z : E₁ × E₂ ↦ fderiv ℝ (fun u ↦ H (u, z.2)) z.1) := by
  have heq : (fun z : E₁ × E₂ ↦ fderiv ℝ (fun u ↦ H (u, z.2)) z.1) =
      fun z ↦ (fderiv ℝ H z).comp (ContinuousLinearMap.inl ℝ E₁ E₂) := by
    funext ⟨u, v⟩
    have h1 : HasFDerivAt (fun u' : E₁ ↦ (u', v)) (ContinuousLinearMap.inl ℝ E₁ E₂) u :=
      (hasFDerivAt_id u).prodMk (hasFDerivAt_const v u)
    exact ((hH.differentiable one_ne_zero (u, v)).hasFDerivAt.comp u h1).fderiv
  rw [heq]
  exact (ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) ℝ).flip
    (ContinuousLinearMap.inl ℝ E₁ E₂) |>.continuous.comp (hH.continuous_fderiv one_ne_zero)

private lemma hasFDerivAt_sq_sub_of_contDiff_one {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H : E₁ × E₂ → ℝ} (hH : ContDiff ℝ 1 H) (q : E₂ → ℝ) (θ : E₁) (x : E₂) :
    HasFDerivAt (fun θ' ↦ (H (θ', x) - q x) ^ 2)
      ((2 * (H (θ, x) - q x)) • fderiv ℝ (fun θ' ↦ H (θ', x)) θ) θ := by
  have hd : DifferentiableAt ℝ (fun θ' ↦ H (θ', x)) θ :=
    (hH.differentiable one_ne_zero).differentiableAt.comp θ
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hsub : HasFDerivAt (fun θ' ↦ H (θ', x) - q x) (fderiv ℝ (fun θ' ↦ H (θ', x)) θ) θ := by
    simpa using hd.hasFDerivAt.sub_const (q x)
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (H (θ, x) - q x)) (H (θ, x) - q x) := by
    simpa using hasDerivAt_pow 2 (H (θ, x) - q x)
  exact hpow.comp_hasFDerivAt θ hsub

private lemma continuousOn_fderiv_sq_sub {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H : E₁ × E₂ → ℝ} (hH : ContDiff ℝ 1 H) {s : Set E₂} {q : E₂ → ℝ} (hq : ContinuousOn q s) :
    ContinuousOn (fun z : E₁ × E₂ ↦ fderiv ℝ (fun θ' ↦ (H (θ', z.2) - q z.2) ^ 2) z.1)
      (Set.univ ×ˢ s) := by
  have heq : (fun z : E₁ × E₂ ↦ fderiv ℝ (fun θ' ↦ (H (θ', z.2) - q z.2) ^ 2) z.1) =
      fun z ↦ (2 * (H z - q z.2)) • fderiv ℝ (fun θ' ↦ H (θ', z.2)) z.1 :=
    funext fun ⟨θ, x⟩ ↦ (hasFDerivAt_sq_sub_of_contDiff_one hH q θ x).fderiv
  rw [heq]
  have hq' : ContinuousOn (fun z : E₁ × E₂ ↦ q z.2) (Set.univ ×ˢ s) :=
    hq.comp continuous_snd.continuousOn fun _ hz ↦ hz.2
  exact (continuousOn_const.mul (hH.continuous.continuousOn.sub hq')).smul
    (continuous_fderiv_fst_of_contDiff_one hH).continuousOn

/-- Differentiation of the Deep Galerkin population objective under the integral sign: when
`Function.uncurry net` is `C³`, `Ω` is compact, `f` and `g` are continuous on `Ω` and `frontier Ω`,
and `ν₁`, `ν₂` are finite measures, the parameter gradient of `dgmObjective` equals the sum of the
interior and boundary Bochner integrals of the pointwise squared-residual parameter gradients. -/
theorem gradient_dgmObjective_eq {d p : ℕ}
    {net : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hnet : ContDiff ℝ 3 (Function.uncurry net))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g (frontier Ω))
    (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (θ : EuclideanSpace ℝ (Fin p)) :
    ∇ (fun θ' ↦ dgmObjective Ω f g ν₁ ν₂ (net θ')) θ =
      (∫ x in Ω, ∇ (fun θ' ↦ (Δ (net θ') x - f x) ^ 2) θ ∂ν₁) +
        ∫ y in frontier Ω, ∇ (fun θ' ↦ (net θ' y - g y) ^ 2) θ ∂ν₂ := by
  have hH₁ := contDiff_laplacian_uncurry hnet
  have hH₂ : ContDiff ℝ 1 (Function.uncurry net) := hnet.of_le (by norm_num)
  have hΩ_fr : IsCompact (frontier Ω) :=
    hΩ.of_isClosed_subset isClosed_frontier hΩ.isClosed.frontier_subset
  have hd₁ : HasFDerivAt (fun θ' ↦ ∫ x in Ω, (Δ (net θ') x - f x) ^ 2 ∂ν₁)
      (∫ x in Ω, fderiv ℝ (fun θ' ↦ (Δ (net θ') x - f x) ^ 2) θ ∂ν₁) θ := by
    refine hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space Filter.univ_mem hΩ
      (measure_ne_top ν₁ Ω) Set.Subset.rfl ?_ ?_ (continuousOn_fderiv_sq_sub hH₁ hf)
    · have hf' : ContinuousOn
          (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ↦ f z.2)
          (Set.univ ×ˢ Ω) := hf.comp continuous_snd.continuousOn fun _ hz ↦ hz.2
      exact (hH₁.continuous.continuousOn.sub hf').pow 2
    · exact fun x _ θ' _ ↦
        (hasFDerivAt_sq_sub_of_contDiff_one hH₁ f θ' x).differentiableAt.differentiableWithinAt
  have hd₂ : HasFDerivAt (fun θ' ↦ ∫ y in frontier Ω, (net θ' y - g y) ^ 2 ∂ν₂)
      (∫ y in frontier Ω, fderiv ℝ (fun θ' ↦ (net θ' y - g y) ^ 2) θ ∂ν₂) θ := by
    refine hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space Filter.univ_mem hΩ_fr
      (measure_ne_top ν₂ (frontier Ω)) Set.Subset.rfl ?_ ?_ (continuousOn_fderiv_sq_sub hH₂ hg)
    · have hg' : ContinuousOn
          (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ↦ g z.2)
          (Set.univ ×ˢ frontier Ω) := hg.comp continuous_snd.continuousOn fun _ hz ↦ hz.2
      exact (hH₂.continuous.continuousOn.sub hg').pow 2
    · exact fun y _ θ' _ ↦
        (hasFDerivAt_sq_sub_of_contDiff_one hH₂ g θ' y).differentiableAt.differentiableWithinAt
  have hgrad := (hd₁.fun_add hd₂).hasGradientAt.gradient
  have heq_obj : (fun θ' ↦ dgmObjective Ω f g ν₁ ν₂ (net θ')) =
      fun θ' ↦ (∫ x in Ω, (Δ (net θ') x - f x) ^ 2 ∂ν₁) +
        ∫ y in frontier Ω, (net θ' y - g y) ^ 2 ∂ν₂ :=
    funext fun θ' ↦ dgmObjective_def Ω f g ν₁ ν₂ (net θ')
  rw [heq_obj, hgrad, map_add]
  let D := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm.toLinearIsometry
  exact congrArg₂ (· + ·)
    (D.integral_comp_comm (μ := ν₁.restrict Ω)
      (fun x ↦ fderiv ℝ (fun θ' ↦ (Δ (net θ') x - f x) ^ 2) θ)).symm
    (D.integral_comp_comm (μ := ν₂.restrict (frontier Ω))
      (fun y ↦ fderiv ℝ (fun θ' ↦ (net θ' y - g y) ^ 2) θ)).symm

private lemma gradient_dgmEmpiricalLoss_eq {d p M K : ℕ}
    {net : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hnet : ContDiff ℝ 3 (Function.uncurry net)) (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin M → EuclideanSpace ℝ (Fin d)) (y : Fin K → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin p)) :
    ∇ (dgmEmpiricalLoss net f g x y) θ =
      (1 / (M : ℝ)) • (∑ i : Fin M, ∇ (fun θ' ↦ (Δ (net θ') (x i) - f (x i)) ^ 2) θ) +
        (1 / (K : ℝ)) • ∑ j : Fin K, ∇ (fun θ' ↦ (net θ' (y j) - g (y j)) ^ 2) θ := by
  have hH₁ := contDiff_laplacian_uncurry hnet
  have hH₂ : ContDiff ℝ 1 (Function.uncurry net) := hnet.of_le (by norm_num)
  have hsum₁ : HasFDerivAt (fun θ' ↦ ∑ i : Fin M, (Δ (net θ') (x i) - f (x i)) ^ 2)
      (∑ i : Fin M, fderiv ℝ (fun θ' ↦ (Δ (net θ') (x i) - f (x i)) ^ 2) θ) θ :=
    HasFDerivAt.fun_sum fun i _ ↦
      (hasFDerivAt_sq_sub_of_contDiff_one hH₁ f θ (x i)).differentiableAt.hasFDerivAt
  have hsum₂ : HasFDerivAt (fun θ' ↦ ∑ j : Fin K, (net θ' (y j) - g (y j)) ^ 2)
      (∑ j : Fin K, fderiv ℝ (fun θ' ↦ (net θ' (y j) - g (y j)) ^ 2) θ) θ :=
    HasFDerivAt.fun_sum fun j _ ↦
      (hasFDerivAt_sq_sub_of_contDiff_one hH₂ g θ (y j)).differentiableAt.hasFDerivAt
  have htot : HasFDerivAt (dgmEmpiricalLoss net f g x y)
      ((1 / (M : ℝ)) • (∑ i : Fin M, fderiv ℝ (fun θ' ↦ (Δ (net θ') (x i) - f (x i)) ^ 2) θ) +
        (1 / (K : ℝ)) • ∑ j : Fin K, fderiv ℝ (fun θ' ↦ (net θ' (y j) - g (y j)) ^ 2) θ) θ := by
    have heq : dgmEmpiricalLoss net f g x y =
        fun θ' ↦ (1 / (M : ℝ)) * (∑ i : Fin M, (Δ (net θ') (x i) - f (x i)) ^ 2) +
          (1 / (K : ℝ)) * ∑ j : Fin K, (net θ' (y j) - g (y j)) ^ 2 :=
      funext fun θ' ↦ dgmEmpiricalLoss_def net f g x y θ'
    rw [heq]
    exact (hsum₁.const_mul (1 / (M : ℝ))).add (hsum₂.const_mul (1 / (K : ℝ)))
  rw [htot.hasGradientAt.gradient, map_add, map_smul, map_smul, map_sum, map_sum]
  rfl

private lemma integrable_and_integral_map_eq_setIntegral {d : ℕ} {α E : Type*}
    [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsCompact S)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν Sᶜ = 0)
    {Z : α → EuclideanSpace ℝ (Fin d)} (hZm : Measurable Z) (hZ : Measure.map Z P = ν)
    {q : EuclideanSpace ℝ (Fin d) → E} (hq : ContinuousOn q S) :
    Integrable (fun s ↦ q (Z s)) P ∧ ∫ s, q (Z s) ∂P = ∫ x in S, q x ∂ν := by
  have hprob : IsProbabilityMeasure ν := hZ ▸ inferInstance
  have hres : ν.restrict S = ν := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hν)
  have hq_ν : Integrable q ν := by rw [← hres]; exact hq.integrableOn_compact hS
  have hq_map : Integrable q (Measure.map Z P) := hZ.symm ▸ hq_ν
  refine ⟨(integrable_map_measure hq_map.aestronglyMeasurable hZm.aemeasurable).mp hq_map, ?_⟩
  rw [← integral_map hZm.aemeasurable hq_map.aestronglyMeasurable, hZ, hres]

/-- Deterministic unbiasedness of the empirical Deep Galerkin loss: for any fixed parameter `θ`,
if `X i` has law `ν₁` concentrated on `Ω` and `Y j` has law `ν₂` concentrated on `frontier Ω`,
then the expectation of `dgmEmpiricalLoss` equals `dgmObjective`. -/
theorem integral_dgmEmpiricalLoss_eq_dgmObjective {d p M K : ℕ} [NeZero M] [NeZero K]
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {net : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hnet : ContDiff ℝ 3 (Function.uncurry net))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f Ω) (hg : ContinuousOn g (frontier Ω))
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d))} (hν₁ : ν₁ Ωᶜ = 0) (hν₂ : ν₂ (frontier Ω)ᶜ = 0)
    {X : Fin M → α → EuclideanSpace ℝ (Fin d)} {Y : Fin K → α → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hX : ∀ i, Measure.map (X i) P = ν₁) (hY : ∀ j, Measure.map (Y j) P = ν₂)
    (θ : EuclideanSpace ℝ (Fin p)) :
    ∫ s, dgmEmpiricalLoss net f g (fun i ↦ X i s) (fun j ↦ Y j s) θ ∂P =
      dgmObjective Ω f g ν₁ ν₂ (net θ) := by
  have hN_cd : ContDiff ℝ 2 (net θ) :=
    (hnet.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have hΩ_fr : IsCompact (frontier Ω) :=
    hΩ.of_isClosed_subset isClosed_frontier hΩ.isClosed.frontier_subset
  have h₁ := fun i ↦ integrable_and_integral_map_eq_setIntegral hΩ hν₁ (hXm i) (hX i)
    (q := fun x ↦ (Δ (net θ) x - f x) ^ 2) ((hN_cd.continuous_laplacian.continuousOn.sub hf).pow 2)
  have h₂ := fun j ↦ integrable_and_integral_map_eq_setIntegral hΩ_fr hν₂ (hYm j) (hY j)
    (q := fun y ↦ (net θ y - g y) ^ 2) ((hN_cd.continuous.continuousOn.sub hg).pow 2)
  simp_rw [dgmEmpiricalLoss_def]
  rw [integral_add ((integrable_finsetSum _ fun i _ ↦ (h₁ i).1).const_mul _)
      ((integrable_finsetSum _ fun j _ ↦ (h₂ j).1).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ (h₁ i).1, integral_finsetSum _ fun j _ ↦ (h₂ j).1]
  simp_rw [fun i ↦ (h₁ i).2, fun j ↦ (h₂ j).2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, one_div_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne M)), one_mul,
    ← mul_assoc, one_div_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne K)), one_mul,
    ← dgmObjective_def]

/-- Deterministic unbiasedness of the empirical Deep Galerkin gradient: for any fixed parameter `θ`,
the expectation of `∇ (dgmEmpiricalLoss net f g (X · s) (Y · s)) θ` equals the parameter gradient
`∇ (fun θ' ↦ dgmObjective Ω f g ν₁ ν₂ (net θ')) θ`. -/
theorem integral_gradient_dgmEmpiricalLoss_eq {d p M K : ℕ} [NeZero M] [NeZero K]
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {net : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hnet : ContDiff ℝ 3 (Function.uncurry net))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f Ω) (hg : ContinuousOn g (frontier Ω))
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d))} (hν₁ : ν₁ Ωᶜ = 0) (hν₂ : ν₂ (frontier Ω)ᶜ = 0)
    {X : Fin M → α → EuclideanSpace ℝ (Fin d)} {Y : Fin K → α → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hX : ∀ i, Measure.map (X i) P = ν₁) (hY : ∀ j, Measure.map (Y j) P = ν₂)
    (θ : EuclideanSpace ℝ (Fin p)) :
    ∫ s, ∇ (dgmEmpiricalLoss net f g (fun i ↦ X i s) (fun j ↦ Y j s)) θ ∂P =
      ∇ (fun θ' ↦ dgmObjective Ω f g ν₁ ν₂ (net θ')) θ := by
  have hprob₁ : IsProbabilityMeasure ν₁ :=
    hX ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩ ▸ inferInstance
  have hprob₂ : IsProbabilityMeasure ν₂ :=
    hY ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩ ▸ inferInstance
  have hH₁ := contDiff_laplacian_uncurry hnet
  have hH₂ : ContDiff ℝ 1 (Function.uncurry net) := hnet.of_le (by norm_num)
  have hΩ_fr : IsCompact (frontier Ω) :=
    hΩ.of_isClosed_subset isClosed_frontier hΩ.isClosed.frontier_subset
  let D := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm
  have hcont_g₁ : ContinuousOn (fun x ↦ ∇ (fun θ' ↦ (Δ (net θ') x - f x) ^ 2) θ) Ω := by
    have hc := (continuousOn_fderiv_sq_sub hH₁ hf).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ (⟨trivial, hx⟩ : (θ, x) ∈ Set.univ ×ˢ Ω)
    exact D.continuous.comp_continuousOn hc
  have hcont_g₂ : ContinuousOn (fun y ↦ ∇ (fun θ' ↦ (net θ' y - g y) ^ 2) θ) (frontier Ω) := by
    have hc := (continuousOn_fderiv_sq_sub hH₂ hg).comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ (⟨trivial, hy⟩ : (θ, y) ∈ Set.univ ×ˢ frontier Ω)
    exact D.continuous.comp_continuousOn hc
  have h₁ := fun i ↦ integrable_and_integral_map_eq_setIntegral hΩ hν₁ (hXm i) (hX i) hcont_g₁
  have h₂ := fun j ↦ integrable_and_integral_map_eq_setIntegral hΩ_fr hν₂ (hYm j) (hY j) hcont_g₂
  simp_rw [gradient_dgmEmpiricalLoss_eq hnet]
  have hsum_int₁ : Integrable (fun s ↦ (1 / (M : ℝ)) • ∑ i : Fin M,
      ∇ (fun θ' ↦ (Δ (net θ') (X i s) - f (X i s)) ^ 2) θ) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (h₁ i).1).smul (1 / (M : ℝ))
  have hsum_int₂ : Integrable (fun s ↦ (1 / (K : ℝ)) • ∑ j : Fin K,
      ∇ (fun θ' ↦ (net θ' (Y j s) - g (Y j s)) ^ 2) θ) P :=
    (integrable_finsetSum Finset.univ fun j _ ↦ (h₂ j).1).smul (1 / (K : ℝ))
  rw [integral_add hsum_int₁ hsum_int₂, integral_smul, integral_smul,
    integral_finsetSum _ fun i _ ↦ (h₁ i).1, integral_finsetSum _ fun j _ ↦ (h₂ j).1]
  simp_rw [fun i ↦ (h₁ i).2, fun j ↦ (h₂ j).2, Finset.sum_const, Finset.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [one_div_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne M)), one_smul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne K)), one_smul,
    gradient_dgmObjective_eq hnet hΩ hf hg ν₁ ν₂ θ]

private lemma condExp_prod_of_indepFun {α : Type*} {β γ E : Type}
    [MeasurableSpace α] [mβ : MeasurableSpace β] [MeasurableSpace γ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure α} [IsProbabilityMeasure P]
    {T : α → β} {Z : α → γ} (hT : Measurable T) (hZ : Measurable Z)
    (hTZ : ProbabilityTheory.IndepFun T Z P) {Φ : β × γ → E} (hΦ_meas : StronglyMeasurable Φ)
    (hΦ_int : Integrable (fun s ↦ Φ (T s, Z s)) P) :
    P[fun s ↦ Φ (T s, Z s) | mβ.comap T] =ᵐ[P]
      fun s ↦ ∫ z, Φ (T s, z) ∂(Measure.map Z P) := by
  have hmap_prod : Measure.map (fun s ↦ (T s, Z s)) P = (Measure.map T P).prod (Measure.map Z P) :=
    hTZ.map_prod_eq_prod_map_map hT.aemeasurable hZ.aemeasurable
  have hΦ_prod : Integrable Φ ((Measure.map T P).prod (Measure.map Z P)) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hΦ_meas.aestronglyMeasurable (hT.prodMk hZ).aemeasurable).mpr
      hΦ_int
  let ψ : β → E := fun b ↦ ∫ z, Φ (b, z) ∂(Measure.map Z P)
  have hψ_meas : StronglyMeasurable ψ := hΦ_meas.integral_prod_right'
  have hψ_int : Integrable (fun s ↦ ψ (T s)) P :=
    (integrable_map_measure hψ_meas.aestronglyMeasurable hT.aemeasurable).mp
      hΦ_prod.integral_prod_left
  refine (ae_eq_condExp_of_forall_setIntegral_eq hT.comap_le hΦ_int
    (fun _ _ _ ↦ hψ_int.integrableOn) (fun u hu _ ↦ ?_)
    (hψ_meas.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable).symm
  rcases hu with ⟨B, hB, rfl⟩
  have hlhs : ∫ s in T ⁻¹' B, ψ (T s) ∂P = ∫ b in B, ψ b ∂(Measure.map T P) :=
    (setIntegral_map hB hψ_meas.aestronglyMeasurable hT.aemeasurable).symm
  have hrhs : ∫ s in T ⁻¹' B, Φ (T s, Z s) ∂P =
      ∫ p in B ×ˢ Set.univ, Φ p ∂((Measure.map T P).prod (Measure.map Z P)) := by
    have hpre : T ⁻¹' B = (fun s ↦ (T s, Z s)) ⁻¹' (B ×ˢ Set.univ) := by ext s; simp
    rw [hpre, ← setIntegral_map (hB.prod MeasurableSet.univ) hΦ_meas.aestronglyMeasurable
      (hT.prodMk hZ).aemeasurable, hmap_prod]
  rw [hlhs, hrhs, setIntegral_prod Φ hΦ_prod.integrableOn]
  simp [ψ]

private lemma ae_all_batch_mem {d M K : ℕ} {α : Type*} [MeasurableSpace α] {P : Measure α}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d))} (hν₁ : ν₁ Ωᶜ = 0) (hν₂ : ν₂ (frontier Ω)ᶜ = 0)
    {X : Fin M → α → EuclideanSpace ℝ (Fin d)} {Y : Fin K → α → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hX : ∀ i, Measure.map (X i) P = ν₁) (hY : ∀ j, Measure.map (Y j) P = ν₂) :
    ∀ᵐ s ∂P, (∀ i, X i s ∈ Ω) ∧ (∀ j, Y j s ∈ frontier Ω) := by
  have hXae : ∀ᵐ s ∂P, ∀ i, X i s ∈ Ω := by
    rw [ae_all_iff]; intro i; rw [ae_iff]
    change P (X i ⁻¹' Ωᶜ) = 0
    rw [← Measure.map_apply (hXm i) hΩ.isClosed.measurableSet.compl, hX i]; exact hν₁
  have hYae : ∀ᵐ s ∂P, ∀ j, Y j s ∈ frontier Ω := by
    rw [ae_all_iff]; intro j; rw [ae_iff]
    change P (Y j ⁻¹' (frontier Ω)ᶜ) = 0
    rw [← Measure.map_apply (hYm j) isClosed_frontier.measurableSet.compl, hY j]; exact hν₂
  exact hXae.and hYae

private lemma continuous_gradient_dgmEmpiricalLoss_of_continuous {d p M K : ℕ}
    {net : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hnet : ContDiff ℝ 3 (Function.uncurry net))
    {F G : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    Continuous (fun z : EuclideanSpace ℝ (Fin p) ×
        ((Fin M → EuclideanSpace ℝ (Fin d)) × (Fin K → EuclideanSpace ℝ (Fin d))) ↦
      ∇ (dgmEmpiricalLoss net F G z.2.1 z.2.2) z.1) := by
  have hH₁ := contDiff_laplacian_uncurry hnet
  have hH₂ : ContDiff ℝ 1 (Function.uncurry net) := hnet.of_le (by norm_num)
  let D := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm
  have hc₁ : Continuous (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ↦
      ∇ (fun θ' ↦ (Δ (net θ') w.2 - F w.2) ^ 2) w.1) := by
    refine D.continuous.comp (continuousOn_univ.mp ?_)
    simpa [Set.univ_prod_univ] using continuousOn_fderiv_sq_sub hH₁ (s := Set.univ) hF.continuousOn
  have hc₂ : Continuous (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ↦
      ∇ (fun θ' ↦ (net θ' w.2 - G w.2) ^ 2) w.1) := by
    refine D.continuous.comp (continuousOn_univ.mp ?_)
    simpa [Set.univ_prod_univ] using continuousOn_fderiv_sq_sub hH₂ (s := Set.univ) hG.continuousOn
  have heq : (fun z : EuclideanSpace ℝ (Fin p) ×
        ((Fin M → EuclideanSpace ℝ (Fin d)) × (Fin K → EuclideanSpace ℝ (Fin d))) ↦
      ∇ (dgmEmpiricalLoss net F G z.2.1 z.2.2) z.1) =
      fun z ↦ (1 / (M : ℝ)) • (∑ i : Fin M,
          (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ↦
            ∇ (fun θ' ↦ (Δ (net θ') w.2 - F w.2) ^ 2) w.1) (z.1, z.2.1 i)) +
        (1 / (K : ℝ)) • ∑ j : Fin K,
          (fun w : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) ↦
            ∇ (fun θ' ↦ (net θ' w.2 - G w.2) ^ 2) w.1) (z.1, z.2.2 j) :=
    funext fun z ↦ gradient_dgmEmpiricalLoss_eq hnet F G z.2.1 z.2.2 z.1
  rw [heq]
  refine (contDiff_zero (𝕜 := ℝ)).mp
    (((ContDiff.sum fun i _ ↦ ?_).const_smul (1 / (M : ℝ))).add
      ((ContDiff.sum fun j _ ↦ ?_).const_smul (1 / (K : ℝ))))
  · exact ((contDiff_zero (𝕜 := ℝ)).mpr hc₁).comp (contDiff_fst.prodMk
      ((contDiff_zero (𝕜 := ℝ)).mpr
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd))))
  · exact ((contDiff_zero (𝕜 := ℝ)).mpr hc₂).comp (contDiff_fst.prodMk
      ((contDiff_zero (𝕜 := ℝ)).mpr
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd))))

private lemma exists_continuous_grad_rep {d p M K : ℕ}
    {net : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hnet : ContDiff ℝ 3 (Function.uncurry net))
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g (frontier Ω)) :
    ∃ Φ : EuclideanSpace ℝ (Fin p) ×
        ((Fin M → EuclideanSpace ℝ (Fin d)) × (Fin K → EuclideanSpace ℝ (Fin d))) →
        EuclideanSpace ℝ (Fin p),
      Continuous Φ ∧ ∀ (θ : EuclideanSpace ℝ (Fin p))
        (x : Fin M → EuclideanSpace ℝ (Fin d)) (y : Fin K → EuclideanSpace ℝ (Fin d)),
        (∀ i, x i ∈ Ω) → (∀ j, y j ∈ frontier Ω) →
        Φ (θ, (x, y)) = ∇ (dgmEmpiricalLoss net f g x y) θ := by
  obtain ⟨F, hF_eq⟩ := ContinuousMap.exists_restrict_eq hΩ.isClosed
    ⟨Ω.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨G, hG_eq⟩ := ContinuousMap.exists_restrict_eq isClosed_frontier
    ⟨(frontier Ω).domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg⟩
  have hF_on : ∀ u ∈ Ω, (F : EuclideanSpace ℝ (Fin d) → ℝ) u = f u :=
    fun u hu ↦ by simpa using DFunLike.congr_fun hF_eq ⟨u, hu⟩
  have hG_on : ∀ v ∈ frontier Ω, (G : EuclideanSpace ℝ (Fin d) → ℝ) v = g v :=
    fun v hv ↦ by simpa using DFunLike.congr_fun hG_eq ⟨v, hv⟩
  refine ⟨fun z ↦ ∇ (dgmEmpiricalLoss net F G z.2.1 z.2.2) z.1,
    continuous_gradient_dgmEmpiricalLoss_of_continuous hnet F.continuous G.continuous,
    fun θ x y hx hy ↦ ?_⟩
  have hloss : dgmEmpiricalLoss net F G x y = dgmEmpiricalLoss net f g x y := by
    funext θ'
    simp only [dgmEmpiricalLoss_def]
    congr 2
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [hF_on _ (hx i)]
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [hG_on _ (hy j)]
  exact congrArg (fun L ↦ ∇ L θ) hloss

/-- Conditional expectation form of the unbiased Deep Galerkin gradient: if an integrable
minibatch gradient is evaluated at a measurable parameter iterate `θ_t` independent of the
minibatch `(X, Y)`, then its conditional expectation given `θ_t` agrees almost everywhere with the
population objective gradient evaluated at `θ_t`. -/
theorem condExp_gradient_dgmEmpiricalLoss_ae_eq {d p M K : ℕ} [NeZero M] [NeZero K]
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {net : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hnet : ContDiff ℝ 3 (Function.uncurry net)) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g (frontier Ω))
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d))} (hν₁ : ν₁ Ωᶜ = 0) (hν₂ : ν₂ (frontier Ω)ᶜ = 0)
    {X : Fin M → α → EuclideanSpace ℝ (Fin d)} {Y : Fin K → α → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hX : ∀ i, Measure.map (X i) P = ν₁) (hY : ∀ j, Measure.map (Y j) P = ν₂)
    {θ_t : α → EuclideanSpace ℝ (Fin p)} (hθm : Measurable θ_t)
    (hindep : ProbabilityTheory.IndepFun θ_t (fun s ↦ (fun i ↦ X i s, fun j ↦ Y j s)) P)
    (hint : Integrable
      (fun s ↦ ∇ (dgmEmpiricalLoss net f g (fun i ↦ X i s) (fun j ↦ Y j s)) (θ_t s)) P) :
    P[fun s ↦ ∇ (dgmEmpiricalLoss net f g (fun i ↦ X i s) (fun j ↦ Y j s)) (θ_t s) |
        MeasurableSpace.comap θ_t inferInstance] =ᵐ[P]
      fun s ↦ ∇ (fun θ' ↦ dgmObjective Ω f g ν₁ ν₂ (net θ')) (θ_t s) := by
  obtain ⟨Φ, hΦ_cont, hΦ_eq⟩ := exists_continuous_grad_rep (M := M) (K := K) hnet hΩ hf hg
  let Z : α → (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin K → EuclideanSpace ℝ (Fin d)) :=
    fun s ↦ (fun i ↦ X i s, fun j ↦ Y j s)
  have hZm : Measurable Z := (Measurable.of_eval hXm).prodMk (Measurable.of_eval hYm)
  have hae_mem := ae_all_batch_mem hΩ hν₁ hν₂ hXm hYm hX hY
  have hae_eq : (fun s ↦ ∇ (dgmEmpiricalLoss net f g (fun i ↦ X i s) (fun j ↦ Y j s)) (θ_t s))
      =ᵐ[P] fun s ↦ Φ (θ_t s, Z s) := by
    filter_upwards [hae_mem] with s ⟨hXs, hYs⟩ using (hΦ_eq (θ_t s) _ _ hXs hYs).symm
  have hfreeze := condExp_prod_of_indepFun hθm hZm hindep hΦ_cont.stronglyMeasurable
    (hint.congr hae_eq)
  have hident : ∀ θ : EuclideanSpace ℝ (Fin p),
      ∫ z, Φ (θ, z) ∂(Measure.map Z P) =
        ∇ (fun θ' ↦ dgmObjective Ω f g ν₁ ν₂ (net θ')) θ := fun θ ↦ by
    have hslice : Measurable (fun z ↦ Φ (θ, z)) :=
      (hΦ_cont.comp (continuous_const.prodMk continuous_id)).measurable
    rw [integral_map hZm.aemeasurable hslice.stronglyMeasurable.aestronglyMeasurable]
    have hcongr : (fun s ↦ Φ (θ, Z s)) =ᵐ[P]
        fun s ↦ ∇ (dgmEmpiricalLoss net f g (fun i ↦ X i s) (fun j ↦ Y j s)) θ := by
      filter_upwards [hae_mem] with s ⟨hXs, hYs⟩ using hΦ_eq θ _ _ hXs hYs
    rw [integral_congr_ae hcongr]
    exact integral_gradient_dgmEmpiricalLoss_eq hnet hΩ hf hg hν₁ hν₂ hXm hYm hX hY θ
  exact (condExp_congr_ae hae_eq).trans
    (hfreeze.trans (Filter.Eventually.of_forall fun s ↦ hident (θ_t s)))

/-- Bounded-iterate conditional expectation theorem for the Deep Galerkin stochastic gradient:
when `θ_t` is measurable, bounded in norm (`∃ R, ∀ s, ‖θ_t s‖ ≤ R`), and independent of `(X, Y)`,
integrability holds automatically on compact `Ω`, so `P[∇ L(θ_t) | σ(θ_t)] =ᵐ[P] ∇ J(net(·; θ_t))`
with zero integrability side-conditions. -/
theorem condExp_gradient_dgmEmpiricalLoss_ae_eq_of_bdd {d p M K : ℕ} [NeZero M] [NeZero K]
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {net : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hnet : ContDiff ℝ 3 (Function.uncurry net)) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsCompact Ω) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g (frontier Ω))
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d))} (hν₁ : ν₁ Ωᶜ = 0) (hν₂ : ν₂ (frontier Ω)ᶜ = 0)
    {X : Fin M → α → EuclideanSpace ℝ (Fin d)} {Y : Fin K → α → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hX : ∀ i, Measure.map (X i) P = ν₁) (hY : ∀ j, Measure.map (Y j) P = ν₂)
    {θ_t : α → EuclideanSpace ℝ (Fin p)} (hθm : Measurable θ_t)
    (hθ_bdd : ∃ R : ℝ, ∀ s, ‖θ_t s‖ ≤ R)
    (hindep : ProbabilityTheory.IndepFun θ_t (fun s ↦ (fun i ↦ X i s, fun j ↦ Y j s)) P) :
    P[fun s ↦ ∇ (dgmEmpiricalLoss net f g (fun i ↦ X i s) (fun j ↦ Y j s)) (θ_t s) |
        MeasurableSpace.comap θ_t inferInstance] =ᵐ[P]
      fun s ↦ ∇ (fun θ' ↦ dgmObjective Ω f g ν₁ ν₂ (net θ')) (θ_t s) := by
  rcases hθ_bdd with ⟨R, hR⟩
  obtain ⟨Φ, hΦ_cont, hΦ_eq⟩ := exists_continuous_grad_rep (M := M) (K := K) hnet hΩ hf hg
  have hΩ_fr : IsCompact (frontier Ω) :=
    hΩ.of_isClosed_subset isClosed_frontier hΩ.isClosed.frontier_subset
  have hK_comp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R ×ˢ
      ((Set.pi Set.univ fun _ : Fin M ↦ Ω) ×ˢ
        (Set.pi Set.univ fun _ : Fin K ↦ frontier Ω))) :=
    (isCompact_closedBall 0 R).prod
      ((isCompact_univ_pi fun _ ↦ hΩ).prod (isCompact_univ_pi fun _ ↦ hΩ_fr))
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hΦ_cont.continuousOn
  have hZm : Measurable (fun s ↦ (fun i ↦ X i s, fun j ↦ Y j s)) :=
    (Measurable.of_eval hXm).prodMk (Measurable.of_eval hYm)
  have hae_mem := ae_all_batch_mem hΩ hν₁ hν₂ hXm hYm hX hY
  have hae_eq : (fun s ↦ Φ (θ_t s, (fun i ↦ X i s, fun j ↦ Y j s))) =ᵐ[P]
      fun s ↦ ∇ (dgmEmpiricalLoss net f g (fun i ↦ X i s) (fun j ↦ Y j s)) (θ_t s) := by
    filter_upwards [hae_mem] with s ⟨hXs, hYs⟩ using hΦ_eq (θ_t s) _ _ hXs hYs
  have hΦ_int : Integrable (fun s ↦ Φ (θ_t s, (fun i ↦ X i s, fun j ↦ Y j s))) P := by
    refine Integrable.of_bound
      (hΦ_cont.measurable.comp (hθm.prodMk hZm)).stronglyMeasurable.aestronglyMeasurable C ?_
    filter_upwards [hae_mem] with s ⟨hXs, hYs⟩
    refine hC (θ_t s, (fun i ↦ X i s, fun j ↦ Y j s)) ⟨?_, fun i _ ↦ hXs i, fun j _ ↦ hYs j⟩
    simpa using hR s
  exact condExp_gradient_dgmEmpiricalLoss_ae_eq hnet hΩ hf hg hν₁ hν₂ hXm hYm hX hY hθm hindep
    (hΦ_int.congr hae_eq)

end UnbiasedGradient

/-! ### Concrete shallow-network instantiation -/

section ShallowInstantiation

/-- Width-`n` shallow ridge network on `EuclideanSpace ℝ (Fin d)` parameterized by a Euclidean
vector `θ : EuclideanSpace ℝ (Fin (n * d + (n + n)))` via `ShallowNetwork.unflatten` and
`ShallowNetwork.eval`. -/
def shallowEuclidNet (σ : ℝ → ℝ) {d n : ℕ}
    (θ : EuclideanSpace ℝ (Fin (n * d + (n + n)))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ShallowNetwork.eval σ (ShallowNetwork.unflatten θ.ofLp) x

/-- Definitional equation for `shallowEuclidNet`. -/
theorem shallowEuclidNet_def (σ : ℝ → ℝ) {d n : ℕ}
    (θ : EuclideanSpace ℝ (Fin (n * d + (n + n)))) (x : EuclideanSpace ℝ (Fin d)) :
    shallowEuclidNet σ θ x = ShallowNetwork.eval σ (ShallowNetwork.unflatten θ.ofLp) x := by rfl

@[simp, grind =] theorem shallowEuclidNet_zero_width (σ : ℝ → ℝ) {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin (0 * d + (0 + 0)))) (x : EuclideanSpace ℝ (Fin d)) :
    shallowEuclidNet σ θ x = 0 := by simp [shallowEuclidNet_def]

/-- Joint `C^k` smoothness of `(θ, x) ↦ shallowEuclidNet σ θ x` whenever the activation `σ` is
`C^k` (in particular for `k = 3`). -/
theorem contDiff_uncurry_shallowEuclidNet {d n : ℕ} {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) :
    ContDiff ℝ k (Function.uncurry (shallowEuclidNet (d := d) (n := n) σ)) := by
  let P := EuclideanSpace ℝ (Fin (n * d + (n + n))) × EuclideanSpace ℝ (Fin d)
  have heq : Function.uncurry (shallowEuclidNet (d := d) (n := n) σ) =
      fun z : P ↦ ∑ i : Fin n,
        EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd (n * d) (Fin.natAdd n i)) z.1 *
          σ ((∑ j : Fin d, EuclideanSpace.proj (𝕜 := ℝ) j z.2 *
                EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd (n + n) (finProdFinEquiv (i, j))) z.1) +
            EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd (n * d) (Fin.castAdd n i)) z.1) := by
    funext ⟨θ, x⟩
    change shallowEuclidNet σ θ x = _
    rw [shallowEuclidNet_def, ShallowNetwork.eval_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ShallowNetwork.ridgeAtom_def, ShallowNetwork.unflatten_weights,
      ShallowNetwork.unflatten_biases, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, ShallowNetwork.unflatten_dirs]; rfl
  rw [heq]
  refine ContDiff.sum fun i _ ↦ ?_
  have hlin : ContDiff ℝ k (fun z : P ↦ ∑ j : Fin d, EuclideanSpace.proj (𝕜 := ℝ) j z.2 *
      EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd (n + n) (finProdFinEquiv (i, j))) z.1) :=
    ContDiff.sum fun j _ ↦ ((ContinuousLinearMap.contDiff _).comp contDiff_snd).mul
      ((ContinuousLinearMap.contDiff _).comp contDiff_fst)
  exact ((ContinuousLinearMap.contDiff _).comp contDiff_fst).mul
    (hσ.comp (hlin.add ((ContinuousLinearMap.contDiff _).comp contDiff_fst)))

/-- Concrete shallow-network specialization of empirical loss unbiasedness for any `C³`
activation `σ : ℝ → ℝ`. -/
theorem integral_dgmEmpiricalLoss_shallowEuclidNet_eq_dgmObjective {d n M K : ℕ}
    [NeZero M] [NeZero K] {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 3 σ) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f Ω) (hg : ContinuousOn g (frontier Ω))
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d))} (hν₁ : ν₁ Ωᶜ = 0) (hν₂ : ν₂ (frontier Ω)ᶜ = 0)
    {X : Fin M → α → EuclideanSpace ℝ (Fin d)} {Y : Fin K → α → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hX : ∀ i, Measure.map (X i) P = ν₁) (hY : ∀ j, Measure.map (Y j) P = ν₂)
    (θ : EuclideanSpace ℝ (Fin (n * d + (n + n)))) :
    ∫ s, dgmEmpiricalLoss (shallowEuclidNet (d := d) (n := n) σ) f g
        (fun i ↦ X i s) (fun j ↦ Y j s) θ ∂P =
      dgmObjective Ω f g ν₁ ν₂ (shallowEuclidNet (d := d) (n := n) σ θ) :=
  integral_dgmEmpiricalLoss_eq_dgmObjective (contDiff_uncurry_shallowEuclidNet hσ)
    hΩ hf hg hν₁ hν₂ hXm hYm hX hY θ

/-- Concrete shallow-network specialization of deterministic gradient unbiasedness for any `C³`
activation `σ : ℝ → ℝ`. -/
theorem integral_gradient_dgmEmpiricalLoss_shallowEuclidNet_eq {d n M K : ℕ} [NeZero M] [NeZero K]
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 3 σ) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f Ω) (hg : ContinuousOn g (frontier Ω))
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d))} (hν₁ : ν₁ Ωᶜ = 0) (hν₂ : ν₂ (frontier Ω)ᶜ = 0)
    {X : Fin M → α → EuclideanSpace ℝ (Fin d)} {Y : Fin K → α → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hX : ∀ i, Measure.map (X i) P = ν₁) (hY : ∀ j, Measure.map (Y j) P = ν₂)
    (θ : EuclideanSpace ℝ (Fin (n * d + (n + n)))) :
    ∫ s, ∇ (dgmEmpiricalLoss (shallowEuclidNet (d := d) (n := n) σ) f g
        (fun i ↦ X i s) (fun j ↦ Y j s)) θ ∂P =
      ∇ (fun θ' ↦ dgmObjective Ω f g ν₁ ν₂ (shallowEuclidNet (d := d) (n := n) σ θ')) θ :=
  integral_gradient_dgmEmpiricalLoss_eq (contDiff_uncurry_shallowEuclidNet hσ)
    hΩ hf hg hν₁ hν₂ hXm hYm hX hY θ

/-- Concrete shallow-network specialization of conditional-expectation gradient unbiasedness under
integrability of the minibatch gradient for any `C³` activation `σ : ℝ → ℝ`. -/
theorem condExp_gradient_dgmEmpiricalLoss_shallowEuclidNet_ae_eq {d n M K : ℕ}
    [NeZero M] [NeZero K] {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 3 σ) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f Ω) (hg : ContinuousOn g (frontier Ω))
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d))} (hν₁ : ν₁ Ωᶜ = 0) (hν₂ : ν₂ (frontier Ω)ᶜ = 0)
    {X : Fin M → α → EuclideanSpace ℝ (Fin d)} {Y : Fin K → α → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hX : ∀ i, Measure.map (X i) P = ν₁) (hY : ∀ j, Measure.map (Y j) P = ν₂)
    {θ_t : α → EuclideanSpace ℝ (Fin (n * d + (n + n)))} (hθm : Measurable θ_t)
    (hindep : ProbabilityTheory.IndepFun θ_t (fun s ↦ (fun i ↦ X i s, fun j ↦ Y j s)) P)
    (hint : Integrable (fun s ↦ ∇ (dgmEmpiricalLoss (shallowEuclidNet (d := d) (n := n) σ) f g
        (fun i ↦ X i s) (fun j ↦ Y j s)) (θ_t s)) P) :
    P[fun s ↦ ∇ (dgmEmpiricalLoss (shallowEuclidNet (d := d) (n := n) σ) f g
        (fun i ↦ X i s) (fun j ↦ Y j s)) (θ_t s) |
        MeasurableSpace.comap θ_t inferInstance] =ᵐ[P]
      fun s ↦ ∇ (fun θ' ↦ dgmObjective Ω f g ν₁ ν₂
        (shallowEuclidNet (d := d) (n := n) σ θ')) (θ_t s) :=
  condExp_gradient_dgmEmpiricalLoss_ae_eq (contDiff_uncurry_shallowEuclidNet hσ)
    hΩ hf hg hν₁ hν₂ hXm hYm hX hY hθm hindep hint

/-- Concrete shallow-network specialization of conditional-expectation gradient unbiasedness for a
norm-bounded parameter iterate `θ_t` and any `C³` activation `σ : ℝ → ℝ`. -/
theorem condExp_gradient_dgmEmpiricalLoss_shallowEuclidNet_ae_eq_of_bdd {d n M K : ℕ}
    [NeZero M] [NeZero K] {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 3 σ) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f Ω) (hg : ContinuousOn g (frontier Ω))
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d))} (hν₁ : ν₁ Ωᶜ = 0) (hν₂ : ν₂ (frontier Ω)ᶜ = 0)
    {X : Fin M → α → EuclideanSpace ℝ (Fin d)} {Y : Fin K → α → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ j, Measurable (Y j))
    (hX : ∀ i, Measure.map (X i) P = ν₁) (hY : ∀ j, Measure.map (Y j) P = ν₂)
    {θ_t : α → EuclideanSpace ℝ (Fin (n * d + (n + n)))} (hθm : Measurable θ_t)
    (hθ_bdd : ∃ R : ℝ, ∀ s, ‖θ_t s‖ ≤ R)
    (hindep : ProbabilityTheory.IndepFun θ_t (fun s ↦ (fun i ↦ X i s, fun j ↦ Y j s)) P) :
    P[fun s ↦ ∇ (dgmEmpiricalLoss (shallowEuclidNet (d := d) (n := n) σ) f g
        (fun i ↦ X i s) (fun j ↦ Y j s)) (θ_t s) |
        MeasurableSpace.comap θ_t inferInstance] =ᵐ[P]
      fun s ↦ ∇ (fun θ' ↦ dgmObjective Ω f g ν₁ ν₂
        (shallowEuclidNet (d := d) (n := n) σ θ')) (θ_t s) :=
  condExp_gradient_dgmEmpiricalLoss_ae_eq_of_bdd (contDiff_uncurry_shallowEuclidNet hσ)
    hΩ hf hg hν₁ hν₂ hXm hYm hX hY hθm hθ_bdd hindep

end ShallowInstantiation

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

section JointWitnesses

/-- Unconditional non-degenerate joint-hypothesis witness for `eqOn_of_dgmObjective_eq_zero` on the
unit interval `[0, 1] ⊆ ℝ¹` with Lebesgue interior measure `volume.restrict Ω`, balanced two-point
boundary probability measure on `{0, e₀}`, and nonconstant quadratic solution `φ(x) = (x₀)²`. -/
theorem witness_eqOn_of_dgmObjective_eq_zero :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}
    let ν₁ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict Ω
    let ν₂ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (1 / 2 : ENNReal) • Measure.dirac 0 +
        (1 / 2 : ENNReal) • Measure.dirac (EuclideanSpace.single 0 1)
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 2
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x.ofLp 0) ^ 2
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x.ofLp 0) ^ 2
    IsCompact Ω ∧ IsFiniteMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
      ν₁ Ωᶜ = 0 ∧ interior Ω ⊆ ν₁.support ∧
      ν₂ (frontier Ω)ᶜ = 0 ∧ frontier Ω ⊆ ν₂.support ∧
      ContinuousOn f Ω ∧ ContinuousOn g (frontier Ω) ∧
      IsDirichletPoissonSolution Ω f g φ ∧
      ∀ N, ContDiff ℝ 2 N → dgmObjective Ω f g ν₁ ν₂ N = 0 → Set.EqOn N φ Ω := by
  intro Ω ν₁ ν₂ f g φ
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    { toFun := fun x ↦ x.ofLp 0
      invFun := fun t ↦ t • EuclideanSpace.single 0 1
      left_inv := fun x ↦ by
        ext i; rw [Fin.eq_zero i]; simp
      right_inv := fun t ↦ by simp
      continuous_toFun := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
      continuous_invFun := continuous_id.smul continuous_const }
  have hΩ_eq : Ω = e ⁻¹' Set.Icc (0 : ℝ) 1 := rfl
  have hΩ : IsCompact Ω := hΩ_eq ▸ e.isCompact_preimage.mpr isCompact_Icc
  have he_apply : ∀ x : EuclideanSpace ℝ (Fin 1), e x = x.ofLp 0 := fun _ ↦ rfl
  have hfr : frontier Ω = {0, EuclideanSpace.single 0 1} := by
    rw [hΩ_eq, ← e.preimage_frontier, frontier_Icc zero_le_one]
    ext x
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, he_apply]
    constructor
    · rintro (h0 | h1)
      · left; ext i; rw [Fin.eq_zero i]; exact h0
      · right; ext i; rw [Fin.eq_zero i]; simpa using h1
    · rintro (rfl | rfl)
      · left; simp
      · right; simp
  have hfin₁ : IsFiniteMeasure ν₁ := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hprob₂ : IsProbabilityMeasure ν₂ := ⟨by simp [ν₂, ENNReal.inv_two_add_inv_two]⟩
  have hν₁ : ν₁ Ωᶜ = 0 := by
    simp [ν₁, Measure.restrict_apply hΩ.isClosed.measurableSet.compl]
  have hsupp₁ : interior Ω ⊆ ν₁.support := fun x hx ↦ by
    rw [Measure.mem_support_iff_forall]
    intro U hU
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hxV⟩
    have hWpos : 0 < volume (V ∩ interior Ω) :=
      (hVopen.inter isOpen_interior).measure_pos volume ⟨x, hxV, hx⟩
    calc
      (0 : ENNReal) < volume (V ∩ interior Ω) := hWpos
      _ ≤ volume (U ∩ Ω) := measure_mono (Set.inter_subset_inter hVU interior_subset)
      _ = ν₁ U := (Measure.restrict_apply' hΩ.isClosed.measurableSet).symm
  have hν₂ : ν₂ (frontier Ω)ᶜ = 0 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ frontier Ω := by simp [hfr]
    have h1 : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ frontier Ω := by simp [hfr]
    simp [ν₂, Measure.dirac_apply' _ isClosed_frontier.measurableSet.compl, h0, h1]
  have hsupp₂ : frontier Ω ⊆ ν₂.support := fun y hy ↦ by
    rw [Measure.mem_support_iff_forall]
    intro U hU
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hyV⟩
    rw [hfr] at hy
    rcases hy with rfl | rfl
    · calc
        (0 : ENNReal) < (1 / 2 : ENNReal) * Measure.dirac 0 V := by
          rw [Measure.dirac_apply' _ hVopen.measurableSet, Set.indicator_of_mem hyV]; norm_num
        _ ≤ ν₂ V := le_self_add
        _ ≤ ν₂ U := measure_mono hVU
    · calc
        (0 : ENNReal) < (1 / 2 : ENNReal) * Measure.dirac (EuclideanSpace.single 0 1) V := by
          rw [Measure.dirac_apply' _ hVopen.measurableSet, Set.indicator_of_mem hyV]; norm_num
        _ ≤ ν₂ V := le_add_self
        _ ≤ ν₂ U := measure_mono hVU
  have hf : ContinuousOn f Ω := continuousOn_const
  have hg : ContinuousOn g (frontier Ω) := (e.continuous.pow 2).continuousOn
  have hφ_eq : φ = fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 := by
    funext x
    rw [EuclideanSpace.norm_sq_eq]
    simp [φ]
  have hφ : IsDirichletPoissonSolution Ω f g φ := by
    rw [hφ_eq]
    refine IsDirichletPoissonSolution.of_contDiff (contDiff_norm_sq ℝ) (fun x _ ↦ ?_)
      (fun x _ ↦ (congrFun hφ_eq x).symm)
    rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
    norm_num [f]
  exact ⟨hΩ, hfin₁, hprob₂, hν₁, hsupp₁, hν₂, hsupp₂, hf, hg, hφ,
    fun N hN hJ ↦ eqOn_of_dgmObjective_eq_zero hΩ hν₁ hsupp₁ hν₂ hsupp₂ hN hf hg hφ hJ⟩

/-- Unconditional non-degenerate joint-hypothesis witness for
`condExp_gradient_dgmEmpiricalLoss_shallowEuclidNet_ae_eq_of_bdd` with `d = 2`, `n = 1`, `M = 2`,
`K = 1`, `σ = Real.sin`, unit disk `Ω = Metric.closedBall 0 1`, `f = 4`, `g = 1`, two-point
interior probability measure `ν₁`, boundary Dirac measure `ν₂`, and a genuine product probability
space `P = μ_θ.prod (μ_X.prod μ_Y)` carrying a nonconstant norm-bounded iterate `θ_t` independent
of the minibatch `(X, Y)`. -/
theorem witness_condExp_gradient_dgmEmpiricalLoss_shallowEuclidNet :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 4
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let ν₁ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ENNReal) • Measure.dirac 0 +
        (1 / 2 : ENNReal) • Measure.dirac (EuclideanSpace.single 0 (1 / 2 : ℝ))
    let ν₂ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac (EuclideanSpace.single 0 1)
    let μ_θ : Measure Bool :=
      (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true
    let μ_X : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2)) := Measure.pi (fun _ : Fin 2 ↦ ν₁)
    let μ_Y : Measure (Fin 1 → EuclideanSpace ℝ (Fin 2)) := Measure.pi (fun _ : Fin 1 ↦ ν₂)
    let P : Measure
        (Bool × ((Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 1 → EuclideanSpace ℝ (Fin 2)))) :=
      μ_θ.prod (μ_X.prod μ_Y)
    let X : Fin 2 →
        Bool × ((Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 1 → EuclideanSpace ℝ (Fin 2))) →
        EuclideanSpace ℝ (Fin 2) := fun i s ↦ s.2.1 i
    let Y : Fin 1 →
        Bool × ((Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 1 → EuclideanSpace ℝ (Fin 2))) →
        EuclideanSpace ℝ (Fin 2) := fun j s ↦ s.2.2 j
    let θ_t :
        Bool × ((Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 1 → EuclideanSpace ℝ (Fin 2))) →
        EuclideanSpace ℝ (Fin (1 * 2 + (1 + 1))) :=
      fun s ↦ cond s.1 (EuclideanSpace.single 0 1) 0
    IsProbabilityMeasure P ∧ IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
      ν₁ Ωᶜ = 0 ∧ ν₂ (frontier Ω)ᶜ = 0 ∧
      (∀ i, Measure.map (X i) P = ν₁) ∧ (∀ j, Measure.map (Y j) P = ν₂) ∧
      (∃ R : ℝ, ∀ s, ‖θ_t s‖ ≤ R) ∧
      ProbabilityTheory.IndepFun θ_t (fun s ↦ (fun i ↦ X i s, fun j ↦ Y j s)) P ∧
      P[fun s ↦ ∇ (dgmEmpiricalLoss (shallowEuclidNet (d := 2) (n := 1) Real.sin) f g
            (fun i ↦ X i s) (fun j ↦ Y j s)) (θ_t s) |
          MeasurableSpace.comap θ_t inferInstance] =ᵐ[P]
        fun s ↦ ∇ (fun θ' ↦ dgmObjective Ω f g ν₁ ν₂
          (shallowEuclidNet (d := 2) (n := 1) Real.sin θ')) (θ_t s) := by
  intro Ω f g ν₁ ν₂ μ_θ μ_X μ_Y P X Y θ_t
  have hnorm_single : ∀ {m : ℕ} (i : Fin m) (c : ℝ), ‖EuclideanSpace.single i c‖ = |c| := by
    intro m i c
    have hsq : ‖EuclideanSpace.single i c‖ ^ 2 = |c| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_eq_single i]
      · simp
      · intro j hj; simp [hj]
    nlinarith [norm_nonneg (EuclideanSpace.single i c), abs_nonneg c]
  have hprob₁ : IsProbabilityMeasure ν₁ := ⟨by simp [ν₁, ENNReal.inv_two_add_inv_two]⟩
  have hprob₂ : IsProbabilityMeasure ν₂ := inferInstance
  have hprob_θ : IsProbabilityMeasure μ_θ := ⟨by simp [μ_θ, ENNReal.inv_two_add_inv_two]⟩
  have hprob_X : IsProbabilityMeasure μ_X := inferInstance
  have hprob_Y : IsProbabilityMeasure μ_Y := inferInstance
  have hprob_P : IsProbabilityMeasure P := inferInstance
  have hΩ : IsCompact Ω := isCompact_closedBall 0 1
  have hν₁ : ν₁ Ωᶜ = 0 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := by simp [Ω]
    have hhalf : EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ) ∈ Ω := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm_single]; norm_num
    simp only [ν₁, add_apply, smul_apply,
      Measure.dirac_apply' _ hΩ.isClosed.measurableSet.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h0),
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hhalf), smul_zero, add_zero]
  have hν₂ : ν₂ (frontier Ω)ᶜ = 0 := by
    have h1 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ frontier Ω := by
      rw [frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere,
        dist_zero_right, hnorm_single]
      norm_num
    simp [ν₂, Measure.dirac_apply' _ isClosed_frontier.measurableSet.compl, h1]
  have hXm : ∀ i, Measurable (X i) :=
    fun i ↦ (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hYm : ∀ j, Measurable (Y j) :=
    fun j ↦ (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  have hX : ∀ i, Measure.map (X i) P = ν₁ := fun i ↦
    (((measurePreserving_eval (fun _ : Fin 2 ↦ ν₁) i).comp measurePreserving_fst).comp
      measurePreserving_snd).map_eq
  have hY : ∀ j, Measure.map (Y j) P = ν₂ := fun j ↦
    (((measurePreserving_eval (fun _ : Fin 1 ↦ ν₂) j).comp measurePreserving_snd).comp
      measurePreserving_snd).map_eq
  let gθ : Bool → EuclideanSpace ℝ (Fin (1 * 2 + (1 + 1))) :=
    fun b ↦ cond b (EuclideanSpace.single 0 1) 0
  have hgθ : Measurable gθ := measurable_of_countable gθ
  have hθm : Measurable θ_t := hgθ.comp measurable_fst
  have hθ_bdd : ∃ R : ℝ, ∀ s, ‖θ_t s‖ ≤ R :=
    ⟨1, fun ⟨b, _⟩ ↦ by cases b <;> simp [θ_t, hnorm_single]⟩
  have hindep_prod : ProbabilityTheory.IndepFun Prod.fst Prod.snd P := by
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    have hfst : Measure.map Prod.fst P = μ_θ := measurePreserving_fst.map_eq
    have hsnd : Measure.map Prod.snd P = μ_X.prod μ_Y := measurePreserving_snd.map_eq
    rw [hfst, hsnd]
    exact Measure.map_id
  have hindep : ProbabilityTheory.IndepFun θ_t (fun s ↦ (fun i ↦ X i s, fun j ↦ Y j s)) P :=
    hindep_prod.comp hgθ measurable_id
  exact ⟨hprob_P, hprob₁, hprob₂, hν₁, hν₂, hX, hY, hθ_bdd, hindep,
    condExp_gradient_dgmEmpiricalLoss_shallowEuclidNet_ae_eq_of_bdd Real.contDiff_sin hΩ
      continuousOn_const continuousOn_const hν₁ hν₂ hXm hYm hX hY hθm hθ_bdd hindep⟩

end JointWitnesses

end Papers.arxiv_2301_13146

end
