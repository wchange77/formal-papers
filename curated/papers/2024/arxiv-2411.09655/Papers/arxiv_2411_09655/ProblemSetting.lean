module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan R. Cangelosi, Matthias
   Heinkenschloss, "Sensitivity of ODE Solutions and Quantities of Interest with Respect to
   Component Functions in the Dynamics", arXiv:2411.09655, https://arxiv.org/abs/2411.09655,
   DOI: https://doi.org/10.1137/25m1729563. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.CaratheodorySpace
public import PaperLib.Analysis.ODE.CaratheodoryPeano
public import PaperLib.Analysis.Sobolev.W1InfInterval

import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Problem Setting and Well-Posedness for ODEs with State-Dependent Component Functions

This module formalizes the coupled Carathéodory and $W^{1,\infty}$ initial value problem setting
and well-posedness theory for ordinary differential equations whose dynamics depend on a
state-dependent component function:
$$
  x'(t) = f\bigl(t, x(t), g(t, x(t))\bigr) \quad \text{a.e. } t \in (t_0, t_f),
  \qquad x(t_0) = x_0,
$$
together with the automatic component-hypothesis bridges on the Banach spaces
$\mathcal{G}^k((t_0, t_f); \mathbb{R}^\iota, \mathbb{R}^\kappa)$ (`ComponentSpace`).

## Main declarations

* `Papers.arxiv_2411_09655.IsComponentODESolOn`,
  `Papers.arxiv_2411_09655.isComponentODESolOn_iff_picard`,
  `Papers.arxiv_2411_09655.controlDynamics`, `Papers.arxiv_2411_09655.controlComponent`,
  `Papers.arxiv_2411_09655.isComponentODESolOn_controlDynamics_iff`,
  `Papers.arxiv_2411_09655.hasDynamicsGrowthL2_controlDynamics`,
  `Papers.arxiv_2411_09655.hasComponentGrowthL2_controlComponent`: Carathéodory IVP solutions,
  Picard characterization, and $L^\infty$-control instantiations.
* `Papers.arxiv_2411_09655.IsComponentW1InfSol`,
  `Papers.arxiv_2411_09655.isComponentW1InfSol_iff_isComponentODESolOn`: $W^{1,\infty}$ solution
  predicate on `(t₀, t_f)` and equivalence with `IsComponentODESolOn`.
* `Papers.arxiv_2411_09655.HasDynamicsGrowthL2`,
  `Papers.arxiv_2411_09655.HasDynamicsLipschitzL2`,
  `Papers.arxiv_2411_09655.HasComponentGrowthL2`,
  `Papers.arxiv_2411_09655.HasComponentLipschitzL2`,
  `Papers.arxiv_2411_09655.HasEssentialBounds`,
  `Papers.arxiv_2411_09655.HasDynamicsIVPAssumptions`: coupled Carathéodory $L^2$ growth, $L^2$
  Lipschitz, and $L^\infty$ essential-bound predicates.
* `Papers.arxiv_2411_09655.exists_isComponentODESolOn_of_growth`,
  `Papers.arxiv_2411_09655.exists_unique_on_Icc_isComponentODESolOn`,
  `Papers.arxiv_2411_09655.existsUnique_isComponentW1InfSol`: global Carathéodory existence,
  interval uniqueness, and unique $W^{1,\infty}$ well-posedness.
* `Papers.arxiv_2411_09655.ComponentSpace`, `Papers.arxiv_2411_09655.hasComponentGrowthL2_rep`,
  `Papers.arxiv_2411_09655.memLp_top_norm_castLE_zero`,
  `Papers.arxiv_2411_09655.hasComponentLipschitzL2_rep`,
  `Papers.arxiv_2411_09655.existsUnique_isComponentW1InfSol_of_componentSpace`,
  `Papers.arxiv_2411_09655.componentW1InfSol`,
  `Papers.arxiv_2411_09655.componentW1InfSol_castLE`,
  `Papers.arxiv_2411_09655.exists_unique_on_Icc_of_integrableOn_rep`: $\mathcal{G}^k$ bridges,
  canonical global solution operator, `castLE` invariance, and $L^1$ weakening.
* `Papers.arxiv_2411_09655.hasDynamicsIVPAssumptions_boundedPassDynamics`,
  `Papers.arxiv_2411_09655.not_hasDynamicsIVPAssumptions_unboundedStateDynamics`,
  `Papers.arxiv_2411_09655.exists_and_exists_not_isComponentW1InfSol`: `[Nontrivial]` positive and
  negative witnesses on `EuclideanSpace ℝ (Fin 2)` over `(0, 1)`.

## Source correspondence

* `M172956.tex`:
  - `\label{sec:problem_formulation}`, `\label{eq:IVP_control}`:
    `IsComponentODESolOn`, `IsComponentW1InfSol`, `controlDynamics`, `controlComponent`.
  - `\label{as:IVP_unique_solution}`: `HasDynamicsGrowthL2`, `HasDynamicsLipschitzL2`,
    `HasComponentGrowthL2`, `HasComponentLipschitzL2`, `HasEssentialBounds`,
    `HasDynamicsIVPAssumptions`.
  - `\label{th:IVP_unique_solution}`, `\label{eq:essentially-bounded}`:
    `exists_isComponentODESolOn_of_growth`, `exists_unique_on_Icc_isComponentODESolOn`,
    `existsUnique_isComponentW1InfSol`, `memLp_top_comp_of_essentialBounds`.
  - `\label{sec:frechet-differentiability-rhs}`,
    `\label{eq:sensitivity:g-norm}` (`M172956.tex:262–291`): `ComponentSpace`,
    `hasComponentGrowthL2_rep`, `memLp_top_norm_castLE_zero`, `hasComponentLipschitzL2_rep`,
    `componentW1InfSol`, `componentW1InfSol_castLE`, `exists_unique_on_Icc_of_integrableOn_rep`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2411_09655

/-! ### 1. Carathéodory and $W^{1,\infty}$ IVP solution predicates -/

section CaratheodorySolutions

variable {ι κ : Type*} [Fintype ι]

/-- Carathéodory solution predicate on `[t₀, t_f]` for the coupled initial value problem
`x'(t) = f(t, x(t), g(t, x(t)))` a.e. on `Ioo t₀ t_f` with `x(t₀) = x₀`. -/
def IsComponentODESolOn (t₀ t_f : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (x : ℝ → EuclideanSpace ℝ ι) : Prop :=
  t₀ ≤ t_f ∧ AbsolutelyContinuousOnInterval x t₀ t_f ∧ x t₀ = x₀ ∧
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), HasDerivAt x (f t (x t) (g t (x t))) t

theorem isComponentODESolOn_def (t₀ t_f : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (x : ℝ → EuclideanSpace ℝ ι) :
    IsComponentODESolOn t₀ t_f x₀ f g x =
      (t₀ ≤ t_f ∧ AbsolutelyContinuousOnInterval x t₀ t_f ∧ x t₀ = x₀ ∧
        ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), HasDerivAt x (f t (x t) (g t (x t))) t) := rfl

section ODESolAPI

variable {t₀ t_f : ℝ} {x₀ : EuclideanSpace ℝ ι}
  {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
  {g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {x : ℝ → EuclideanSpace ℝ ι}

@[simp, grind =]
theorem isComponentODESolOn_iff :
    IsComponentODESolOn t₀ t_f x₀ f g x ↔
      t₀ ≤ t_f ∧ AbsolutelyContinuousOnInterval x t₀ t_f ∧ x t₀ = x₀ ∧
        ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), HasDerivAt x (f t (x t) (g t (x t))) t := Iff.rfl

theorem IsComponentODESolOn.le (hx : IsComponentODESolOn t₀ t_f x₀ f g x) : t₀ ≤ t_f := hx.1
theorem IsComponentODESolOn.absolutelyContinuousOnInterval
    (hx : IsComponentODESolOn t₀ t_f x₀ f g x) : AbsolutelyContinuousOnInterval x t₀ t_f := hx.2.1
theorem IsComponentODESolOn.initial (hx : IsComponentODESolOn t₀ t_f x₀ f g x) : x t₀ = x₀ :=
  hx.2.2.1
theorem IsComponentODESolOn.ae_hasDerivAt (hx : IsComponentODESolOn t₀ t_f x₀ f g x) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), HasDerivAt x (f t (x t) (g t (x t))) t := hx.2.2.2

/-- Every Carathéodory solution on `[t₀, t_f]` is continuous on `Icc t₀ t_f`. -/
theorem IsComponentODESolOn.continuousOn (hx : IsComponentODESolOn t₀ t_f x₀ f g x) :
    ContinuousOn x (Icc t₀ t_f) :=
  uIcc_of_le hx.le ▸ hx.absolutelyContinuousOnInterval.continuousOn

/-- Closed-interval form of the a.e. differential equation for `IsComponentODESolOn`. -/
theorem IsComponentODESolOn.ae_hasDerivAt_Icc (hx : IsComponentODESolOn t₀ t_f x₀ f g x) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t_f), HasDerivAt x (f t (x t) (g t (x t))) t := by
  rw [← restrict_Ioo_eq_restrict_Icc]; exact hx.ae_hasDerivAt

/-- Picard integral identity for a Carathéodory solution whenever `t ↦ f t (x t) (g t (x t))`
is integrable on `Icc t₀ t_f`. -/
theorem IsComponentODESolOn.eq_add_intervalIntegral (hx : IsComponentODESolOn t₀ t_f x₀ f g x)
    (hint : IntegrableOn (fun t ↦ f t (x t) (g t (x t))) (Icc t₀ t_f)) :
    ∀ t ∈ Icc t₀ t_f, x t = x₀ + ∫ s in t₀..t, f s (x s) (g s (x s)) := by
  have hpic := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hx.le hint).mp ⟨hx.absolutelyContinuousOnInterval, hx.ae_hasDerivAt_Icc⟩
  exact fun t ht ↦ hx.initial ▸ hpic t ht

/-- **Picard integral characterization of `IsComponentODESolOn`.**
When `t₀ ≤ t_f` and `t ↦ f t (x t) (g t (x t))` is integrable on `Icc t₀ t_f`, `x` is a
Carathéodory solution on `[t₀, t_f]` if and only if `x` is continuous on `Icc t₀ t_f` and
satisfies `x t = x₀ + ∫ s in t₀..t, f s (x s) (g s (x s))` for every `t ∈ Icc t₀ t_f`. -/
theorem isComponentODESolOn_iff_picard (ht : t₀ ≤ t_f)
    (hint : IntegrableOn (fun t ↦ f t (x t) (g t (x t))) (Icc t₀ t_f)) :
    IsComponentODESolOn t₀ t_f x₀ f g x ↔
      ContinuousOn x (Icc t₀ t_f) ∧
        ∀ t ∈ Icc t₀ t_f, x t = x₀ + ∫ s in t₀..t, f s (x s) (g s (x s)) := by
  refine ⟨fun hx ↦ ⟨hx.continuousOn, hx.eq_add_intervalIntegral hint⟩, fun ⟨_, hpic⟩ ↦ ?_⟩
  have hxt₀ : x t₀ = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hpic t₀ (left_mem_Icc.mpr ht)
  obtain ⟨hx_ac, hderiv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral (x := x) ht
      hint).mpr fun t hmem ↦ by rw [hxt₀]; exact hpic t hmem
  exact ⟨ht, hx_ac, hxt₀, by rwa [restrict_Ioo_eq_restrict_Icc]⟩

/-- Congruence of `IsComponentODESolOn` under a.e. agreement of the component function. -/
theorem IsComponentODESolOn.congr_component_ae {g₂ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hx : IsComponentODESolOn t₀ t_f x₀ f g x)
    (hgg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ z, g t z = g₂ t z) :
    IsComponentODESolOn t₀ t_f x₀ f g₂ x := by
  refine ⟨hx.le, hx.absolutelyContinuousOnInterval, hx.initial, ?_⟩
  filter_upwards [hx.ae_hasDerivAt, hgg] with t hd ht using ht (x t) ▸ hd

end ODESolAPI
end CaratheodorySolutions

section ControlInstantiation

/-- Instantiation `(t, x, y) ↦ f_tilde t x (u t) y` of control-dependent dynamics along an input
signal `u : ℝ → U`. -/
def controlDynamics {ι κ U : Type*}
    (f_tilde : ℝ → EuclideanSpace ℝ ι → U → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (u : ℝ → U) : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι :=
  fun t x y ↦ f_tilde t x (u t) y

theorem controlDynamics_def {ι κ U : Type*}
    (f_tilde : ℝ → EuclideanSpace ℝ ι → U → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) (u : ℝ → U) :
    controlDynamics f_tilde u = fun t x y ↦ f_tilde t x (u t) y := rfl

@[simp, grind =]
theorem controlDynamics_apply {ι κ U : Type*}
    (f_tilde : ℝ → EuclideanSpace ℝ ι → U → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (u : ℝ → U) (t : ℝ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    controlDynamics f_tilde u t x y = f_tilde t x (u t) y := rfl

/-- Instantiation `(t, x) ↦ g_tilde t x (u t)` of a control-dependent component function along an
input signal `u : ℝ → U`. -/
def controlComponent {ι κ U : Type*}
    (g_tilde : ℝ → EuclideanSpace ℝ ι → U → EuclideanSpace ℝ κ) (u : ℝ → U) :
    ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ :=
  fun t x ↦ g_tilde t x (u t)

theorem controlComponent_def {ι κ U : Type*}
    (g_tilde : ℝ → EuclideanSpace ℝ ι → U → EuclideanSpace ℝ κ) (u : ℝ → U) :
    controlComponent g_tilde u = fun t x ↦ g_tilde t x (u t) := rfl

@[simp, grind =]
theorem controlComponent_apply {ι κ U : Type*}
    (g_tilde : ℝ → EuclideanSpace ℝ ι → U → EuclideanSpace ℝ κ)
    (u : ℝ → U) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    controlComponent g_tilde u t x = g_tilde t x (u t) := rfl

/-- Control-system initial value problems `x'(t) = f_tilde(t, x(t), u(t), g_tilde(t, x(t), u(t)))`
instantiate `IsComponentODESolOn` via `controlDynamics` and `controlComponent`. -/
theorem isComponentODESolOn_controlDynamics_iff {ι κ U : Type*} [Fintype ι]
    (t₀ t_f : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (f_tilde : ℝ → EuclideanSpace ℝ ι → U → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (g_tilde : ℝ → EuclideanSpace ℝ ι → U → EuclideanSpace ℝ κ)
    (u : ℝ → U) (x : ℝ → EuclideanSpace ℝ ι) :
    IsComponentODESolOn t₀ t_f x₀ (controlDynamics f_tilde u) (controlComponent g_tilde u) x ↔
      t₀ ≤ t_f ∧ AbsolutelyContinuousOnInterval x t₀ t_f ∧ x t₀ = x₀ ∧
        ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
          HasDerivAt x (f_tilde t (x t) (u t) (g_tilde t (x t) (u t))) t := Iff.rfl

end ControlInstantiation

section W1InfSolutions

variable {t₀ t_f : ℝ} {ι κ : Type*} [Fintype ι]

local instance instIsFiniteMeasureW1InfSolutionsIoo :
    IsFiniteMeasure (volume.restrict (Ioo t₀ t_f)) :=
  Real.isFiniteMeasure_restrict_Ioo t₀ t_f

/-- $W^{1,\infty}$ solution predicate on `(t₀, t_f)` for the coupled initial value problem: the
weak derivative `vecDerivLpL t₀ t_f ι u` equals `t ↦ f t (u t) (g t (u t))` a.e. on `Ioo t₀ t_f`
and the left-endpoint trace `vecEvalLeftL ht ι u` equals `x₀`. -/
def IsComponentW1InfSol (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (u : Sobolev.W1InfVec t₀ t_f ι) : Prop :=
  (Sobolev.vecDerivLpL t₀ t_f ι u : ℝ → EuclideanSpace ℝ ι)
      =ᵐ[volume.restrict (Ioo t₀ t_f)]
    (fun t ↦ f t (Sobolev.vecValueLpL t₀ t_f ι u t)
      (g t (Sobolev.vecValueLpL t₀ t_f ι u t))) ∧
  Sobolev.vecEvalLeftL ht ι u = x₀

theorem isComponentW1InfSol_def (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (u : Sobolev.W1InfVec t₀ t_f ι) :
    IsComponentW1InfSol ht x₀ f g u =
      ((Sobolev.vecDerivLpL t₀ t_f ι u : ℝ → EuclideanSpace ℝ ι)
          =ᵐ[volume.restrict (Ioo t₀ t_f)]
        (fun t ↦ f t (Sobolev.vecValueLpL t₀ t_f ι u t)
          (g t (Sobolev.vecValueLpL t₀ t_f ι u t))) ∧
      Sobolev.vecEvalLeftL ht ι u = x₀) := rfl

section W1InfSolAPI

variable {ht : t₀ < t_f} {x₀ : EuclideanSpace ℝ ι}
  {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
  {g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
  {u : Sobolev.W1InfVec t₀ t_f ι}

@[simp, grind =]
theorem isComponentW1InfSol_iff :
    IsComponentW1InfSol ht x₀ f g u ↔
      (Sobolev.vecDerivLpL t₀ t_f ι u : ℝ → EuclideanSpace ℝ ι)
          =ᵐ[volume.restrict (Ioo t₀ t_f)]
        (fun t ↦ f t (Sobolev.vecValueLpL t₀ t_f ι u t)
          (g t (Sobolev.vecValueLpL t₀ t_f ι u t))) ∧
      Sobolev.vecEvalLeftL ht ι u = x₀ := Iff.rfl

theorem IsComponentW1InfSol.vecDerivLpL_ae_eq (hu : IsComponentW1InfSol ht x₀ f g u) :
    (Sobolev.vecDerivLpL t₀ t_f ι u : ℝ → EuclideanSpace ℝ ι)
      =ᵐ[volume.restrict (Ioo t₀ t_f)]
      fun t ↦ f t (Sobolev.vecValueLpL t₀ t_f ι u t)
        (g t (Sobolev.vecValueLpL t₀ t_f ι u t)) := hu.1

theorem IsComponentW1InfSol.vecEvalLeftL_eq (hu : IsComponentW1InfSol ht x₀ f g u) :
    Sobolev.vecEvalLeftL ht ι u = x₀ := hu.2

/-- Congruence of `IsComponentW1InfSol` under a.e. agreement of the component function. -/
theorem IsComponentW1InfSol.congr_component_ae {g₂ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hu : IsComponentW1InfSol ht x₀ f g u)
    (hgg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ z, g t z = g₂ t z) :
    IsComponentW1InfSol ht x₀ f g₂ u := by
  refine ⟨?_, hu.2⟩
  filter_upwards [hu.1, hgg] with t hd ht using ht (Sobolev.vecValueLpL t₀ t_f ι u t) ▸ hd

end W1InfSolAPI

/-- **Equivalence between $W^{1,\infty}$ solutions and Carathéodory solutions along the continuous
representative.** For every `u : Sobolev.W1InfVec t₀ t_f ι` (`t₀ < t_f`), `u` satisfies
`IsComponentW1InfSol ht x₀ f g u` if and only if its clamped continuous representative
`fun t ↦ vecIntervalRepL ht ι u (Set.projIcc t₀ t_f ht.le t)` satisfies
`IsComponentODESolOn t₀ t_f x₀ f g`. -/
theorem isComponentW1InfSol_iff_isComponentODESolOn (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (u : Sobolev.W1InfVec t₀ t_f ι) :
    IsComponentW1InfSol ht x₀ f g u ↔
      IsComponentODESolOn t₀ t_f x₀ f g
        (fun t ↦ Sobolev.vecIntervalRepL ht ι u (Set.projIcc t₀ t_f ht.le t)) := by
  let x : ℝ → EuclideanSpace ℝ ι :=
    fun t ↦ Sobolev.vecIntervalRepL ht ι u (Set.projIcc t₀ t_f ht.le t)
  have hxt₀ : x t₀ = Sobolev.vecEvalLeftL ht ι u := by
    rw [Sobolev.vecEvalLeftL_apply]
    exact congrArg (Sobolev.vecIntervalRepL ht ι u)
      (Set.projIcc_of_mem ht.le (left_mem_Icc.mpr ht.le))
  have hftc : ∀ t ∈ Icc t₀ t_f,
      x t = x t₀ + ∫ s in t₀..t, Sobolev.vecDerivLpL t₀ t_f ι u s := fun t hmem ↦ by
    have hsub := Sobolev.vecEvalAtL_sub_eq_intervalIntegral_vecDerivLpL ht u
      ⟨t₀, left_mem_Icc.mpr ht.le⟩ ⟨t, hmem⟩
    rw [Sobolev.vecEvalAtL_apply, Sobolev.vecEvalAtL_apply] at hsub
    have hxt : x t = Sobolev.vecIntervalRepL ht ι u ⟨t, hmem⟩ :=
      congrArg (Sobolev.vecIntervalRepL ht ι u) (Set.projIcc_of_mem ht.le hmem)
    rw [hxt, hxt₀, Sobolev.vecEvalLeftL_apply]
    exact eq_add_of_sub_eq' hsub
  have hint_deriv : IntegrableOn (Sobolev.vecDerivLpL t₀ t_f ι u) (Icc t₀ t_f) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    exact (Lp.memLp (Sobolev.vecDerivLpL t₀ t_f ι u)).integrable le_top
  obtain ⟨hx_ac, hx_deriv_Icc⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht.le
      hint_deriv).mpr hftc
  have hx_deriv : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      HasDerivAt x (Sobolev.vecDerivLpL t₀ t_f ι u t) t :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hx_deriv_Icc
  have hval_ae := Sobolev.vecValueLpL_ae_eq_vecIntervalRepL ht u
  refine ⟨fun ⟨hode, hleft⟩ ↦ ⟨ht.le, hx_ac, hxt₀.trans hleft, ?_⟩,
    fun ⟨_, _, hx₀, hderiv_f⟩ ↦ ⟨?_, hxt₀.symm.trans hx₀⟩⟩
  · filter_upwards [hx_deriv, hode, hval_ae] with t hdx hd hv
    exact hdx.congr_deriv (hd.trans (by rw [hv]))
  · filter_upwards [hx_deriv, hderiv_f, hval_ae] with t hdx hdf hv
    rw [hv]; exact hdx.unique hdf

/-- Every $W^{1,\infty}$ solution induces a Carathéodory solution on `[t₀, t_f]` via its clamped
continuous representative. -/
theorem IsComponentW1InfSol.isComponentODESolOn {ht : t₀ < t_f} {x₀ : EuclideanSpace ℝ ι}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    {u : Sobolev.W1InfVec t₀ t_f ι} (hu : IsComponentW1InfSol ht x₀ f g u) :
    IsComponentODESolOn t₀ t_f x₀ f g
      (fun t ↦ Sobolev.vecIntervalRepL ht ι u (Set.projIcc t₀ t_f ht.le t)) :=
  (isComponentW1InfSol_iff_isComponentODESolOn ht x₀ f g u).mp hu

end W1InfSolutions

/-! ### 2. Carathéodory growth, Lipschitz, and essential-bound assumptions -/

section DynamicsAssumptions

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Dynamics Carathéodory $L^2$-growth condition on `Ioo t₀ t_f`: `f t` is jointly continuous in
`(x, y)` for a.e. `t ∈ Ioo t₀ t_f`, measurable in `t` at every `(x, y)`, and bounded a.e. by
`m_f t * (1 + ‖y‖)` for a square-integrable function `m_f`. -/
def HasDynamicsGrowthL2 (t₀ t_f : ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) (m_f : ℝ → ℝ) : Prop :=
  (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), Continuous (Function.uncurry (f t))) ∧
    (∀ x y, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Ioo t₀ t_f))) ∧
    MemLp m_f 2 (volume.restrict (Ioo t₀ t_f)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x y, ‖f t x y‖ ≤ m_f t * (1 + ‖y‖))

theorem hasDynamicsGrowthL2_def (t₀ t_f : ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) (m_f : ℝ → ℝ) :
    HasDynamicsGrowthL2 t₀ t_f f m_f =
      ((∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), Continuous (Function.uncurry (f t))) ∧
        (∀ x y, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Ioo t₀ t_f))) ∧
        MemLp m_f 2 (volume.restrict (Ioo t₀ t_f)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x y, ‖f t x y‖ ≤ m_f t * (1 + ‖y‖))) := rfl

/-- Dynamics $L^2$-Lipschitz condition on `Ioo t₀ t_f`: `‖f t x₁ y₁ - f t x₂ y₂‖ ≤
l_f t * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)` a.e. for a square-integrable function `l_f`. -/
def HasDynamicsLipschitzL2 (t₀ t_f : ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) (l_f : ℝ → ℝ) : Prop :=
  MemLp l_f 2 (volume.restrict (Ioo t₀ t_f)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x₁ x₂ y₁ y₂,
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ l_f t * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))

theorem hasDynamicsLipschitzL2_def (t₀ t_f : ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) (l_f : ℝ → ℝ) :
    HasDynamicsLipschitzL2 t₀ t_f f l_f =
      (MemLp l_f 2 (volume.restrict (Ioo t₀ t_f)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x₁ x₂ y₁ y₂,
          ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ l_f t * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))) := rfl

/-- Bundled dynamics-side IVP hypotheses on `f` when `g` ranges over `CaratheodoryCk`: existence of
`m_f, l_f` satisfying `HasDynamicsGrowthL2`, `HasDynamicsLipschitzL2`, and `m_f ∈ L^\infty(I)`. -/
def HasDynamicsIVPAssumptions (t₀ t_f : ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) : Prop :=
  ∃ m_f l_f : ℝ → ℝ, HasDynamicsGrowthL2 t₀ t_f f m_f ∧
    HasDynamicsLipschitzL2 t₀ t_f f l_f ∧ MemLp m_f ⊤ (volume.restrict (Ioo t₀ t_f))

theorem hasDynamicsIVPAssumptions_def (t₀ t_f : ℝ)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) :
    HasDynamicsIVPAssumptions t₀ t_f f =
      (∃ m_f l_f : ℝ → ℝ, HasDynamicsGrowthL2 t₀ t_f f m_f ∧
        HasDynamicsLipschitzL2 t₀ t_f f l_f ∧ MemLp m_f ⊤ (volume.restrict (Ioo t₀ t_f))) := rfl

section DynamicsAccessors

variable {t₀ t_f : ℝ} {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}

@[simp, grind =]
theorem hasDynamicsGrowthL2_iff {m_f : ℝ → ℝ} :
    HasDynamicsGrowthL2 t₀ t_f f m_f ↔
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), Continuous (Function.uncurry (f t))) ∧
        (∀ x y, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Ioo t₀ t_f))) ∧
        MemLp m_f 2 (volume.restrict (Ioo t₀ t_f)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x y, ‖f t x y‖ ≤ m_f t * (1 + ‖y‖)) := Iff.rfl

theorem HasDynamicsGrowthL2.ae_continuous {m_f : ℝ → ℝ} (hf : HasDynamicsGrowthL2 t₀ t_f f m_f) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), Continuous (Function.uncurry (f t)) := hf.1
theorem HasDynamicsGrowthL2.aestronglyMeasurable {m_f : ℝ → ℝ}
    (hf : HasDynamicsGrowthL2 t₀ t_f f m_f) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Ioo t₀ t_f)) := hf.2.1 x y
theorem HasDynamicsGrowthL2.memLp {m_f : ℝ → ℝ} (hf : HasDynamicsGrowthL2 t₀ t_f f m_f) :
    MemLp m_f 2 (volume.restrict (Ioo t₀ t_f)) := hf.2.2.1
theorem HasDynamicsGrowthL2.ae_norm_le {m_f : ℝ → ℝ} (hf : HasDynamicsGrowthL2 t₀ t_f f m_f) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x y, ‖f t x y‖ ≤ m_f t * (1 + ‖y‖) := hf.2.2.2

/-- Automatic a.e. nonnegativity of `m_f` from `0 ≤ ‖f t 0 0‖ ≤ m_f t * (1 + 0)`. -/
theorem HasDynamicsGrowthL2.ae_nonneg {m_f : ℝ → ℝ} (hf : HasDynamicsGrowthL2 t₀ t_f f m_f) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), 0 ≤ m_f t :=
  hf.ae_norm_le.mono fun t ht ↦ by
    simpa only [norm_zero, add_zero, mul_one] using (norm_nonneg (f t 0 0)).trans (ht 0 0)

@[simp, grind =]
theorem hasDynamicsLipschitzL2_iff {l_f : ℝ → ℝ} :
    HasDynamicsLipschitzL2 t₀ t_f f l_f ↔
      MemLp l_f 2 (volume.restrict (Ioo t₀ t_f)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x₁ x₂ y₁ y₂,
          ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ l_f t * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) := Iff.rfl

theorem HasDynamicsLipschitzL2.memLp {l_f : ℝ → ℝ} (hf : HasDynamicsLipschitzL2 t₀ t_f f l_f) :
    MemLp l_f 2 (volume.restrict (Ioo t₀ t_f)) := hf.1
theorem HasDynamicsLipschitzL2.ae_lipschitz {l_f : ℝ → ℝ}
    (hf : HasDynamicsLipschitzL2 t₀ t_f f l_f) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x₁ x₂ y₁ y₂,
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ l_f t * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := hf.2

@[simp, grind =]
theorem hasDynamicsIVPAssumptions_iff :
    HasDynamicsIVPAssumptions t₀ t_f f ↔
      ∃ m_f l_f : ℝ → ℝ, HasDynamicsGrowthL2 t₀ t_f f m_f ∧
        HasDynamicsLipschitzL2 t₀ t_f f l_f ∧ MemLp m_f ⊤ (volume.restrict (Ioo t₀ t_f)) := Iff.rfl

end DynamicsAccessors
end DynamicsAssumptions

section ComponentGrowthAssumption

variable {ι κ : Type*} [Fintype κ]

/-- Component Carathéodory $L^2$-growth condition on `Ioo t₀ t_f`: `g t` is continuous in `x` for
a.e. `t ∈ Ioo t₀ t_f`, measurable in `t` at every `x`, and bounded a.e. by `m_g t` for a
square-integrable function `m_g`. -/
def HasComponentGrowthL2 (t₀ t_f : ℝ)
    (g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (m_g : ℝ → ℝ) : Prop :=
  (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), Continuous (g t)) ∧
    (∀ x, AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Ioo t₀ t_f))) ∧
    MemLp m_g 2 (volume.restrict (Ioo t₀ t_f)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x, ‖g t x‖ ≤ m_g t)

theorem hasComponentGrowthL2_def (t₀ t_f : ℝ)
    (g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (m_g : ℝ → ℝ) :
    HasComponentGrowthL2 t₀ t_f g m_g =
      ((∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), Continuous (g t)) ∧
        (∀ x, AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Ioo t₀ t_f))) ∧
        MemLp m_g 2 (volume.restrict (Ioo t₀ t_f)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x, ‖g t x‖ ≤ m_g t)) := rfl

section ComponentGrowthAccessors

variable {t₀ t_f : ℝ} {g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {m_g : ℝ → ℝ}

@[simp, grind =]
theorem hasComponentGrowthL2_iff :
    HasComponentGrowthL2 t₀ t_f g m_g ↔
      (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), Continuous (g t)) ∧
        (∀ x, AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Ioo t₀ t_f))) ∧
        MemLp m_g 2 (volume.restrict (Ioo t₀ t_f)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x, ‖g t x‖ ≤ m_g t) := Iff.rfl

theorem HasComponentGrowthL2.ae_continuous (hg : HasComponentGrowthL2 t₀ t_f g m_g) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), Continuous (g t) := hg.1

theorem HasComponentGrowthL2.aestronglyMeasurable (hg : HasComponentGrowthL2 t₀ t_f g m_g)
    (x : EuclideanSpace ℝ ι) :
    AEStronglyMeasurable (fun t ↦ g t x) (volume.restrict (Ioo t₀ t_f)) := hg.2.1 x

theorem HasComponentGrowthL2.memLp (hg : HasComponentGrowthL2 t₀ t_f g m_g) :
    MemLp m_g 2 (volume.restrict (Ioo t₀ t_f)) := hg.2.2.1

theorem HasComponentGrowthL2.ae_norm_le (hg : HasComponentGrowthL2 t₀ t_f g m_g) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x, ‖g t x‖ ≤ m_g t := hg.2.2.2

/-- Automatic a.e. nonnegativity of `m_g` from `0 ≤ ‖g t 0‖ ≤ m_g t`. -/
theorem HasComponentGrowthL2.ae_nonneg (hg : HasComponentGrowthL2 t₀ t_f g m_g) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), 0 ≤ m_g t :=
  hg.ae_norm_le.mono fun t ht ↦ (norm_nonneg (g t 0)).trans (ht 0)

end ComponentGrowthAccessors
end ComponentGrowthAssumption

section ComponentLipschitzAndEssential

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Component $L^2$-Lipschitz condition on `Ioo t₀ t_f`: `‖g t x₁ - g t x₂‖ ≤ l_g t * ‖x₁ - x₂‖`
a.e. for a square-integrable function `l_g`. -/
def HasComponentLipschitzL2 (t₀ t_f : ℝ)
    (g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (l_g : ℝ → ℝ) : Prop :=
  MemLp l_g 2 (volume.restrict (Ioo t₀ t_f)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x₁ x₂, ‖g t x₁ - g t x₂‖ ≤ l_g t * ‖x₁ - x₂‖)

theorem hasComponentLipschitzL2_def (t₀ t_f : ℝ)
    (g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (l_g : ℝ → ℝ) :
    HasComponentLipschitzL2 t₀ t_f g l_g =
      (MemLp l_g 2 (volume.restrict (Ioo t₀ t_f)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x₁ x₂,
          ‖g t x₁ - g t x₂‖ ≤ l_g t * ‖x₁ - x₂‖)) := rfl

section ComponentLipschitzAccessors

variable {t₀ t_f : ℝ} {g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {l_g : ℝ → ℝ}

@[simp, grind =]
theorem hasComponentLipschitzL2_iff :
    HasComponentLipschitzL2 t₀ t_f g l_g ↔
      MemLp l_g 2 (volume.restrict (Ioo t₀ t_f)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x₁ x₂,
          ‖g t x₁ - g t x₂‖ ≤ l_g t * ‖x₁ - x₂‖) := Iff.rfl

theorem HasComponentLipschitzL2.memLp (hg : HasComponentLipschitzL2 t₀ t_f g l_g) :
    MemLp l_g 2 (volume.restrict (Ioo t₀ t_f)) := hg.1

theorem HasComponentLipschitzL2.ae_lipschitz (hg : HasComponentLipschitzL2 t₀ t_f g l_g) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x₁ x₂, ‖g t x₁ - g t x₂‖ ≤ l_g t * ‖x₁ - x₂‖ := hg.2

end ComponentLipschitzAccessors
end ComponentLipschitzAndEssential

section EssentialBounds

/-- Essential-boundedness condition `m_f, m_g ∈ L^\infty(Ioo t₀ t_f)` for the growth majorants. -/
def HasEssentialBounds (t₀ t_f : ℝ) (m_f m_g : ℝ → ℝ) : Prop :=
  MemLp m_f ⊤ (volume.restrict (Ioo t₀ t_f)) ∧ MemLp m_g ⊤ (volume.restrict (Ioo t₀ t_f))

theorem hasEssentialBounds_def (t₀ t_f : ℝ) (m_f m_g : ℝ → ℝ) :
    HasEssentialBounds t₀ t_f m_f m_g =
      (MemLp m_f ⊤ (volume.restrict (Ioo t₀ t_f)) ∧
        MemLp m_g ⊤ (volume.restrict (Ioo t₀ t_f))) := rfl

@[simp, grind =]
theorem hasEssentialBounds_iff {t₀ t_f : ℝ} {m_f m_g : ℝ → ℝ} :
    HasEssentialBounds t₀ t_f m_f m_g ↔
      MemLp m_f ⊤ (volume.restrict (Ioo t₀ t_f)) ∧
        MemLp m_g ⊤ (volume.restrict (Ioo t₀ t_f)) := Iff.rfl

theorem HasEssentialBounds.memLp_left {t₀ t_f : ℝ} {m_f m_g : ℝ → ℝ}
    (h : HasEssentialBounds t₀ t_f m_f m_g) : MemLp m_f ⊤ (volume.restrict (Ioo t₀ t_f)) := h.1

theorem HasEssentialBounds.memLp_right {t₀ t_f : ℝ} {m_f m_g : ℝ → ℝ}
    (h : HasEssentialBounds t₀ t_f m_f m_g) : MemLp m_g ⊤ (volume.restrict (Ioo t₀ t_f)) := h.2

end EssentialBounds

section ControlRegularityBridge

/-- Substituting an essentially bounded measurable control `u ∈ L^\infty(Ioo t₀ t_f; U)` into a
Carathéodory control vector field `f_tilde` preserves `HasDynamicsGrowthL2`, even when `u` is
discontinuous in `t`. -/
theorem hasDynamicsGrowthL2_controlDynamics {t₀ t_f : ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {U : Type*} [NormedAddCommGroup U]
    {f_tilde : ℝ → EuclideanSpace ℝ ι → U → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {u : ℝ → U} {m_f : ℝ → ℝ}
    (hf_cont : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      Continuous (fun p : EuclideanSpace ℝ ι × U × EuclideanSpace ℝ κ ↦
        f_tilde t p.1 p.2.1 p.2.2))
    (hf_meas : ∀ x w y, AEStronglyMeasurable (fun t ↦ f_tilde t x w y)
      (volume.restrict (Ioo t₀ t_f)))
    (hu : MemLp u ⊤ (volume.restrict (Ioo t₀ t_f)))
    (hm_f : MemLp m_f 2 (volume.restrict (Ioo t₀ t_f)))
    (hf_bdd : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x w y,
      ‖f_tilde t x w y‖ ≤ m_f t * (1 + ‖w‖ + ‖y‖)) :
    HasDynamicsGrowthL2 t₀ t_f (controlDynamics f_tilde u)
      (fun t ↦ m_f t * (1 + ‖hu.toLp u‖)) := by
  let uLp := hu.toLp u
  refine ⟨?_, fun x y ↦ ?_, hm_f.mul_const (1 + ‖uLp‖), ?_⟩
  · filter_upwards [hf_cont] with t htc
    exact htc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  · refine hu.aestronglyMeasurable.apply_of_forall_of_continuousAt (fun w ↦ hf_meas x w y) ?_
    filter_upwards [hf_cont] with t htc
    exact (htc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousAt
  · filter_upwards [hf_bdd, hu.coeFn_toLp, Lp.ae_norm_le_norm_top uLp] with t htb hcoe hnorm x y
    have hmf_nn : 0 ≤ m_f t := by
      simpa only [norm_zero, add_zero, mul_one] using
        (norm_nonneg (f_tilde t 0 0 0)).trans (htb 0 0 0)
    have hut : ‖u t‖ ≤ ‖uLp‖ := by rwa [← hcoe]
    have h1 : 1 + ‖u t‖ + ‖y‖ ≤ (1 + ‖uLp‖) * (1 + ‖y‖) := by
      have : 0 ≤ ‖uLp‖ * ‖y‖ := mul_nonneg (norm_nonneg uLp) (norm_nonneg y)
      linarith
    calc ‖controlDynamics f_tilde u t x y‖
      _ ≤ m_f t * (1 + ‖u t‖ + ‖y‖) := htb x (u t) y
      _ ≤ m_f t * ((1 + ‖uLp‖) * (1 + ‖y‖)) := mul_le_mul_of_nonneg_left h1 hmf_nn
      _ = m_f t * (1 + ‖uLp‖) * (1 + ‖y‖) := by ring

/-- Substituting an essentially bounded measurable control `u ∈ L^\infty(Ioo t₀ t_f; U)` into a
Carathéodory control component `g_tilde` preserves `HasComponentGrowthL2`. -/
theorem hasComponentGrowthL2_controlComponent {t₀ t_f : ℝ} {ι κ : Type*} [Fintype κ]
    {U : Type*} [NormedAddCommGroup U]
    {g_tilde : ℝ → EuclideanSpace ℝ ι → U → EuclideanSpace ℝ κ} {u : ℝ → U} {m_g : ℝ → ℝ}
    (hg_cont : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), Continuous (Function.uncurry (g_tilde t)))
    (hg_meas : ∀ x w, AEStronglyMeasurable (fun t ↦ g_tilde t x w)
      (volume.restrict (Ioo t₀ t_f)))
    (hu : MemLp u ⊤ (volume.restrict (Ioo t₀ t_f)))
    (hm_g : MemLp m_g 2 (volume.restrict (Ioo t₀ t_f)))
    (hg_bdd : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x w,
      ‖g_tilde t x w‖ ≤ m_g t * (1 + ‖w‖)) :
    HasComponentGrowthL2 t₀ t_f (controlComponent g_tilde u)
      (fun t ↦ m_g t * (1 + ‖hu.toLp u‖)) := by
  let uLp := hu.toLp u
  refine ⟨?_, fun x ↦ ?_, hm_g.mul_const (1 + ‖uLp‖), ?_⟩
  · filter_upwards [hg_cont] with t htc using htc.comp (continuous_id.prodMk continuous_const)
  · refine hu.aestronglyMeasurable.apply_of_forall_of_continuousAt (fun w ↦ hg_meas x w) ?_
    filter_upwards [hg_cont] with t htc
    exact (htc.comp (continuous_const.prodMk continuous_id)).continuousAt
  · filter_upwards [hg_bdd, hu.coeFn_toLp, Lp.ae_norm_le_norm_top uLp] with t htb hcoe hnorm x
    have hmg_nn : 0 ≤ m_g t := by
      simpa only [norm_zero, add_zero, mul_one] using
        (norm_nonneg (g_tilde t 0 0)).trans (htb 0 0)
    have hut : ‖u t‖ ≤ ‖uLp‖ := by rwa [← hcoe]
    exact (htb x (u t)).trans (mul_le_mul_of_nonneg_left (by linarith) hmg_nn)

end ControlRegularityBridge

/-! ### 3. Global Carathéodory and $W^{1,\infty}$ well-posedness of the coupled IVP -/

section WellPosedness

variable {t₀ t_f : ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
  {g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
  {m_f l_f m_g l_g : ℝ → ℝ}

/-- Coupled $L^2$ growth assumptions yield a bounded Carathéodory vector field
`(t, x) ↦ f t x (g t x)` on `[t₀, t_f]` with integrable majorant `t ↦ m_f t * (1 + m_g t)`. -/
theorem isCaratheodoryBoundedOn_of_growth (ht : t₀ ≤ t_f)
    (hf : HasDynamicsGrowthL2 t₀ t_f f m_f) (hg : HasComponentGrowthL2 t₀ t_f g m_g) :
    ODE.IsCaratheodoryBoundedOn (fun t x ↦ f t x (g t x)) t₀ t_f
      (fun t ↦ m_f t * (1 + m_g t)) :=
  ODE.isCaratheodoryBoundedOn_comp_of_memLp_two_Ioo ht hf.memLp hg.memLp
    hf.aestronglyMeasurable hf.ae_continuous hf.ae_norm_le
    hg.aestronglyMeasurable hg.ae_continuous hg.ae_norm_le

/-- Coupled $L^2$ growth and $L^2$ Lipschitz assumptions yield an $L^1$-Carathéodory-Lipschitz
vector field `(t, x) ↦ f t x (g t x)` on `[t₀, t_f]`. -/
theorem isCaratheodoryLipschitzOn_of_assumptions (ht : t₀ ≤ t_f)
    (hf : HasDynamicsGrowthL2 t₀ t_f f m_f) (hlf : HasDynamicsLipschitzL2 t₀ t_f f l_f)
    (hg : HasComponentGrowthL2 t₀ t_f g m_g) (hlg : HasComponentLipschitzL2 t₀ t_f g l_g) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f t x (g t x)) t₀ t_f
      (fun t ↦ max (l_f t) 0 * (1 + max (l_g t) 0)) :=
  ODE.isCaratheodoryLipschitzOn_comp_of_memLp_two_bound_Ioo ht hf.memLp hg.memLp
    hlf.memLp hlg.memLp hf.aestronglyMeasurable hg.aestronglyMeasurable
    hf.ae_norm_le hg.ae_norm_le hlf.ae_lipschitz hlg.ae_lipschitz

/-- Under `HasDynamicsGrowthL2`, `HasComponentGrowthL2`, and `HasEssentialBounds`, the coupled
superposition `t ↦ f t (x t) (g t (x t))` belongs to `L^\infty(Ioo t₀ t_f)` along every a.e.
strongly measurable trajectory `x`. -/
theorem memLp_top_comp_of_essentialBounds (ht : t₀ ≤ t_f)
    (hf : HasDynamicsGrowthL2 t₀ t_f f m_f) (hg : HasComponentGrowthL2 t₀ t_f g m_g)
    (hbdd : HasEssentialBounds t₀ t_f m_f m_g) {x : ℝ → EuclideanSpace ℝ ι}
    (hx : AEStronglyMeasurable x (volume.restrict (Ioo t₀ t_f))) :
    MemLp (fun t ↦ f t (x t) (g t (x t))) ⊤ (volume.restrict (Ioo t₀ t_f)) := by
  have hx_Icc : AEStronglyMeasurable x (volume.restrict (Icc t₀ t_f)) := by
    rwa [← restrict_Ioo_eq_restrict_Icc]
  have hmeas_Icc := (isCaratheodoryBoundedOn_of_growth ht hf hg).aestronglyMeasurable_comp hx_Icc
  have hmeas : AEStronglyMeasurable (fun t ↦ f t (x t) (g t (x t)))
      (volume.restrict (Ioo t₀ t_f)) := by rwa [restrict_Ioo_eq_restrict_Icc]
  let mfLp := hbdd.memLp_left.toLp m_f
  let mgLp := hbdd.memLp_right.toLp m_g
  refine memLp_top_of_bound hmeas (‖mfLp‖ * (1 + ‖mgLp‖)) ?_
  filter_upwards [hf.ae_norm_le, hf.ae_nonneg, hg.ae_norm_le,
    hbdd.memLp_left.coeFn_toLp, Lp.ae_norm_le_norm_top mfLp,
    hbdd.memLp_right.coeFn_toLp, Lp.ae_norm_le_norm_top mgLp] with
    t hfb hmf_nn hgb hmfc hmfn hmgc hmgn
  have hmf_le : m_f t ≤ ‖mfLp‖ := (le_abs_self _).trans (by rwa [← Real.norm_eq_abs, ← hmfc])
  have hmg_le : m_g t ≤ ‖mgLp‖ := (le_abs_self _).trans (by rwa [← Real.norm_eq_abs, ← hmgc])
  calc ‖f t (x t) (g t (x t))‖
    _ ≤ m_f t * (1 + ‖g t (x t)‖) := hfb (x t) (g t (x t))
    _ ≤ m_f t * (1 + m_g t) := mul_le_mul_of_nonneg_left (by linarith [hgb (x t)]) hmf_nn
    _ ≤ ‖mfLp‖ * (1 + ‖mgLp‖) :=
        mul_le_mul hmf_le (by linarith) (by linarith [norm_nonneg (g t (x t)), hgb (x t)])
          (norm_nonneg mfLp)

/-- **Global Carathéodory existence under coupled $L^2$ growth.**
If `t₀ ≤ t_f`, `HasDynamicsGrowthL2 t₀ t_f f m_f`, and `HasComponentGrowthL2 t₀ t_f g m_g`, then
for every initial state `x₀` the coupled IVP admits a Carathéodory solution on `[t₀, t_f]`. -/
theorem exists_isComponentODESolOn_of_growth (ht : t₀ ≤ t_f)
    (hf : HasDynamicsGrowthL2 t₀ t_f f m_f) (hg : HasComponentGrowthL2 t₀ t_f g m_g)
    (x₀ : EuclideanSpace ℝ ι) :
    ∃ x : ℝ → EuclideanSpace ℝ ι, IsComponentODESolOn t₀ t_f x₀ f g x := by
  obtain ⟨x, _, hx_ac, hx₀, _, _, _, hx_deriv⟩ :=
    (isCaratheodoryBoundedOn_of_growth ht hf hg).exists_solution x₀
  exact ⟨x, ht, hx_ac, hx₀, hx_deriv⟩

/-- **Interval uniqueness of Carathéodory solutions under coupled $L^2$ growth and Lipschitz
bounds.** Any two Carathéodory solutions `x₁, x₂` on `[t₀, t_f]` with initial value `x₀` agree at
every point of `Icc t₀ t_f`. -/
theorem eqOn_Icc_of_isComponentODESolOn
    (hf : HasDynamicsGrowthL2 t₀ t_f f m_f) (hlf : HasDynamicsLipschitzL2 t₀ t_f f l_f)
    (hg : HasComponentGrowthL2 t₀ t_f g m_g) (hlg : HasComponentLipschitzL2 t₀ t_f g l_g)
    {x₀ : EuclideanSpace ℝ ι} {x₁ x₂ : ℝ → EuclideanSpace ℝ ι}
    (hx₁ : IsComponentODESolOn t₀ t_f x₀ f g x₁) (hx₂ : IsComponentODESolOn t₀ t_f x₀ f g x₂) :
    Set.EqOn x₁ x₂ (Icc t₀ t_f) := by
  have hlip := isCaratheodoryLipschitzOn_of_assumptions hx₁.le hf hlf hg hlg
  have heq₁ := hlip.eqOn_forwardSol_of_eq_add_intervalIntegral hx₁.continuousOn
    (hx₁.eq_add_intervalIntegral (hlip.integrableOn_comp hx₁.continuousOn))
  have heq₂ := hlip.eqOn_forwardSol_of_eq_add_intervalIntegral hx₂.continuousOn
    (hx₂.eq_add_intervalIntegral (hlip.integrableOn_comp hx₂.continuousOn))
  exact heq₁.trans heq₂.symm

/-- **Global Carathéodory existence and interval uniqueness under coupled $L^2$ growth and
Lipschitz bounds.** If `t₀ ≤ t_f` and the coupled $L^2$ growth and Lipschitz assumptions hold, then
for every initial state `x₀` a Carathéodory solution exists and any two Carathéodory solutions
agree on `Icc t₀ t_f`. -/
theorem exists_unique_on_Icc_isComponentODESolOn (ht : t₀ ≤ t_f)
    (hf : HasDynamicsGrowthL2 t₀ t_f f m_f) (hlf : HasDynamicsLipschitzL2 t₀ t_f f l_f)
    (hg : HasComponentGrowthL2 t₀ t_f g m_g) (hlg : HasComponentLipschitzL2 t₀ t_f g l_g)
    (x₀ : EuclideanSpace ℝ ι) :
    (∃ x : ℝ → EuclideanSpace ℝ ι, IsComponentODESolOn t₀ t_f x₀ f g x) ∧
      ∀ x₁ x₂ : ℝ → EuclideanSpace ℝ ι,
        IsComponentODESolOn t₀ t_f x₀ f g x₁ → IsComponentODESolOn t₀ t_f x₀ f g x₂ →
        Set.EqOn x₁ x₂ (Icc t₀ t_f) :=
  ⟨exists_isComponentODESolOn_of_growth ht hf hg x₀,
    fun _ _ hx₁ hx₂ ↦ eqOn_Icc_of_isComponentODESolOn hf hlf hg hlg hx₁ hx₂⟩

/-- **Unique $W^{1,\infty}$ well-posedness under coupled $L^2$ Lipschitz and $L^\infty$ growth
bounds.** If `ht : t₀ < t_f` and all five clauses of the coupled IVP assumptions hold, then for
every initial state `x₀` there exists a unique `u : Sobolev.W1InfVec t₀ t_f ι` satisfying
`IsComponentW1InfSol ht x₀ f g u`. -/
theorem existsUnique_isComponentW1InfSol (ht : t₀ < t_f)
    (hf : HasDynamicsGrowthL2 t₀ t_f f m_f) (hlf : HasDynamicsLipschitzL2 t₀ t_f f l_f)
    (hg : HasComponentGrowthL2 t₀ t_f g m_g) (hlg : HasComponentLipschitzL2 t₀ t_f g l_g)
    (hbdd : HasEssentialBounds t₀ t_f m_f m_g) (x₀ : EuclideanSpace ℝ ι) :
    ∃! u : Sobolev.W1InfVec t₀ t_f ι, IsComponentW1InfSol ht x₀ f g u := by
  have hlip := isCaratheodoryLipschitzOn_of_assumptions ht.le hf hlf hg hlg
  let x := hlip.forwardSol x₀
  have hx_cont : ContinuousOn x (Icc t₀ t_f) := hlip.continuousOn_forwardSol x₀
  have hx_pic : ∀ t ∈ Icc t₀ t_f, x t = x₀ + ∫ s in t₀..t, f s (x s) (g s (x s)) :=
    hlip.forwardSol_eq_add_intervalIntegral x₀
  have hx_sol : IsComponentODESolOn t₀ t_f x₀ f g x :=
    ⟨ht.le, hlip.absolutelyContinuousOnInterval_forwardSol x₀, hlip.forwardSol_initial x₀, by
      rw [restrict_Ioo_eq_restrict_Icc]; exact hlip.ae_hasDerivAt_forwardSol x₀⟩
  have hfg_lp : MemLp (fun t ↦ f t (x t) (g t (x t))) ⊤ (volume.restrict (Ioo t₀ t_f)) :=
    memLp_top_comp_of_essentialBounds ht.le hf hg hbdd
      ((hx_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
  obtain ⟨u, hrep, hval, hgrad, huniq⟩ := Sobolev.exists_w1InfVec_of_picard ht hfg_lp hx_pic
  have hu_sol : IsComponentW1InfSol ht x₀ f g u := by
    refine ⟨?_, ?_⟩
    · filter_upwards [hgrad, hval] with t hd hv; rw [hd, hv]
    · rw [Sobolev.vecEvalLeftL_apply, hrep ⟨t₀, left_mem_Icc.mpr ht.le⟩]
      exact hlip.forwardSol_initial x₀
  refine ⟨u, hu_sol, fun w hw ↦ huniq w fun t ↦ ?_⟩
  simpa only [Set.projIcc_of_mem ht.le t.2] using
    eqOn_Icc_of_isComponentODESolOn hf hlf hg hlg hw.isComponentODESolOn hx_sol t.2

end WellPosedness

/-! ### 4. $\mathcal{G}^k$ component spaces and canonical global solution map -/

/-- The Banach space $\mathcal{G}^k((t_0, t_f); \mathbb{R}^\iota, \mathbb{R}^\kappa)$ of
$k$-times continuously spatially differentiable, essentially bounded Carathéodory component
functions on `Ioo t₀ t_f`. -/
abbrev ComponentSpace (t₀ t_f : ℝ) (ι κ : Type*) [Fintype ι] [Fintype κ] (k : ℕ) :=
  MeasureTheory.CaratheodoryCk (volume.restrict (Ioo t₀ t_f))
    (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) k

section ComponentSpaceBridges

variable {t₀ t_f : ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ]

local instance instIsFiniteMeasureCompBridgesIoo :
    IsFiniteMeasure (volume.restrict (Ioo t₀ t_f)) :=
  Real.isFiniteMeasure_restrict_Ioo t₀ t_f

/-- Every `g : ComponentSpace t₀ t_f ι κ k` automatically satisfies `HasComponentGrowthL2` with
constant majorant `‖CaratheodoryCk.castLE (Nat.zero_le k) g‖`. -/
theorem hasComponentGrowthL2_rep {k : ℕ} (g : ComponentSpace t₀ t_f ι κ k) :
    HasComponentGrowthL2 t₀ t_f g.rep
      (fun _ ↦ ‖MeasureTheory.CaratheodoryCk.castLE (Nat.zero_le k) g‖) :=
  ⟨g.ae_contDiff_rep.mono fun _ ht ↦ ht.continuous, g.aestronglyMeasurable_rep, memLp_const _,
    MeasureTheory.CaratheodoryCk.ae_norm_rep_le_castLE_zero g⟩

/-- The constant $\mathcal{G}^0$-norm majorant of `g : ComponentSpace t₀ t_f ι κ k` belongs to
`L^\infty(Ioo t₀ t_f)`. -/
theorem memLp_top_norm_castLE_zero {k : ℕ} (g : ComponentSpace t₀ t_f ι κ k) :
    MemLp (fun _ : ℝ ↦ ‖MeasureTheory.CaratheodoryCk.castLE (Nat.zero_le k) g‖) ⊤
      (volume.restrict (Ioo t₀ t_f)) :=
  memLp_top_const _

/-- For `1 ≤ k`, every `g : ComponentSpace t₀ t_f ι κ k` automatically satisfies
`HasComponentLipschitzL2` with constant Lipschitz modulus `‖CaratheodoryCk.castLE hk g‖`. -/
theorem hasComponentLipschitzL2_rep {k : ℕ} (hk : 1 ≤ k) (g : ComponentSpace t₀ t_f ι κ k) :
    HasComponentLipschitzL2 t₀ t_f g.rep
      (fun _ ↦ ‖MeasureTheory.CaratheodoryCk.castLE hk g‖) := by
  refine ⟨memLp_const _, ?_⟩
  filter_upwards [MeasureTheory.CaratheodoryCk.rep_castLE_ae hk g,
    MeasureTheory.CaratheodoryCk.ae_norm_rep_sub_le (le_rfl : 1 ≤ 1)
      (MeasureTheory.CaratheodoryCk.castLE hk g)] with t hrep hlip x₁ x₂
  rw [← hrep x₁, ← hrep x₂]; exact hlip x₁ x₂

/-- Under `HasDynamicsIVPAssumptions t₀ t_f f`, for `ht : t₀ < t_f`, `1 ≤ k`, `x₀`, and any
`g : ComponentSpace t₀ t_f ι κ k`, there exists a unique $W^{1,\infty}$ solution
`u : Sobolev.W1InfVec t₀ t_f ι` of the coupled IVP with component `g.rep`. -/
theorem existsUnique_isComponentW1InfSol_of_componentSpace (ht : t₀ < t_f)
    (x₀ : EuclideanSpace ℝ ι)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsIVPAssumptions t₀ t_f f) {k : ℕ} (hk : 1 ≤ k)
    (g : ComponentSpace t₀ t_f ι κ k) :
    ∃! u : Sobolev.W1InfVec t₀ t_f ι, IsComponentW1InfSol ht x₀ f g.rep u := by
  obtain ⟨m_f, l_f, hfg, hfl, hmf_top⟩ := hf
  exact existsUnique_isComponentW1InfSol ht hfg hfl (hasComponentGrowthL2_rep g)
    (hasComponentLipschitzL2_rep hk g) ⟨hmf_top, memLp_top_norm_castLE_zero g⟩ x₀

/-- Canonical global $W^{1,\infty}$ state solution map `g ↦ x(· ; g)` sending any component
`g : ComponentSpace t₀ t_f ι κ k` (`1 ≤ k`) to the unique `u : Sobolev.W1InfVec t₀ t_f ι`
solving `IsComponentW1InfSol ht x₀ f g.rep u`. -/
noncomputable def componentW1InfSol (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsIVPAssumptions t₀ t_f f) {k : ℕ} (hk : 1 ≤ k)
    (g : ComponentSpace t₀ t_f ι κ k) : Sobolev.W1InfVec t₀ t_f ι :=
  (existsUnique_isComponentW1InfSol_of_componentSpace ht x₀ hf hk g).choose

/-- Defining specification of `componentW1InfSol`. -/
theorem isComponentW1InfSol_componentW1InfSol (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsIVPAssumptions t₀ t_f f) {k : ℕ} (hk : 1 ≤ k)
    (g : ComponentSpace t₀ t_f ι κ k) :
    IsComponentW1InfSol ht x₀ f g.rep (componentW1InfSol ht x₀ hf hk g) :=
  (existsUnique_isComponentW1InfSol_of_componentSpace ht x₀ hf hk g).choose_spec.1

/-- Almost-everywhere differential equation satisfied by `componentW1InfSol`. -/
theorem vecDerivLpL_componentW1InfSol_ae_eq (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsIVPAssumptions t₀ t_f f) {k : ℕ} (hk : 1 ≤ k)
    (g : ComponentSpace t₀ t_f ι κ k) :
    (Sobolev.vecDerivLpL t₀ t_f ι (componentW1InfSol ht x₀ hf hk g) :
        ℝ → EuclideanSpace ℝ ι) =ᵐ[volume.restrict (Ioo t₀ t_f)]
      fun t ↦ f t (Sobolev.vecValueLpL t₀ t_f ι (componentW1InfSol ht x₀ hf hk g) t)
        (g.rep t (Sobolev.vecValueLpL t₀ t_f ι (componentW1InfSol ht x₀ hf hk g) t)) :=
  (isComponentW1InfSol_componentW1InfSol ht x₀ hf hk g).1

@[simp, grind =]
theorem vecIntervalRepL_componentW1InfSol_left (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsIVPAssumptions t₀ t_f f) {k : ℕ} (hk : 1 ≤ k)
    (g : ComponentSpace t₀ t_f ι κ k) :
    Sobolev.vecIntervalRepL ht ι (componentW1InfSol ht x₀ hf hk g)
      ⟨t₀, left_mem_Icc.mpr ht.le⟩ = x₀ :=
  (isComponentW1InfSol_componentW1InfSol ht x₀ hf hk g).2

/-- Left-endpoint trace of `componentW1InfSol`. -/
@[grind =]
theorem vecEvalLeftL_componentW1InfSol (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsIVPAssumptions t₀ t_f f) {k : ℕ} (hk : 1 ≤ k)
    (g : ComponentSpace t₀ t_f ι κ k) :
    Sobolev.vecEvalLeftL ht ι (componentW1InfSol ht x₀ hf hk g) = x₀ := by simp

/-- The clamped continuous representative of `componentW1InfSol` solves `IsComponentODESolOn`. -/
theorem isComponentODESolOn_componentW1InfSol (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsIVPAssumptions t₀ t_f f) {k : ℕ} (hk : 1 ≤ k)
    (g : ComponentSpace t₀ t_f ι κ k) :
    IsComponentODESolOn t₀ t_f x₀ f g.rep
      (fun t ↦ Sobolev.vecIntervalRepL ht ι (componentW1InfSol ht x₀ hf hk g)
        (Set.projIcc t₀ t_f ht.le t)) :=
  (isComponentW1InfSol_componentW1InfSol ht x₀ hf hk g).isComponentODESolOn

/-- Uniqueness characterization of `componentW1InfSol`. -/
theorem componentW1InfSol_unique {ht : t₀ < t_f} {x₀ : EuclideanSpace ℝ ι}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsIVPAssumptions t₀ t_f f) {k : ℕ} (hk : 1 ≤ k)
    {g : ComponentSpace t₀ t_f ι κ k} {u : Sobolev.W1InfVec t₀ t_f ι}
    (hu : IsComponentW1InfSol ht x₀ f g.rep u) : u = componentW1InfSol ht x₀ hf hk g :=
  (existsUnique_isComponentW1InfSol_of_componentSpace ht x₀ hf hk g).choose_spec.2 u hu

/-- Equivalence characterization `u = componentW1InfSol ht x₀ hf hk g ↔ ...`. -/
theorem eq_componentW1InfSol_iff {ht : t₀ < t_f} {x₀ : EuclideanSpace ℝ ι}
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsIVPAssumptions t₀ t_f f) {k : ℕ} (hk : 1 ≤ k)
    {g : ComponentSpace t₀ t_f ι κ k} {u : Sobolev.W1InfVec t₀ t_f ι} :
    u = componentW1InfSol ht x₀ hf hk g ↔ IsComponentW1InfSol ht x₀ f g.rep u :=
  ⟨fun h ↦ h ▸ isComponentW1InfSol_componentW1InfSol ht x₀ hf hk g,
    componentW1InfSol_unique hf hk⟩

/-- Compatibility of `componentW1InfSol` with the order-restriction embedding
`MeasureTheory.CaratheodoryCk.castLE` (`\mathcal{G}^l \hookrightarrow \mathcal{G}^k`). -/
@[simp, grind =]
theorem componentW1InfSol_castLE (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    (hf : HasDynamicsIVPAssumptions t₀ t_f f) {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l)
    (g : ComponentSpace t₀ t_f ι κ l) :
    componentW1InfSol ht x₀ hf hk (MeasureTheory.CaratheodoryCk.castLE hkl g) =
      componentW1InfSol ht x₀ hf (hk.trans hkl) g :=
  (componentW1InfSol_unique hf hk
    ((isComponentW1InfSol_componentW1InfSol ht x₀ hf (hk.trans hkl) g).congr_component_ae
      ((MeasureTheory.CaratheodoryCk.rep_castLE_ae hkl g).mono fun _ ht z ↦ (ht z).symm))).symm

private lemma isCaratheodoryBoundedOn_rep_of_integrableOn (ht : t₀ ≤ t_f)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {m_f : ℝ → ℝ} {k : ℕ} (g : ComponentSpace t₀ t_f ι κ k)
    (hf_cont : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), Continuous (Function.uncurry (f t)))
    (hf_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Ioo t₀ t_f)))
    (hm_f : IntegrableOn m_f (Ioo t₀ t_f))
    (hf_bdd : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x y, ‖f t x y‖ ≤ m_f t * (1 + ‖y‖)) :
    ODE.IsCaratheodoryBoundedOn (fun t x ↦ f t x (g.rep t x)) t₀ t_f
      (fun t ↦ m_f t * (1 + ‖MeasureTheory.CaratheodoryCk.castLE (Nat.zero_le k) g‖)) := by
  let C₀ : ℝ := ‖MeasureTheory.CaratheodoryCk.castLE (Nat.zero_le k) g‖
  have hm_Icc : IntegrableOn (fun t ↦ m_f t * (1 + C₀)) (Icc t₀ t_f) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact hm_f.mul_const (1 + C₀)
  rw [ODE.isCaratheodoryBoundedOn_iff]
  refine ⟨ht, hm_Icc, fun x ↦ ?_, ?_, ?_⟩
  · rw [← restrict_Ioo_eq_restrict_Icc]
    refine (g.aestronglyMeasurable_rep x).apply_of_forall_of_continuousAt (fun y ↦ hf_meas x y) ?_
    filter_upwards [hf_cont] with t htc
    exact (htc.comp (continuous_const.prodMk continuous_id)).continuousAt
  · rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [hf_cont, g.ae_contDiff_rep] with t htf htg
    exact htf.comp (continuous_id.prodMk htg.continuous)
  · rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [hf_bdd, MeasureTheory.CaratheodoryCk.ae_norm_rep_le_castLE_zero g]
      with t htf htg x
    have hmf_nn : 0 ≤ m_f t := by
      simpa only [norm_zero, add_zero, mul_one] using (norm_nonneg (f t 0 0)).trans (htf 0 0)
    exact (htf x (g.rep t x)).trans (mul_le_mul_of_nonneg_left (by linarith [htg x]) hmf_nn)

/-- **$L^1$-weakened global existence for components in `ComponentSpace`.**
Because `g : ComponentSpace t₀ t_f ι κ k` has essentially bounded values on `Ioo t₀ t_f`, mere
Lebesgue integrability `IntegrableOn m_f (Ioo t₀ t_f)` (rather than square integrability) suffices
for global Carathéodory existence on `[t₀, t_f]`. -/
theorem exists_isComponentODESolOn_of_integrableOn_rep (ht : t₀ ≤ t_f)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {m_f : ℝ → ℝ} {k : ℕ} (g : ComponentSpace t₀ t_f ι κ k)
    (hf_cont : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), Continuous (Function.uncurry (f t)))
    (hf_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Ioo t₀ t_f)))
    (hm_f : IntegrableOn m_f (Ioo t₀ t_f))
    (hf_bdd : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x y, ‖f t x y‖ ≤ m_f t * (1 + ‖y‖))
    (x₀ : EuclideanSpace ℝ ι) :
    ∃ x : ℝ → EuclideanSpace ℝ ι, IsComponentODESolOn t₀ t_f x₀ f g.rep x := by
  obtain ⟨x, _, hx_ac, hx₀, _, _, _, hx_deriv⟩ :=
    (isCaratheodoryBoundedOn_rep_of_integrableOn ht g hf_cont hf_meas hm_f hf_bdd).exists_solution
      x₀
  exact ⟨x, ht, hx_ac, hx₀, hx_deriv⟩

/-- **$L^1$-weakened global existence and interval uniqueness for `g ∈ ComponentSpace` (`1 ≤ k`).**
When `g : ComponentSpace t₀ t_f ι κ k` with `1 ≤ k`, both `g` and `g_x` are essentially bounded on
`Ioo t₀ t_f`, so weakening square integrability of `m_f` and `l_f` to Lebesgue integrability
`IntegrableOn m_f (Ioo t₀ t_f)` and `IntegrableOn l_f (Ioo t₀ t_f)` still guarantees existence and
`Icc t₀ t_f`-uniqueness of Carathéodory solutions. -/
theorem exists_unique_on_Icc_of_integrableOn_rep (ht : t₀ ≤ t_f)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {m_f l_f : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) (g : ComponentSpace t₀ t_f ι κ k)
    (hf_cont : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), Continuous (Function.uncurry (f t)))
    (hf_meas : ∀ x y, AEStronglyMeasurable (fun t ↦ f t x y) (volume.restrict (Ioo t₀ t_f)))
    (hm_f : IntegrableOn m_f (Ioo t₀ t_f))
    (hf_bdd : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x y, ‖f t x y‖ ≤ m_f t * (1 + ‖y‖))
    (hl_f : IntegrableOn l_f (Ioo t₀ t_f))
    (hf_lip : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ x₁ x₂ y₁ y₂,
      ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ l_f t * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (x₀ : EuclideanSpace ℝ ι) :
    (∃ x : ℝ → EuclideanSpace ℝ ι, IsComponentODESolOn t₀ t_f x₀ f g.rep x) ∧
      ∀ x₁ x₂ : ℝ → EuclideanSpace ℝ ι,
        IsComponentODESolOn t₀ t_f x₀ f g.rep x₁ → IsComponentODESolOn t₀ t_f x₀ f g.rep x₂ →
        Set.EqOn x₁ x₂ (Icc t₀ t_f) := by
  have hbnd := isCaratheodoryBoundedOn_rep_of_integrableOn ht g hf_cont hf_meas hm_f hf_bdd
  let C₁ : ℝ := ‖MeasureTheory.CaratheodoryCk.castLE hk g‖
  have hl_max_Ioo : IntegrableOn (fun t ↦ max (l_f t) 0) (Ioo t₀ t_f) := by
    refine hl_f.norm.mono' (hl_f.aestronglyMeasurable.sup aestronglyMeasurable_const) ?_
    exact Eventually.of_forall fun t ↦ by
      rcases le_total (l_f t) 0 with h | h
      · rw [max_eq_right h, Real.norm_eq_abs, abs_zero]; exact norm_nonneg _
      · rw [max_eq_left h]
  have hk_int : IntegrableOn (fun t ↦ max (l_f t) 0 * (1 + C₁)) (Icc t₀ t_f) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact hl_max_Ioo.mul_const (1 + C₁)
  have hlip : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f t x (g.rep t x)) t₀ t_f
      (fun t ↦ max (l_f t) 0 * (1 + C₁)) := by
    rw [ODE.isCaratheodoryLipschitzOn_iff]
    refine ⟨ht, hk_int, Eventually.of_forall fun _ ↦ by positivity, hbnd.aestronglyMeasurable,
      hbnd.integrableOn_comp continuousOn_const, ?_⟩
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [hf_lip, (hasComponentLipschitzL2_rep hk g).ae_lipschitz]
      with t htf htg x₁ x₂
    have h1 : ‖f t x₁ (g.rep t x₁) - f t x₂ (g.rep t x₂)‖ ≤
        max (l_f t) 0 * (‖x₁ - x₂‖ + ‖g.rep t x₁ - g.rep t x₂‖) :=
      (htf x₁ x₂ (g.rep t x₁) (g.rep t x₂)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc ‖f t x₁ (g.rep t x₁) - f t x₂ (g.rep t x₂)‖
      _ ≤ max (l_f t) 0 * (‖x₁ - x₂‖ + ‖g.rep t x₁ - g.rep t x₂‖) := h1
      _ ≤ max (l_f t) 0 * (‖x₁ - x₂‖ + C₁ * ‖x₁ - x₂‖) := by gcongr; exact htg x₁ x₂
      _ = max (l_f t) 0 * (1 + C₁) * ‖x₁ - x₂‖ := by ring
  refine ⟨exists_isComponentODESolOn_of_integrableOn_rep ht g hf_cont hf_meas hm_f hf_bdd x₀,
    fun x₁ x₂ hx₁ hx₂ ↦ ?_⟩
  have heq₁ := hlip.eqOn_forwardSol_of_eq_add_intervalIntegral hx₁.continuousOn
    (hx₁.eq_add_intervalIntegral (hlip.integrableOn_comp hx₁.continuousOn))
  have heq₂ := hlip.eqOn_forwardSol_of_eq_add_intervalIntegral hx₂.continuousOn
    (hx₂.eq_add_intervalIntegral (hlip.integrableOn_comp hx₂.continuousOn))
  exact heq₁.trans heq₂.symm

end ComponentSpaceBridges

/-! ### 5. Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` over `(0, 1)` -/

section Witnesses

local instance instIsFiniteMeasureProbSettingUnitIoo :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-- Pass-through dynamics `(t, _x, y) ↦ y` on `EuclideanSpace ℝ (Fin 2)`. -/
def boundedPassDynamics :
    ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ _ y ↦ y

theorem boundedPassDynamics_def :
    boundedPassDynamics =
      fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) ↦ y := rfl

@[simp, grind =]
theorem boundedPassDynamics_apply (t : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    boundedPassDynamics t x y = y := rfl

/-- Unbounded linear state dynamics `(t, x, _y) ↦ x` on `EuclideanSpace ℝ (Fin 2)`. -/
def unboundedStateDynamics :
    ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ x _ ↦ x

theorem unboundedStateDynamics_def :
    unboundedStateDynamics =
      fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (_ : EuclideanSpace ℝ (Fin 2)) ↦ x := rfl

@[simp, grind =]
theorem unboundedStateDynamics_apply (t : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    unboundedStateDynamics t x y = x := rfl

/-- Positive witness: `boundedPassDynamics` satisfies `HasDynamicsIVPAssumptions 0 1` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem hasDynamicsIVPAssumptions_boundedPassDynamics :
    HasDynamicsIVPAssumptions (ι := Fin 2) (κ := Fin 2) 0 1 boundedPassDynamics := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1,
    ⟨Eventually.of_forall fun _ ↦ continuous_snd, fun _ _ ↦ aestronglyMeasurable_const,
      memLp_const 1, Eventually.of_forall fun _ _ y ↦ ?_⟩,
    ⟨memLp_const 1, Eventually.of_forall fun _ x₁ x₂ y₁ y₂ ↦ ?_⟩, memLp_top_const 1⟩
  · rw [boundedPassDynamics_apply, one_mul]; linarith
  · rw [boundedPassDynamics_apply, boundedPassDynamics_apply, one_mul]
    exact le_add_of_nonneg_left (norm_nonneg (x₁ - x₂))

/-- Negative witness: `unboundedStateDynamics` satisfies `HasDynamicsLipschitzL2 0 1` yet refutes
`HasDynamicsGrowthL2 0 1` for every `m_f` and hence refutes `HasDynamicsIVPAssumptions 0 1`. -/
theorem not_hasDynamicsIVPAssumptions_unboundedStateDynamics :
    HasDynamicsLipschitzL2 (ι := Fin 2) (κ := Fin 2) 0 1 unboundedStateDynamics (fun _ ↦ 1) ∧
      ¬ HasDynamicsIVPAssumptions (ι := Fin 2) (κ := Fin 2) 0 1 unboundedStateDynamics := by
  refine ⟨⟨memLp_const 1, Eventually.of_forall fun _ x₁ x₂ y₁ y₂ ↦ ?_⟩, ?_⟩
  · rw [unboundedStateDynamics_apply, unboundedStateDynamics_apply, one_mul]
    exact le_add_of_nonneg_right (norm_nonneg (y₁ - y₂))
  · rintro ⟨m_f, _, hf_growth, _, _⟩
    let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
    have hne : (ae μ₀).NeBot := ae_neBot.mpr fun h0 ↦ by
      have hm : μ₀ univ = 0 := by simp [h0]
      rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hm
      exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 - 0)).ne' hm
    obtain ⟨t, ht⟩ := hf_growth.ae_norm_le.exists
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; norm_num [e₀]
    let R : ℝ := max (m_f t) 0 + 1
    have hR : 0 < R := by positivity
    have hbd := ht (R • e₀) 0
    rw [unboundedStateDynamics_apply, norm_smul, Real.norm_of_nonneg hR.le, he₀, mul_one,
      norm_zero, add_zero, mul_one] at hbd
    linarith [le_max_left (m_f t) 0]

/-- Concrete `[Nontrivial]` positive and negative witnesses for `IsComponentW1InfSol` on
`Sobolev.W1InfVec 0 1 (Fin 2)` with `ComponentSpace 0 1 (Fin 2) (Fin 2) 1`. -/
theorem exists_and_exists_not_isComponentW1InfSol :
    let ht : (0 : ℝ) < 1 := by norm_num
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let g_const : ComponentSpace 0 1 (Fin 2) (Fin 2) 1 :=
      MeasureTheory.CaratheodoryCk.mkOfPre (fun _ _ ↦ v₀)
        (MeasureTheory.isPreCaratheodoryCk_const _ 1 v₀)
    (∃ u : Sobolev.W1InfVec 0 1 (Fin 2),
      IsComponentW1InfSol ht x₀ boundedPassDynamics g_const.rep u ∧
        Sobolev.vecEvalRightL ht (Fin 2) u = WithLp.toLp 2 ![2, 2]) ∧
    (∃ w : Sobolev.W1InfVec 0 1 (Fin 2),
      ¬ IsComponentW1InfSol ht x₀ boundedPassDynamics g_const.rep w) := by
  intro ht x₀ v₀ g_const
  let x_curve : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![1 + t, 2 * t]
  have hx_pic : ∀ t ∈ Icc (0 : ℝ) 1, x_curve t = x₀ + ∫ _ in (0 : ℝ)..t, v₀ := fun t _ ↦ by
    rw [intervalIntegral.integral_const, sub_zero]
    exact PiLp.ext fun i ↦ by fin_cases i <;> simp [x_curve, x₀, v₀]; ring
  obtain ⟨u, hrep, _, hgrad, -⟩ :=
    Sobolev.exists_w1InfVec_of_picard ht (memLp_top_const v₀) hx_pic
  have hu_sol : IsComponentW1InfSol ht x₀ boundedPassDynamics g_const.rep u := by
    refine ⟨?_, ?_⟩
    · filter_upwards [hgrad,
        MeasureTheory.CaratheodoryCk.rep_mkOfPre_ae
          (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) ↦ v₀)
          (MeasureTheory.isPreCaratheodoryCk_const (volume.restrict (Ioo (0 : ℝ) 1)) 1 v₀)]
        with t hg hrep_g
      rw [hg, boundedPassDynamics_apply, hrep_g]
    · rw [Sobolev.vecEvalLeftL_apply, hrep ⟨0, left_mem_Icc.mpr ht.le⟩]
      exact PiLp.ext fun i ↦ by fin_cases i <;> simp [x_curve, x₀]
  have hu_right : Sobolev.vecEvalRightL ht (Fin 2) u = WithLp.toLp 2 ![2, 2] := by
    rw [Sobolev.vecEvalRightL_apply, hrep ⟨1, right_mem_Icc.mpr ht.le⟩]
    exact PiLp.ext fun i ↦ by fin_cases i <;> norm_num [x_curve]
  refine ⟨⟨u, hu_sol, hu_right⟩, ⟨0, fun h0 ↦ ?_⟩⟩
  have hleft := h0.vecEvalLeftL_eq
  rw [ContinuousLinearMap.map_zero] at hleft
  have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = x₀ 0 := congrArg (fun z ↦ z 0) hleft
  simp [x₀] at h00

end Witnesses

end Papers.arxiv_2411_09655
