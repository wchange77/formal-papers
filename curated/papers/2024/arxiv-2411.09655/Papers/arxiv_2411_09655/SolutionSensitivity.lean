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

public import Papers.arxiv_2411_09655.Nemytskii

import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Fréchet Differentiability and Sensitivity of ODE Solutions

This module formalizes the nonlinear initial value problem residual operator
$\boldsymbol{\psi}(\mathbf{x}, \mathbf{g}) := (\mathbf{F}_2(\mathbf{x}, \mathbf{g}) - \mathbf{x}',
\mathbf{x}(t_0) - \mathbf{x}_0)$ on $W^{1,\infty}((t_0, t_f); \mathbb{R}^\iota) \times
\mathcal{G}^2((t_0, t_f); \mathbb{R}^\iota, \mathbb{R}^\kappa)$, proves its continuous Fréchet
differentiability and the Banach isomorphism property of $\boldsymbol{\psi}_{\mathbf{x}}$, proves
the Banach Implicit Function Theorem in $(x, g)$ order, and derives local and global $C^1$ Fréchet
differentiability of $\mathbf{g} \mapsto \mathbf{x}(\cdot; \mathbf{g})$ together with the linearized
state sensitivity initial value problem under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_09655.ivpResidualOp`, `Papers.arxiv_2411_09655.ivpResidualOp_eq_zero_iff`,
  `Papers.arxiv_2411_09655.ivpResidualOp_componentW1InfSol`,
  `Papers.arxiv_2411_09655.eq_componentW1InfSol_iff_ivpResidualOp_eq_zero`: residual operator
  $\boldsymbol{\psi}$ and zero-set characterization of $W^{1,\infty}$ IVP solutions.
* `Papers.arxiv_2411_09655.ivpResidualFDerivX`, `Papers.arxiv_2411_09655.ivpResidualFDerivG`,
  `Papers.arxiv_2411_09655.ivpResidualFDeriv`,
  `Papers.arxiv_2411_09655.contDiff_one_ivpResidualOp`,
  `Papers.arxiv_2411_09655.hasFDerivAt_ivpResidualOp`: continuous Fréchet differentiability and
  partial derivatives $\boldsymbol{\psi}_{\mathbf{x}}, \boldsymbol{\psi}_{\mathbf{g}}$.
* `Papers.arxiv_2411_09655.bijective_fderiv_ivpResidualOp_fst`,
  `Papers.arxiv_2411_09655.ivpResidualFDerivXEquiv`: bijectivity and Banach isomorphism for
  $\boldsymbol{\psi}_{\mathbf{x}}(\mathbf{x}, \mathbf{g})$.
* `Papers.arxiv_2411_09655.banach_implicit_function_theorem`: Banach Implicit Function Theorem.
* `Papers.arxiv_2411_09655.IsStateSensitivitySol`, `Papers.arxiv_2411_09655.stateSensitivityOp`,
  `Papers.arxiv_2411_09655.ode_solution_sensitivity_local`,
  `Papers.arxiv_2411_09655.contDiff_one_componentW1InfSol`,
  `Papers.arxiv_2411_09655.hasFDerivAt_componentW1InfSol`,
  `Papers.arxiv_2411_09655.fderiv_ne_zero_componentW1InfSol_witness`: linearized sensitivity IVP,
  local and global $C^1$ solution sensitivity, and `[Nontrivial]` sensitivity witness.

## Source correspondence

* `M172956.tex`:
  - `\label{sec:frechet-differentiability-solution}`, `\label{eq:psi}` (`M172956.tex:376–390`):
    `ivpResidualOp`, `ivpResidualOp_eq_zero_iff`, `ivpResidualOp_componentW1InfSol`,
    `eq_componentW1InfSol_iff_ivpResidualOp_eq_zero`.
  - `\label{cor:psi-Frechet_derivative}`,
    `\label{eq:partial-frechet-derivatives}` (`M172956.tex:395–437`): `ivpResidualFDerivX`,
    `ivpResidualFDerivG`, `ivpResidualFDeriv`, `contDiff_one_ivpResidualOp`,
    `hasFDerivAt_ivpResidualOp`, `coeFn_fst_ivpResidualFDeriv`, `snd_ivpResidualFDeriv`.
  - `\label{lemma:psi-Frechet_bijection}` (`M172956.tex:440–457`): `bijective_ivpResidualFDerivX`,
    `bijective_fderiv_ivpResidualOp_fst`, `ivpResidualFDerivXEquiv`.
  - `\label{thm:Sensitivity:intro:IFT}`, `\label{eq:sensitivity:sensitivity_eqn}`
    (`M172956.tex:464–482`): `banach_implicit_function_theorem`.
  - `\label{thm:sensitivity_result}`, `\label{eq:x-sensitivity}` (`M172956.tex:485–511`):
    `IsStateSensitivitySol`, `stateSensitivityOp`, `ode_solution_sensitivity_local`,
    `contDiff_one_componentW1InfSol`, `fderiv_componentW1InfSol`,
    `isStateSensitivitySol_fderiv_componentW1InfSol`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2411_09655

/-! ### 1. Nonlinear IVP residual operator $\boldsymbol{\psi}$ -/

section IVPResidualOperator

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {t₀ t_f : ℝ}
  {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}

/-- Nonlinear initial value problem residual operator mapping `(x, g)` to
`(F₂(x, g) - x', x(t₀) - x₀)` in `StateLpTop t₀ t_f ι × EuclideanSpace ℝ ι`. -/
noncomputable def ivpResidualOp (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) :
    Sobolev.W1InfVec t₀ t_f ι × ComponentSpace t₀ t_f ι κ 2 →
      StateLpTop t₀ t_f ι × EuclideanSpace ℝ ι :=
  fun p ↦ (dynamicsSuperposition t₀ t_f 2 hf (Sobolev.vecValueLpL t₀ t_f ι p.1, p.2) -
    Sobolev.vecDerivLpL t₀ t_f ι p.1, Sobolev.vecEvalLeftL ht ι p.1 - x₀)

theorem ivpResidualOp_def (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) :
    ivpResidualOp ht x₀ hf = fun p ↦
      (dynamicsSuperposition t₀ t_f 2 hf (Sobolev.vecValueLpL t₀ t_f ι p.1, p.2) -
        Sobolev.vecDerivLpL t₀ t_f ι p.1, Sobolev.vecEvalLeftL ht ι p.1 - x₀) := by rfl

@[simp, grind =]
theorem ivpResidualOp_apply (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : Sobolev.W1InfVec t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    ivpResidualOp ht x₀ hf (x, g) =
      (dynamicsSuperposition t₀ t_f 2 hf (Sobolev.vecValueLpL t₀ t_f ι x, g) -
        Sobolev.vecDerivLpL t₀ t_f ι x, Sobolev.vecEvalLeftL ht ι x - x₀) := by rfl

theorem fst_ivpResidualOp (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : Sobolev.W1InfVec t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    (ivpResidualOp ht x₀ hf (x, g)).1 =
      dynamicsSuperposition t₀ t_f 2 hf (Sobolev.vecValueLpL t₀ t_f ι x, g) -
        Sobolev.vecDerivLpL t₀ t_f ι x := by rfl

theorem snd_ivpResidualOp (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : Sobolev.W1InfVec t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    (ivpResidualOp ht x₀ hf (x, g)).2 = Sobolev.vecEvalLeftL ht ι x - x₀ := by rfl

/-- Zero-set characterization: `ivpResidualOp ht x₀ hf (x, g) = 0` iff `x` solves the coupled
$W^{1,\infty}$ initial value problem `IsComponentW1InfSol ht x₀ f g.rep x`. -/
@[grind =]
theorem ivpResidualOp_eq_zero_iff (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f)
    {x : Sobolev.W1InfVec t₀ t_f ι} {g : ComponentSpace t₀ t_f ι κ 2} :
    ivpResidualOp ht x₀ hf (x, g) = 0 ↔ IsComponentW1InfSol ht x₀ f g.rep x := by
  rw [ivpResidualOp_apply, Prod.mk_eq_zero, sub_eq_zero, sub_eq_zero,
    eq_comm (b := Sobolev.vecDerivLpL t₀ t_f ι x),
    isComponentW1InfSol_iff_dynamicsSuperposition ht x₀ hf g x]

@[grind =]
theorem ivpResidualOp_componentW1InfSol (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (g : ComponentSpace t₀ t_f ι κ 2) :
    ivpResidualOp ht x₀ hf
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g, g) = 0 :=
  (ivpResidualOp_eq_zero_iff ht x₀ hf).mpr
    (isComponentW1InfSol_componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g)

theorem eq_componentW1InfSol_iff_ivpResidualOp_eq_zero (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f)
    {x : Sobolev.W1InfVec t₀ t_f ι} {g : ComponentSpace t₀ t_f ι κ 2} :
    x = componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g ↔
      ivpResidualOp ht x₀ hf (x, g) = 0 := by
  rw [eq_componentW1InfSol_iff, ivpResidualOp_eq_zero_iff]

end IVPResidualOperator

/-! ### 2. Continuous Fréchet differentiability and partial derivatives of $\boldsymbol{\psi}$ -/

section IVPResidualDifferentiability

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {t₀ t_f : ℝ}
  {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}

/-- Partial Fréchet derivative operator $\boldsymbol{\psi}_{\mathbf{x}}(\mathbf{x}, \mathbf{g})$
sending `δx` to `(A(·) δx(·) - δx'(·), δx(t₀))`. -/
noncomputable def ivpResidualFDerivX (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x : Sobolev.W1InfVec t₀ t_f ι) (g : ComponentSpace t₀ t_f ι κ 2) :
    Sobolev.W1InfVec t₀ t_f ι →L[ℝ] StateLpTop t₀ t_f ι × EuclideanSpace ℝ ι :=
  Sobolev.forwardLinIVPL ht
    (aestronglyMeasurable_linearizedStateCLM (by decide) hf (Sobolev.vecValueLpL t₀ t_f ι x) g)
    (exists_ae_norm_linearizedStateCLM_le (by decide) hf (Sobolev.vecValueLpL t₀ t_f ι x) g)

theorem ivpResidualFDerivX_def (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x : Sobolev.W1InfVec t₀ t_f ι) (g : ComponentSpace t₀ t_f ι κ 2) :
    ivpResidualFDerivX ht hf x g = Sobolev.forwardLinIVPL ht
      (aestronglyMeasurable_linearizedStateCLM (by decide) hf (Sobolev.vecValueLpL t₀ t_f ι x) g)
      (exists_ae_norm_linearizedStateCLM_le (by decide) hf
        (Sobolev.vecValueLpL t₀ t_f ι x) g) := by rfl

theorem coeFn_fst_ivpResidualFDerivX (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x δx : Sobolev.W1InfVec t₀ t_f ι) (g : ComponentSpace t₀ t_f ι κ 2) :
    (ivpResidualFDerivX ht hf x g δx).1 =ᵐ[volume.restrict (Ioo t₀ t_f)]
      fun t ↦ linearizedStateCLM f (Sobolev.vecValueLpL t₀ t_f ι x) g t
        (Sobolev.vecValueLpL t₀ t_f ι δx t) - Sobolev.vecDerivLpL t₀ t_f ι δx t :=
  Sobolev.coeFn_fst_forwardLinIVPL ht
    (aestronglyMeasurable_linearizedStateCLM (by decide) hf (Sobolev.vecValueLpL t₀ t_f ι x) g)
    (exists_ae_norm_linearizedStateCLM_le (by decide) hf (Sobolev.vecValueLpL t₀ t_f ι x) g) δx

@[simp, grind =]
theorem snd_ivpResidualFDerivX (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x δx : Sobolev.W1InfVec t₀ t_f ι) (g : ComponentSpace t₀ t_f ι κ 2) :
    (ivpResidualFDerivX ht hf x g δx).2 = Sobolev.vecEvalLeftL ht ι δx := by rfl

/-- Partial Fréchet derivative operator $\boldsymbol{\psi}_{\mathbf{g}}(\mathbf{x}, \mathbf{g})$
sending `δg` to `(B(·) δg(·, x(·)), 0)`. -/
noncomputable def ivpResidualFDerivG (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x : Sobolev.W1InfVec t₀ t_f ι) (g : ComponentSpace t₀ t_f ι κ 2) :
    ComponentSpace t₀ t_f ι κ 2 →L[ℝ] StateLpTop t₀ t_f ι × EuclideanSpace ℝ ι :=
  ((linearizedCompMulLpTopL hf (Sobolev.vecValueLpL t₀ t_f ι x) g).comp
    (MeasureTheory.CaratheodoryCk.evalAlong (Sobolev.vecValueLpL t₀ t_f ι x))).prod 0

theorem ivpResidualFDerivG_def (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x : Sobolev.W1InfVec t₀ t_f ι) (g : ComponentSpace t₀ t_f ι κ 2) :
    ivpResidualFDerivG hf x g =
      ((linearizedCompMulLpTopL hf (Sobolev.vecValueLpL t₀ t_f ι x) g).comp
        (MeasureTheory.CaratheodoryCk.evalAlong (Sobolev.vecValueLpL t₀ t_f ι x))).prod 0 := by rfl

@[simp, grind =]
theorem ivpResidualFDerivG_apply (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x : Sobolev.W1InfVec t₀ t_f ι) (g δg : ComponentSpace t₀ t_f ι κ 2) :
    ivpResidualFDerivG hf x g δg =
      (linearizedCompMulLpTopL hf (Sobolev.vecValueLpL t₀ t_f ι x) g
        (MeasureTheory.CaratheodoryCk.evalAlong (Sobolev.vecValueLpL t₀ t_f ι x) δg), 0) := by rfl

theorem coeFn_fst_ivpResidualFDerivG (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x : Sobolev.W1InfVec t₀ t_f ι) (g δg : ComponentSpace t₀ t_f ι κ 2) :
    (ivpResidualFDerivG hf x g δg).1 =ᵐ[volume.restrict (Ioo t₀ t_f)]
      fun t ↦ linearizedCompCLM f (Sobolev.vecValueLpL t₀ t_f ι x) g t
        (δg.rep t (Sobolev.vecValueLpL t₀ t_f ι x t)) := by
  let xLp := Sobolev.vecValueLpL t₀ t_f ι x
  filter_upwards [coeFn_linearizedCompMulLpTopL hf xLp g
      (MeasureTheory.CaratheodoryCk.evalAlong xLp δg),
    MeasureTheory.CaratheodoryCk.coeFn_evalAlong xLp δg] with t hmul heval
  rw [ivpResidualFDerivG_apply, hmul, heval]

theorem snd_ivpResidualFDerivG (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x : Sobolev.W1InfVec t₀ t_f ι) (g δg : ComponentSpace t₀ t_f ι κ 2) :
    (ivpResidualFDerivG hf x g δg).2 = 0 := by rfl

/-- Joint Fréchet derivative operator $\boldsymbol{\psi}'(\mathbf{x}, \mathbf{g})$ of
`ivpResidualOp` at `(x, g)`. -/
noncomputable def ivpResidualFDeriv (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x : Sobolev.W1InfVec t₀ t_f ι) (g : ComponentSpace t₀ t_f ι κ 2) :
    (Sobolev.W1InfVec t₀ t_f ι × ComponentSpace t₀ t_f ι κ 2) →L[ℝ]
      StateLpTop t₀ t_f ι × EuclideanSpace ℝ ι :=
  (ivpResidualFDerivX ht hf x g).coprod (ivpResidualFDerivG hf x g)

theorem ivpResidualFDeriv_def (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x : Sobolev.W1InfVec t₀ t_f ι) (g : ComponentSpace t₀ t_f ι κ 2) :
    ivpResidualFDeriv ht hf x g =
      (ivpResidualFDerivX ht hf x g).coprod (ivpResidualFDerivG hf x g) := by rfl

@[simp, grind =]
theorem ivpResidualFDeriv_apply (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x δx : Sobolev.W1InfVec t₀ t_f ι) (g δg : ComponentSpace t₀ t_f ι κ 2) :
    ivpResidualFDeriv ht hf x g (δx, δg) =
      ivpResidualFDerivX ht hf x g δx + ivpResidualFDerivG hf x g δg := by rfl

theorem coeFn_fst_ivpResidualFDeriv (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x δx : Sobolev.W1InfVec t₀ t_f ι) (g δg : ComponentSpace t₀ t_f ι κ 2) :
    (ivpResidualFDeriv ht hf x g (δx, δg)).1 =ᵐ[volume.restrict (Ioo t₀ t_f)]
      fun t ↦ linearizedStateCLM f (Sobolev.vecValueLpL t₀ t_f ι x) g t
          (Sobolev.vecValueLpL t₀ t_f ι δx t) +
        linearizedCompCLM f (Sobolev.vecValueLpL t₀ t_f ι x) g t
          (δg.rep t (Sobolev.vecValueLpL t₀ t_f ι x t)) -
        Sobolev.vecDerivLpL t₀ t_f ι δx t := by
  change ((ivpResidualFDerivX ht hf x g δx).1 + (ivpResidualFDerivG hf x g δg).1)
    =ᵐ[volume.restrict (Ioo t₀ t_f)] _
  filter_upwards [Lp.coeFn_add (ivpResidualFDerivX ht hf x g δx).1
      (ivpResidualFDerivG hf x g δg).1,
    coeFn_fst_ivpResidualFDerivX ht hf x δx g,
    coeFn_fst_ivpResidualFDerivG hf x g δg] with t hadd hx hg
  rw [hadd, Pi.add_apply, hx, hg]; abel

theorem snd_ivpResidualFDeriv (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x δx : Sobolev.W1InfVec t₀ t_f ι) (g δg : ComponentSpace t₀ t_f ι κ 2) :
    (ivpResidualFDeriv ht hf x g (δx, δg)).2 = Sobolev.vecEvalLeftL ht ι δx := by simp

/-- **Global continuous Fréchet differentiability (`ContDiff ℝ 1`) of `ivpResidualOp`.** -/
theorem contDiff_one_ivpResidualOp (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) :
    ContDiff ℝ 1 (ivpResidualOp ht x₀ hf) := by
  let fstL := ContinuousLinearMap.fst ℝ (Sobolev.W1InfVec t₀ t_f ι) (ComponentSpace t₀ t_f ι κ 2)
  let embedL : (Sobolev.W1InfVec t₀ t_f ι × ComponentSpace t₀ t_f ι κ 2) →L[ℝ]
      StateLpTop t₀ t_f ι × ComponentSpace t₀ t_f ι κ 2 :=
    (Sobolev.vecValueLpL t₀ t_f ι).prodMap (ContinuousLinearMap.id ℝ _)
  exact (((contDiff_one_dynamicsSuperposition_two hf).comp embedL.contDiff).sub
    ((Sobolev.vecDerivLpL t₀ t_f ι).comp fstL).contDiff).prodMk
    (((Sobolev.vecEvalLeftL ht ι).comp fstL).contDiff.sub contDiff_const)

/-- **Pointwise Fréchet derivative of `ivpResidualOp`.** -/
theorem hasFDerivAt_ivpResidualOp (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : Sobolev.W1InfVec t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    HasFDerivAt (ivpResidualOp ht x₀ hf) (ivpResidualFDeriv ht hf x g) (x, g) := by
  let xLp := Sobolev.vecValueLpL t₀ t_f ι x
  let fstL := ContinuousLinearMap.fst ℝ (Sobolev.W1InfVec t₀ t_f ι) (ComponentSpace t₀ t_f ι κ 2)
  let embedL : (Sobolev.W1InfVec t₀ t_f ι × ComponentSpace t₀ t_f ι κ 2) →L[ℝ]
      StateLpTop t₀ t_f ι × ComponentSpace t₀ t_f ι κ 2 :=
    (Sobolev.vecValueLpL t₀ t_f ι).prodMap (ContinuousLinearMap.id ℝ _)
  let derivL := (Sobolev.vecDerivLpL t₀ t_f ι).comp fstL
  let evalL := (Sobolev.vecEvalLeftL ht ι).comp fstL
  have hF := (hasFDerivAt_dynamicsSuperposition_two hf xLp g).comp (x, g) embedL.hasFDerivAt
  refine ((hF.sub derivL.hasFDerivAt).prodMk (evalL.hasFDerivAt.sub_const x₀)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨δx, δg⟩ ↦ Prod.ext (Lp.ext ?_) (by simp [evalL, fstL]))
  filter_upwards [Lp.coeFn_sub
      (dynamicsSuperpositionFDeriv t₀ t_f (by decide) hf xLp g
        (Sobolev.vecValueLpL t₀ t_f ι δx, δg)) (Sobolev.vecDerivLpL t₀ t_f ι δx),
    coeFn_dynamicsSuperpositionFDeriv (by decide) hf xLp g (Sobolev.vecValueLpL t₀ t_f ι δx) δg,
    coeFn_fst_ivpResidualFDeriv ht hf x δx g δg] with t hsub hFD hpsi
  change (dynamicsSuperpositionFDeriv t₀ t_f (by decide) hf xLp g
      (Sobolev.vecValueLpL t₀ t_f ι δx, δg) - Sobolev.vecDerivLpL t₀ t_f ι δx) t =
    (ivpResidualFDeriv ht hf x g (δx, δg)).1 t
  rw [hsub, Pi.sub_apply, hFD, hpsi]

theorem hasFDerivAt_ivpResidualOp_fst (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : Sobolev.W1InfVec t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    HasFDerivAt (fun x' ↦ ivpResidualOp ht x₀ hf (x', g)) (ivpResidualFDerivX ht hf x g) x := by
  have hinl : HasFDerivAt (fun x' ↦ (x', g))
      (ContinuousLinearMap.inl ℝ (Sobolev.W1InfVec t₀ t_f ι) (ComponentSpace t₀ t_f ι κ 2)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const g x)
  refine ((hasFDerivAt_ivpResidualOp ht x₀ hf x g).comp x hinl).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun δx ↦ Prod.ext (by simp) (by simp)

theorem hasFDerivAt_ivpResidualOp_snd (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : Sobolev.W1InfVec t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    HasFDerivAt (fun g' ↦ ivpResidualOp ht x₀ hf (x, g')) (ivpResidualFDerivG hf x g) g := by
  have hinr : HasFDerivAt (fun g' ↦ (x, g'))
      (ContinuousLinearMap.inr ℝ (Sobolev.W1InfVec t₀ t_f ι) (ComponentSpace t₀ t_f ι κ 2)) g :=
    (hasFDerivAt_const x g).prodMk (hasFDerivAt_id g)
  refine ((hasFDerivAt_ivpResidualOp ht x₀ hf x g).comp g hinr).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun δg ↦ by simp

theorem fderiv_ivpResidualOp (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : Sobolev.W1InfVec t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    fderiv ℝ (ivpResidualOp ht x₀ hf) (x, g) = ivpResidualFDeriv ht hf x g :=
  (hasFDerivAt_ivpResidualOp ht x₀ hf x g).fderiv

theorem fderiv_ivpResidualOp_fst_eq (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : Sobolev.W1InfVec t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    fderiv ℝ (fun x' ↦ ivpResidualOp ht x₀ hf (x', g)) x = ivpResidualFDerivX ht hf x g :=
  (hasFDerivAt_ivpResidualOp_fst ht x₀ hf x g).fderiv

theorem fderiv_ivpResidualOp_snd_eq (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : Sobolev.W1InfVec t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    fderiv ℝ (fun g' ↦ ivpResidualOp ht x₀ hf (x, g')) g = ivpResidualFDerivG hf x g :=
  (hasFDerivAt_ivpResidualOp_snd ht x₀ hf x g).fderiv

end IVPResidualDifferentiability

/-! ### 3. Bijectivity and Banach isomorphism of $\boldsymbol{\psi}_{\mathbf{x}}$ -/

section IVPResidualBijection

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {t₀ t_f : ℝ}
  {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}

theorem bijective_ivpResidualFDerivX (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x : Sobolev.W1InfVec t₀ t_f ι) (g : ComponentSpace t₀ t_f ι κ 2) :
    Function.Bijective (ivpResidualFDerivX ht hf x g) :=
  Sobolev.bijective_forwardLinIVPL ht
    (aestronglyMeasurable_linearizedStateCLM (by decide) hf (Sobolev.vecValueLpL t₀ t_f ι x) g)
    (exists_ae_norm_linearizedStateCLM_le (by decide) hf (Sobolev.vecValueLpL t₀ t_f ι x) g)

/-- **Bijectivity of the state partial Fréchet derivative** $\boldsymbol{\psi}_{\mathbf{x}}$. -/
theorem bijective_fderiv_ivpResidualOp_fst (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : Sobolev.W1InfVec t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    Function.Bijective (fderiv ℝ (fun x' ↦ ivpResidualOp ht x₀ hf (x', g)) x) := by
  rw [fderiv_ivpResidualOp_fst_eq]; exact bijective_ivpResidualFDerivX ht hf x g

/-- Banach isomorphism `Sobolev.W1InfVec t₀ t_f ι ≃L[ℝ] (StateLpTop t₀ t_f ι × EuclideanSpace ℝ ι)`
induced by $\boldsymbol{\psi}_{\mathbf{x}}(\mathbf{x}, \mathbf{g})$. -/
noncomputable def ivpResidualFDerivXEquiv (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x : Sobolev.W1InfVec t₀ t_f ι) (g : ComponentSpace t₀ t_f ι κ 2) :
    Sobolev.W1InfVec t₀ t_f ι ≃L[ℝ] (StateLpTop t₀ t_f ι × EuclideanSpace ℝ ι) :=
  Sobolev.forwardLinIVPEquiv ht
    (aestronglyMeasurable_linearizedStateCLM (by decide) hf (Sobolev.vecValueLpL t₀ t_f ι x) g)
    (exists_ae_norm_linearizedStateCLM_le (by decide) hf (Sobolev.vecValueLpL t₀ t_f ι x) g)

theorem ivpResidualFDerivXEquiv_def (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x : Sobolev.W1InfVec t₀ t_f ι) (g : ComponentSpace t₀ t_f ι κ 2) :
    ivpResidualFDerivXEquiv ht hf x g = Sobolev.forwardLinIVPEquiv ht
      (aestronglyMeasurable_linearizedStateCLM (by decide) hf (Sobolev.vecValueLpL t₀ t_f ι x) g)
      (exists_ae_norm_linearizedStateCLM_le (by decide) hf
        (Sobolev.vecValueLpL t₀ t_f ι x) g) := by rfl

@[simp, grind =]
theorem ivpResidualFDerivXEquiv_apply (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x δx : Sobolev.W1InfVec t₀ t_f ι) (g : ComponentSpace t₀ t_f ι κ 2) :
    ivpResidualFDerivXEquiv ht hf x g δx = ivpResidualFDerivX ht hf x g δx := by rfl

@[simp]
theorem toContinuousLinearMap_ivpResidualFDerivXEquiv (ht : t₀ < t_f)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (x : Sobolev.W1InfVec t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    (ivpResidualFDerivXEquiv ht hf x g).toContinuousLinearMap = ivpResidualFDerivX ht hf x g :=
  Sobolev.toContinuousLinearMap_forwardLinIVPEquiv ht
    (aestronglyMeasurable_linearizedStateCLM (by decide) hf (Sobolev.vecValueLpL t₀ t_f ι x) g)
    (exists_ae_norm_linearizedStateCLM_le (by decide) hf (Sobolev.vecValueLpL t₀ t_f ι x) g)

end IVPResidualBijection

/-! ### 4. Banach-space Implicit Function Theorem in $(x, g)$ variable order -/

section BanachImplicitFunctionTheorem

/-- **Banach-Space Implicit Function Theorem** in `(x, g) ∈ X × G` argument order. -/
theorem banach_implicit_function_theorem
    {X G Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {D : Set (X × G)} {ψ : X × G → Z} {x_bar : X} {g_bar : G}
    (hD : IsOpen D) (hmem : (x_bar, g_bar) ∈ D) (hzero : ψ (x_bar, g_bar) = 0)
    (hC1 : ContDiffOn ℝ 1 ψ D)
    (hbij : Function.Bijective (fderiv ℝ (fun x ↦ ψ (x, g_bar)) x_bar)) :
    ∃ (N_x : Set X) (N_g : Set G) (sol : G → X),
      IsOpen N_x ∧ x_bar ∈ N_x ∧ IsOpen N_g ∧ g_bar ∈ N_g ∧ N_x ×ˢ N_g ⊆ D ∧
      ContDiffOn ℝ 1 sol N_g ∧ sol g_bar = x_bar ∧
      (∀ g ∈ N_g, sol g ∈ N_x ∧ ψ (sol g, g) = 0) ∧
      (∀ x ∈ N_x, ∀ g ∈ N_g, ψ (x, g) = 0 ↔ x = sol g) ∧
      (∀ sol' : G → X, (∀ g ∈ N_g, sol' g ∈ N_x ∧ ψ (sol' g, g) = 0) → Set.EqOn sol' sol N_g) ∧
      HasFDerivAt sol
        (-(ContinuousLinearEquiv.ofBijective (fderiv ℝ (fun x ↦ ψ (x, g_bar)) x_bar)
            (LinearMap.ker_eq_bot.2 hbij.1)
            (LinearMap.range_eq_top.2 hbij.2)).symm.toContinuousLinearMap ∘L
          fderiv ℝ (fun g ↦ ψ (x_bar, g)) g_bar) g_bar ∧
      fderiv ℝ sol g_bar =
        -(ContinuousLinearEquiv.ofBijective (fderiv ℝ (fun x ↦ ψ (x, g_bar)) x_bar)
            (LinearMap.ker_eq_bot.2 hbij.1)
            (LinearMap.range_eq_top.2 hbij.2)).symm.toContinuousLinearMap ∘L
          fderiv ℝ (fun g ↦ ψ (x_bar, g)) g_bar := by
  let swapCLE : (G × X) ≃L[ℝ] (X × G) := ContinuousLinearEquiv.prodComm ℝ G X
  let f : G × X → Z := ψ ∘ swapCLE
  let s : Set (G × X) := swapCLE ⁻¹' D
  let u : G × X := (g_bar, x_bar)
  have hs : IsOpen s := hD.preimage swapCLE.continuous
  have hn : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  have hf : ContDiffOn ℝ 1 f s := hC1.comp swapCLE.contDiff.contDiffOn (fun _ hp ↦ hp)
  have hfu : ContDiffAt ℝ 1 f u := hf.contDiffAt (hs.mem_nhds hmem)
  have hf_at : HasFDerivAt f (fderiv ℝ f u) (g_bar, x_bar) := (hfu.differentiableAt hn).hasFDerivAt
  have hinr_x : HasFDerivAt (fun x ↦ (g_bar, x)) (ContinuousLinearMap.inr ℝ G X) x_bar :=
    (hasFDerivAt_const g_bar x_bar).prodMk (hasFDerivAt_id x_bar)
  have hinl_g : HasFDerivAt (fun g ↦ (g, x_bar)) (ContinuousLinearMap.inl ℝ G X) g_bar :=
    (hasFDerivAt_id g_bar).prodMk (hasFDerivAt_const x_bar g_bar)
  have hf_inr : fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ G X =
      fderiv ℝ (fun x ↦ ψ (x, g_bar)) x_bar := (hf_at.comp x_bar hinr_x).fderiv.symm
  have hf_inl : fderiv ℝ f u ∘L ContinuousLinearMap.inl ℝ G X =
      fderiv ℝ (fun g ↦ ψ (x_bar, g)) g_bar := (hf_at.comp g_bar hinl_g).fderiv.symm
  let ψxEquiv : X ≃L[ℝ] Z := ContinuousLinearEquiv.ofBijective
    (fderiv ℝ (fun x ↦ ψ (x, g_bar)) x_bar)
    (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
  have hψx_coe : (ψxEquiv : X →L[ℝ] Z) = fderiv ℝ (fun x ↦ ψ (x, g_bar)) x_bar :=
    ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hi : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ G X).IsInvertible :=
    ⟨ψxEquiv, hψx_coe.trans hf_inr.symm⟩
  let sol : G → X := hfu.implicitFunction hn hi
  obtain ⟨U₀, hU₀_open, hgU₀, hsol_C1_U₀⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hf hs hmem hn hi
  have hsol_self : sol g_bar = x_bar := hfu.implicitFunction_apply_self hn hi
  obtain ⟨V_g, N_x, hVg_open, hgVg, hNx_open, hxNx, hprod_sub⟩ := mem_nhds_prod_iff'.mp
    (Filter.inter_mem (hs.mem_nhds hmem) (hfu.eventually_apply_eq_iff_implicitFunction hn hi))
  let N_g : Set G := (U₀ ∩ sol ⁻¹' N_x) ∩ V_g
  have hNg_open : IsOpen N_g :=
    (hsol_C1_U₀.continuousOn.isOpen_inter_preimage hU₀_open hNx_open).inter hVg_open
  have hgNg : g_bar ∈ N_g := ⟨⟨hgU₀, by rw [mem_preimage, hsol_self]; exact hxNx⟩, hgVg⟩
  have hND : N_x ×ˢ N_g ⊆ D := fun ⟨x, g⟩ ⟨hx, hg⟩ ↦ (hprod_sub (mk_mem_prod hg.2 hx)).1
  have hsol_C1 : ContDiffOn ℝ 1 sol N_g :=
    hsol_C1_U₀.mono (inter_subset_left.trans inter_subset_left)
  have hiff : ∀ x ∈ N_x, ∀ g ∈ N_g, ψ (x, g) = 0 ↔ x = sol g := fun x hx g hg ↦ by
    have hmem_sub := (hprod_sub (mk_mem_prod hg.2 hx)).2
    change ψ (x, g) = ψ (x_bar, g_bar) ↔ sol g = x at hmem_sub
    rw [hzero] at hmem_sub; exact hmem_sub.trans eq_comm
  have hinv_eq : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ G X).inverse =
      ψxEquiv.symm.toContinuousLinearMap := by
    rw [hf_inr, ← hψx_coe, ContinuousLinearMap.inverse_equiv]
  have hsol_fderiv : HasFDerivAt sol
      (-ψxEquiv.symm.toContinuousLinearMap ∘L fderiv ℝ (fun g ↦ ψ (x_bar, g)) g_bar) g_bar := by
    simpa only [hinv_eq, hf_inl] using (hfu.hasStrictFDerivAt_implicitFunction hn hi).hasFDerivAt
  exact ⟨N_x, N_g, sol, hNx_open, hxNx, hNg_open, hgNg, hND, hsol_C1, hsol_self,
    fun g hg ↦ ⟨hg.1.2, (hiff (sol g) hg.1.2 g hg).mpr rfl⟩, hiff,
    fun sol' hsol' g hg ↦ (hiff (sol' g) (hsol' g hg).1 g hg).mp (hsol' g hg).2,
    hsol_fderiv, hsol_fderiv.fderiv⟩

end BanachImplicitFunctionTheorem

/-! ### 5. Linearized state sensitivity IVP and local/global $C^1$ ODE solution sensitivity -/

section StateSensitivity

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {t₀ t_f : ℝ}
  {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}

/-- Linearized state sensitivity initial value problem predicate on `(t₀, t_f)`:
`δx'(t) = Ā(t) δx(t) + B̄(t) δg(t, x̄(t))` a.e. on `Ioo t₀ t_f` with `vecEvalLeftL ht ι δx = 0`. -/
def IsStateSensitivitySol (ht : t₀ < t_f)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) {k : ℕ}
    (x_bar : Sobolev.W1InfVec t₀ t_f ι) (g_bar δg : ComponentSpace t₀ t_f ι κ k)
    (δx : Sobolev.W1InfVec t₀ t_f ι) : Prop :=
  (Sobolev.vecDerivLpL t₀ t_f ι δx : ℝ → EuclideanSpace ℝ ι) =ᵐ[volume.restrict (Ioo t₀ t_f)]
    (fun t ↦ linearizedStateCLM f (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar t
        (Sobolev.vecValueLpL t₀ t_f ι δx t) +
      linearizedCompCLM f (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar t
        (δg.rep t (Sobolev.vecValueLpL t₀ t_f ι x_bar t))) ∧
  Sobolev.vecEvalLeftL ht ι δx = 0

theorem isStateSensitivitySol_def (ht : t₀ < t_f)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) {k : ℕ}
    (x_bar : Sobolev.W1InfVec t₀ t_f ι) (g_bar δg : ComponentSpace t₀ t_f ι κ k)
    (δx : Sobolev.W1InfVec t₀ t_f ι) :
    IsStateSensitivitySol ht f x_bar g_bar δg δx =
      ((Sobolev.vecDerivLpL t₀ t_f ι δx : ℝ → EuclideanSpace ℝ ι) =ᵐ[volume.restrict (Ioo t₀ t_f)]
        (fun t ↦ linearizedStateCLM f (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar t
            (Sobolev.vecValueLpL t₀ t_f ι δx t) +
          linearizedCompCLM f (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar t
            (δg.rep t (Sobolev.vecValueLpL t₀ t_f ι x_bar t))) ∧
        Sobolev.vecEvalLeftL ht ι δx = 0) := by rfl

@[simp, grind =]
theorem isStateSensitivitySol_iff {ht : t₀ < t_f} {k : ℕ} {x_bar : Sobolev.W1InfVec t₀ t_f ι}
    {g_bar δg : ComponentSpace t₀ t_f ι κ k} {δx : Sobolev.W1InfVec t₀ t_f ι} :
    IsStateSensitivitySol ht f x_bar g_bar δg δx ↔
      (Sobolev.vecDerivLpL t₀ t_f ι δx : ℝ → EuclideanSpace ℝ ι) =ᵐ[volume.restrict (Ioo t₀ t_f)]
        (fun t ↦ linearizedStateCLM f (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar t
            (Sobolev.vecValueLpL t₀ t_f ι δx t) +
          linearizedCompCLM f (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar t
            (δg.rep t (Sobolev.vecValueLpL t₀ t_f ι x_bar t))) ∧
        Sobolev.vecEvalLeftL ht ι δx = 0 := by rfl

theorem IsStateSensitivitySol.vecDerivLpL_ae_eq {ht : t₀ < t_f} {k : ℕ}
    {x_bar : Sobolev.W1InfVec t₀ t_f ι} {g_bar δg : ComponentSpace t₀ t_f ι κ k}
    {δx : Sobolev.W1InfVec t₀ t_f ι} (h : IsStateSensitivitySol ht f x_bar g_bar δg δx) :
    (Sobolev.vecDerivLpL t₀ t_f ι δx : ℝ → EuclideanSpace ℝ ι) =ᵐ[volume.restrict (Ioo t₀ t_f)]
      fun t ↦ linearizedStateCLM f (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar t
          (Sobolev.vecValueLpL t₀ t_f ι δx t) +
        linearizedCompCLM f (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar t
          (δg.rep t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)) := by exact h.1

theorem IsStateSensitivitySol.vecEvalLeftL_eq {ht : t₀ < t_f} {k : ℕ}
    {x_bar : Sobolev.W1InfVec t₀ t_f ι} {g_bar δg : ComponentSpace t₀ t_f ι κ k}
    {δx : Sobolev.W1InfVec t₀ t_f ι} (h : IsStateSensitivitySol ht f x_bar g_bar δg δx) :
    Sobolev.vecEvalLeftL ht ι δx = 0 := by exact h.2

/-- Continuous linear state sensitivity operator `-ψ_x(x_bar, g_bar)⁻¹ ∘L ψ_g(x_bar, g_bar)`. -/
noncomputable def stateSensitivityOp (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x_bar : Sobolev.W1InfVec t₀ t_f ι) (g_bar : ComponentSpace t₀ t_f ι κ 2) :
    ComponentSpace t₀ t_f ι κ 2 →L[ℝ] Sobolev.W1InfVec t₀ t_f ι :=
  -(ivpResidualFDerivXEquiv ht hf x_bar g_bar).symm.toContinuousLinearMap ∘L
    ivpResidualFDerivG hf x_bar g_bar

theorem stateSensitivityOp_def (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x_bar : Sobolev.W1InfVec t₀ t_f ι) (g_bar : ComponentSpace t₀ t_f ι κ 2) :
    stateSensitivityOp ht hf x_bar g_bar =
      -(ivpResidualFDerivXEquiv ht hf x_bar g_bar).symm.toContinuousLinearMap ∘L
        ivpResidualFDerivG hf x_bar g_bar := by rfl

@[simp, grind =]
theorem stateSensitivityOp_apply (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x_bar : Sobolev.W1InfVec t₀ t_f ι) (g_bar δg : ComponentSpace t₀ t_f ι κ 2) :
    stateSensitivityOp ht hf x_bar g_bar δg =
      -(ivpResidualFDerivXEquiv ht hf x_bar g_bar).symm
        (ivpResidualFDerivG hf x_bar g_bar δg) := by rfl

theorem eq_stateSensitivityOp_iff_isStateSensitivitySol (ht : t₀ < t_f)
    (hf : HasDynamicsC1Assumptions t₀ t_f f)
    {x_bar δx : Sobolev.W1InfVec t₀ t_f ι} {g_bar δg : ComponentSpace t₀ t_f ι κ 2} :
    δx = stateSensitivityOp ht hf x_bar g_bar δg ↔
      IsStateSensitivitySol ht f x_bar g_bar δg δx := by
  rw [stateSensitivityOp_apply, ivpResidualFDerivG_apply, ivpResidualFDerivXEquiv_def,
    Sobolev.eq_neg_forwardLinIVPEquiv_symm_zero_iff, isStateSensitivitySol_iff]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, coeFn_fst_ivpResidualFDerivG hf x_bar g_bar δg] with t ht hB
    rw [ivpResidualFDerivG_apply] at hB; rw [ht, hB]
  · filter_upwards [h, coeFn_fst_ivpResidualFDerivG hf x_bar g_bar δg] with t ht hB
    rw [ivpResidualFDerivG_apply] at hB; rw [ht, ← hB]

theorem isStateSensitivitySol_stateSensitivityOp (ht : t₀ < t_f)
    (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x_bar : Sobolev.W1InfVec t₀ t_f ι) (g_bar δg : ComponentSpace t₀ t_f ι κ 2) :
    IsStateSensitivitySol ht f x_bar g_bar δg (stateSensitivityOp ht hf x_bar g_bar δg) :=
  (eq_stateSensitivityOp_iff_isStateSensitivitySol ht hf).mp rfl

theorem vecEvalLeftL_stateSensitivityOp (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (x_bar : Sobolev.W1InfVec t₀ t_f ι) (g_bar δg : ComponentSpace t₀ t_f ι κ 2) :
    Sobolev.vecEvalLeftL ht ι (stateSensitivityOp ht hf x_bar g_bar δg) = 0 :=
  (isStateSensitivitySol_stateSensitivityOp ht hf x_bar g_bar δg).vecEvalLeftL_eq

/-- **Local ODE Solution Sensitivity Theorem via the Banach Implicit Function Theorem.** -/
theorem ode_solution_sensitivity_local (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f)
    {x_bar : Sobolev.W1InfVec t₀ t_f ι} {g_bar : ComponentSpace t₀ t_f ι κ 2}
    (hzero : ivpResidualOp ht x₀ hf (x_bar, g_bar) = 0) :
    ∃ (N_x : Set (Sobolev.W1InfVec t₀ t_f ι)) (N_g : Set (ComponentSpace t₀ t_f ι κ 2))
        (sol : ComponentSpace t₀ t_f ι κ 2 → Sobolev.W1InfVec t₀ t_f ι),
      IsOpen N_x ∧ x_bar ∈ N_x ∧ IsOpen N_g ∧ g_bar ∈ N_g ∧
      ContDiffOn ℝ 1 sol N_g ∧ sol g_bar = x_bar ∧
      (∀ g ∈ N_g, sol g ∈ N_x ∧ ivpResidualOp ht x₀ hf (sol g, g) = 0) ∧
      (∀ x ∈ N_x, ∀ g ∈ N_g, ivpResidualOp ht x₀ hf (x, g) = 0 ↔ x = sol g) ∧
      (∀ sol' : ComponentSpace t₀ t_f ι κ 2 → Sobolev.W1InfVec t₀ t_f ι,
        (∀ g ∈ N_g, sol' g ∈ N_x ∧ ivpResidualOp ht x₀ hf (sol' g, g) = 0) →
          Set.EqOn sol' sol N_g) ∧
      HasFDerivAt sol (stateSensitivityOp ht hf x_bar g_bar) g_bar ∧
      fderiv ℝ sol g_bar = stateSensitivityOp ht hf x_bar g_bar ∧
      (∀ δg : ComponentSpace t₀ t_f ι κ 2,
        IsStateSensitivitySol ht f x_bar g_bar δg (fderiv ℝ sol g_bar δg)) := by
  have hbij := bijective_fderiv_ivpResidualOp_fst ht x₀ hf x_bar g_bar
  obtain ⟨N_x, N_g, sol, hNx, hxNx, hNg, hgNg, -, hC1, hself, hmem0, hiff, huniq, hfd, _⟩ :=
    banach_implicit_function_theorem isOpen_univ (mem_univ (x_bar, g_bar)) hzero
      (contDiff_one_ivpResidualOp ht x₀ hf).contDiffOn hbij
  have hsymm_eq :
      (ContinuousLinearEquiv.ofBijective
          (fderiv ℝ (fun x ↦ ivpResidualOp ht x₀ hf (x, g_bar)) x_bar)
          (LinearMap.ker_eq_bot.2 hbij.1)
          (LinearMap.range_eq_top.2 hbij.2)).symm.toContinuousLinearMap =
        (ivpResidualFDerivXEquiv ht hf x_bar g_bar).symm.toContinuousLinearMap := by
    have h1 : (ContinuousLinearEquiv.ofBijective
          (fderiv ℝ (fun x ↦ ivpResidualOp ht x₀ hf (x, g_bar)) x_bar)
          (LinearMap.ker_eq_bot.2 hbij.1)
          (LinearMap.range_eq_top.2 hbij.2)).symm.toContinuousLinearMap =
        (fderiv ℝ (fun x ↦ ivpResidualOp ht x₀ hf (x, g_bar)) x_bar).inverse := by
      rw [← ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.ofBijective _
        (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)),
        ContinuousLinearEquiv.coe_ofBijective]
    rw [h1, fderiv_ivpResidualOp_fst_eq, ← toContinuousLinearMap_ivpResidualFDerivXEquiv,
      ContinuousLinearMap.inverse_equiv]
  have hfd_op : HasFDerivAt sol (stateSensitivityOp ht hf x_bar g_bar) g_bar := by
    simpa only [hsymm_eq, fderiv_ivpResidualOp_snd_eq, stateSensitivityOp_def] using hfd
  refine ⟨N_x, N_g, sol, hNx, hxNx, hNg, hgNg, hC1, hself, hmem0, hiff, huniq,
    hfd_op, hfd_op.fderiv, fun δg ↦ ?_⟩
  rw [hfd_op.fderiv]; exact isStateSensitivitySol_stateSensitivityOp ht hf x_bar g_bar δg

/-- **Global pointwise Fréchet differentiability of `componentW1InfSol`.** -/
theorem hasFDerivAt_componentW1InfSol (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (g_bar : ComponentSpace t₀ t_f ι κ 2) :
    HasFDerivAt (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2))
      (stateSensitivityOp ht hf
        (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar) g_bar) g_bar := by
  obtain ⟨_, N_g, sol, -, -, hNg_open, hgNg, -, -, hmem0, -, -, hfd, -, -⟩ :=
    ode_solution_sensitivity_local ht x₀ hf (ivpResidualOp_componentW1InfSol ht x₀ hf g_bar)
  exact hfd.congr_of_eventuallyEq (Filter.eventually_of_mem (hNg_open.mem_nhds hgNg) fun g hg ↦
    ((eq_componentW1InfSol_iff_ivpResidualOp_eq_zero ht x₀ hf).mpr (hmem0 g hg).2).symm)

/-- **Global continuous Fréchet differentiability (`ContDiff ℝ 1`) of `componentW1InfSol`.** -/
theorem contDiff_one_componentW1InfSol (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) :
    ContDiff ℝ 1 (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)) := by
  refine contDiff_iff_contDiffAt.mpr fun g_bar ↦ ?_
  obtain ⟨_, N_g, sol, -, -, hNg_open, hgNg, hC1, -, hmem0, -, -, -, -, -⟩ :=
    ode_solution_sensitivity_local ht x₀ hf (ivpResidualOp_componentW1InfSol ht x₀ hf g_bar)
  exact (hC1.contDiffAt (hNg_open.mem_nhds hgNg)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hNg_open.mem_nhds hgNg) fun g hg ↦
      ((eq_componentW1InfSol_iff_ivpResidualOp_eq_zero ht x₀ hf).mpr (hmem0 g hg).2).symm)

theorem differentiable_componentW1InfSol (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) :
    Differentiable ℝ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)) :=
  (contDiff_one_componentW1InfSol ht x₀ hf).differentiable one_ne_zero

theorem fderiv_componentW1InfSol (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (g_bar : ComponentSpace t₀ t_f ι κ 2) :
    fderiv ℝ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)) g_bar =
      stateSensitivityOp ht hf
        (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar) g_bar :=
  (hasFDerivAt_componentW1InfSol ht x₀ hf g_bar).fderiv

theorem isStateSensitivitySol_fderiv_componentW1InfSol (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (g_bar δg : ComponentSpace t₀ t_f ι κ 2) :
    IsStateSensitivitySol ht f
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar) g_bar δg
      (fderiv ℝ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)) g_bar δg) := by
  rw [fderiv_componentW1InfSol]; exact isStateSensitivitySol_stateSensitivityOp ht hf _ g_bar δg

end StateSensitivity

/-! ### 6. Concrete non-vacuity witness on `Fin 2` over `(0, 1)` -/

section Witnesses

local instance instIsFiniteMeasureSolSensUnitIoo :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-- Concrete `[Nontrivial]` sensitivity witness on `Fin 2` over `(0, 1)` via `embedPassDynamics`:
`componentW1InfSol` is `ContDiff ℝ 1`, its Fréchet derivative at a non-zero component `g_bar` has
terminal value `![1, 0]` and is strictly non-zero, and `IsStateSensitivitySol` is non-trivial. -/
theorem fderiv_ne_zero_componentW1InfSol_witness :
    let ht : (0 : ℝ) < 1 := by norm_num
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let hf := hasDynamicsC1Assumptions_embedPassDynamics
    ContDiff ℝ 1 (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)) ∧
      ∃ (g_bar δg : ComponentSpace 0 1 (Fin 2) (Fin 1) 2),
        g_bar ≠ 0 ∧
        Sobolev.vecEvalRightL ht (Fin 2)
          (fderiv ℝ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)) g_bar δg) =
            WithLp.toLp 2 ![1, 0] ∧
        fderiv ℝ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)) g_bar δg ≠ 0 ∧
        ∃ δx_bad : Sobolev.W1InfVec 0 1 (Fin 2),
          ¬ IsStateSensitivitySol ht embedPassDynamics
              (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar)
              g_bar δg δx_bad := by
  intro ht x₀ hf; refine ⟨contDiff_one_componentW1InfSol ht x₀ hf, ?_⟩
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  let u₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let hpre_u₁ := MeasureTheory.isPreCaratheodoryCk_const (E := EuclideanSpace ℝ (Fin 2)) μ₀ 2 u₁
  let g_bar : ComponentSpace 0 1 (Fin 2) (Fin 1) 2 :=
    MeasureTheory.CaratheodoryCk.mkOfPre (fun _ _ ↦ u₁) hpre_u₁
  have hg_ne : g_bar ≠ 0 := by
    rw [ne_eq, MeasureTheory.CaratheodoryCk.mkOfPre_eq_zero_iff]; intro hae
    have hne : (ae μ₀).NeBot := ae_neBot.mpr fun h0 ↦ by
      have hm : μ₀ univ = 0 := by simp [h0]
      rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hm
      exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 - 0)).ne' hm
    have hu0 : u₁ 0 = 0 := congrArg (fun v ↦ v 0) (hae.exists.choose_spec 0)
    simp [u₁] at hu0
  let x_bar := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar
  let linCurve : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 0]
  have hpic : ∀ t ∈ Icc (0 : ℝ) 1, linCurve t = 0 + ∫ _ in (0 : ℝ)..t, e₀ := fun t _ ↦ by
    rw [zero_add, intervalIntegral.integral_const, sub_zero]
    exact PiLp.ext fun i ↦ by fin_cases i <;> simp [linCurve, e₀]
  obtain ⟨δx_lin, hrep_lin, _, hgrad_lin, -⟩ :=
    Sobolev.exists_w1InfVec_of_picard ht (memLp_top_const e₀) hpic
  have hsol_lin : IsStateSensitivitySol ht embedPassDynamics x_bar g_bar g_bar δx_lin := by
    refine ⟨?_, ?_⟩
    · filter_upwards [hgrad_lin, MeasureTheory.CaratheodoryCk.rep_mkOfPre_ae _ hpre_u₁]
        with t hgr hg_rep
      let xt := Sobolev.vecValueLpL 0 1 (Fin 2) x_bar t
      have hfx : fderiv ℝ (fun u ↦ embedPassDynamics t u (g_bar.rep t xt)) xt = 0 :=
        (hasFDerivAt_const (𝕜 := ℝ) _ _).fderiv
      have hfy : fderiv ℝ (fun v ↦ embedPassDynamics t xt v) (g_bar.rep t xt) =
          embedFin1ToFin2CLM := embedFin1ToFin2CLM.hasFDerivAt.fderiv
      have hg_fderiv : fderiv ℝ (g_bar.rep t) xt = 0 := by
        rw [show g_bar.rep t = fun _ ↦ u₁ from funext hg_rep]
        exact (hasFDerivAt_const (𝕜 := ℝ) u₁ _).fderiv
      rw [hgr, linearizedStateCLM_apply, linearizedCompCLM_apply, hfx, hfy, hg_fderiv,
        zero_apply, zero_apply, map_zero, add_zero, zero_add, hg_rep, embedFin1ToFin2CLM_def]
      exact PiLp.ext fun i ↦ by fin_cases i <;> simp [e₀, u₁]
    · rw [Sobolev.vecEvalLeftL_apply, hrep_lin ⟨0, left_mem_Icc.mpr ht.le⟩]
      exact PiLp.ext fun i ↦ by fin_cases i <;> simp [linCurve]
  have hfd_eq : fderiv ℝ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2))
      g_bar g_bar = δx_lin := by
    rw [fderiv_componentW1InfSol]
    exact ((eq_stateSensitivityOp_iff_isStateSensitivitySol ht hf).mpr hsol_lin).symm
  have hright : Sobolev.vecEvalRightL ht (Fin 2) δx_lin = e₀ := by
    rw [Sobolev.vecEvalRightL_apply, hrep_lin ⟨1, right_mem_Icc.mpr ht.le⟩]
  have hne_zero : δx_lin ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hright
    have h01 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = e₀ 0 := congrArg (fun v ↦ v 0) hright
    simp [e₀] at h01
  refine ⟨g_bar, g_bar, hg_ne, hfd_eq ▸ hright, hfd_eq ▸ hne_zero, 0, fun h0sol ↦ ?_⟩
  exact hne_zero (((eq_stateSensitivityOp_iff_isStateSensitivitySol ht hf).mpr hsol_lin).trans
    ((eq_stateSensitivityOp_iff_isStateSensitivitySol ht hf).mpr h0sol).symm)

end Witnesses

end Papers.arxiv_2411_09655
