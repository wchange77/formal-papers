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

public import Papers.arxiv_2411_09655.SolutionSensitivity

/-!
# Fréchet Differentiability of a Quantity of Interest and Adjoint Sensitivity

This module formalizes coupled and reduced Bolza quantities of interest $q(\mathbf{x}, \mathbf{g})
:= \varphi(\mathbf{x}(t_f)) + \int_{t_0}^{t_f} l(t, \mathbf{x}(t), \mathbf{g}(t,
\mathbf{x}(t)))\,dt$ and $\widetilde{q}(\mathbf{g}) := q(\mathbf{x}(\cdot; \mathbf{g}),
\mathbf{g})$ on $W^{1,\infty}((t_0, t_f); \mathbb{R}^\iota) \times \mathcal{G}^2((t_0, t_f);
\mathbb{R}^\iota, \mathbb{R}^\kappa)$, proves their continuous Fréchet differentiability and
Euclidean gradient-integral derivative formulas, establishes global $W^{1,\infty}$ well-posedness
of the backward linear adjoint terminal value problem, and derives the adjoint integral formula for
$\widetilde{q}_{\mathbf{g}}(\overline{\mathbf{g}})\,\delta\mathbf{g}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_09655.gradPhi`, `Papers.arxiv_2411_09655.qoiFunctional`,
  `Papers.arxiv_2411_09655.qoiFunctional_eq_add_intervalIntegral`,
  `Papers.arxiv_2411_09655.reducedQoI`: terminal gradient $\nabla_x \varphi$ and coupled /
  reduced quantities of interest $q, \widetilde{q}$.
* `Papers.arxiv_2411_09655.qoiFDeriv`, `Papers.arxiv_2411_09655.contDiff_one_qoiFunctional`,
  `Papers.arxiv_2411_09655.fderiv_qoiFunctional_apply`,
  `Papers.arxiv_2411_09655.contDiff_one_reducedQoI`,
  `Papers.arxiv_2411_09655.fderiv_reducedQoI_apply`,
  `Papers.arxiv_2411_09655.fderiv_reducedQoI_apply_of_isStateSensitivitySol`: $C^1$ Fréchet
  differentiability and derivative formulas for $q$ and $\widetilde{q}$.
* `Papers.arxiv_2411_09655.IsQoIAdjointSol`, `Papers.arxiv_2411_09655.qoiAdjointSol`,
  `Papers.arxiv_2411_09655.existsUnique_isQoIAdjointSol`,
  `Papers.arxiv_2411_09655.qoiAdjointWeight`,
  `Papers.arxiv_2411_09655.memLp_top_qoiAdjointWeight`,
  `Papers.arxiv_2411_09655.integrableOn_Icc_qoiAdjointWeight`,
  `Papers.arxiv_2411_09655.fderiv_reducedQoI_eq_adjoint_integral_of_isQoIAdjointSol`,
  `Papers.arxiv_2411_09655.fderiv_reducedQoI_eq_adjoint_integral`: backward adjoint equation,
  $L^\infty$ adjoint sensitivity weight, and adjoint gradient integral representation.
* `Papers.arxiv_2411_09655.fderiv_ne_zero_reducedQoI_adjoint_witness`: concrete `[Nontrivial]`
  adjoint sensitivity witness on `Fin 2` and `Fin 1` over `(0, 1)`.

## Source correspondence

* `M172956.tex`:
  - `\label{sec:frechet-differentiability-adjoints}`,
    `\label{eq:sensitivity:QoI-xg}` (`M172956.tex:518–553`): `gradPhi`, `qoiFunctional`,
    `qoiFunctional_eq_add_intervalIntegral`, `reducedQoI`.
  - `\label{eq:l-Frechet_deriv}`,
    `\label{eq:q-Frechet_deriv}` (`M172956.tex:554–597`): `qoiFDeriv`,
    `contDiff_one_qoiFunctional`, `hasFDerivAt_qoiFunctional`, `fderiv_qoiFunctional`,
    `qoiFDeriv_apply_eq_add_intervalIntegral`, `fderiv_qoiFunctional_apply`,
    `contDiff_one_reducedQoI`, `hasFDerivAt_reducedQoI`, `fderiv_reducedQoI_apply`,
    `fderiv_reducedQoI_apply_of_isStateSensitivitySol`.
  - `\label{thm:qoi-sensitivity-g-dependent}`,
    `\label{eq:x-adjoint}` (`M172956.tex:601–627`): `IsQoIAdjointSol`, `qoiAdjointSol`,
    `isQoIAdjointSol_qoiAdjointSol`, `eq_qoiAdjointSol_iff_isQoIAdjointSol`,
    `existsUnique_isQoIAdjointSol`, `qoiAdjointWeight`, `memLp_top_qoiAdjointWeight`,
    `integrableOn_Icc_qoiAdjointWeight`, `terminal_inner_eq_adjoint_pairing`,
    `fderiv_reducedQoI_eq_adjoint_integral_of_isQoIAdjointSol`,
    `fderiv_reducedQoI_eq_adjoint_integral`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2411_09655

/-! ### 1. Terminal Euclidean gradient and coupled / reduced quantities of interest -/

section QoIFunctionals

/-- Euclidean gradient $\nabla_x \varphi(y) \in \mathbb{R}^\iota$ dual to `fderiv ℝ φ y`. -/
noncomputable def gradPhi {ι : Type*} [Fintype ι] (φ : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm (fderiv ℝ φ y)

theorem gradPhi_def {ι : Type*} [Fintype ι] (φ : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) :
    gradPhi φ y = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm (fderiv ℝ φ y) := by rfl

@[simp, grind =]
theorem inner_gradPhi_left {ι : Type*} [Fintype ι] (φ : EuclideanSpace ℝ ι → ℝ)
    (y δy : EuclideanSpace ℝ ι) :
    ⟪gradPhi φ y, δy⟫_ℝ = fderiv ℝ φ y δy := by exact InnerProductSpace.toDual_symm_apply

@[simp, grind =]
theorem inner_gradPhi_right {ι : Type*} [Fintype ι] (φ : EuclideanSpace ℝ ι → ℝ)
    (y δy : EuclideanSpace ℝ ι) :
    ⟪δy, gradPhi φ y⟫_ℝ = fderiv ℝ φ y δy := by rw [real_inner_comm, inner_gradPhi_left]

@[simp]
theorem norm_gradPhi {ι : Type*} [Fintype ι] (φ : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) :
    ‖gradPhi φ y‖ = ‖fderiv ℝ φ y‖ := by
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.norm_map _

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {t₀ t_f : ℝ}
  {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
  {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}

/-- Identically zero running-cost kernels satisfy `HasLagrangianC1Assumptions`. -/
theorem hasLagrangianC1Assumptions_zero :
    HasLagrangianC1Assumptions (ι := ι) (κ := κ) t₀ t_f (fun _ _ _ ↦ 0) := by
  simpa using hasLagrangianC1Assumptions_quadraticTracking (ι := ι) (κ := κ)
    (0 : EuclideanSpace ℝ ι →L[ℝ] ℝ) (memLp_top_const (0 : ℝ))

/-- Coupled Bolza quantity of interest `(x, g) ↦ φ(x(t_f)) + ∫_{t₀}^{t_f} L₂(x, g)(t) dt`. -/
noncomputable def qoiFunctional (ht : t₀ < t_f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    (φ : EuclideanSpace ℝ ι → ℝ) :
    Sobolev.W1InfVec t₀ t_f ι × ComponentSpace t₀ t_f ι κ 2 → ℝ :=
  fun p ↦ φ (Sobolev.vecEvalRightL ht ι p.1) +
    Sobolev.integralLpTopL ht (lagrangianSuperposition t₀ t_f 2 hl
      (Sobolev.vecValueLpL t₀ t_f ι p.1, p.2))

theorem qoiFunctional_def (ht : t₀ < t_f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    (φ : EuclideanSpace ℝ ι → ℝ) :
    qoiFunctional ht hl φ = fun p ↦ φ (Sobolev.vecEvalRightL ht ι p.1) +
      Sobolev.integralLpTopL ht (lagrangianSuperposition t₀ t_f 2 hl
        (Sobolev.vecValueLpL t₀ t_f ι p.1, p.2)) := by rfl

@[simp, grind =]
theorem qoiFunctional_apply (ht : t₀ < t_f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    (φ : EuclideanSpace ℝ ι → ℝ) (x : Sobolev.W1InfVec t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    qoiFunctional ht hl φ (x, g) = φ (Sobolev.vecEvalRightL ht ι x) +
      Sobolev.integralLpTopL ht (lagrangianSuperposition t₀ t_f 2 hl
        (Sobolev.vecValueLpL t₀ t_f ι x, g)) := by rfl

/-- Explicit interval-integral evaluation of `qoiFunctional ht hl φ (x, g)`. -/
theorem qoiFunctional_eq_add_intervalIntegral (ht : t₀ < t_f)
    (hl : HasLagrangianC1Assumptions t₀ t_f l) (φ : EuclideanSpace ℝ ι → ℝ)
    (x : Sobolev.W1InfVec t₀ t_f ι) (g : ComponentSpace t₀ t_f ι κ 2) :
    qoiFunctional ht hl φ (x, g) = φ (Sobolev.vecEvalRightL ht ι x) +
      ∫ t in t₀..t_f, l t (Sobolev.vecValueLpL t₀ t_f ι x t)
        (g.rep t (Sobolev.vecValueLpL t₀ t_f ι x t)) := by
  rw [qoiFunctional_apply, Sobolev.integralLpTopL_apply, intervalIntegral.integral_of_le ht.le,
    integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le ht.le,
    integral_Ioc_eq_integral_Ioo]
  exact congrArg (φ (Sobolev.vecEvalRightL ht ι x) + ·)
    (integral_congr_ae (coeFn_lagrangianSuperposition hl (Sobolev.vecValueLpL t₀ t_f ι x) g))

/-- Reduced quantity of interest `g ↦ q(x(·; g), g)` on `ComponentSpace t₀ t_f ι κ 2`. -/
noncomputable def reducedQoI (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    (φ : EuclideanSpace ℝ ι → ℝ) : ComponentSpace t₀ t_f ι κ 2 → ℝ :=
  fun g ↦ qoiFunctional ht hl φ
    (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g, g)

theorem reducedQoI_def (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    (φ : EuclideanSpace ℝ ι → ℝ) :
    reducedQoI ht x₀ hf hl φ = fun g ↦ qoiFunctional ht hl φ
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g, g) := by rfl

@[simp, grind =]
theorem reducedQoI_apply (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    (φ : EuclideanSpace ℝ ι → ℝ) (g : ComponentSpace t₀ t_f ι κ 2) :
    reducedQoI ht x₀ hf hl φ g = qoiFunctional ht hl φ
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g, g) := by rfl

end QoIFunctionals

/-! ### 2. Continuous Fréchet differentiability of coupled and reduced quantities of interest -/

section QoIDifferentiability

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {t₀ t_f : ℝ}
  {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
  {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}

/-- Bounded linear Fréchet derivative operator $q'(\mathbf{x}, \mathbf{g})$ of `qoiFunctional`. -/
noncomputable def qoiFDeriv (ht : t₀ < t_f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    (φ : EuclideanSpace ℝ ι → ℝ) (x : Sobolev.W1InfVec t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    (Sobolev.W1InfVec t₀ t_f ι × ComponentSpace t₀ t_f ι κ 2) →L[ℝ] ℝ :=
  let fstL := ContinuousLinearMap.fst ℝ (Sobolev.W1InfVec t₀ t_f ι) (ComponentSpace t₀ t_f ι κ 2)
  let embedL := (Sobolev.vecValueLpL t₀ t_f ι).prodMap
    (ContinuousLinearMap.id ℝ (ComponentSpace t₀ t_f ι κ 2))
  (fderiv ℝ φ (Sobolev.vecEvalRightL ht ι x)).comp ((Sobolev.vecEvalRightL ht ι).comp fstL) +
    (Sobolev.integralLpTopL ht).comp ((fderiv ℝ (lagrangianSuperposition t₀ t_f 2 hl)
      (Sobolev.vecValueLpL t₀ t_f ι x, g)).comp embedL)

theorem qoiFDeriv_def (ht : t₀ < t_f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    (φ : EuclideanSpace ℝ ι → ℝ) (x : Sobolev.W1InfVec t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    qoiFDeriv ht hl φ x g =
      (fderiv ℝ φ (Sobolev.vecEvalRightL ht ι x)).comp ((Sobolev.vecEvalRightL ht ι).comp
        (ContinuousLinearMap.fst ℝ (Sobolev.W1InfVec t₀ t_f ι) (ComponentSpace t₀ t_f ι κ 2))) +
      (Sobolev.integralLpTopL ht).comp ((fderiv ℝ (lagrangianSuperposition t₀ t_f 2 hl)
        (Sobolev.vecValueLpL t₀ t_f ι x, g)).comp ((Sobolev.vecValueLpL t₀ t_f ι).prodMap
          (ContinuousLinearMap.id ℝ (ComponentSpace t₀ t_f ι κ 2)))) := by rfl

@[simp, grind =]
theorem qoiFDeriv_apply (ht : t₀ < t_f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    (φ : EuclideanSpace ℝ ι → ℝ) (x δx : Sobolev.W1InfVec t₀ t_f ι)
    (g δg : ComponentSpace t₀ t_f ι κ 2) :
    qoiFDeriv ht hl φ x g (δx, δg) =
      fderiv ℝ φ (Sobolev.vecEvalRightL ht ι x) (Sobolev.vecEvalRightL ht ι δx) +
        Sobolev.integralLpTopL ht (fderiv ℝ (lagrangianSuperposition t₀ t_f 2 hl)
          (Sobolev.vecValueLpL t₀ t_f ι x, g) (Sobolev.vecValueLpL t₀ t_f ι δx, δg)) := by rfl

/-- **Global continuous Fréchet differentiability (`ContDiff ℝ 1`) of `qoiFunctional`.** -/
theorem contDiff_one_qoiFunctional (ht : t₀ < t_f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (qoiFunctional ht hl φ) := by
  let fstL := ContinuousLinearMap.fst ℝ (Sobolev.W1InfVec t₀ t_f ι) (ComponentSpace t₀ t_f ι κ 2)
  let embedL := (Sobolev.vecValueLpL t₀ t_f ι).prodMap
    (ContinuousLinearMap.id ℝ (ComponentSpace t₀ t_f ι κ 2))
  have hint_C1 : ContDiff ℝ 1 (fun p : StateLpTop t₀ t_f ι × ComponentSpace t₀ t_f ι κ 2 ↦
      Sobolev.integralLpTopL ht (lagrangianSuperposition t₀ t_f 2 hl p)) :=
    (Sobolev.integralLpTopL ht).contDiff.comp (contDiff_one_lagrangianSuperposition_two hl)
  exact (hφ.comp ((Sobolev.vecEvalRightL ht ι).comp fstL).contDiff).add
    (hint_C1.comp embedL.contDiff)

/-- **Pointwise Fréchet derivative of `qoiFunctional`.** -/
theorem hasFDerivAt_qoiFunctional (ht : t₀ < t_f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ 1 φ) (x : Sobolev.W1InfVec t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    HasFDerivAt (qoiFunctional ht hl φ) (qoiFDeriv ht hl φ x g) (x, g) := by
  let fstL := ContinuousLinearMap.fst ℝ (Sobolev.W1InfVec t₀ t_f ι) (ComponentSpace t₀ t_f ι κ 2)
  let embedL := (Sobolev.vecValueLpL t₀ t_f ι).prodMap
    (ContinuousLinearMap.id ℝ (ComponentSpace t₀ t_f ι κ 2))
  have hterm := ((hφ.differentiable one_ne_zero (Sobolev.vecEvalRightL ht ι x)).hasFDerivAt).comp
    (x, g) ((Sobolev.vecEvalRightL ht ι).comp fstL).hasFDerivAt
  have hL := (hasFDerivAt_lagrangianSuperposition_two hl
    (Sobolev.vecValueLpL t₀ t_f ι x) g).differentiableAt.hasFDerivAt
  exact hterm.add ((Sobolev.integralLpTopL ht).hasFDerivAt.comp (x, g)
    (hL.comp (x, g) embedL.hasFDerivAt))

theorem fderiv_qoiFunctional (ht : t₀ < t_f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ 1 φ) (x : Sobolev.W1InfVec t₀ t_f ι)
    (g : ComponentSpace t₀ t_f ι κ 2) :
    fderiv ℝ (qoiFunctional ht hl φ) (x, g) = qoiFDeriv ht hl φ x g :=
  (hasFDerivAt_qoiFunctional ht hl hφ x g).fderiv

/-- Explicit Euclidean gradient and interval-integral formula for `qoiFDeriv`. -/
theorem qoiFDeriv_apply_eq_add_intervalIntegral (ht : t₀ < t_f)
    (hl : HasLagrangianC1Assumptions t₀ t_f l) (φ : EuclideanSpace ℝ ι → ℝ)
    (x δx : Sobolev.W1InfVec t₀ t_f ι) (g δg : ComponentSpace t₀ t_f ι κ 2) :
    qoiFDeriv ht hl φ x g (δx, δg) =
      ⟪gradPhi φ (Sobolev.vecEvalRightL ht ι x), Sobolev.vecEvalRightL ht ι δx⟫_ℝ +
        ∫ t in t₀..t_f, (⟪gradX l t (Sobolev.vecValueLpL t₀ t_f ι x t)
              (g.rep t (Sobolev.vecValueLpL t₀ t_f ι x t)) +
            (fderiv ℝ (g.rep t) (Sobolev.vecValueLpL t₀ t_f ι x t)).adjoint
              (gradG l t (Sobolev.vecValueLpL t₀ t_f ι x t)
                (g.rep t (Sobolev.vecValueLpL t₀ t_f ι x t))),
            Sobolev.vecValueLpL t₀ t_f ι δx t⟫_ℝ +
          ⟪gradG l t (Sobolev.vecValueLpL t₀ t_f ι x t)
              (g.rep t (Sobolev.vecValueLpL t₀ t_f ι x t)),
            δg.rep t (Sobolev.vecValueLpL t₀ t_f ι x t)⟫_ℝ) := by
  rw [qoiFDeriv_apply, ← inner_gradPhi_left, Sobolev.integralLpTopL_apply,
    intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  exact congrArg (⟪gradPhi φ (Sobolev.vecEvalRightL ht ι x), Sobolev.vecEvalRightL ht ι δx⟫_ℝ + ·)
    (integral_congr_ae (fderiv_lagrangianSuperposition_two_ae hl
      (Sobolev.vecValueLpL t₀ t_f ι x) g (Sobolev.vecValueLpL t₀ t_f ι δx) δg))

/-- **Explicit Fréchet derivative formula for `qoiFunctional`.** -/
theorem fderiv_qoiFunctional_apply (ht : t₀ < t_f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ 1 φ) (x δx : Sobolev.W1InfVec t₀ t_f ι)
    (g δg : ComponentSpace t₀ t_f ι κ 2) :
    fderiv ℝ (qoiFunctional ht hl φ) (x, g) (δx, δg) =
      ⟪gradPhi φ (Sobolev.vecEvalRightL ht ι x), Sobolev.vecEvalRightL ht ι δx⟫_ℝ +
        ∫ t in t₀..t_f, (⟪gradX l t (Sobolev.vecValueLpL t₀ t_f ι x t)
              (g.rep t (Sobolev.vecValueLpL t₀ t_f ι x t)) +
            (fderiv ℝ (g.rep t) (Sobolev.vecValueLpL t₀ t_f ι x t)).adjoint
              (gradG l t (Sobolev.vecValueLpL t₀ t_f ι x t)
                (g.rep t (Sobolev.vecValueLpL t₀ t_f ι x t))),
            Sobolev.vecValueLpL t₀ t_f ι δx t⟫_ℝ +
          ⟪gradG l t (Sobolev.vecValueLpL t₀ t_f ι x t)
              (g.rep t (Sobolev.vecValueLpL t₀ t_f ι x t)),
            δg.rep t (Sobolev.vecValueLpL t₀ t_f ι x t)⟫_ℝ) := by
  rw [fderiv_qoiFunctional ht hl hφ x g, qoiFDeriv_apply_eq_add_intervalIntegral]

/-- **Global continuous Fréchet differentiability (`ContDiff ℝ 1`) of `reducedQoI`.** -/
theorem contDiff_one_reducedQoI (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (reducedQoI ht x₀ hf hl φ) :=
  (contDiff_one_qoiFunctional ht hl hφ).comp
    ((contDiff_one_componentW1InfSol ht x₀ hf).prodMk contDiff_id)

/-- **Pointwise Fréchet derivative of `reducedQoI` via the chain rule.** -/
theorem hasFDerivAt_reducedQoI (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ 1 φ) (g_bar : ComponentSpace t₀ t_f ι κ 2) :
    HasFDerivAt (reducedQoI ht x₀ hf hl φ)
      ((fderiv ℝ (qoiFunctional ht hl φ)
          (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar, g_bar)).comp
        ((fderiv ℝ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)) g_bar).prod
          (ContinuousLinearMap.id ℝ (ComponentSpace t₀ t_f ι κ 2)))) g_bar := by
  let sol := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)
  let pairMap : ComponentSpace t₀ t_f ι κ 2 →
      Sobolev.W1InfVec t₀ t_f ι × ComponentSpace t₀ t_f ι κ 2 := fun g ↦ (sol g, g)
  have hpair : HasFDerivAt pairMap
      ((fderiv ℝ sol g_bar).prod (ContinuousLinearMap.id ℝ (ComponentSpace t₀ t_f ι κ 2))) g_bar :=
    (differentiable_componentW1InfSol ht x₀ hf g_bar).hasFDerivAt.prodMk (hasFDerivAt_id g_bar)
  have hq : HasFDerivAt (qoiFunctional ht hl φ)
      (fderiv ℝ (qoiFunctional ht hl φ) (pairMap g_bar)) (pairMap g_bar) :=
    (hasFDerivAt_qoiFunctional ht hl hφ (sol g_bar) g_bar).differentiableAt.hasFDerivAt
  exact hq.comp g_bar hpair

/-- Chain-rule sensitivity formula for `fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_bar δg`. -/
theorem fderiv_reducedQoI_apply (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ 1 φ)
    (g_bar δg : ComponentSpace t₀ t_f ι κ 2) :
    fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_bar δg =
      fderiv ℝ (qoiFunctional ht hl φ)
        (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar, g_bar)
        (fderiv ℝ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)) g_bar δg,
          δg) := by
  rw [(hasFDerivAt_reducedQoI ht x₀ hf hl hφ g_bar).fderiv]; rfl

/-- Sensitivity characterization of `fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_bar δg` in terms of any
solution `δx` of `IsStateSensitivitySol`. -/
theorem fderiv_reducedQoI_apply_of_isStateSensitivitySol (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ 1 φ)
    {g_bar δg : ComponentSpace t₀ t_f ι κ 2} {δx : Sobolev.W1InfVec t₀ t_f ι}
    (hδx : IsStateSensitivitySol ht f
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar) g_bar δg δx) :
    fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_bar δg =
      fderiv ℝ (qoiFunctional ht hl φ)
        (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar, g_bar) (δx, δg) := by
  rw [fderiv_reducedQoI_apply ht x₀ hf hl hφ g_bar δg, fderiv_componentW1InfSol ht x₀ hf g_bar,
    ← (eq_stateSensitivityOp_iff_isStateSensitivitySol ht hf).mpr hδx]

end QoIDifferentiability

/-! ### 3. Backward adjoint terminal value problem and adjoint QoI gradient formula -/

section AdjointSensitivity

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {t₀ t_f : ℝ}
  {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
  {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}

/-- Backward linear adjoint terminal value problem predicate in $W^{1,\infty}((t_0, t_f);
\mathbb{R}^\iota)$: $-\overline{\lambda}'(t) = \overline{A}(t)^* \overline{\lambda}(t) + \nabla_x l
+ \overline{g}_x^* \nabla_g l$ a.e. on `Ioo t₀ t_f` with $\overline{\lambda}(t_f) = \nabla_x \varphi
(\overline{x}(t_f))$. -/
def IsQoIAdjointSol (ht : t₀ < t_f)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ) (φ : EuclideanSpace ℝ ι → ℝ) {k : ℕ}
    (x_bar : Sobolev.W1InfVec t₀ t_f ι) (g_bar : ComponentSpace t₀ t_f ι κ k)
    (lam : Sobolev.W1InfVec t₀ t_f ι) : Prop :=
  (-Sobolev.vecDerivLpL t₀ t_f ι lam =ᵐ[volume.restrict (Ioo t₀ t_f)]
    fun t ↦ (linearizedStateCLM f (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar t).adjoint
          (Sobolev.vecValueLpL t₀ t_f ι lam t) +
        gradX l t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)
          (g_bar.rep t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)) +
        (fderiv ℝ (g_bar.rep t) (Sobolev.vecValueLpL t₀ t_f ι x_bar t)).adjoint
          (gradG l t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)
            (g_bar.rep t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)))) ∧
  Sobolev.vecEvalRightL ht ι lam = gradPhi φ (Sobolev.vecEvalRightL ht ι x_bar)

theorem isQoIAdjointSol_def (ht : t₀ < t_f)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ) (φ : EuclideanSpace ℝ ι → ℝ) {k : ℕ}
    (x_bar : Sobolev.W1InfVec t₀ t_f ι) (g_bar : ComponentSpace t₀ t_f ι κ k)
    (lam : Sobolev.W1InfVec t₀ t_f ι) :
    IsQoIAdjointSol ht f l φ x_bar g_bar lam =
      ((-Sobolev.vecDerivLpL t₀ t_f ι lam =ᵐ[volume.restrict (Ioo t₀ t_f)]
        fun t ↦ (linearizedStateCLM f (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar t).adjoint
              (Sobolev.vecValueLpL t₀ t_f ι lam t) +
            gradX l t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)
              (g_bar.rep t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)) +
            (fderiv ℝ (g_bar.rep t) (Sobolev.vecValueLpL t₀ t_f ι x_bar t)).adjoint
              (gradG l t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)
                (g_bar.rep t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)))) ∧
      Sobolev.vecEvalRightL ht ι lam = gradPhi φ (Sobolev.vecEvalRightL ht ι x_bar)) := by rfl

@[simp, grind =]
theorem isQoIAdjointSol_iff {ht : t₀ < t_f} {φ : EuclideanSpace ℝ ι → ℝ} {k : ℕ}
    {x_bar : Sobolev.W1InfVec t₀ t_f ι} {g_bar : ComponentSpace t₀ t_f ι κ k}
    {lam : Sobolev.W1InfVec t₀ t_f ι} :
    IsQoIAdjointSol ht f l φ x_bar g_bar lam ↔
      (-Sobolev.vecDerivLpL t₀ t_f ι lam =ᵐ[volume.restrict (Ioo t₀ t_f)]
        fun t ↦ (linearizedStateCLM f (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar t).adjoint
              (Sobolev.vecValueLpL t₀ t_f ι lam t) +
            gradX l t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)
              (g_bar.rep t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)) +
            (fderiv ℝ (g_bar.rep t) (Sobolev.vecValueLpL t₀ t_f ι x_bar t)).adjoint
              (gradG l t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)
                (g_bar.rep t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)))) ∧
      Sobolev.vecEvalRightL ht ι lam = gradPhi φ (Sobolev.vecEvalRightL ht ι x_bar) := by rfl

/-- Canonical $W^{1,\infty}$ solution $\overline{\boldsymbol{\lambda}}$ of the backward adjoint
terminal value problem along `(x_bar, g_bar)`. -/
noncomputable def qoiAdjointSol (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (hl : HasLagrangianC1Assumptions t₀ t_f l) (φ : EuclideanSpace ℝ ι → ℝ)
    (x_bar : Sobolev.W1InfVec t₀ t_f ι) (g_bar : ComponentSpace t₀ t_f ι κ 2) :
    Sobolev.W1InfVec t₀ t_f ι :=
  Sobolev.backwardAdjointSol ht
    (aestronglyMeasurable_linearizedStateCLM (by decide) hf (Sobolev.vecValueLpL t₀ t_f ι x_bar)
      g_bar)
    (exists_ae_norm_linearizedStateCLM_le (by decide) hf (Sobolev.vecValueLpL t₀ t_f ι x_bar)
      g_bar)
    ((memLp_gradX_add_adjoint_gradG_comp (by decide) hl (Sobolev.vecValueLpL t₀ t_f ι x_bar)
        g_bar).toLp _)
    (gradPhi φ (Sobolev.vecEvalRightL ht ι x_bar))

theorem qoiAdjointSol_def (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (hl : HasLagrangianC1Assumptions t₀ t_f l) (φ : EuclideanSpace ℝ ι → ℝ)
    (x_bar : Sobolev.W1InfVec t₀ t_f ι) (g_bar : ComponentSpace t₀ t_f ι κ 2) :
    qoiAdjointSol ht hf hl φ x_bar g_bar =
      Sobolev.backwardAdjointSol ht
        (aestronglyMeasurable_linearizedStateCLM (by decide) hf
          (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar)
        (exists_ae_norm_linearizedStateCLM_le (by decide) hf
          (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar)
        ((memLp_gradX_add_adjoint_gradG_comp (by decide) hl
            (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar).toLp _)
        (gradPhi φ (Sobolev.vecEvalRightL ht ι x_bar)) := by rfl

/-- Characterization of `qoiAdjointSol` as the unique solution of `IsQoIAdjointSol`. -/
theorem eq_qoiAdjointSol_iff_isQoIAdjointSol (ht : t₀ < t_f)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    (φ : EuclideanSpace ℝ ι → ℝ) {x_bar lam : Sobolev.W1InfVec t₀ t_f ι}
    {g_bar : ComponentSpace t₀ t_f ι κ 2} :
    lam = qoiAdjointSol ht hf hl φ x_bar g_bar ↔ IsQoIAdjointSol ht f l φ x_bar g_bar lam := by
  let hq_mem := memLp_gradX_add_adjoint_gradG_comp (by decide) hl
    (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar
  rw [qoiAdjointSol_def, Sobolev.eq_backwardAdjointSol_iff, isQoIAdjointSol_iff]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    (filter_upwards [h, hq_mem.coeFn_toLp] with t ht_eq hq; rw [ht_eq, hq]; abel)

theorem isQoIAdjointSol_qoiAdjointSol (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (hl : HasLagrangianC1Assumptions t₀ t_f l) (φ : EuclideanSpace ℝ ι → ℝ)
    (x_bar : Sobolev.W1InfVec t₀ t_f ι) (g_bar : ComponentSpace t₀ t_f ι κ 2) :
    IsQoIAdjointSol ht f l φ x_bar g_bar (qoiAdjointSol ht hf hl φ x_bar g_bar) :=
  (eq_qoiAdjointSol_iff_isQoIAdjointSol ht hf hl φ).mp rfl

@[grind =]
theorem vecEvalRightL_qoiAdjointSol (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (hl : HasLagrangianC1Assumptions t₀ t_f l) (φ : EuclideanSpace ℝ ι → ℝ)
    (x_bar : Sobolev.W1InfVec t₀ t_f ι) (g_bar : ComponentSpace t₀ t_f ι κ 2) :
    Sobolev.vecEvalRightL ht ι (qoiAdjointSol ht hf hl φ x_bar g_bar) =
      gradPhi φ (Sobolev.vecEvalRightL ht ι x_bar) :=
  (isQoIAdjointSol_iff.mp (isQoIAdjointSol_qoiAdjointSol ht hf hl φ x_bar g_bar)).2

/-- **Global existence and uniqueness of the backward QoI adjoint equation in $W^{1,\infty}$.** -/
theorem existsUnique_isQoIAdjointSol (ht : t₀ < t_f) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (hl : HasLagrangianC1Assumptions t₀ t_f l) (φ : EuclideanSpace ℝ ι → ℝ)
    (x_bar : Sobolev.W1InfVec t₀ t_f ι) (g_bar : ComponentSpace t₀ t_f ι κ 2) :
    ∃! lam : Sobolev.W1InfVec t₀ t_f ι, IsQoIAdjointSol ht f l φ x_bar g_bar lam :=
  ⟨qoiAdjointSol ht hf hl φ x_bar g_bar, isQoIAdjointSol_qoiAdjointSol ht hf hl φ x_bar g_bar,
    fun _ hlam ↦ (eq_qoiAdjointSol_iff_isQoIAdjointSol ht hf hl φ).mpr hlam⟩

/-- Pointwise adjoint sensitivity weight $\overline{\mathbf{B}}(t)^* \overline{\boldsymbol{\lambda}}
(t) + \nabla_g l(t, \overline{\mathbf{x}}(t), \overline{\mathbf{g}}(t, \overline{\mathbf{x}}(t)))$
in `EuclideanSpace ℝ κ`. -/
noncomputable def qoiAdjointWeight
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ) {k : ℕ}
    (x_bar : Sobolev.W1InfVec t₀ t_f ι) (g_bar : ComponentSpace t₀ t_f ι κ k)
    (lam : Sobolev.W1InfVec t₀ t_f ι) (t : ℝ) : EuclideanSpace ℝ κ :=
  (linearizedCompCLM f (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar t).adjoint
      (Sobolev.vecValueLpL t₀ t_f ι lam t) +
    gradG l t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)
      (g_bar.rep t (Sobolev.vecValueLpL t₀ t_f ι x_bar t))

theorem qoiAdjointWeight_def
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ) {k : ℕ}
    (x_bar : Sobolev.W1InfVec t₀ t_f ι) (g_bar : ComponentSpace t₀ t_f ι κ k)
    (lam : Sobolev.W1InfVec t₀ t_f ι) :
    qoiAdjointWeight f l x_bar g_bar lam = fun t ↦
      (linearizedCompCLM f (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar t).adjoint
          (Sobolev.vecValueLpL t₀ t_f ι lam t) +
        gradG l t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)
          (g_bar.rep t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)) := by rfl

@[simp, grind =]
theorem qoiAdjointWeight_apply
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ) {k : ℕ}
    (x_bar : Sobolev.W1InfVec t₀ t_f ι) (g_bar : ComponentSpace t₀ t_f ι κ k)
    (lam : Sobolev.W1InfVec t₀ t_f ι) (t : ℝ) :
    qoiAdjointWeight f l x_bar g_bar lam t =
      (linearizedCompCLM f (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar t).adjoint
          (Sobolev.vecValueLpL t₀ t_f ι lam t) +
        gradG l t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)
          (g_bar.rep t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)) := by rfl

section AdjointWeightIntegrability

local instance instIsFiniteMeasureAdjointQoIIoo :
    IsFiniteMeasure (volume.restrict (Ioo t₀ t_f)) :=
  Real.isFiniteMeasure_restrict_Ioo t₀ t_f

/-- Essential boundedness and strong measurability (`MemLp · ⊤`) of `qoiAdjointWeight` on
`Ioo t₀ t_f`. -/
theorem memLp_top_qoiAdjointWeight {k : ℕ} (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (hl : HasLagrangianC1Assumptions t₀ t_f l) (x_bar : Sobolev.W1InfVec t₀ t_f ι)
    (g_bar : ComponentSpace t₀ t_f ι κ k) (lam : Sobolev.W1InfVec t₀ t_f ι) :
    MemLp (qoiAdjointWeight f l x_bar g_bar lam) ⊤ (volume.restrict (Ioo t₀ t_f)) := by
  let xLp := Sobolev.vecValueLpL t₀ t_f ι x_bar
  let lamLp := Sobolev.vecValueLpL t₀ t_f ι lam
  rw [qoiAdjointWeight_def]
  refine (?_ : MemLp (fun t ↦ (linearizedCompCLM f xLp g_bar t).adjoint (lamLp t)) ⊤
      (volume.restrict (Ioo t₀ t_f))).add (memLp_gradG_comp hl xLp g_bar)
  have hadj_m := isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    ((ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_linearizedCompCLM hf xLp g_bar)).prodMk
      (Lp.aestronglyMeasurable lamLp))
  obtain ⟨K, hK⟩ := exists_ae_norm_linearizedCompCLM_le hf xLp g_bar
  refine MemLp.of_le_mul (Lp.memLp lamLp) hadj_m (c := max K 0) ?_
  filter_upwards [hK] with t ht
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_mul_of_nonneg_right (ht.trans (le_max_left K 0)) (norm_nonneg _)

/-- Bochner integrability of `qoiAdjointWeight` on `Icc t₀ t_f`. -/
theorem integrableOn_Icc_qoiAdjointWeight {k : ℕ} (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (hl : HasLagrangianC1Assumptions t₀ t_f l) (x_bar : Sobolev.W1InfVec t₀ t_f ι)
    (g_bar : ComponentSpace t₀ t_f ι κ k) (lam : Sobolev.W1InfVec t₀ t_f ι) :
    IntegrableOn (qoiAdjointWeight f l x_bar g_bar lam) (Icc t₀ t_f) volume := by
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  exact (memLp_top_qoiAdjointWeight hf hl x_bar g_bar lam).integrable le_top

/-- Interval integrability of `qoiAdjointWeight` on `[t₀, t_f]` when `t₀ ≤ t_f`. -/
theorem intervalIntegrable_qoiAdjointWeight {k : ℕ} (ht : t₀ ≤ t_f)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    (x_bar : Sobolev.W1InfVec t₀ t_f ι) (g_bar : ComponentSpace t₀ t_f ι κ k)
    (lam : Sobolev.W1InfVec t₀ t_f ι) :
    IntervalIntegrable (qoiAdjointWeight f l x_bar g_bar lam) volume t₀ t_f := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht, integrableOn_Ioc_iff_integrableOn_Ioo]
  exact (memLp_top_qoiAdjointWeight hf hl x_bar g_bar lam).integrable le_top

private lemma ibp_integrand_ae_eq {ht : t₀ < t_f} {φ : EuclideanSpace ℝ ι → ℝ} {k : ℕ}
    {x_bar δx lam_bar : Sobolev.W1InfVec t₀ t_f ι} {g_bar δg : ComponentSpace t₀ t_f ι κ k}
    (hδx : IsStateSensitivitySol ht f x_bar g_bar δg δx)
    (hlam : IsQoIAdjointSol ht f l φ x_bar g_bar lam_bar) :
    let xLp := Sobolev.vecValueLpL t₀ t_f ι x_bar
    (fun t ↦ ⟪Sobolev.vecDerivLpL t₀ t_f ι lam_bar t, Sobolev.vecValueLpL t₀ t_f ι δx t⟫_ℝ +
        ⟪Sobolev.vecValueLpL t₀ t_f ι lam_bar t, Sobolev.vecDerivLpL t₀ t_f ι δx t⟫_ℝ)
      =ᵐ[volume.restrict (Ioo t₀ t_f)]
      fun t ↦ -⟪gradX l t (xLp t) (g_bar.rep t (xLp t)) +
            (fderiv ℝ (g_bar.rep t) (xLp t)).adjoint (gradG l t (xLp t) (g_bar.rep t (xLp t))),
            Sobolev.vecValueLpL t₀ t_f ι δx t⟫_ℝ +
          ⟪Sobolev.vecValueLpL t₀ t_f ι lam_bar t,
            linearizedCompCLM f xLp g_bar t (δg.rep t (xLp t))⟫_ℝ := by
  intro xLp
  filter_upwards [Lp.coeFn_neg (Sobolev.vecDerivLpL t₀ t_f ι lam_bar),
    (isQoIAdjointSol_iff.mp hlam).1, hδx.vecDerivLpL_ae_eq] with t hneg hlam_ode hdx_ode
  have hlam_deriv : Sobolev.vecDerivLpL t₀ t_f ι lam_bar t =
      -((linearizedStateCLM f xLp g_bar t).adjoint (Sobolev.vecValueLpL t₀ t_f ι lam_bar t) +
        (gradX l t (xLp t) (g_bar.rep t (xLp t)) +
          (fderiv ℝ (g_bar.rep t) (xLp t)).adjoint (gradG l t (xLp t) (g_bar.rep t (xLp t))))) := by
    rw [hneg, Pi.neg_apply] at hlam_ode
    rw [← neg_neg (Sobolev.vecDerivLpL t₀ t_f ι lam_bar t), hlam_ode, add_assoc]
  rw [hlam_deriv, hdx_ode, inner_neg_left, inner_add_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left]; ring

/-- Integration-by-parts pairing identity eliminating the terminal sensitivity trace
`⟪gradPhi φ (x_bar(t_f)), δx(t_f)⟫_ℝ` between `IsStateSensitivitySol` and `IsQoIAdjointSol`. -/
theorem terminal_inner_eq_adjoint_pairing (ht : t₀ < t_f) {φ : EuclideanSpace ℝ ι → ℝ} {k : ℕ}
    {x_bar δx lam_bar : Sobolev.W1InfVec t₀ t_f ι} {g_bar δg : ComponentSpace t₀ t_f ι κ k}
    (hδx : IsStateSensitivitySol ht f x_bar g_bar δg δx)
    (hlam : IsQoIAdjointSol ht f l φ x_bar g_bar lam_bar) :
    ⟪gradPhi φ (Sobolev.vecEvalRightL ht ι x_bar), Sobolev.vecEvalRightL ht ι δx⟫_ℝ =
      ∫ t in t₀..t_f, (-⟪gradX l t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)
              (g_bar.rep t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)) +
            (fderiv ℝ (g_bar.rep t) (Sobolev.vecValueLpL t₀ t_f ι x_bar t)).adjoint
              (gradG l t (Sobolev.vecValueLpL t₀ t_f ι x_bar t)
                (g_bar.rep t (Sobolev.vecValueLpL t₀ t_f ι x_bar t))),
            Sobolev.vecValueLpL t₀ t_f ι δx t⟫_ℝ +
          ⟪Sobolev.vecValueLpL t₀ t_f ι lam_bar t,
            linearizedCompCLM f (Sobolev.vecValueLpL t₀ t_f ι x_bar) g_bar t
              (δg.rep t (Sobolev.vecValueLpL t₀ t_f ι x_bar t))⟫_ℝ) := by
  have hibp := (Sobolev.integral_inner_vecDerivLpL_add_inner_vecDerivLpL ht lam_bar δx).symm
  rw [(isQoIAdjointSol_iff.mp hlam).2, hδx.vecEvalLeftL_eq, inner_zero_right, sub_zero] at hibp
  rw [hibp, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (ibp_integrand_ae_eq hδx hlam)

/-- **Adjoint Sensitivity Theorem for Reduced Quantity of Interest (general adjoint solution).**
Computes `fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_bar δg` as the interval integral of
`⟪qoiAdjointWeight ..., δg(t, x_bar(t))⟫_ℝ` for any solution `lam_bar` of `IsQoIAdjointSol`,
without solving any forward sensitivity equation. -/
theorem fderiv_reducedQoI_eq_adjoint_integral_of_isQoIAdjointSol (ht : t₀ < t_f)
    (x₀ : EuclideanSpace ℝ ι) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (hl : HasLagrangianC1Assumptions t₀ t_f l) {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ 1 φ) {g_bar : ComponentSpace t₀ t_f ι κ 2}
    {lam_bar : Sobolev.W1InfVec t₀ t_f ι}
    (hlam : IsQoIAdjointSol ht f l φ
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar) g_bar lam_bar)
    (δg : ComponentSpace t₀ t_f ι κ 2) :
    fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_bar δg =
      ∫ t in t₀..t_f, ⟪qoiAdjointWeight f l
          (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar) g_bar lam_bar t,
        δg.rep t (Sobolev.vecValueLpL t₀ t_f ι
          (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar) t)⟫_ℝ := by
  let μ := volume.restrict (Ioo t₀ t_f)
  let x_bar := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar
  let δx := fderiv ℝ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)) g_bar δg
  let xLp := Sobolev.vecValueLpL t₀ t_f ι x_bar
  let δxLp := Sobolev.vecValueLpL t₀ t_f ι δx
  let lamLp := Sobolev.vecValueLpL t₀ t_f ι lam_bar
  have hδx := isStateSensitivitySol_fderiv_componentW1InfSol ht x₀ hf g_bar δg
  have hibp_int : Integrable (fun t ↦ ⟪Sobolev.vecDerivLpL t₀ t_f ι lam_bar t, δxLp t⟫_ℝ +
      ⟪lamLp t, Sobolev.vecDerivLpL t₀ t_f ι δx t⟫_ℝ) μ := by
    rw [← IntegrableOn, ← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    exact (Sobolev.intervalIntegrable_inner_lpTop ht.le _ _).add
      (Sobolev.intervalIntegrable_inner_lpTop ht.le _ _)
  have hF₁_int := hibp_int.congr (ibp_integrand_ae_eq hδx hlam)
  have hF₂_int := ((Lp.memLp (fderiv ℝ (lagrangianSuperposition t₀ t_f 2 hl)
      (xLp, g_bar) (δxLp, δg))).integrable le_top).congr
    (fderiv_lagrangianSuperposition_two_ae hl xLp g_bar δxLp δg)
  rw [fderiv_reducedQoI_apply ht x₀ hf hl hφ g_bar δg, fderiv_qoiFunctional_apply ht hl hφ,
    terminal_inner_eq_adjoint_pairing ht hδx hlam,
    intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
    ← integral_add hF₁_int hF₂_int]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only [x_bar, δx, xLp, δxLp, lamLp]
  simp only [qoiAdjointWeight_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left]; ring

/-- **Adjoint Sensitivity Theorem for Reduced Quantity of Interest (`qoiAdjointSol` form).** -/
theorem fderiv_reducedQoI_eq_adjoint_integral (ht : t₀ < t_f)
    (x₀ : EuclideanSpace ℝ ι) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    (hl : HasLagrangianC1Assumptions t₀ t_f l) {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ 1 φ) (g_bar δg : ComponentSpace t₀ t_f ι κ 2) :
    fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_bar δg =
      ∫ t in t₀..t_f, ⟪qoiAdjointWeight f l
          (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar) g_bar
          (qoiAdjointSol ht hf hl φ
            (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar) g_bar) t,
        δg.rep t (Sobolev.vecValueLpL t₀ t_f ι
          (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar) t)⟫_ℝ :=
  fderiv_reducedQoI_eq_adjoint_integral_of_isQoIAdjointSol ht x₀ hf hl hφ
    (isQoIAdjointSol_qoiAdjointSol ht hf hl φ _ g_bar) δg

end AdjointWeightIntegrability

end AdjointSensitivity

/-! ### 4. Concrete non-vacuity witness on `Fin 2` and `Fin 1` over `(0, 1)` -/

section Witnesses

local instance instIsFiniteMeasureAdjointQoIUnitIoo :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-- Concrete `[Nontrivial]` adjoint sensitivity witness on `Fin 2` and `Fin 1` over `(0, 1)` via
`embedPassDynamics` and terminal cost `φ x = x 0`: `reducedQoI` is `ContDiff ℝ 1`, `qoiAdjointSol`
is non-zero, the adjoint integral yields `fderiv ℝ (reducedQoI ...) g_bar δg = 1` (hence `≠ 0`),
and `IsQoIAdjointSol` is non-trivial. -/
theorem fderiv_ne_zero_reducedQoI_adjoint_witness :
    let ht : (0 : ℝ) < 1 := by norm_num
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let hf := hasDynamicsC1Assumptions_embedPassDynamics
    let l : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 0
    let hl : HasLagrangianC1Assumptions 0 1 l := hasLagrangianC1Assumptions_zero
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := EuclideanSpace.proj 0
    ContDiff ℝ 1 (reducedQoI ht x₀ hf hl φ) ∧
      ∃ (g_bar δg : ComponentSpace 0 1 (Fin 2) (Fin 1) 2),
        g_bar ≠ 0 ∧
        qoiAdjointSol ht hf hl φ
          (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar) g_bar ≠ 0 ∧
        fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_bar δg = 1 ∧
        fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_bar δg ≠ 0 ∧
        ∃ lam_bad : Sobolev.W1InfVec 0 1 (Fin 2),
          ¬ IsQoIAdjointSol ht embedPassDynamics l φ
              (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar)
              g_bar lam_bad := by
  intro ht x₀ hf l hl φ
  have hφ : ContDiff ℝ 1 φ := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  refine ⟨contDiff_one_reducedQoI ht x₀ hf hl hφ, ?_⟩
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  let u₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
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
  have hgradPhi (y : EuclideanSpace ℝ (Fin 2)) : gradPhi φ y = e₀ := ext_inner_right ℝ fun v ↦ by
    rw [inner_gradPhi_left, p₀.hasFDerivAt.fderiv, PiLp.inner_apply, Fin.sum_univ_two]
    simp [p₀, e₀]
  have hgradX0 (t x y) : gradX l t x y = 0 := ext_inner_right ℝ fun v ↦ by
    rw [inner_gradX_left, inner_zero_left]
    change (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) _) v = 0
    rw [fderiv_const_apply, zero_apply]
  have hgradG0 (t x y) : gradG l t x y = 0 := ext_inner_right ℝ fun w ↦ by
    rw [inner_gradG_left, inner_zero_left]
    change (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) _) w = 0
    rw [fderiv_const_apply, zero_apply]
  let x_bar := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_bar
  obtain ⟨lam_c, hlam_rep, hlam_val, hlam_grad, -⟩ := Sobolev.exists_w1InfVec_of_picard ht
    (memLp_top_const (0 : EuclideanSpace ℝ (Fin 2)))
    (fun _ _ ↦ by simp : ∀ t ∈ Icc (0 : ℝ) 1, (fun _ : ℝ ↦ e₀) t = e₀ + ∫ _ in (0 : ℝ)..t, 0)
  have hlam_sol : IsQoIAdjointSol ht embedPassDynamics l φ x_bar g_bar lam_c := by
    refine ⟨?_, by
      rw [Sobolev.vecEvalRightL_apply, hlam_rep ⟨1, right_mem_Icc.mpr ht.le⟩, hgradPhi]⟩
    filter_upwards [Lp.coeFn_neg (Sobolev.vecDerivLpL 0 1 (Fin 2) lam_c), hlam_grad,
      MeasureTheory.CaratheodoryCk.rep_mkOfPre_ae _ hpre_u₁] with t hneg hlg hg_rep
    have hA0 : linearizedStateCLM embedPassDynamics
        (Sobolev.vecValueLpL 0 1 (Fin 2) x_bar) g_bar t = 0 := by
      ext v
      have hfx : fderiv ℝ (fun u ↦ embedPassDynamics t u
          (g_bar.rep t (Sobolev.vecValueLpL 0 1 (Fin 2) x_bar t)))
          (Sobolev.vecValueLpL 0 1 (Fin 2) x_bar t) = 0 := (hasFDerivAt_const (𝕜 := ℝ) _ _).fderiv
      have hg_fd : fderiv ℝ (g_bar.rep t) (Sobolev.vecValueLpL 0 1 (Fin 2) x_bar t) = 0 := by
        rw [show g_bar.rep t = fun _ ↦ u₁ from funext hg_rep]
        exact (hasFDerivAt_const (𝕜 := ℝ) u₁ _).fderiv
      rw [linearizedStateCLM_apply, hfx, hg_fd, zero_apply, zero_apply, map_zero, add_zero]
    rw [hneg, Pi.neg_apply, hlg, hA0, hgradX0, hgradG0]; simp
  have hlam_eq : qoiAdjointSol ht hf hl φ x_bar g_bar = lam_c :=
    ((eq_qoiAdjointSol_iff_isQoIAdjointSol ht hf hl φ).mpr hlam_sol).symm
  have hlam_ne : qoiAdjointSol ht hf hl φ x_bar g_bar ≠ 0 := fun h0 ↦ by
    have hr := vecEvalRightL_qoiAdjointSol ht hf hl φ x_bar g_bar
    rw [h0, map_zero, hgradPhi] at hr
    have h01 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = e₀ 0 := congrArg (fun v ↦ v 0) hr
    simp [e₀] at h01
  have hfd_one : fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_bar g_bar = 1 := by
    rw [fderiv_reducedQoI_eq_adjoint_integral ht x₀ hf hl hφ g_bar g_bar,
      intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    have hae_one : (fun t ↦ ⟪qoiAdjointWeight embedPassDynamics l x_bar g_bar
          (qoiAdjointSol ht hf hl φ x_bar g_bar) t,
        g_bar.rep t (Sobolev.vecValueLpL 0 1 (Fin 2) x_bar t)⟫_ℝ) =ᵐ[μ₀] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hlam_eq ▸ hlam_val, MeasureTheory.CaratheodoryCk.rep_mkOfPre_ae _ hpre_u₁]
        with t hlv hg_rep
      have hB : linearizedCompCLM embedPassDynamics
          (Sobolev.vecValueLpL 0 1 (Fin 2) x_bar) g_bar t = embedFin1ToFin2CLM :=
        embedFin1ToFin2CLM.hasFDerivAt.fderiv
      rw [qoiAdjointWeight_apply, hB, hgradG0, add_zero, hlv, hg_rep,
        ContinuousLinearMap.adjoint_inner_left, embedFin1ToFin2CLM_def, PiLp.inner_apply,
        Fin.sum_univ_two]
      simp [e₀, u₁]
    rw [integral_congr_ae hae_one]; simp [μ₀, Real.volume_real_Ioo_of_le ht.le]
  refine ⟨g_bar, g_bar, hg_ne, hlam_ne, hfd_one, by rw [hfd_one]; exact one_ne_zero, 0,
    fun h0sol ↦ hlam_ne (((eq_qoiAdjointSol_iff_isQoIAdjointSol ht hf hl φ).mpr h0sol).symm)⟩

end Witnesses

end Papers.arxiv_2411_09655
