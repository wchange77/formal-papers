module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harsh Sharma, Mayuresh Patil, and Craig Woolsey,
"Hermite-based, One-step, Variational and Galerkin Time Integrators for Mechanical Systems",
arXiv:2201.07327 (v1), https://arxiv.org/abs/2201.07327. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2201_07327.Symplecticity

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Failure of Canonical Symplecticity for Nonlinear Potentials

Formalization of the nonlinear-potential non-symplecticity analysis in Subsection 4.2
(`\subsection{Symplectic Nature}`, `main.tex`, lines 428, 439) of
Harsh Sharma, Mayuresh Patil, and Craig Woolsey, *Hermite-based, One-step, Variational and Galerkin
Time Integrators for Mechanical Systems* (`arXiv:2201.07327v1`), under standard Lean axioms,
building on `Papers.arxiv_2201_07327.Symplecticity`.

## Main declarations

* **Nonlinear implicit residuals & strict Fréchet partial Jacobians** (lines 428, 439):
  `nonlinearVariationalResidual`, `nonlinearVariationalResidual_eq_zero_iff`,
  `nonlinearVariationalRightJacobian`, `nonlinearVariationalLeftJacobian`,
  `hasStrictFDerivAt_nonlinearVariationalResidual`, `nonlinearGalerkinResidual`,
  `nonlinearGalerkinResidual_eq_zero_iff`, `nonlinearGalerkinRightJacobian`,
  `nonlinearGalerkinLeftJacobian`, `hasStrictFDerivAt_nonlinearGalerkinResidual`.
* **Quartic double-well non-symplecticity witnesses** (line 439):
  `nonlinearVariationalDoubleWellPotential`, `nonlinearVariational_doubleWell_not_symplectic`,
  `nonlinearGalerkinDoubleWellPotential`, `nonlinearGalerkinDoubleWellDeriv`,
  `nonlinearGalerkin_doubleWell_not_symplectic`.

## Source correspondence

* `main.tex` (Subsection 4.2, lines 428, 439):
  * Implicit differentiation of conservative nonlinear variational and Petrov–Galerkin step
    residuals: `hasStrictFDerivAt_nonlinearVariationalResidual`,
    `hasStrictFDerivAt_nonlinearGalerkinResidual`.
  * Explicit smooth nonlinear conservative potentials for which neither the cubic-Hermite one-step
    variational integrator nor the cubic-Hermite one-step Petrov–Galerkin integrator preserves the
    canonical symplectic form `canonicalJ`:
    `nonlinearVariational_doubleWell_not_symplectic` ($\det J_{\phi_V} = -\frac{53}{70} \ne 1$),
    `nonlinearGalerkin_doubleWell_not_symplectic` ($\det J_{\phi_G} = -\frac{64}{85} \ne 1$).
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2201_07327

open NumericalAnalysis VariationalIntegrator

/-! ### 4. Failure of Canonical Symplecticity for Nonlinear Potentials -/

section NonlinearPotentials

/-- Implicit phase-space residual of the conservative 1-DOF one-step variational method for
$L(q, \dot{q}) = \frac{1}{2} m \dot{q}^2 - U(q)$ in coordinates $\mathbf{y} = (p, q) = (m v, q)$. -/
@[expose] noncomputable def nonlinearVariationalResidual (m dt : ℝ) (U : ℝ → ℝ)
    (y₀ y₁ : ℝ × ℝ) : ℝ × ℝ :=
  (deriv (fun w₀ ↦ oneStepDiscreteAction (fun qv : ℝ × ℝ ↦ (1 / 2 : ℝ) * m * qv.2 ^ 2 - U qv.1)
      dt y₀.2 w₀ y₁.2 (y₁.1 / m)) (y₀.1 / m),
   deriv (fun w₁ ↦ oneStepDiscreteAction (fun qv : ℝ × ℝ ↦ (1 / 2 : ℝ) * m * qv.2 ^ 2 - U qv.1)
      dt y₀.2 (y₀.1 / m) y₁.2 w₁) (y₁.1 / m))

/-- Vanishing of `nonlinearVariationalResidual` is equivalent to `IsScalarOneStepVariationalStep`.
-/
theorem nonlinearVariationalResidual_eq_zero_iff (m dt : ℝ) (U : ℝ → ℝ) (y₀ y₁ : ℝ × ℝ) :
    nonlinearVariationalResidual m dt U y₀ y₁ = 0 ↔
      IsScalarOneStepVariationalStep (fun qv ↦ (1 / 2 : ℝ) * m * qv.2 ^ 2 - U qv.1) 0 dt
        y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m) := by
  rw [nonlinearVariationalResidual, Prod.ext_iff, isScalarOneStepVariationalStep_zero_force]
  rfl

/-- Right partial Jacobian $\partial_{\mathbf{y}_1} F_V$ of `nonlinearVariationalResidual`. -/
@[expose] noncomputable def nonlinearVariationalRightJacobian (m dt : ℝ) (U : ℝ → ℝ)
    (y₀ y₁ : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let qd := panelCubicHermite dt y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)
  let U'' := deriv (deriv U)
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
        -dt / 30 - (1 / m) * ∫ t in (0 : ℝ)..dt, cubicHermiteN2 dt t * cubicHermiteN4 dt t *
          U'' (qd t)
    | ⟨0, _⟩, ⟨1, _⟩ =>
        -m / 10 - ∫ t in (0 : ℝ)..dt, cubicHermiteN2 dt t * cubicHermiteN3 dt t * U'' (qd t)
    | ⟨1, _⟩, ⟨0, _⟩ =>
        2 * dt / 15 - (1 / m) * ∫ t in (0 : ℝ)..dt, cubicHermiteN4 dt t * cubicHermiteN4 dt t *
          U'' (qd t)
    | ⟨1, _⟩, ⟨1, _⟩ =>
        -m / 10 - ∫ t in (0 : ℝ)..dt, cubicHermiteN4 dt t * cubicHermiteN3 dt t * U'' (qd t)

/-- Left partial Jacobian $\partial_{\mathbf{y}_0} F_V$ of `nonlinearVariationalResidual`. -/
@[expose] noncomputable def nonlinearVariationalLeftJacobian (m dt : ℝ) (U : ℝ → ℝ)
    (y₀ y₁ : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let qd := panelCubicHermite dt y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)
  let U'' := deriv (deriv U)
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
        2 * dt / 15 - (1 / m) * ∫ t in (0 : ℝ)..dt, cubicHermiteN2 dt t * cubicHermiteN2 dt t *
          U'' (qd t)
    | ⟨0, _⟩, ⟨1, _⟩ =>
        m / 10 - ∫ t in (0 : ℝ)..dt, cubicHermiteN2 dt t * cubicHermiteN1 dt t * U'' (qd t)
    | ⟨1, _⟩, ⟨0, _⟩ =>
        -dt / 30 - (1 / m) * ∫ t in (0 : ℝ)..dt, cubicHermiteN4 dt t * cubicHermiteN2 dt t *
          U'' (qd t)
    | ⟨1, _⟩, ⟨1, _⟩ =>
        m / 10 - ∫ t in (0 : ℝ)..dt, cubicHermiteN4 dt t * cubicHermiteN1 dt t * U'' (qd t)

/-- Implicit phase-space residual of the conservative 1-DOF one-step Petrov–Galerkin method for
$m \ddot{q} + U'(q) = 0$ in coordinates $\mathbf{y} = (p, q) = (m v, q)$. -/
@[expose] noncomputable def nonlinearGalerkinResidual (m dt : ℝ) (U' : ℝ → ℝ)
    (y₀ y₁ : ℝ × ℝ) : ℝ × ℝ :=
  let qd := panelCubicHermite dt y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)
  (∫ t in (0 : ℝ)..dt, (m * iteratedDeriv 2 qd t + U' (qd t)),
   ∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) * (m * iteratedDeriv 2 qd t + U' (qd t)))

/-- Vanishing of `nonlinearGalerkinResidual` is equivalent to `IsScalarOneStepGalerkinStep`. -/
theorem nonlinearGalerkinResidual_eq_zero_iff (m dt : ℝ) (U' : ℝ → ℝ) (y₀ y₁ : ℝ × ℝ) :
    nonlinearGalerkinResidual m dt U' y₀ y₁ = 0 ↔
      IsScalarOneStepGalerkinStep (fun q _ q'' ↦ m * q'' + U' q) dt
        y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m) := by
  rw [nonlinearGalerkinResidual, Prod.ext_iff, isScalarOneStepGalerkinStep_iff]; rfl

/-- Right partial Jacobian $\partial_{\mathbf{y}_1} F_G$ of `nonlinearGalerkinResidual`. -/
@[expose] noncomputable def nonlinearGalerkinRightJacobian (m dt : ℝ) (U' : ℝ → ℝ)
    (y₀ y₁ : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let qd := panelCubicHermite dt y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)
  let U'' := deriv U'
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
        1 + (1 / m) * ∫ t in (0 : ℝ)..dt, cubicHermiteN4 dt t * U'' (qd t)
    | ⟨0, _⟩, ⟨1, _⟩ =>
        ∫ t in (0 : ℝ)..dt, cubicHermiteN3 dt t * U'' (qd t)
    | ⟨1, _⟩, ⟨0, _⟩ =>
        1 + (1 / m) * ∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) * cubicHermiteN4 dt t * U'' (qd t)
    | ⟨1, _⟩, ⟨1, _⟩ =>
        -2 * m / dt + ∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) * cubicHermiteN3 dt t * U'' (qd t)

/-- Left partial Jacobian $\partial_{\mathbf{y}_0} F_G$ of `nonlinearGalerkinResidual`. -/
@[expose] noncomputable def nonlinearGalerkinLeftJacobian (m dt : ℝ) (U' : ℝ → ℝ)
    (y₀ y₁ : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let qd := panelCubicHermite dt y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)
  let U'' := deriv U'
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
        -1 + (1 / m) * ∫ t in (0 : ℝ)..dt, cubicHermiteN2 dt t * U'' (qd t)
    | ⟨0, _⟩, ⟨1, _⟩ =>
        ∫ t in (0 : ℝ)..dt, cubicHermiteN1 dt t * U'' (qd t)
    | ⟨1, _⟩, ⟨0, _⟩ =>
        1 + (1 / m) * ∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) * cubicHermiteN2 dt t * U'' (qd t)
    | ⟨1, _⟩, ⟨1, _⟩ =>
        2 * m / dt + ∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) * cubicHermiteN1 dt t * U'' (qd t)

private noncomputable def hermitePhaseEvalCLM (m dt t : ℝ) : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
  (cubicHermiteN2 dt t / m) • ((fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))) +
    cubicHermiteN1 dt t • ((snd ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))) +
    (cubicHermiteN4 dt t / m) • ((fst ℝ ℝ ℝ).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ))) +
    cubicHermiteN3 dt t • ((snd ℝ ℝ ℝ).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ)))

private theorem hermitePhaseEvalCLM_apply (m dt t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    hermitePhaseEvalCLM m dt t p =
      panelCubicHermite dt p.1.2 (p.1.1 / m) p.2.2 (p.2.1 / m) t := by
  simp only [hermitePhaseEvalCLM, add_apply, smul_apply, ContinuousLinearMap.comp_apply, coe_fst',
    coe_snd', smul_eq_mul, panelCubicHermite_def]; ring

private theorem hasStrictFDerivAt_weighted_hermite_integral (m dt : ℝ) {w g : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hg : ContDiff ℝ 1 g) (p₀ : (ℝ × ℝ) × (ℝ × ℝ)) :
    let qd := panelCubicHermite dt p₀.1.2 (p₀.1.1 / m) p₀.2.2 (p₀.2.1 / m)
    HasStrictFDerivAt
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ∫ t in (0 : ℝ)..dt, w t * g (panelCubicHermite dt p.1.2 (p.1.1 / m) p.2.2 (p.2.1 / m) t))
      (((1 / m) * ∫ t in (0 : ℝ)..dt, w t * cubicHermiteN2 dt t * deriv g (qd t)) •
          ((fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))) +
        (∫ t in (0 : ℝ)..dt, w t * cubicHermiteN1 dt t * deriv g (qd t)) •
          ((snd ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))) +
        ((1 / m) * ∫ t in (0 : ℝ)..dt, w t * cubicHermiteN4 dt t * deriv g (qd t)) •
          ((fst ℝ ℝ ℝ).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ))) +
        (∫ t in (0 : ℝ)..dt, w t * cubicHermiteN3 dt t * deriv g (qd t)) •
          ((snd ℝ ℝ ℝ).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ)))) p₀ := by
  intro qd
  let f : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ := fun pt ↦
    w pt.2 * g (panelCubicHermite dt pt.1.1.2 (pt.1.1.1 / m) pt.1.2.2 (pt.1.2.1 / m) pt.2)
  have hf_c1 : ContDiff ℝ 1 f := by
    have hfeq : f = fun pt : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦ w pt.2 * g
        ((2 * (pt.2 / dt) ^ 3 - 3 * (pt.2 / dt) ^ 2 + 1) * pt.1.1.2 +
          (dt * ((pt.2 / dt) ^ 3 - 2 * (pt.2 / dt) ^ 2 + pt.2 / dt)) * (pt.1.1.1 / m) +
          (-2 * (pt.2 / dt) ^ 3 + 3 * (pt.2 / dt) ^ 2) * pt.1.2.2 +
          (dt * ((pt.2 / dt) ^ 3 - (pt.2 / dt) ^ 2)) * (pt.1.2.1 / m)) := by
      ext pt; simp only [f, panelCubicHermite_def, cubicHermiteN1_def, cubicHermiteN2_def,
        cubicHermiteN3_def, cubicHermiteN4_def, smul_eq_mul]
    rw [hfeq]
    exact (hw.comp contDiff_snd).mul (hg.comp (by fun_prop))
  let Ψ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ ∫ t in (0 : ℝ)..dt, f (p, t)
  have hΨ_c1 : ContDiff ℝ 1 Ψ := hf_c1.parametric_intervalIntegral
  have hΨ_fderiv : HasFDerivAt Ψ
      (∫ t in (0 : ℝ)..dt, fderiv ℝ (fun p ↦ f (p, t)) p₀) p₀ :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn Filter.univ_mem
      (hf_c1.contDiffOn :
        ContDiffOn ℝ 1 (Function.uncurry fun p t ↦ f (p, t)) (univ ×ˢ uIcc 0 dt))
  have hpt (t : ℝ) : fderiv ℝ (fun p ↦ f (p, t)) p₀ =
      (w t * deriv g (qd t)) • hermitePhaseEvalCLM m dt t := by
    have hcomp : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ f (p, t)) =
        fun p ↦ w t * g (hermitePhaseEvalCLM m dt t p) := by
      ext p; simp [f, hermitePhaseEvalCLM_apply]
    rw [hcomp]
    have hg_d := (hg.differentiable one_ne_zero (qd t)).hasDerivAt
    have hch := (hg_d.comp_hasFDerivAt_of_eq p₀
      (hermitePhaseEvalCLM m dt t).hasFDerivAt
      (hermitePhaseEvalCLM_apply m dt t p₀).symm).const_mul (w t)
    exact hch.fderiv.trans (smul_smul _ _ _)
  have hint_c (N : ℝ → ℝ) (hN : Continuous N) :
      IntervalIntegrable (fun t ↦ w t * N t * deriv g (qd t)) volume 0 dt :=
    ((hw.continuous.mul hN).mul
      ((hg.continuous_deriv le_rfl).comp (contDiff_panelCubicHermite (E := ℝ) dt
        p₀.1.2 (p₀.1.1 / m) p₀.2.2 (p₀.2.1 / m)).continuous)).intervalIntegrable 0 dt
  have hN1c : Continuous (cubicHermiteN1 dt) := by rw [funext (cubicHermiteN1_def dt)]; fun_prop
  have hN2c : Continuous (cubicHermiteN2 dt) := by rw [funext (cubicHermiteN2_def dt)]; fun_prop
  have hN3c : Continuous (cubicHermiteN3 dt) := by rw [funext (cubicHermiteN3_def dt)]; fun_prop
  have hN4c : Continuous (cubicHermiteN4 dt) := by rw [funext (cubicHermiteN4_def dt)]; fun_prop
  have hclm_int : IntervalIntegrable (fun t ↦ (w t * deriv g (qd t)) • hermitePhaseEvalCLM m dt t)
      volume 0 dt := by
    have hcont : Continuous (fun t ↦ (w t * deriv g (qd t)) • hermitePhaseEvalCLM m dt t) := by
      simp only [hermitePhaseEvalCLM, smul_add, smul_smul]
      have hdg : Continuous (fun t ↦ deriv g (qd t)) :=
        (hg.continuous_deriv le_rfl).comp
          (contDiff_panelCubicHermite (E := ℝ) dt p₀.1.2 (p₀.1.1 / m) p₀.2.2
            (p₀.2.1 / m)).continuous
      fun_prop
    exact hcont.intervalIntegrable 0 dt
  refine hΨ_c1.contDiffAt.hasStrictFDerivAt (hΨ_fderiv.congr_fderiv ?_) one_ne_zero
  rw [funext hpt]
  refine ContinuousLinearMap.ext fun δ ↦ ?_
  have hcomm := ((ContinuousLinearMap.apply ℝ ℝ δ).intervalIntegral_comp_comm hclm_int).symm
  simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul] at hcomm
  rw [hcomm]
  simp only [hermitePhaseEvalCLM, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    coe_fst', coe_snd', smul_eq_mul]
  have hsplit : (fun t ↦ w t * deriv g (qd t) * (cubicHermiteN2 dt t / m * δ.1.1 +
      cubicHermiteN1 dt t * δ.1.2 + cubicHermiteN4 dt t / m * δ.2.1 +
      cubicHermiteN3 dt t * δ.2.2)) =
    fun t ↦ (((w t * cubicHermiteN2 dt t * deriv g (qd t)) * (δ.1.1 / m) +
      (w t * cubicHermiteN1 dt t * deriv g (qd t)) * δ.1.2) +
      (w t * cubicHermiteN4 dt t * deriv g (qd t)) * (δ.2.1 / m)) +
      (w t * cubicHermiteN3 dt t * deriv g (qd t)) * δ.2.2 := by ext t; ring
  rw [hsplit, intervalIntegral.integral_add
      (((hint_c _ hN2c |>.mul_const _).add (hint_c _ hN1c |>.mul_const _)).add
        (hint_c _ hN4c |>.mul_const _))
      (hint_c _ hN3c |>.mul_const _),
    intervalIntegral.integral_add
      ((hint_c _ hN2c |>.mul_const _).add (hint_c _ hN1c |>.mul_const _))
      (hint_c _ hN4c |>.mul_const _),
    intervalIntegral.integral_add (hint_c _ hN2c |>.mul_const _) (hint_c _ hN1c |>.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  ring

private theorem nonlinearVariationalResidual_closedForm {m dt : ℝ} (hm : m ≠ 0) (hdt : dt ≠ 0)
    {U : ℝ → ℝ} (hU : ContDiff ℝ 1 U) (y₀ y₁ : ℝ × ℝ) :
    let qd := panelCubicHermite dt y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)
    nonlinearVariationalResidual m dt U y₀ y₁ =
      ((2 * dt / 15) * y₀.1 + (m / 10) * y₀.2 - (dt / 30) * y₁.1 - (m / 10) * y₁.2 -
          ∫ t in (0 : ℝ)..dt, cubicHermiteN2 dt t * deriv U (qd t),
       -(dt / 30) * y₀.1 + (m / 10) * y₀.2 + (2 * dt / 15) * y₁.1 - (m / 10) * y₁.2 -
          ∫ t in (0 : ℝ)..dt, cubicHermiteN4 dt t * deriv U (qd t)) := by
  intro qd
  let L : ℝ × ℝ → ℝ := fun qv ↦ (1 / 2 : ℝ) * m * qv.2 ^ 2 - U qv.1
  have hSplit (q₀ v₀ q₁ v₁ : ℝ) :
      oneStepDiscreteAction L dt q₀ v₀ q₁ v₁ =
        oneStepDiscreteAction (linearConservativeLagrangian m 0) dt q₀ v₀ q₁ v₁ -
          ∫ t in (0 : ℝ)..dt, U (panelCubicHermite dt q₀ v₀ q₁ v₁ t) := by
    let c := panelCubicHermite dt q₀ v₀ q₁ v₁
    have hc := contDiff_panelCubicHermite (E := ℝ) dt q₀ v₀ q₁ v₁
    have hi1 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * m * (deriv c t) ^ 2) volume 0 dt :=
      (continuous_const.mul
        (((hc.of_le (by simp)).continuous_deriv le_rfl).pow 2)).intervalIntegrable 0 dt
    have hi2 : IntervalIntegrable (fun t ↦ U (c t)) volume 0 dt :=
      (hU.continuous.comp hc.continuous).intervalIntegrable 0 dt
    rw [oneStepDiscreteAction_def, oneStepDiscreteAction_def]
    have hl0 : (fun t ↦ linearConservativeLagrangian m 0 (c t, deriv c t)) =
        fun t ↦ (1 / 2 : ℝ) * m * (deriv c t) ^ 2 := by
      ext t; simp [linearConservativeLagrangian_def]
    change (∫ t in (0 : ℝ)..dt, ((1 / 2 : ℝ) * m * (deriv c t) ^ 2 - U (c t))) =
      (∫ t in (0 : ℝ)..dt, linearConservativeLagrangian m 0 (c t, deriv c t)) - _
    rw [hl0, intervalIntegral.integral_sub hi1 hi2]
  have hd_U0 : HasDerivAt
      (fun w₀ ↦ ∫ t in (0 : ℝ)..dt, U (panelCubicHermite dt y₀.2 w₀ y₁.2 (y₁.1 / m) t))
      (∫ t in (0 : ℝ)..dt, cubicHermiteN2 dt t * deriv U (qd t)) (y₀.1 / m) := by
    have hs := hasStrictFDerivAt_weighted_hermite_integral 1 dt (w := fun _ ↦ 1) (g := U)
      contDiff_const hU ((y₀.1 / m, y₀.2), (y₁.1 / m, y₁.2))
    have hcurve0 : HasDerivAt (fun w₀ : ℝ ↦ ((w₀, y₀.2), (y₁.1 / m, y₁.2)))
        ((1, 0), (0, 0)) (y₀.1 / m) :=
      ((hasDerivAt_id (y₀.1 / m)).prodMk (hasDerivAt_const (y₀.1 / m) y₀.2)).prodMk
        (hasDerivAt_const (y₀.1 / m) (y₁.1 / m, y₁.2))
    have hc := hs.hasFDerivAt.comp_hasDerivAt (y₀.1 / m) hcurve0
    exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun w₀ ↦ by
      simp [div_one])).congr_deriv (by simp [qd, div_one])
  have hd_U1 : HasDerivAt
      (fun w₁ ↦ ∫ t in (0 : ℝ)..dt, U (panelCubicHermite dt y₀.2 (y₀.1 / m) y₁.2 w₁ t))
      (∫ t in (0 : ℝ)..dt, cubicHermiteN4 dt t * deriv U (qd t)) (y₁.1 / m) := by
    have hs := hasStrictFDerivAt_weighted_hermite_integral 1 dt (w := fun _ ↦ 1) (g := U)
      contDiff_const hU ((y₀.1 / m, y₀.2), (y₁.1 / m, y₁.2))
    have hcurve1 : HasDerivAt (fun w₁ : ℝ ↦ ((y₀.1 / m, y₀.2), (w₁, y₁.2)))
        ((0, 0), (1, 0)) (y₁.1 / m) :=
      (hasDerivAt_const (y₁.1 / m) (y₀.1 / m, y₀.2)).prodMk
        ((hasDerivAt_id (y₁.1 / m)).prodMk (hasDerivAt_const (y₁.1 / m) y₁.2))
    have hc := hs.hasFDerivAt.comp_hasDerivAt (y₁.1 / m) hcurve1
    exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun w₁ ↦ by
      simp [div_one])).congr_deriv (by simp [qd, div_one])
  have hd0 : HasDerivAt (fun w₀ ↦ oneStepDiscreteAction L dt y₀.2 w₀ y₁.2 (y₁.1 / m)) _
      (y₀.1 / m) :=
    ((hasDerivAt_linearAction_v0 hdt m 0 y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)).sub
      hd_U0).congr_of_eventuallyEq (Eventually.of_forall fun w₀ ↦ hSplit y₀.2 w₀ y₁.2 (y₁.1 / m))
  have hd1 : HasDerivAt (fun w₁ ↦ oneStepDiscreteAction L dt y₀.2 (y₀.1 / m) y₁.2 w₁) _
      (y₁.1 / m) :=
    ((hasDerivAt_linearAction_v1 hdt m 0 y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)).sub
      hd_U1).congr_of_eventuallyEq (Eventually.of_forall fun w₁ ↦ hSplit y₀.2 (y₀.1 / m) y₁.2 w₁)
  rw [nonlinearVariationalResidual]
  change (deriv (fun w₀ ↦ oneStepDiscreteAction L dt y₀.2 w₀ y₁.2 (y₁.1 / m)) (y₀.1 / m),
    deriv (fun w₁ ↦ oneStepDiscreteAction L dt y₀.2 (y₀.1 / m) y₁.2 w₁) (y₁.1 / m)) = _
  rw [hd0.deriv, hd1.deriv]
  ext <;> (dsimp; congr 1; field_simp [hm]; ring)

/-- Strict Fréchet differentiability of `nonlinearVariationalResidual` with explicit partial
Jacobians `nonlinearVariationalLeftJacobian` and `nonlinearVariationalRightJacobian`. -/
theorem hasStrictFDerivAt_nonlinearVariationalResidual {m dt : ℝ} (hm : m ≠ 0) (hdt : dt ≠ 0)
    {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (y₀ y₁ : ℝ × ℝ) :
    HasStrictFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ nonlinearVariationalResidual m dt U p.1 p.2)
      ((matrixToProdCLM (nonlinearVariationalLeftJacobian m dt U y₀ y₁)).comp
          (fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
        (matrixToProdCLM (nonlinearVariationalRightJacobian m dt U y₀ y₁)).comp
          (snd ℝ (ℝ × ℝ) (ℝ × ℝ))) (y₀, y₁) := by
  let pt : (ℝ × ℝ) × (ℝ × ℝ) := (y₀, y₁)
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  have hdU : ContDiff ℝ 1 (deriv U) := (contDiff_succ_iff_deriv (n := 1)).mp hU |>.2.2
  have hN2 : ContDiff ℝ 1 (cubicHermiteN2 dt) := by rw [funext (cubicHermiteN2_def dt)]; fun_prop
  have hN4 : ContDiff ℝ 1 (cubicHermiteN4 dt) := by rw [funext (cubicHermiteN4_def dt)]; fun_prop
  have hI2 := hasStrictFDerivAt_weighted_hermite_integral m dt hN2 hdU pt
  have hI4 := hasStrictFDerivAt_weighted_hermite_integral m dt hN4 hdU pt
  have hlin0 : HasStrictFDerivAt
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (2 * dt / 15) * p.1.1 + (m / 10) * p.1.2 - (dt / 30) * p.2.1 - (m / 10) * p.2.2)
      ((2 * dt / 15) • ((fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))) +
        (m / 10) • ((snd ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))) -
        (dt / 30) • ((fst ℝ ℝ ℝ).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ))) -
        (m / 10) • ((snd ℝ ℝ ℝ).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ)))) pt :=
    (((((hasStrictFDerivAt_fst.comp pt hasStrictFDerivAt_fst).const_mul (2 * dt / 15)).add
      ((hasStrictFDerivAt_snd.comp pt hasStrictFDerivAt_fst).const_mul (m / 10))).sub
      ((hasStrictFDerivAt_fst.comp pt hasStrictFDerivAt_snd).const_mul (dt / 30))).sub
      ((hasStrictFDerivAt_snd.comp pt hasStrictFDerivAt_snd).const_mul (m / 10))).congr_fderiv
        (by refine ContinuousLinearMap.ext fun z ↦ ?_; simp)
  have hlin1 : HasStrictFDerivAt
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        -(dt / 30) * p.1.1 + (m / 10) * p.1.2 + (2 * dt / 15) * p.2.1 - (m / 10) * p.2.2)
      ((-(dt / 30)) • ((fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))) +
        (m / 10) • ((snd ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))) +
        (2 * dt / 15) • ((fst ℝ ℝ ℝ).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ))) -
        (m / 10) • ((snd ℝ ℝ ℝ).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ)))) pt :=
    (((((hasStrictFDerivAt_fst.comp pt hasStrictFDerivAt_fst).const_mul (-(dt / 30))).add
      ((hasStrictFDerivAt_snd.comp pt hasStrictFDerivAt_fst).const_mul (m / 10))).add
      ((hasStrictFDerivAt_fst.comp pt hasStrictFDerivAt_snd).const_mul (2 * dt / 15))).sub
      ((hasStrictFDerivAt_snd.comp pt hasStrictFDerivAt_snd).const_mul (m / 10))).congr_fderiv
        (by refine ContinuousLinearMap.ext fun z ↦ ?_; simp)
  have hfn : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ nonlinearVariationalResidual m dt U p.1 p.2) =
      fun p ↦ ((2 * dt / 15) * p.1.1 + (m / 10) * p.1.2 - (dt / 30) * p.2.1 - (m / 10) * p.2.2 -
          ∫ t in (0 : ℝ)..dt, cubicHermiteN2 dt t *
            deriv U (panelCubicHermite dt p.1.2 (p.1.1 / m) p.2.2 (p.2.1 / m) t),
        -(dt / 30) * p.1.1 + (m / 10) * p.1.2 + (2 * dt / 15) * p.2.1 - (m / 10) * p.2.2 -
          ∫ t in (0 : ℝ)..dt, cubicHermiteN4 dt t *
            deriv U (panelCubicHermite dt p.1.2 (p.1.1 / m) p.2.2 (p.2.1 / m) t)) :=
    funext fun p ↦ nonlinearVariationalResidual_closedForm hm hdt hU1 p.1 p.2
  rw [hfn]
  refine ((hlin0.sub hI2).prodMk (hlin1.sub hI4)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨⟨dp₀, dq₀⟩, ⟨dp₁, dq₁⟩⟩ ↦ ?_
  ext <;> simp [pt, nonlinearVariationalLeftJacobian, nonlinearVariationalRightJacobian] <;> ring

private theorem nonlinearGalerkinResidual_closedForm {m dt : ℝ} (hm : m ≠ 0) (hdt : dt ≠ 0)
    {U' : ℝ → ℝ} (hU' : Continuous U') (y₀ y₁ : ℝ × ℝ) :
    let qd := panelCubicHermite dt y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)
    nonlinearGalerkinResidual m dt U' y₀ y₁ =
      (y₁.1 - y₀.1 + ∫ t in (0 : ℝ)..dt, 1 * U' (qd t),
       y₀.1 + (2 * m / dt) * y₀.2 + y₁.1 - (2 * m / dt) * y₁.2 +
         ∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) * U' (qd t)) := by
  intro qd
  have hc := contDiff_panelCubicHermite (E := ℝ) dt y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)
  have hqd''_cont : Continuous (iteratedDeriv 2 qd) := by
    have h2 : iteratedDeriv 2 qd = deriv (deriv qd) := by
      ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]; exact ((contDiff_succ_iff_deriv (n := 1)).1 (hc.of_le (by simp))).2.2.continuous_deriv
      le_rfl
  have hp1_cont : Continuous (fun t : ℝ ↦ (2 * t - dt) / dt) := by fun_prop
  have hi0_a : IntervalIntegrable (fun t ↦ m * iteratedDeriv 2 qd t) volume 0 dt :=
    (continuous_const.mul hqd''_cont).intervalIntegrable 0 dt
  have hi0_b : IntervalIntegrable (fun t ↦ U' (qd t)) volume 0 dt :=
    (hU'.comp hc.continuous).intervalIntegrable 0 dt
  have hi1_a : IntervalIntegrable (fun t ↦ m * (((2 * t - dt) / dt) * iteratedDeriv 2 qd t))
      volume 0 dt := (continuous_const.mul (hp1_cont.mul hqd''_cont)).intervalIntegrable 0 dt
  have hi1_b : IntervalIntegrable (fun t ↦ ((2 * t - dt) / dt) * U' (qd t)) volume 0 dt :=
    (hp1_cont.mul (hU'.comp hc.continuous)).intervalIntegrable 0 dt
  have hI1 := integral_iteratedDeriv_two_panelCubicHermite hdt y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)
  have hI3 := integral_p1_smul_iteratedDeriv_two_panelCubicHermite hdt
    y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m)
  simp only [smul_eq_mul] at hI3
  rw [nonlinearGalerkinResidual]
  have hdist : (fun t ↦ ((2 * t - dt) / dt) * (m * iteratedDeriv 2 qd t + U' (qd t))) =
      fun t ↦ m * (((2 * t - dt) / dt) * iteratedDeriv 2 qd t) +
        ((2 * t - dt) / dt) * U' (qd t) := by ext t; ring
  change (∫ t in (0 : ℝ)..dt, (m * iteratedDeriv 2 qd t + U' (qd t)),
    ∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) * (m * iteratedDeriv 2 qd t + U' (qd t))) = _
  rw [intervalIntegral.integral_add hi0_a hi0_b, intervalIntegral.integral_const_mul, hdist,
    intervalIntegral.integral_add hi1_a hi1_b, intervalIntegral.integral_const_mul,
    show qd = panelCubicHermite dt y₀.2 (y₀.1 / m) y₁.2 (y₁.1 / m) from rfl, hI1, hI3]
  ext
  · simp only [one_mul]; field_simp [hm]
  · dsimp; congr 1; field_simp [hm, hdt]; ring

/-- Strict Fréchet differentiability of `nonlinearGalerkinResidual` with explicit partial Jacobians
`nonlinearGalerkinLeftJacobian` and `nonlinearGalerkinRightJacobian`. -/
theorem hasStrictFDerivAt_nonlinearGalerkinResidual {m dt : ℝ} (hm : m ≠ 0) (hdt : dt ≠ 0)
    {U' : ℝ → ℝ} (hU' : ContDiff ℝ 1 U') (y₀ y₁ : ℝ × ℝ) :
    HasStrictFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ nonlinearGalerkinResidual m dt U' p.1 p.2)
      ((matrixToProdCLM (nonlinearGalerkinLeftJacobian m dt U' y₀ y₁)).comp
          (fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
        (matrixToProdCLM (nonlinearGalerkinRightJacobian m dt U' y₀ y₁)).comp
          (snd ℝ (ℝ × ℝ) (ℝ × ℝ))) (y₀, y₁) := by
  let pt : (ℝ × ℝ) × (ℝ × ℝ) := (y₀, y₁)
  have hw0 : ContDiff ℝ 1 (fun _ : ℝ ↦ (1 : ℝ)) := contDiff_const
  have hw1 : ContDiff ℝ 1 (fun t : ℝ ↦ (2 * t - dt) / dt) := by fun_prop
  have hI0 := hasStrictFDerivAt_weighted_hermite_integral m dt hw0 hU' pt
  have hI1 := hasStrictFDerivAt_weighted_hermite_integral m dt hw1 hU' pt
  have hlin0 : HasStrictFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.2.1 - p.1.1)
      ((fst ℝ ℝ ℝ).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ)) -
        (fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))) pt :=
    (hasStrictFDerivAt_fst.comp pt hasStrictFDerivAt_snd).sub
      (hasStrictFDerivAt_fst.comp pt hasStrictFDerivAt_fst)
  have hlin1 : HasStrictFDerivAt
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        p.1.1 + (2 * m / dt) * p.1.2 + p.2.1 - (2 * m / dt) * p.2.2)
      ((fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
        (2 * m / dt) • ((snd ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))) +
        (fst ℝ ℝ ℝ).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ)) -
        (2 * m / dt) • ((snd ℝ ℝ ℝ).comp (snd ℝ (ℝ × ℝ) (ℝ × ℝ)))) pt :=
    (((((hasStrictFDerivAt_fst.comp pt hasStrictFDerivAt_fst).add
      ((hasStrictFDerivAt_snd.comp pt hasStrictFDerivAt_fst).const_mul (2 * m / dt))).add
      (hasStrictFDerivAt_fst.comp pt hasStrictFDerivAt_snd)).sub
      ((hasStrictFDerivAt_snd.comp pt hasStrictFDerivAt_snd).const_mul (2 * m / dt)))).congr_fderiv
        (by refine ContinuousLinearMap.ext fun z ↦ ?_; simp)
  have hfn : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ nonlinearGalerkinResidual m dt U' p.1 p.2) =
      fun p ↦ (p.2.1 - p.1.1 + ∫ t in (0 : ℝ)..dt, 1 *
          U' (panelCubicHermite dt p.1.2 (p.1.1 / m) p.2.2 (p.2.1 / m) t),
        p.1.1 + (2 * m / dt) * p.1.2 + p.2.1 - (2 * m / dt) * p.2.2 +
          ∫ t in (0 : ℝ)..dt, ((2 * t - dt) / dt) *
            U' (panelCubicHermite dt p.1.2 (p.1.1 / m) p.2.2 (p.2.1 / m) t)) :=
    funext fun p ↦ nonlinearGalerkinResidual_closedForm hm hdt hU'.continuous p.1 p.2
  rw [hfn]
  refine ((hlin0.add hI0).prodMk (hlin1.add hI1)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨⟨dp₀, dq₀⟩, ⟨dp₁, dq₁⟩⟩ ↦ ?_
  ext <;> simp [pt, nonlinearGalerkinLeftJacobian, nonlinearGalerkinRightJacobian] <;> ring

private theorem integral_poly10_zero_one (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, f t = c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 +
      c₅ * t ^ 5 + c₆ * t ^ 6 + c₇ * t ^ 7 + c₈ * t ^ 8 + c₉ * t ^ 9 + c₁₀ * t ^ 10) :
    (∫ t in (0 : ℝ)..1, f t) = c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 +
      c₅ / 6 + c₆ / 7 + c₇ / 8 + c₈ / 9 + c₉ / 10 + c₁₀ / 11 := by
  let P : ℝ → ℝ := fun t ↦ c₀ * t + (c₁ / 2) * t ^ 2 + (c₂ / 3) * t ^ 3 + (c₃ / 4) * t ^ 4 +
    (c₄ / 5) * t ^ 5 + (c₅ / 6) * t ^ 6 + (c₆ / 7) * t ^ 7 + (c₇ / 8) * t ^ 8 +
    (c₈ / 9) * t ^ 9 + (c₉ / 10) * t ^ 10 + (c₁₀ / 11) * t ^ 11
  have hP (t : ℝ) : HasDerivAt P (f t) t := by
    rw [hf t]
    refine ((((((((((((hasDerivAt_id t).const_mul c₀).add
      ((hasDerivAt_pow 2 t).const_mul (c₁ / 2))).add
      ((hasDerivAt_pow 3 t).const_mul (c₂ / 3))).add
      ((hasDerivAt_pow 4 t).const_mul (c₃ / 4))).add
      ((hasDerivAt_pow 5 t).const_mul (c₄ / 5))).add
      ((hasDerivAt_pow 6 t).const_mul (c₅ / 6))).add
      ((hasDerivAt_pow 7 t).const_mul (c₆ / 7))).add
      ((hasDerivAt_pow 8 t).const_mul (c₇ / 8))).add
      ((hasDerivAt_pow 9 t).const_mul (c₈ / 9))).add
      ((hasDerivAt_pow 10 t).const_mul (c₉ / 10))).add
      ((hasDerivAt_pow 11 t).const_mul (c₁₀ / 11))).congr_deriv (by ring)
  have hf_cont : Continuous f := by rw [funext hf]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hP t)
    (hf_cont.intervalIntegrable 0 1)]
  dsimp [P]; ring

/-- Smooth quartic double-well potential $U_V(q) = -\frac{15}{2} q^2 + \frac{15}{2} q^4$ used to
witness failure of canonical symplecticity for the one-step variational integrator. -/
@[expose] noncomputable def nonlinearVariationalDoubleWellPotential (q : ℝ) : ℝ :=
  -(15 / 2 : ℝ) * q ^ 2 + (15 / 2 : ℝ) * q ^ 4

private theorem panelCubicHermite_parabola_unit (t : ℝ) :
    panelCubicHermite 1 (0 : ℝ) 0 1 2 t = t ^ 2 := by
  simp [panelCubicHermite_def, cubicHermiteN1_def, cubicHermiteN2_def, cubicHermiteN3_def,
    cubicHermiteN4_def]; ring

/-- **Nonlinear Double-Well Non-Symplecticity of the One-Step Variational Method**: for
$L(q, \dot{q}) = \frac{1}{2}\dot{q}^2 - U_V(q)$ with $U_V(q) = -\frac{15}{2}q^2 +
\frac{15}{2}q^4$ and $\Delta t = 1$, the panel $\mathbf{y}_0 = (0, 0) \mapsto \mathbf{y}_1 = (2, 1)$
solves `IsScalarOneStepVariationalStep` with nonsingular right partial Jacobian
($\det = -\frac{5}{154} \ne 0$), inducing a differentiable local step map $\phi_V$ whose phase-space
Jacobian has determinant $-\frac{53}{70} \ne 1$ and fails $J_{\phi_V}^\top J J_{\phi_V} = J$. -/
theorem nonlinearVariational_doubleWell_not_symplectic :
    let U := nonlinearVariationalDoubleWellPotential
    let L : ℝ × ℝ → ℝ := fun qv ↦ (1 / 2 : ℝ) * qv.2 ^ 2 - U qv.1
    IsScalarOneStepVariationalStep L 0 1 0 0 1 2 ∧
      (nonlinearVariationalRightJacobian 1 1 U (0, 0) (2, 1)).det = -5 / 154 ∧
      ∃ ϕ : ℝ × ℝ → ℝ × ℝ, ϕ (0, 0) = (2, 1) ∧ DifferentiableAt ℝ ϕ (0, 0) ∧
        (∀ᶠ y in 𝓝 (0, 0), IsScalarOneStepVariationalStep L 0 1 y.2 y.1 (ϕ y).2 (ϕ y).1) ∧
        (jacobianMatrix ϕ (0, 0)).det = -53 / 70 ∧
        (jacobianMatrix ϕ (0, 0)).transpose * canonicalJ * jacobianMatrix ϕ (0, 0) ≠ canonicalJ ∧
        ¬ SeparableSplitting.IsSymplecticFDerivAt ϕ (0, 0) := by
  intro U L
  have hU_c2 : ContDiff ℝ 2 U := by
    rw [show U = fun q : ℝ ↦ -(15 / 2 : ℝ) * q ^ 2 + (15 / 2 : ℝ) * q ^ 4 from rfl]; fun_prop
  have hdU : deriv U = fun q : ℝ ↦ -15 * q + 30 * q ^ 3 := funext fun q ↦
    ((((hasDerivAt_pow 2 q).const_mul (-(15 / 2 : ℝ))).add
      ((hasDerivAt_pow 4 q).const_mul (15 / 2 : ℝ))).congr_deriv (by ring)).deriv
  have hddU : deriv (deriv U) = fun q : ℝ ↦ -15 + 90 * q ^ 2 := funext fun q ↦ by
    rw [hdU]
    exact ((((hasDerivAt_id q).const_mul (-15 : ℝ)).add
      ((hasDerivAt_pow 3 q).const_mul (30 : ℝ))).congr_deriv (by ring)).deriv
  have hqd : panelCubicHermite 1 (0 : ℝ) (0 / 1) 1 (2 / 1) = fun t ↦ t ^ 2 := by
    ext t; simpa using panelCubicHermite_parabola_unit t
  have hres0 : nonlinearVariationalResidual 1 1 U (0, 0) (2, 1) = 0 := by
    rw [nonlinearVariationalResidual_closedForm one_ne_zero one_ne_zero (hU_c2.of_le (by norm_num))]
    simp only [hqd, hdU]
    have hI1 : (∫ t in (0 : ℝ)..1, cubicHermiteN2 1 t * (-15 * (t ^ 2) + 30 * (t ^ 2) ^ 3)) =
        -1 / 6 := by
      rw [integral_poly10_zero_one 0 0 0 (-15) 30 (-15) 0 30 (-60) 30 0
        (fun t ↦ by simp [cubicHermiteN2_def]; ring)]; norm_num
    have hI2 : (∫ t in (0 : ℝ)..1, cubicHermiteN4 1 t * (-15 * (t ^ 2) + 30 * (t ^ 2) ^ 3)) =
        1 / 6 := by
      rw [integral_poly10_zero_one 0 0 0 0 15 (-15) 0 0 (-30) 30 0
        (fun t ↦ by simp [cubicHermiteN4_def]; ring)]; norm_num
    rw [hI1, hI2]; ext <;> norm_num
  have hstep : IsScalarOneStepVariationalStep L 0 1 0 0 1 2 := by
    simpa [L] using (nonlinearVariationalResidual_eq_zero_iff 1 1 U (0, 0) (2, 1)).mp hres0
  let A := nonlinearVariationalRightJacobian 1 1 U (0, 0) (2, 1)
  let B := nonlinearVariationalLeftJacobian 1 1 U (0, 0) (2, 1)
  have hA00 : A 0 0 = -167 / 2310 := by
    simp only [A, nonlinearVariationalRightJacobian, Matrix.of_apply, hqd, hddU]
    rw [integral_poly10_zero_one 0 0 0 15 (-45) 45 (-15) (-90) 270 (-270) 90
      (fun t ↦ by simp [cubicHermiteN2_def, cubicHermiteN4_def]; ring)]; norm_num
  have hA01 : A 0 1 = -17 / 770 := by
    simp only [A, nonlinearVariationalRightJacobian, Matrix.of_apply, hqd, hddU]
    rw [integral_poly10_zero_one 0 0 0 (-45) 120 (-105) 30 270 (-720) 630 (-180)
      (fun t ↦ by simp [cubicHermiteN2_def, cubicHermiteN3_def]; ring)]; norm_num
  have hA10 : A 1 0 = 109 / 1155 := by
    simp only [A, nonlinearVariationalRightJacobian, Matrix.of_apply, hqd, hddU]
    rw [integral_poly10_zero_one 0 0 0 0 (-15) 30 (-15) 0 90 (-180) 90
      (fun t ↦ by simp [cubicHermiteN4_def]; ring)]; norm_num
  have hA11 : A 1 1 = 184 / 385 := by
    simp only [A, nonlinearVariationalRightJacobian, Matrix.of_apply, hqd, hddU]
    rw [integral_poly10_zero_one 0 0 0 0 45 (-75) 30 0 (-270) 450 (-180)
      (fun t ↦ by simp [cubicHermiteN4_def, cubicHermiteN3_def]; ring)]; norm_num
  have hB00 : B 0 0 = 274 / 1155 := by
    simp only [B, nonlinearVariationalLeftJacobian, Matrix.of_apply, hqd, hddU]
    rw [integral_poly10_zero_one 0 0 (-15) 60 (-90) 60 75 (-360) 540 (-360) 90
      (fun t ↦ by simp [cubicHermiteN2_def]; ring)]; norm_num
  have hB01 : B 0 1 = 81 / 110 := by
    simp only [B, nonlinearVariationalLeftJacobian, Matrix.of_apply, hqd, hddU]
    rw [integral_poly10_zero_one 0 (-15) 30 30 (-120) 195 (-210) (-180) 720 (-630) 180
      (fun t ↦ by simp [cubicHermiteN2_def, cubicHermiteN1_def]; ring)]; norm_num
  have hB10 : B 1 0 = -167 / 2310 := by
    simp only [B, nonlinearVariationalLeftJacobian, Matrix.of_apply, hqd, hddU]
    rw [integral_poly10_zero_one 0 0 0 15 (-45) 45 (-15) (-90) 270 (-270) 90
      (fun t ↦ by simp [cubicHermiteN4_def, cubicHermiteN2_def]; ring)]; norm_num
  have hB11 : B 1 1 = -93 / 770 := by
    simp only [B, nonlinearVariationalLeftJacobian, Matrix.of_apply, hqd, hddU]
    rw [integral_poly10_zero_one 0 0 15 (-15) (-45) 75 (-120) 90 270 (-450) 180
      (fun t ↦ by simp [cubicHermiteN4_def, cubicHermiteN1_def]; ring)]; norm_num
  have hAdet : A.det = -5 / 154 := by
    rw [Matrix.det_fin_two, hA00, hA01, hA10, hA11]; norm_num
  have hBdet : B.det = 53 / 2156 := by
    rw [Matrix.det_fin_two, hB00, hB01, hB10, hB11]; norm_num
  obtain ⟨_, ϕ, hϕ0, hϕeq, hϕd, _, hdetϕ, hJiff, hSiff⟩ :=
    implicitStep_symplectic_iff
      (hasStrictFDerivAt_nonlinearVariationalResidual one_ne_zero one_ne_zero hU_c2 (0, 0) (2, 1))
      hres0 (by rw [hAdet]; norm_num)
  rw [hAdet, hBdet] at hdetϕ hJiff hSiff
  have hdet_val : (jacobianMatrix ϕ (0, 0)).det = -53 / 70 := by rw [hdetϕ]; norm_num
  have hneq : (-5 / 154 : ℝ) ≠ 53 / 2156 := by norm_num
  refine ⟨hstep, hAdet, ϕ, hϕ0, hϕd.differentiableAt, ?_, hdet_val, mt hJiff.mp hneq,
    mt hSiff.mp hneq⟩
  exact hϕeq.mono fun y hy ↦ by
    simpa [L] using (nonlinearVariationalResidual_eq_zero_iff 1 1 U y (ϕ y)).mp hy

/-- Smooth quartic double-well potential $U_G(q) = -9 q^2 + 7 q^4$ used to witness failure of
canonical symplecticity for the one-step Petrov–Galerkin integrator. -/
@[expose] def nonlinearGalerkinDoubleWellPotential (q : ℝ) : ℝ := -9 * q ^ 2 + 7 * q ^ 4

/-- Restoring force $U_G'(q) = -18 q + 28 q^3$ of `nonlinearGalerkinDoubleWellPotential`. -/
@[expose] def nonlinearGalerkinDoubleWellDeriv (q : ℝ) : ℝ := -18 * q + 28 * q ^ 3

/-- **Nonlinear Double-Well Non-Symplecticity of the One-Step Petrov–Galerkin Method**: for
$\ddot{q} + U_G'(q) = 0$ with $U_G(q) = -9q^2 + 7q^4$ and $\Delta t = 1$, the panel
$\mathbf{y}_0 = (0, 0) \mapsto \mathbf{y}_1 = (2, 1)$ solves `IsScalarOneStepGalerkinStep` with
nonsingular right partial Jacobian ($\det = \frac{34}{15} \ne 0$), inducing a differentiable local
step map $\phi_G$ whose phase-space Jacobian has determinant $-\frac{64}{85} \ne 1$ and fails
$J_{\phi_G}^\top J J_{\phi_G} = J$. -/
theorem nonlinearGalerkin_doubleWell_not_symplectic :
    let U := nonlinearGalerkinDoubleWellPotential
    let U' := nonlinearGalerkinDoubleWellDeriv
    deriv U = U' ∧
      IsScalarOneStepGalerkinStep (fun q _ q'' ↦ q'' + U' q) 1 0 0 1 2 ∧
      (nonlinearGalerkinRightJacobian 1 1 U' (0, 0) (2, 1)).det = 34 / 15 ∧
      ∃ ϕ : ℝ × ℝ → ℝ × ℝ, ϕ (0, 0) = (2, 1) ∧ DifferentiableAt ℝ ϕ (0, 0) ∧
        (∀ᶠ y in 𝓝 (0, 0),
          IsScalarOneStepGalerkinStep (fun q _ q'' ↦ q'' + U' q) 1 y.2 y.1 (ϕ y).2 (ϕ y).1) ∧
        (jacobianMatrix ϕ (0, 0)).det = -64 / 85 ∧
        (jacobianMatrix ϕ (0, 0)).transpose * canonicalJ * jacobianMatrix ϕ (0, 0) ≠ canonicalJ ∧
        ¬ SeparableSplitting.IsSymplecticFDerivAt ϕ (0, 0) := by
  intro U U'
  have hdU : deriv U = U' := funext fun q ↦
    ((((hasDerivAt_pow 2 q).const_mul (-9 : ℝ)).add
      ((hasDerivAt_pow 4 q).const_mul (7 : ℝ))).congr_deriv
        (by dsimp [U', nonlinearGalerkinDoubleWellDeriv]; ring)).deriv
  have hU'_c1 : ContDiff ℝ 1 U' := by
    rw [show U' = fun q : ℝ ↦ -18 * q + 28 * q ^ 3 from rfl]; fun_prop
  have hdU' : deriv U' = fun q : ℝ ↦ -18 + 84 * q ^ 2 := funext fun q ↦
    ((((hasDerivAt_id q).const_mul (-18 : ℝ)).add
      ((hasDerivAt_pow 3 q).const_mul (28 : ℝ))).congr_deriv (by ring)).deriv
  have hqd : panelCubicHermite 1 (0 : ℝ) (0 / 1) 1 (2 / 1) = fun t ↦ t ^ 2 := by
    ext t; simpa using panelCubicHermite_parabola_unit t
  have hres0 : nonlinearGalerkinResidual 1 1 U' (0, 0) (2, 1) = 0 := by
    rw [nonlinearGalerkinResidual_closedForm one_ne_zero one_ne_zero hU'_c1.continuous]
    simp only [hqd, U', nonlinearGalerkinDoubleWellDeriv]
    have hI0 : (∫ t in (0 : ℝ)..1, 1 * (-18 * (t ^ 2) + 28 * (t ^ 2) ^ 3)) = -2 := by
      rw [integral_poly10_zero_one 0 0 (-18) 0 0 0 28 0 0 0 0 (fun t ↦ by ring)]; norm_num
    have hI1 : (∫ t in (0 : ℝ)..1, ((2 * t - 1) / 1) * (-18 * (t ^ 2) + 28 * (t ^ 2) ^ 3)) = 0 := by
      rw [integral_poly10_zero_one 0 0 18 (-36) 0 0 (-28) 56 0 0 0 (fun t ↦ by ring)]; norm_num
    rw [hI0, hI1]; ext <;> norm_num
  have hstep : IsScalarOneStepGalerkinStep (fun q _ q'' ↦ q'' + U' q) 1 0 0 1 2 := by
    simpa using (nonlinearGalerkinResidual_eq_zero_iff 1 1 U' (0, 0) (2, 1)).mp hres0
  let A := nonlinearGalerkinRightJacobian 1 1 U' (0, 0) (2, 1)
  let B := nonlinearGalerkinLeftJacobian 1 1 U' (0, 0) (2, 1)
  have hA00 : A 0 0 = 1 := by
    simp only [A, nonlinearGalerkinRightJacobian, Matrix.of_apply, hqd, hdU']
    rw [integral_poly10_zero_one 0 0 18 (-18) 0 0 (-84) 84 0 0 0
      (fun t ↦ by simp [cubicHermiteN4_def]; ring)]; norm_num
  have hA01 : A 0 1 = 6 := by
    simp only [A, nonlinearGalerkinRightJacobian, Matrix.of_apply, hqd, hdU']
    rw [integral_poly10_zero_one 0 0 (-54) 36 0 0 252 (-168) 0 0 0
      (fun t ↦ by simp [cubicHermiteN3_def]; ring)]; norm_num
  have hA10 : A 1 0 = 7 / 15 := by
    simp only [A, nonlinearGalerkinRightJacobian, Matrix.of_apply, hqd, hdU']
    rw [integral_poly10_zero_one 0 0 (-18) 54 (-36) 0 84 (-252) 168 0 0
      (fun t ↦ by simp [cubicHermiteN4_def]; ring)]; norm_num
  have hA11 : A 1 1 = 76 / 15 := by
    simp only [A, nonlinearGalerkinRightJacobian, Matrix.of_apply, hqd, hdU']
    rw [integral_poly10_zero_one 0 0 54 (-144) 72 0 (-252) 672 (-336) 0 0
      (fun t ↦ by simp [cubicHermiteN3_def]; ring)]; norm_num
  have hB00 : B 0 0 = -2 := by
    simp only [B, nonlinearGalerkinLeftJacobian, Matrix.of_apply, hqd, hdU']
    rw [integral_poly10_zero_one 0 (-18) 36 (-18) 0 84 (-168) 84 0 0 0
      (fun t ↦ by simp [cubicHermiteN2_def]; ring)]; norm_num
  have hB01 : B 0 1 = -36 / 5 := by
    simp only [B, nonlinearGalerkinLeftJacobian, Matrix.of_apply, hqd, hdU']
    rw [integral_poly10_zero_one (-18) 0 54 (-36) 84 0 (-252) 168 0 0 0
      (fun t ↦ by simp [cubicHermiteN1_def]; ring)]; norm_num
  have hB10 : B 1 0 = 22 / 15 := by
    simp only [B, nonlinearGalerkinLeftJacobian, Matrix.of_apply, hqd, hdU']
    rw [integral_poly10_zero_one 0 18 (-72) 90 (-36) (-84) 336 (-420) 168 0 0
      (fun t ↦ by simp [cubicHermiteN2_def]; ring)]; norm_num
  have hB11 : B 1 1 = 92 / 15 := by
    simp only [B, nonlinearGalerkinLeftJacobian, Matrix.of_apply, hqd, hdU']
    rw [integral_poly10_zero_one 18 (-36) (-54) 144 (-156) 168 252 (-672) 336 0 0
      (fun t ↦ by simp [cubicHermiteN1_def]; ring)]; norm_num
  have hAdet : A.det = 34 / 15 := by
    rw [Matrix.det_fin_two, hA00, hA01, hA10, hA11]; norm_num
  have hBdet : B.det = -128 / 75 := by
    rw [Matrix.det_fin_two, hB00, hB01, hB10, hB11]; norm_num
  obtain ⟨_, ϕ, hϕ0, hϕeq, hϕd, _, hdetϕ, hJiff, hSiff⟩ :=
    implicitStep_symplectic_iff
      (hasStrictFDerivAt_nonlinearGalerkinResidual one_ne_zero one_ne_zero hU'_c1 (0, 0) (2, 1))
      hres0 (by rw [hAdet]; norm_num)
  rw [hAdet, hBdet] at hdetϕ hJiff hSiff
  have hdet_val : (jacobianMatrix ϕ (0, 0)).det = -64 / 85 := by rw [hdetϕ]; norm_num
  have hneq : (34 / 15 : ℝ) ≠ -128 / 75 := by norm_num
  refine ⟨hdU, hstep, hAdet, ϕ, hϕ0, hϕd.differentiableAt, ?_, hdet_val, mt hJiff.mp hneq,
    mt hSiff.mp hneq⟩
  exact hϕeq.mono fun y hy ↦ by
    simpa using (nonlinearGalerkinResidual_eq_zero_iff 1 1 U' y (ϕ y)).mp hy

end NonlinearPotentials

end Papers.arxiv_2201_07327
