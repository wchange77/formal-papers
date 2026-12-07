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

public import PaperLib.Optimization.Control.BoxLinearProgram
public import Papers.arxiv_2411_09655.AdjointQoI
public import Papers.arxiv_2411_09655.BenchmarkModels
public import Papers.arxiv_2411_09655.HodgkinHuxley
public import Papers.arxiv_2411_09655.PerturbationBounds

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Sensitivity-Based Error Estimation for Quantities of Interest

Adjoint sensitivity error estimation for Bolza quantities of interest via $L^\infty$ symmetric-box
linear programming, equivalence of Carathéodory and $L^\infty$ box linear programs, analytical
sign-selection optimality and weighted-$L^1$ objective value, componentwise and norm model-error
bounds, the quadratic tracking factor-of-two identity for Hodgkin–Huxley voltage tracking, and
joint domain instantiation on `zermeloBoundedDynamics` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_09655.qoiErrorMeasure`, `Papers.arxiv_2411_09655.IsOptimalQoILP0`,
  `Papers.arxiv_2411_09655.IsOptimalQoILP`, `Papers.arxiv_2411_09655.qoiLP0_equiv_qoiLP`,
  `Papers.arxiv_2411_09655.IsQoISignSelection`,
  `Papers.arxiv_2411_09655.isOptimalQoILP_of_isQoISignSelection`.
* `Papers.arxiv_2411_09655.qoi_sensitivity_error_bound`,
  `Papers.arxiv_2411_09655.qoi_sensitivity_error_bound_of_norm_constraints`,
  `Papers.arxiv_2411_09655.fderiv_trackingQoI_sub_two_mul_diff`,
  `Papers.arxiv_2411_09655.hhVoltageTrackingQoI_factor_of_two`,
  `Papers.arxiv_2411_09655.zermeloBounded_joint_qoi_error_bound_instantiation`,
  `Papers.arxiv_2411_09655.qoi_error_bound_strict_pos_witness`.

## Source correspondence

* `M172956.tex` (`M172956.tex:932–1043`):
  `\label{sec:ODE_sensitivity_qoi}`, `\label{rem:Refinement:ODE:control-constraints-norm-QoI}`.
* `M172956_supplement.tex` (`M172956_supplement.tex:336–371`):
  `\label{eq:HH_QoI}`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2411_09655

/-! ### 1. QoI error measure and adjoint-based linear programs -/
section QoIErrorAndLinearPrograms
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {t₀ t_f : ℝ}
  {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
  {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
section ErrorMeasure
variable (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι) (hf : HasDynamicsC1Assumptions t₀ t_f f)
  (hl : HasLagrangianC1Assumptions t₀ t_f l)
/-- Reduced QoI error $|\widetilde{q}(\widehat{\mathbf{g}}) - \widetilde{q}(\mathbf{g}_*)|$. -/
noncomputable def qoiErrorMeasure (φ : EuclideanSpace ℝ ι → ℝ)
    (g_hat g_star : ComponentSpace t₀ t_f ι κ 2) : ℝ :=
  |reducedQoI ht x₀ hf hl φ g_hat - reducedQoI ht x₀ hf hl φ g_star|
theorem qoiErrorMeasure_def (φ : EuclideanSpace ℝ ι → ℝ) : qoiErrorMeasure ht x₀ hf hl φ =
    fun g_hat g_star ↦ |reducedQoI ht x₀ hf hl φ g_hat - reducedQoI ht x₀ hf hl φ g_star| := by rfl
@[simp, grind =] theorem qoiErrorMeasure_apply (φ : EuclideanSpace ℝ ι → ℝ)
    (g_hat g_star : ComponentSpace t₀ t_f ι κ 2) : qoiErrorMeasure ht x₀ hf hl φ g_hat g_star =
      |reducedQoI ht x₀ hf hl φ g_hat - reducedQoI ht x₀ hf hl φ g_star| := by rfl
/-- Coupled state-and-component representation of `qoiErrorMeasure`. -/
theorem qoiErrorMeasure_eq_abs_qoiFunctional_sub (φ : EuclideanSpace ℝ ι → ℝ)
    (g_hat g_star : ComponentSpace t₀ t_f ι κ 2) : qoiErrorMeasure ht x₀ hf hl φ g_hat g_star =
      |qoiFunctional ht hl φ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat, g_hat) -
        qoiFunctional ht hl φ
          (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_star, g_star)| := by simp
theorem qoiErrorMeasure_self (φ : EuclideanSpace ℝ ι → ℝ)
    (g : ComponentSpace t₀ t_f ι κ 2) : qoiErrorMeasure ht x₀ hf hl φ g g = 0 := by simp
/-- Nominal-trajectory adjoint integral representation of the linearized QoI error magnitude. -/
theorem abs_fderiv_reducedQoI_sub_eq_adjoint_integral {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ 1 φ) {g_hat : ComponentSpace t₀ t_f ι κ 2}
    (g_star : ComponentSpace t₀ t_f ι κ 2) {lam_hat : Sobolev.W1InfVec t₀ t_f ι}
    (hlam : IsQoIAdjointSol ht f l φ
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat) g_hat lam_hat) :
    let x_hat := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat
    |fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_hat (g_hat - g_star)| =
      |∫ t in t₀..t_f, ⟪qoiAdjointWeight f l x_hat g_hat lam_hat t,
        (g_hat - g_star).rep t (Sobolev.vecValueLpL t₀ t_f ι x_hat t)⟫_ℝ| := by
  dsimp only
  rw [fderiv_reducedQoI_eq_adjoint_integral_of_isQoIAdjointSol ht x₀ hf hl hφ hlam (g_hat - g_star)]
/-- Specialization of `abs_fderiv_reducedQoI_sub_eq_adjoint_integral` to `qoiAdjointSol`. -/
theorem abs_fderiv_reducedQoI_sub_eq_qoiAdjointSol_integral {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ 1 φ) (g_hat g_star : ComponentSpace t₀ t_f ι κ 2) :
    let x_hat := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat
    |fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_hat (g_hat - g_star)| =
      |∫ t in t₀..t_f, ⟪qoiAdjointWeight f l x_hat g_hat (qoiAdjointSol ht hf hl φ x_hat g_hat) t,
        (g_hat - g_star).rep t (Sobolev.vecValueLpL t₀ t_f ι x_hat t)⟫_ℝ| :=
  abs_fderiv_reducedQoI_sub_eq_adjoint_integral ht x₀ hf hl hφ g_star
    (isQoIAdjointSol_qoiAdjointSol ht hf hl φ _ g_hat)
end ErrorMeasure

/-- Objective of the Carathéodory perturbation maximization problem. -/
noncomputable def qoiLP0Objective (t₀ t_f : ℝ) (w : ℝ → EuclideanSpace ℝ κ)
    (x_hat : Sobolev.W1InfVec t₀ t_f ι) (δg : ComponentSpace t₀ t_f ι κ 2) : ℝ :=
  |∫ t in t₀..t_f, ⟪w t, δg.rep t (Sobolev.vecValueLpL t₀ t_f ι x_hat t)⟫_ℝ|
theorem qoiLP0Objective_def (t₀ t_f : ℝ) (w : ℝ → EuclideanSpace ℝ κ)
    (x_hat : Sobolev.W1InfVec t₀ t_f ι) : qoiLP0Objective t₀ t_f w x_hat = fun δg ↦
      |∫ t in t₀..t_f, ⟪w t, δg.rep t (Sobolev.vecValueLpL t₀ t_f ι x_hat t)⟫_ℝ| := by rfl
@[simp, grind =] theorem qoiLP0Objective_apply (t₀ t_f : ℝ) (w : ℝ → EuclideanSpace ℝ κ)
    (x_hat : Sobolev.W1InfVec t₀ t_f ι) (δg : ComponentSpace t₀ t_f ι κ 2) :
    qoiLP0Objective t₀ t_f w x_hat δg =
      |∫ t in t₀..t_f, ⟪w t, δg.rep t (Sobolev.vecValueLpL t₀ t_f ι x_hat t)⟫_ℝ| := by rfl
/-- Symmetric componentwise box-feasibility predicate along `x_hat` for `δg ∈ ComponentSpace`. -/
def IsFeasibleQoILP0 (t₀ t_f : ℝ) (x_hat : Sobolev.W1InfVec t₀ t_f ι)
    (eps_traj : ℝ → EuclideanSpace ℝ κ) (δg : ComponentSpace t₀ t_f ι κ 2) : Prop :=
  OptimalControl.IsSymmBoxBounded (volume.restrict (Ioo t₀ t_f)) eps_traj
    (fun t ↦ δg.rep t (Sobolev.vecValueLpL t₀ t_f ι x_hat t))
theorem isFeasibleQoILP0_def (t₀ t_f : ℝ) (x_hat : Sobolev.W1InfVec t₀ t_f ι)
    (eps_traj : ℝ → EuclideanSpace ℝ κ) (δg : ComponentSpace t₀ t_f ι κ 2) :
    IsFeasibleQoILP0 t₀ t_f x_hat eps_traj δg = OptimalControl.IsSymmBoxBounded
      (volume.restrict (Ioo t₀ t_f)) eps_traj
      (fun t ↦ δg.rep t (Sobolev.vecValueLpL t₀ t_f ι x_hat t)) := by rfl
@[simp, grind =] theorem isFeasibleQoILP0_iff {x_hat : Sobolev.W1InfVec t₀ t_f ι}
    {eps_traj : ℝ → EuclideanSpace ℝ κ} {δg : ComponentSpace t₀ t_f ι κ 2} :
    IsFeasibleQoILP0 t₀ t_f x_hat eps_traj δg ↔ OptimalControl.IsSymmBoxBounded
      (volume.restrict (Ioo t₀ t_f)) eps_traj
      (fun t ↦ δg.rep t (Sobolev.vecValueLpL t₀ t_f ι x_hat t)) := by rfl
/-- Global optimality predicate for the Carathéodory perturbation maximization problem. -/
def IsOptimalQoILP0 (t₀ t_f : ℝ) (w : ℝ → EuclideanSpace ℝ κ) (x_hat : Sobolev.W1InfVec t₀ t_f ι)
    (eps_traj : ℝ → EuclideanSpace ℝ κ) (δg : ComponentSpace t₀ t_f ι κ 2) : Prop :=
  IsFeasibleQoILP0 t₀ t_f x_hat eps_traj δg ∧ ∀ δg', IsFeasibleQoILP0 t₀ t_f x_hat eps_traj δg' →
    qoiLP0Objective t₀ t_f w x_hat δg' ≤ qoiLP0Objective t₀ t_f w x_hat δg
theorem isOptimalQoILP0_def (t₀ t_f : ℝ) (w : ℝ → EuclideanSpace ℝ κ)
    (x_hat : Sobolev.W1InfVec t₀ t_f ι) (eps_traj : ℝ → EuclideanSpace ℝ κ)
    (δg : ComponentSpace t₀ t_f ι κ 2) : IsOptimalQoILP0 t₀ t_f w x_hat eps_traj δg =
      (IsFeasibleQoILP0 t₀ t_f x_hat eps_traj δg ∧
        ∀ δg', IsFeasibleQoILP0 t₀ t_f x_hat eps_traj δg' →
          qoiLP0Objective t₀ t_f w x_hat δg' ≤ qoiLP0Objective t₀ t_f w x_hat δg) := by rfl
@[simp, grind =] theorem isOptimalQoILP0_iff {w eps_traj : ℝ → EuclideanSpace ℝ κ}
    {x_hat : Sobolev.W1InfVec t₀ t_f ι} {δg : ComponentSpace t₀ t_f ι κ 2} :
    IsOptimalQoILP0 t₀ t_f w x_hat eps_traj δg ↔ IsFeasibleQoILP0 t₀ t_f x_hat eps_traj δg ∧
      ∀ δg', IsFeasibleQoILP0 t₀ t_f x_hat eps_traj δg' →
        qoiLP0Objective t₀ t_f w x_hat δg' ≤ qoiLP0Objective t₀ t_f w x_hat δg := by rfl
/-- Objective of the $L^\infty$ symmetric-box linear program. -/
noncomputable def qoiLPObjective (t₀ t_f : ℝ) (w δ : ℝ → EuclideanSpace ℝ κ) : ℝ :=
  |∫ t in t₀..t_f, ⟪w t, δ t⟫_ℝ|
theorem qoiLPObjective_def (t₀ t_f : ℝ) (w : ℝ → EuclideanSpace ℝ κ) :
    qoiLPObjective t₀ t_f w = fun δ ↦ |∫ t in t₀..t_f, ⟪w t, δ t⟫_ℝ| := by rfl
@[simp, grind =] theorem qoiLPObjective_apply (t₀ t_f : ℝ) (w δ : ℝ → EuclideanSpace ℝ κ) :
    qoiLPObjective t₀ t_f w δ = |∫ t in t₀..t_f, ⟪w t, δ t⟫_ℝ| := by rfl
theorem qoiLPObjective_neg (t₀ t_f : ℝ) (w δ : ℝ → EuclideanSpace ℝ κ) :
    qoiLPObjective t₀ t_f w (-δ) = qoiLPObjective t₀ t_f w δ := by
  simp [Pi.neg_apply, inner_neg_right, intervalIntegral.integral_neg]
/-- Feasibility predicate for the $L^\infty$ symmetric-box linear program. -/
def IsFeasibleQoILP (t₀ t_f : ℝ) (eps_traj δ : ℝ → EuclideanSpace ℝ κ) : Prop :=
  MemLp δ ∞ (volume.restrict (Ioo t₀ t_f)) ∧
    OptimalControl.IsSymmBoxBounded (volume.restrict (Ioo t₀ t_f)) eps_traj δ
theorem isFeasibleQoILP_def (t₀ t_f : ℝ) (eps_traj δ : ℝ → EuclideanSpace ℝ κ) :
    IsFeasibleQoILP t₀ t_f eps_traj δ = (MemLp δ ∞ (volume.restrict (Ioo t₀ t_f)) ∧
      OptimalControl.IsSymmBoxBounded (volume.restrict (Ioo t₀ t_f)) eps_traj δ) := by rfl
@[simp, grind =] theorem isFeasibleQoILP_iff {eps_traj δ : ℝ → EuclideanSpace ℝ κ} :
    IsFeasibleQoILP t₀ t_f eps_traj δ ↔ MemLp δ ∞ (volume.restrict (Ioo t₀ t_f)) ∧
      OptimalControl.IsSymmBoxBounded (volume.restrict (Ioo t₀ t_f)) eps_traj δ := by rfl
theorem isFeasibleQoILP_neg_iff {eps_traj δ : ℝ → EuclideanSpace ℝ κ} :
    IsFeasibleQoILP t₀ t_f eps_traj (-δ) ↔ IsFeasibleQoILP t₀ t_f eps_traj δ := by
  rw [isFeasibleQoILP_iff, isFeasibleQoILP_iff]
  exact ⟨fun ⟨hLp, hb⟩ ↦ ⟨by simpa using hLp.neg, OptimalControl.isSymmBoxBounded_neg_iff.mp hb⟩,
    fun ⟨hLp, hb⟩ ↦ ⟨hLp.neg, hb.neg⟩⟩
/-- Global optimality predicate for the $L^\infty$ symmetric-box linear program. -/
def IsOptimalQoILP (t₀ t_f : ℝ) (w eps_traj δ : ℝ → EuclideanSpace ℝ κ) : Prop :=
  IsFeasibleQoILP t₀ t_f eps_traj δ ∧ ∀ δ', IsFeasibleQoILP t₀ t_f eps_traj δ' →
    qoiLPObjective t₀ t_f w δ' ≤ qoiLPObjective t₀ t_f w δ
theorem isOptimalQoILP_def (t₀ t_f : ℝ) (w eps_traj δ : ℝ → EuclideanSpace ℝ κ) :
    IsOptimalQoILP t₀ t_f w eps_traj δ = (IsFeasibleQoILP t₀ t_f eps_traj δ ∧
      ∀ δ', IsFeasibleQoILP t₀ t_f eps_traj δ' →
        qoiLPObjective t₀ t_f w δ' ≤ qoiLPObjective t₀ t_f w δ) := by rfl
@[simp, grind =] theorem isOptimalQoILP_iff {w eps_traj δ : ℝ → EuclideanSpace ℝ κ} :
    IsOptimalQoILP t₀ t_f w eps_traj δ ↔ IsFeasibleQoILP t₀ t_f eps_traj δ ∧
      ∀ δ', IsFeasibleQoILP t₀ t_f eps_traj δ' →
        qoiLPObjective t₀ t_f w δ' ≤ qoiLPObjective t₀ t_f w δ := by rfl
theorem isOptimalQoILP_neg_iff {w eps_traj δ : ℝ → EuclideanSpace ℝ κ} :
    IsOptimalQoILP t₀ t_f w eps_traj (-δ) ↔ IsOptimalQoILP t₀ t_f w eps_traj δ := by
  simp only [isOptimalQoILP_iff, isFeasibleQoILP_neg_iff, qoiLPObjective_neg]
private lemma qoiLPObjective_eq_abs_integral_Ioo (ht : t₀ ≤ t_f) (w δ : ℝ → EuclideanSpace ℝ κ) :
    qoiLPObjective t₀ t_f w δ = |∫ t, ⟪w t, δ t⟫_ℝ ∂volume.restrict (Ioo t₀ t_f)| := by
  rw [qoiLPObjective_apply, intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
/-- Exact equivalence between `IsOptimalQoILP` and `OptimalControl.IsSymmBoxMaxOptimal`. -/
theorem isOptimalQoILP_iff_isSymmBoxMaxOptimal (ht : t₀ ≤ t_f)
    {w eps_traj δ : ℝ → EuclideanSpace ℝ κ} : IsOptimalQoILP t₀ t_f w eps_traj δ ↔
      OptimalControl.IsSymmBoxMaxOptimal (volume.restrict (Ioo t₀ t_f)) w eps_traj δ := by
  simp only [isOptimalQoILP_iff, isFeasibleQoILP_iff, OptimalControl.isSymmBoxMaxOptimal_iff,
    and_assoc, and_imp, qoiLPObjective_eq_abs_integral_Ioo ht]
end QoIErrorAndLinearPrograms

/-! ### 2. Equivalence of `(QoI-LP0)` and `(QoI-LP)` and analytical three-branch solution -/
section QoILPEquivalenceAndSolution
/-- Three-branch componentwise sign-selection predicate characterizing analytical solutions of the
symmetric-box QoI linear program. -/
def IsQoISignSelection {κ : Type*} (t₀ t_f : ℝ) (w eps_traj δ : ℝ → EuclideanSpace ℝ κ) : Prop :=
  AEStronglyMeasurable δ (volume.restrict (Ioo t₀ t_f)) ∧ ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
    ∀ i : κ, (0 < w t i → δ t i = eps_traj t i) ∧ (w t i < 0 → δ t i = -eps_traj t i) ∧
      (w t i = 0 → -eps_traj t i ≤ δ t i ∧ δ t i ≤ eps_traj t i)
theorem isQoISignSelection_def {κ : Type*} (t₀ t_f : ℝ) (w eps_traj δ : ℝ → EuclideanSpace ℝ κ) :
    IsQoISignSelection t₀ t_f w eps_traj δ =
      (AEStronglyMeasurable δ (volume.restrict (Ioo t₀ t_f)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ i : κ, (0 < w t i → δ t i = eps_traj t i) ∧
          (w t i < 0 → δ t i = -eps_traj t i) ∧
          (w t i = 0 → -eps_traj t i ≤ δ t i ∧ δ t i ≤ eps_traj t i)) := by rfl
@[simp, grind =] theorem isQoISignSelection_iff {κ : Type*} {t₀ t_f : ℝ}
    {w eps_traj δ : ℝ → EuclideanSpace ℝ κ} : IsQoISignSelection t₀ t_f w eps_traj δ ↔
      AEStronglyMeasurable δ (volume.restrict (Ioo t₀ t_f)) ∧ ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
        ∀ i : κ, (0 < w t i → δ t i = eps_traj t i) ∧ (w t i < 0 → δ t i = -eps_traj t i) ∧
          (w t i = 0 → -eps_traj t i ≤ δ t i ∧ δ t i ≤ eps_traj t i) := by rfl
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {t₀ t_f : ℝ}
/-- Pulling back any feasible Carathéodory perturbation `δg` along `x_hat` via `evalAlong` yields a
feasible $L^\infty$ box perturbation with identical objective value. -/
theorem isFeasibleQoILP_evalAlong_of_isFeasibleQoILP0 (ht : t₀ ≤ t_f)
    (w : ℝ → EuclideanSpace ℝ κ) {x_hat : Sobolev.W1InfVec t₀ t_f ι}
    {eps_traj : ℝ → EuclideanSpace ℝ κ} {δg : ComponentSpace t₀ t_f ι κ 2}
    (hfeas : IsFeasibleQoILP0 t₀ t_f x_hat eps_traj δg) :
    let δ := MeasureTheory.CaratheodoryCk.evalAlong (Sobolev.vecValueLpL t₀ t_f ι x_hat) δg
    IsFeasibleQoILP t₀ t_f eps_traj δ ∧
      qoiLPObjective t₀ t_f w δ = qoiLP0Objective t₀ t_f w x_hat δg := by
  intro δ; have hae := MeasureTheory.CaratheodoryCk.coeFn_evalAlong
    (Sobolev.vecValueLpL t₀ t_f ι x_hat) δg
  rw [isFeasibleQoILP_iff]; refine ⟨⟨Lp.memLp δ, OptimalControl.isSymmBoxBounded_iff.mpr ?_⟩, ?_⟩
  · filter_upwards [hae, OptimalControl.isSymmBoxBounded_iff.mp (isFeasibleQoILP0_iff.mp hfeas)]
      with t ht_eq hbox i; rw [ht_eq]; exact hbox i
  · rw [qoiLPObjective_eq_abs_integral_Ioo ht, qoiLP0Objective_apply,
      intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
    exact congrArg abs (integral_congr_ae (hae.mono fun t ↦ congrArg (⟪w t, ·⟫_ℝ)))
/-- Lifting any symmetric-box-bounded `Lp ⊤` perturbation via `constX` yields a feasible
Carathéodory perturbation for `IsFeasibleQoILP0` with identical objective value. -/
theorem isFeasibleQoILP0_constX_of_isFeasibleQoILP (ht : t₀ ≤ t_f) (w : ℝ → EuclideanSpace ℝ κ)
    (x_hat : Sobolev.W1InfVec t₀ t_f ι) {eps_traj : ℝ → EuclideanSpace ℝ κ}
    {hδ_lp : MeasureTheory.Lp (EuclideanSpace ℝ κ) ⊤ (volume.restrict (Ioo t₀ t_f))}
    (hbox : OptimalControl.IsSymmBoxBounded (volume.restrict (Ioo t₀ t_f)) eps_traj hδ_lp) :
    let δg := MeasureTheory.CaratheodoryCk.constX (EuclideanSpace ℝ ι) 2 hδ_lp
    IsFeasibleQoILP0 t₀ t_f x_hat eps_traj δg ∧
      qoiLP0Objective t₀ t_f w x_hat δg = qoiLPObjective t₀ t_f w hδ_lp := by
  intro δg; have hrep := MeasureTheory.CaratheodoryCk.rep_constX_ae (EuclideanSpace ℝ ι) 2 hδ_lp
  refine ⟨isFeasibleQoILP0_iff.mpr (OptimalControl.isSymmBoxBounded_iff.mpr ?_), ?_⟩
  · filter_upwards [hrep, OptimalControl.isSymmBoxBounded_iff.mp hbox] with t hr hb i
    rw [hr _]; exact hb i
  · rw [qoiLP0Objective_apply, intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
      qoiLPObjective_eq_abs_integral_Ioo ht]
    exact congrArg abs (integral_congr_ae (hrep.mono fun t hr ↦ congrArg (⟪w t, ·⟫_ℝ) (hr _)))
private lemma exists_isFeasibleQoILP0_of_isFeasibleQoILP (ht : t₀ ≤ t_f)
    (w : ℝ → EuclideanSpace ℝ κ) (x_hat : Sobolev.W1InfVec t₀ t_f ι)
    {eps_traj δ : ℝ → EuclideanSpace ℝ κ} (hfeas : IsFeasibleQoILP t₀ t_f eps_traj δ) :
    ∃ δg : ComponentSpace t₀ t_f ι κ 2, IsFeasibleQoILP0 t₀ t_f x_hat eps_traj δg ∧
      qoiLP0Objective t₀ t_f w x_hat δg = qoiLPObjective t₀ t_f w δ := by
  rcases isFeasibleQoILP_iff.mp hfeas with ⟨hLp, hbox⟩
  have hbox_lp : OptimalControl.IsSymmBoxBounded (volume.restrict (Ioo t₀ t_f)) eps_traj
      (hLp.toLp δ) := OptimalControl.isSymmBoxBounded_iff.mpr (by
    filter_upwards [hLp.coeFn_toLp, OptimalControl.isSymmBoxBounded_iff.mp hbox] with t hlp hb i
    rw [hlp]; exact hb i)
  obtain ⟨h0, hobj⟩ := isFeasibleQoILP0_constX_of_isFeasibleQoILP ht w x_hat hbox_lp
  refine ⟨_, h0, hobj.trans ?_⟩
  rw [qoiLPObjective_eq_abs_integral_Ioo ht, qoiLPObjective_eq_abs_integral_Ioo ht]
  exact congrArg abs (integral_congr_ae (hLp.coeFn_toLp.mono fun t ↦ congrArg (⟪w t, ·⟫_ℝ)))
/-- **Equivalence of the Carathéodory and $L^\infty$ box linear programs**: achievable objective
value sets coincide and `evalAlong` / `constX` give an exact correspondence of optimal solutions. -/
theorem qoiLP0_equiv_qoiLP (ht : t₀ ≤ t_f) (w : ℝ → EuclideanSpace ℝ κ)
    (x_hat : Sobolev.W1InfVec t₀ t_f ι) (eps_traj : ℝ → EuclideanSpace ℝ κ) :
    ({v : ℝ | ∃ δg, IsFeasibleQoILP0 t₀ t_f x_hat eps_traj δg ∧
        qoiLP0Objective t₀ t_f w x_hat δg = v} =
      {v : ℝ | ∃ δ, IsFeasibleQoILP t₀ t_f eps_traj δ ∧ qoiLPObjective t₀ t_f w δ = v}) ∧
    (∀ δg : ComponentSpace t₀ t_f ι κ 2, IsOptimalQoILP0 t₀ t_f w x_hat eps_traj δg ↔
      IsOptimalQoILP t₀ t_f w eps_traj
        (MeasureTheory.CaratheodoryCk.evalAlong (Sobolev.vecValueLpL t₀ t_f ι x_hat) δg)) ∧
    (∀ hδ_lp : MeasureTheory.Lp (EuclideanSpace ℝ κ) ⊤ (volume.restrict (Ioo t₀ t_f)),
      IsOptimalQoILP t₀ t_f w eps_traj hδ_lp ↔ IsOptimalQoILP0 t₀ t_f w x_hat eps_traj
        (MeasureTheory.CaratheodoryCk.constX (EuclideanSpace ℝ ι) 2 hδ_lp)) := by
  have heval_iff (δg : ComponentSpace t₀ t_f ι κ 2) :
      IsOptimalQoILP0 t₀ t_f w x_hat eps_traj δg ↔ IsOptimalQoILP t₀ t_f w eps_traj
        (MeasureTheory.CaratheodoryCk.evalAlong (Sobolev.vecValueLpL t₀ t_f ι x_hat) δg) := by
    rw [isOptimalQoILP0_iff, isOptimalQoILP_iff]; constructor
    · rintro ⟨hf0, hmax0⟩
      obtain ⟨hfeas, hobj⟩ := isFeasibleQoILP_evalAlong_of_isFeasibleQoILP0 ht w hf0
      refine ⟨hfeas, fun δ' hf' ↦ ?_⟩
      obtain ⟨δg', hf0', hobj'⟩ := exists_isFeasibleQoILP0_of_isFeasibleQoILP ht w x_hat hf'
      rw [← hobj', hobj]; exact hmax0 δg' hf0'
    · rintro ⟨hfeas, hmax⟩
      have hf0 : IsFeasibleQoILP0 t₀ t_f x_hat eps_traj δg :=
        isFeasibleQoILP0_iff.mpr (OptimalControl.isSymmBoxBounded_iff.mpr (by
          filter_upwards [MeasureTheory.CaratheodoryCk.coeFn_evalAlong
            (Sobolev.vecValueLpL t₀ t_f ι x_hat) δg, OptimalControl.isSymmBoxBounded_iff.mp
            (isFeasibleQoILP_iff.mp hfeas).2] with t heq hb i; rw [← heq]; exact hb i))
      obtain ⟨_, hobj⟩ := isFeasibleQoILP_evalAlong_of_isFeasibleQoILP0 ht w hf0
      refine ⟨hf0, fun δg' hf0' ↦ ?_⟩
      obtain ⟨hf', hobj'⟩ := isFeasibleQoILP_evalAlong_of_isFeasibleQoILP0 ht w hf0'
      rw [← hobj', ← hobj]; exact hmax _ hf'
  refine ⟨Set.ext fun v ↦ ⟨fun ⟨δg, hf0, h⟩ ↦ ?_, fun ⟨δ, hf1, h⟩ ↦ ?_⟩, heval_iff, fun hδ_lp ↦ by
    rw [heval_iff, MeasureTheory.CaratheodoryCk.evalAlong_constX]⟩
  · obtain ⟨hf1, hobj⟩ := isFeasibleQoILP_evalAlong_of_isFeasibleQoILP0 ht w hf0
    exact ⟨_, hf1, hobj.trans h⟩
  · obtain ⟨δg, hf0, hobj⟩ := exists_isFeasibleQoILP0_of_isFeasibleQoILP ht w x_hat hf1
    exact ⟨δg, hf0, hobj.trans h⟩
omit [Fintype κ] in
/-- `OptimalControl.symmBoxMaximizer` satisfies `IsQoISignSelection` when `0 ≤ eps_traj` a.e. -/
theorem isQoISignSelection_symmBoxMaximizer [Finite κ] {w eps_traj : ℝ → EuclideanSpace ℝ κ}
    (hw : AEStronglyMeasurable w (volume.restrict (Ioo t₀ t_f)))
    (hε_meas : AEStronglyMeasurable eps_traj (volume.restrict (Ioo t₀ t_f)))
    (hε_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ i : κ, 0 ≤ eps_traj t i) :
    IsQoISignSelection t₀ t_f w eps_traj (OptimalControl.symmBoxMaximizer w eps_traj) := by
  rw [isQoISignSelection_iff]
  refine ⟨OptimalControl.aestronglyMeasurable_symmBoxMaximizer hw hε_meas,
    hε_nonneg.mono fun t hεt i ↦ ⟨OptimalControl.symmBoxMaximizer_apply_of_pos,
      OptimalControl.symmBoxMaximizer_apply_of_neg, fun hz ↦ ?_⟩⟩
  rw [OptimalControl.symmBoxMaximizer_apply_of_eq_zero hz]; exact ⟨neg_nonpos.mpr (hεt i), hεt i⟩
/-- **Analytical Optimality of Three-Branch Sign Selections for the Symmetric-Box QoI LP.** -/
theorem isOptimalQoILP_of_isQoISignSelection (ht : t₀ < t_f)
    {w eps_traj δ_hat : ℝ → EuclideanSpace ℝ κ} (hw : IntegrableOn w (Icc t₀ t_f) volume)
    (hε : MemLp eps_traj ∞ (volume.restrict (Ioo t₀ t_f)))
    (hε_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ i : κ, 0 ≤ eps_traj t i)
    (hδ : IsQoISignSelection t₀ t_f w eps_traj δ_hat) :
    IsOptimalQoILP t₀ t_f w eps_traj δ_hat ∧ IsOptimalQoILP t₀ t_f w eps_traj (-δ_hat) ∧
      qoiLPObjective t₀ t_f w δ_hat = (∫ t in t₀..t_f, ∑ i : κ, |w t i| * eps_traj t i) ∧
      qoiLPObjective t₀ t_f w (-δ_hat) = ∫ t in t₀..t_f, ∑ i : κ, |w t i| * eps_traj t i := by
  have hw_ioo : Integrable w (volume.restrict (Ioo t₀ t_f)) := hw.mono_set Ioo_subset_Icc_self
  rcases isQoISignSelection_iff.mp hδ with ⟨hδ_meas, hsel_ae⟩
  have hbox : OptimalControl.IsSymmBoxBounded (volume.restrict (Ioo t₀ t_f)) eps_traj δ_hat := by
    rw [OptimalControl.isSymmBoxBounded_iff]; filter_upwards [hε_nonneg, hsel_ae] with t hεt hsel i
    rcases lt_trichotomy (w t i) 0 with hn | hz | hp
    · rw [(hsel i).2.1 hn]; exact ⟨le_rfl, by linarith [hεt i]⟩
    · exact (hsel i).2.2 hz
    · rw [(hsel i).1 hp]; exact ⟨by linarith [hεt i], le_rfl⟩
  have hinner_ae : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f),
      ⟪w t, δ_hat t⟫_ℝ = ∑ i : κ, |w t i| * eps_traj t i := by
    filter_upwards [hsel_ae] with t hsel
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rcases lt_trichotomy (w t i) 0 with hn | hz | hp
    · rw [(hsel i).2.1 hn, abs_of_neg hn]; ring
    · simp [hz]
    · rw [(hsel i).1 hp, abs_of_pos hp]; ring
  have hsign_ae : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ i : κ,
      w t i ≠ 0 → eps_traj t i ≠ 0 → δ_hat t i = Real.sign (w t i) * eps_traj t i := by
    filter_upwards [hsel_ae] with t hsel i hne _; rcases lt_trichotomy (w t i) 0 with hn | hz | hp
    · rw [(hsel i).2.1 hn, Real.sign_of_neg hn, neg_one_mul]
    · exact (hne hz).elim
    · rw [(hsel i).1 hp, Real.sign_of_pos hp, one_mul]
  have hopt : IsOptimalQoILP t₀ t_f w eps_traj δ_hat := by
    rw [isOptimalQoILP_iff_isSymmBoxMaxOptimal ht.le,
      OptimalControl.isSymmBoxMaxOptimal_iff_ae hw_ioo hε hε_nonneg]
    exact ⟨OptimalControl.memLp_top_of_isSymmBoxBounded hε hδ_meas hbox, hbox, Or.inl hsign_ae⟩
  have hval : qoiLPObjective t₀ t_f w δ_hat = ∫ t in t₀..t_f, ∑ i : κ, |w t i| * eps_traj t i := by
    rw [qoiLPObjective_eq_abs_integral_Ioo ht.le, integral_congr_ae hinner_ae,
      intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo, abs_of_nonneg]
    exact integral_nonneg_of_ae (hε_nonneg.mono fun t hεt ↦
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hεt i))
  exact ⟨hopt, isOptimalQoILP_neg_iff.mpr hopt, hval, by rw [qoiLPObjective_neg, hval]⟩
/-- **Analytical Optimality of `symmBoxMaximizer` for the Symmetric-Box QoI LP.** -/
theorem isOptimalQoILP_symmBoxMaximizer (ht : t₀ < t_f) {w eps_traj : ℝ → EuclideanSpace ℝ κ}
    (hw : IntegrableOn w (Icc t₀ t_f) volume)
    (hε : MemLp eps_traj ∞ (volume.restrict (Ioo t₀ t_f)))
    (hε_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ i : κ, 0 ≤ eps_traj t i) :
    IsOptimalQoILP t₀ t_f w eps_traj (OptimalControl.symmBoxMaximizer w eps_traj) ∧
      IsOptimalQoILP t₀ t_f w eps_traj (-OptimalControl.symmBoxMaximizer w eps_traj) ∧
      qoiLPObjective t₀ t_f w (OptimalControl.symmBoxMaximizer w eps_traj) =
        ∫ t in t₀..t_f, ∑ i : κ, |w t i| * eps_traj t i := by
  obtain ⟨h1, h2, h3, -⟩ := isOptimalQoILP_of_isQoISignSelection ht hw hε hε_nonneg
    (isQoISignSelection_symmBoxMaximizer (hw.mono_set Ioo_subset_Icc_self).aestronglyMeasurable
      hε.aestronglyMeasurable hε_nonneg); exact ⟨h1, h2, h3⟩
/-- Specialization of `isOptimalQoILP_symmBoxMaximizer` to `qoiAdjointWeight`. -/
theorem isOptimalQoILP_qoiAdjointWeight (ht : t₀ < t_f)
    {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (hl : HasLagrangianC1Assumptions t₀ t_f l)
    (x_hat : Sobolev.W1InfVec t₀ t_f ι) (g_hat : ComponentSpace t₀ t_f ι κ 2)
    (lam_hat : Sobolev.W1InfVec t₀ t_f ι) {eps_traj : ℝ → EuclideanSpace ℝ κ}
    (hε : MemLp eps_traj ∞ (volume.restrict (Ioo t₀ t_f)))
    (hε_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), ∀ i : κ, 0 ≤ eps_traj t i) :
    let w := qoiAdjointWeight f l x_hat g_hat lam_hat
    IsOptimalQoILP t₀ t_f w eps_traj (OptimalControl.symmBoxMaximizer w eps_traj) ∧
      IsOptimalQoILP t₀ t_f w eps_traj (-OptimalControl.symmBoxMaximizer w eps_traj) ∧
      qoiLPObjective t₀ t_f w (OptimalControl.symmBoxMaximizer w eps_traj) =
        ∫ t in t₀..t_f, ∑ i : κ, |w t i| * eps_traj t i :=
  isOptimalQoILP_symmBoxMaximizer ht
    (integrableOn_Icc_qoiAdjointWeight hf hl x_hat g_hat lam_hat) hε hε_nonneg
end QoILPEquivalenceAndSolution

/-! ### 3. Adjoint QoI sensitivity error bounds under componentwise and norm constraints -/
section QoISensitivityErrorBounds
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {t₀ t_f : ℝ}
  {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
  {l : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ}
/-- Pointwise norm-ball feasibility predicate $\|\boldsymbol{\delta}(t)\| \le \epsilon(t)$ a.e. -/
def IsFeasibleNormQoILP (t₀ t_f : ℝ) (eps_norm_traj : ℝ → ℝ) (δ : ℝ → EuclideanSpace ℝ κ) : Prop :=
  MemLp δ ∞ (volume.restrict (Ioo t₀ t_f)) ∧
    OptimalControl.IsNormBounded (volume.restrict (Ioo t₀ t_f)) eps_norm_traj δ
theorem isFeasibleNormQoILP_def (t₀ t_f : ℝ) (eps_norm_traj : ℝ → ℝ) (δ : ℝ → EuclideanSpace ℝ κ) :
    IsFeasibleNormQoILP t₀ t_f eps_norm_traj δ = (MemLp δ ∞ (volume.restrict (Ioo t₀ t_f)) ∧
      OptimalControl.IsNormBounded (volume.restrict (Ioo t₀ t_f)) eps_norm_traj δ) := by rfl
@[simp, grind =] theorem isFeasibleNormQoILP_iff {eps_norm_traj : ℝ → ℝ}
    {δ : ℝ → EuclideanSpace ℝ κ} : IsFeasibleNormQoILP t₀ t_f eps_norm_traj δ ↔
      MemLp δ ∞ (volume.restrict (Ioo t₀ t_f)) ∧
        OptimalControl.IsNormBounded (volume.restrict (Ioo t₀ t_f)) eps_norm_traj δ := by rfl
/-- Cauchy–Schwarz upper bound for perturbations satisfying `IsFeasibleNormQoILP`. -/
theorem qoiLPObjective_le_of_isFeasibleNormQoILP (ht : t₀ ≤ t_f)
    {w δ : ℝ → EuclideanSpace ℝ κ} {eps_norm_traj : ℝ → ℝ}
    (hw : IntegrableOn w (Icc t₀ t_f) volume)
    (hε : MemLp eps_norm_traj ∞ (volume.restrict (Ioo t₀ t_f)))
    (hδ : IsFeasibleNormQoILP t₀ t_f eps_norm_traj δ) :
    qoiLPObjective t₀ t_f w δ ≤ ∫ t in t₀..t_f, ‖w t‖ * eps_norm_traj t := by
  rcases isFeasibleNormQoILP_iff.mp hδ with ⟨hLp, hnorm⟩
  rw [qoiLPObjective_eq_abs_integral_Ioo ht, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo]
  exact OptimalControl.abs_integral_inner_le_of_isNormBounded (hw.mono_set Ioo_subset_Icc_self) hε
    hLp.aestronglyMeasurable hnorm
section Bounds
variable (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι) (hf : HasDynamicsC1Assumptions t₀ t_f f)
  (hl : HasLagrangianC1Assumptions t₀ t_f l) {φ : EuclideanSpace ℝ ι → ℝ}
/-- **Adjoint Sensitivity Error Bound for Quantity of Interest (componentwise error bound).** -/
theorem qoi_sensitivity_error_bound (hφ : ContDiff ℝ 1 φ) {Ω : Set (EuclideanSpace ℝ ι)}
    {g_hat g_star : ComponentSpace t₀ t_f ι κ 2} {eps : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (herr : HasComponentwiseModelErrorBound t₀ t_f Ω g_hat.rep g_star.rep eps)
    (hx_mem : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), Sobolev.vecValueLpL t₀ t_f ι
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat) t ∈ Ω)
    (hε_lp : MemLp (fun t ↦ eps t (Sobolev.vecValueLpL t₀ t_f ι
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat) t)) ∞
      (volume.restrict (Ioo t₀ t_f))) {lam_hat : Sobolev.W1InfVec t₀ t_f ι}
    (hlam : IsQoIAdjointSol ht f l φ
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat) g_hat lam_hat) :
    let x_hat := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat
    |fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_hat (g_hat - g_star)| ≤
      ∫ t in t₀..t_f, ∑ i : κ, |qoiAdjointWeight f l x_hat g_hat lam_hat t i| *
        eps t (Sobolev.vecValueLpL t₀ t_f ι x_hat t) i := by
  intro x_hat; let xLp := Sobolev.vecValueLpL t₀ t_f ι x_hat
  let w := qoiAdjointWeight f l x_hat g_hat lam_hat
  have hfeas0 : IsFeasibleQoILP0 t₀ t_f x_hat (fun t ↦ eps t (xLp t)) (g_hat - g_star) := by
    rw [isFeasibleQoILP0_iff, OptimalControl.isSymmBoxBounded_iff_abs_le]
    filter_upwards [MeasureTheory.CaratheodoryCk.rep_sub_ae g_hat g_star, herr, hx_mem]
      with t hsub ht_err ht_mem i; rw [hsub (xLp t), PiLp.sub_apply]; exact ht_err (xLp t) ht_mem i
  obtain ⟨hfeas, hobj⟩ := isFeasibleQoILP_evalAlong_of_isFeasibleQoILP0 ht.le w hfeas0
  obtain ⟨hopt, -, hopt_val⟩ := isOptimalQoILP_qoiAdjointWeight ht hf hl x_hat g_hat lam_hat hε_lp
    (isFeasibleQoILP_iff.mp hfeas).2.bound_nonneg_ae
  have habs := abs_fderiv_reducedQoI_sub_eq_adjoint_integral ht x₀ hf hl hφ g_star hlam
  dsimp only at habs; rw [habs]; change qoiLP0Objective t₀ t_f w x_hat (g_hat - g_star) ≤ _
  rw [← hobj, ← hopt_val]; exact (isOptimalQoILP_iff.mp hopt).2 _ hfeas
/-- Canonical `qoiAdjointSol` specialization of `qoi_sensitivity_error_bound` on `Ω`. -/
theorem qoi_sensitivity_error_bound_qoiAdjointSol (hφ : ContDiff ℝ 1 φ)
    {Ω : Set (EuclideanSpace ℝ ι)} {g_hat g_star : ComponentSpace t₀ t_f ι κ 2}
    {eps : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (herr : HasComponentwiseModelErrorBound t₀ t_f Ω g_hat.rep g_star.rep eps)
    (hx_mem : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), Sobolev.vecValueLpL t₀ t_f ι
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat) t ∈ Ω)
    (hε_lp : MemLp (fun t ↦ eps t (Sobolev.vecValueLpL t₀ t_f ι
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat) t)) ∞
      (volume.restrict (Ioo t₀ t_f))) :
    let x_hat := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat
    |fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_hat (g_hat - g_star)| ≤
      ∫ t in t₀..t_f, ∑ i : κ,
        |qoiAdjointWeight f l x_hat g_hat (qoiAdjointSol ht hf hl φ x_hat g_hat) t i| *
          eps t (Sobolev.vecValueLpL t₀ t_f ι x_hat t) i :=
  qoi_sensitivity_error_bound ht x₀ hf hl hφ herr hx_mem hε_lp
    (isQoIAdjointSol_qoiAdjointSol ht hf hl φ _ g_hat)
/-- Global-domain (`Ω = Set.univ`, `qoiAdjointSol`) specialization of `qoi_sensitivity_error_bound`
requiring no trajectory-membership or external adjoint-solution binder. -/
theorem qoi_sensitivity_error_bound_univ (hφ : ContDiff ℝ 1 φ)
    {g_hat g_star : ComponentSpace t₀ t_f ι κ 2} {eps : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (herr : HasComponentwiseModelErrorBound t₀ t_f Set.univ g_hat.rep g_star.rep eps)
    (hε_lp : MemLp (fun t ↦ eps t (Sobolev.vecValueLpL t₀ t_f ι
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat) t)) ∞
      (volume.restrict (Ioo t₀ t_f))) :
    let x_hat := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat
    |fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_hat (g_hat - g_star)| ≤
      ∫ t in t₀..t_f, ∑ i : κ,
        |qoiAdjointWeight f l x_hat g_hat (qoiAdjointSol ht hf hl φ x_hat g_hat) t i| *
          eps t (Sobolev.vecValueLpL t₀ t_f ι x_hat t) i :=
  qoi_sensitivity_error_bound_qoiAdjointSol ht x₀ hf hl hφ herr
    (Eventually.of_forall fun _ ↦ mem_univ _) hε_lp
/-- **Adjoint Sensitivity Error Bound under Norm Model-Error Constraints.** -/
theorem qoi_sensitivity_error_bound_of_norm_constraints (hφ : ContDiff ℝ 1 φ)
    {Ω : Set (EuclideanSpace ℝ ι)} {g_hat g_star : ComponentSpace t₀ t_f ι κ 2}
    {eps_norm : ℝ → EuclideanSpace ℝ ι → ℝ}
    (herr : HasNormModelErrorBound t₀ t_f Ω g_hat.rep g_star.rep eps_norm)
    (hx_mem : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), Sobolev.vecValueLpL t₀ t_f ι
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat) t ∈ Ω)
    (hε_lp : MemLp (fun t ↦ eps_norm t (Sobolev.vecValueLpL t₀ t_f ι
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat) t)) ∞
      (volume.restrict (Ioo t₀ t_f))) {lam_hat : Sobolev.W1InfVec t₀ t_f ι}
    (hlam : IsQoIAdjointSol ht f l φ
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat) g_hat lam_hat) :
    let x_hat := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat
    |fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_hat (g_hat - g_star)| ≤
      ∫ t in t₀..t_f, ‖qoiAdjointWeight f l x_hat g_hat lam_hat t‖ *
        eps_norm t (Sobolev.vecValueLpL t₀ t_f ι x_hat t) := by
  intro x_hat; let xLp := Sobolev.vecValueLpL t₀ t_f ι x_hat
  let δ := MeasureTheory.CaratheodoryCk.evalAlong xLp (g_hat - g_star)
  let w := qoiAdjointWeight f l x_hat g_hat lam_hat
  have hae_eval := MeasureTheory.CaratheodoryCk.coeFn_evalAlong xLp (g_hat - g_star)
  have hfeas : IsFeasibleNormQoILP t₀ t_f (fun t ↦ eps_norm t (xLp t)) δ := by
    rw [isFeasibleNormQoILP_iff]; refine ⟨Lp.memLp δ, OptimalControl.isNormBounded_iff.mpr ?_⟩
    filter_upwards [hae_eval, MeasureTheory.CaratheodoryCk.rep_sub_ae g_hat g_star, herr, hx_mem]
      with t hev hsub ht_err ht_mem; rw [hev, hsub (xLp t)]; exact ht_err (xLp t) ht_mem
  have habs := abs_fderiv_reducedQoI_sub_eq_adjoint_integral ht x₀ hf hl hφ g_star hlam
  dsimp only at habs; have hobj : |fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_hat (g_hat - g_star)| =
      qoiLPObjective t₀ t_f w δ := by
    rw [habs, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
      qoiLPObjective_eq_abs_integral_Ioo ht.le]
    exact congrArg abs (integral_congr_ae (hae_eval.symm.mono fun t ↦ congrArg (⟪w t, ·⟫_ℝ)))
  rw [hobj]; exact qoiLPObjective_le_of_isFeasibleNormQoILP ht.le
    (integrableOn_Icc_qoiAdjointWeight hf hl x_hat g_hat lam_hat) hε_lp hfeas
end Bounds
end QoISensitivityErrorBounds

/-! ### 4. Quadratic coordinate-tracking and Hodgkin–Huxley factor-of-two QoI identities -/
section TrackingQoIFactorOfTwo
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {t₀ t_f : ℝ}
  {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
private lemma memLp_top_mul_real {μ : Measure ℝ} {u v : ℝ → ℝ}
    (hu : MemLp u ∞ μ) (hv : MemLp v ∞ μ) : MemLp (fun t ↦ u t * v t) ∞ μ := by
  refine memLp_top_of_bound (hu.aestronglyMeasurable.mul hv.aestronglyMeasurable)
    (lpNorm u ∞ μ * lpNorm v ∞ μ) ?_
  filter_upwards [ae_le_lpNorm_exponent_top hu, ae_le_lpNorm_exponent_top hv] with t htu htv
  rw [norm_mul]; exact mul_le_mul htu htv (norm_nonneg _) lpNorm_nonneg
omit [Fintype ι] in
private lemma gradG_const_snd (g : ℝ → EuclideanSpace ℝ ι → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    gradG (fun s u (_ : EuclideanSpace ℝ κ) ↦ g s u) t x y = 0 :=
  ext_inner_right ℝ fun w ↦ by
    rw [inner_gradG_left, inner_zero_left]
    change (fderiv ℝ (fun _ : EuclideanSpace ℝ κ ↦ g t x) y) w = 0; simp
/-- Unconditional `HasLagrangianC1Assumptions` regularity for quadratic linear-projection tracking
running costs $l(t, \mathbf{x}, \mathbf{g}) = (P\mathbf{x} - P\mathbf{x}_*(t))^2$. -/
theorem hasLagrangianC1Assumptions_projTracking (P : EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (x_star : Sobolev.W1InfVec t₀ t_f ι) : HasLagrangianC1Assumptions (ι := ι) (κ := κ) t₀ t_f
      (fun t x _ ↦ (P x - P (Sobolev.vecValueLpL t₀ t_f ι x_star t)) ^ 2) :=
  hasLagrangianC1Assumptions_quadraticTracking P
    (P.lipschitzWith.comp_memLp (map_zero P) (Lp.memLp (Sobolev.vecValueLpL t₀ t_f ι x_star)))
section GeneralTracking
variable (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι) (hf : HasDynamicsC1Assumptions t₀ t_f f)
  (P : EuclideanSpace ℝ ι →L[ℝ] ℝ) (g_hat g_star : ComponentSpace t₀ t_f ι κ 2)
  (hl : HasLagrangianC1Assumptions t₀ t_f (fun t x (_ : EuclideanSpace ℝ κ) ↦
    (P x - P (Sobolev.vecValueLpL t₀ t_f ι
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_star) t)) ^ 2))
/-- Reference vanishing $\widetilde{q}(\mathbf{g}_*) = 0$ and quadratic difference identity. -/
theorem trackingQoI_self_eq_zero :
    let x_hat := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat
    let x_star := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_star
    reducedQoI ht x₀ hf hl 0 g_star = 0 ∧
      reducedQoI ht x₀ hf hl 0 g_hat - reducedQoI ht x₀ hf hl 0 g_star =
        reducedQoI ht x₀ hf hl 0 g_hat ∧
      reducedQoI ht x₀ hf hl 0 g_hat = ∫ t in t₀..t_f,
        (P (Sobolev.vecValueLpL t₀ t_f ι x_hat t) -
          P (Sobolev.vecValueLpL t₀ t_f ι x_star t)) ^ 2 := by
  intro x_hat x_star; have hstar : reducedQoI ht x₀ hf hl 0 g_star = 0 := by
    rw [reducedQoI_apply, qoiFunctional_eq_add_intervalIntegral]; simp
  refine ⟨hstar, by rw [hstar, sub_zero], ?_⟩
  rw [reducedQoI_apply, qoiFunctional_eq_add_intervalIntegral]; simp; rfl
/-- Exact Fréchet derivative formula for quadratic coordinate-tracking reduced QoIs. -/
theorem fderiv_trackingQoI_eq_two_mul_integral :
    let x_hat := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat
    let x_star := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_star
    let δx_hat := fderiv ℝ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2))
      g_hat (g_hat - g_star)
    fderiv ℝ (reducedQoI ht x₀ hf hl 0) g_hat (g_hat - g_star) = ∫ t in t₀..t_f,
      2 * (P (Sobolev.vecValueLpL t₀ t_f ι x_hat t) - P (Sobolev.vecValueLpL t₀ t_f ι x_star t)) *
        P (Sobolev.vecValueLpL t₀ t_f ι δx_hat t) := by
  intro x_hat x_star δx_hat; let c : ℝ → ℝ := fun t ↦ P (Sobolev.vecValueLpL t₀ t_f ι x_star t)
  let lTrack : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ := fun t x _ ↦ (P x - c t) ^ 2
  have hφ0 : ContDiff ℝ 1 (0 : EuclideanSpace ℝ ι → ℝ) := contDiff_const
  have hgradPhi0 : gradPhi (0 : EuclideanSpace ℝ ι → ℝ) (Sobolev.vecEvalRightL ht ι x_hat) = 0 :=
    ext_inner_right ℝ fun v ↦ by
      rw [inner_gradPhi_left, inner_zero_left]
      change (fderiv ℝ (fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ)) _) v = 0; simp
  have hgradX (t x) (y : EuclideanSpace ℝ κ) (v) :
      ⟪gradX lTrack t x y, v⟫_ℝ = 2 * (P x - c t) * P v := by
    rw [inner_gradX_left]; have hd := (P.hasFDerivAt (x := x)).sub_const (c t)
    have hsq := (hd.mul hd).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ sq (P u - c t))
    change (fderiv ℝ (fun u ↦ (P u - c t) ^ 2) x) v = 2 * (P x - c t) * P v
    rw [hsq.fderiv, add_apply, smul_apply, smul_eq_mul]; ring
  rw [fderiv_reducedQoI_apply ht x₀ hf hl hφ0 g_hat (g_hat - g_star),
    fderiv_qoiFunctional_apply ht hl hφ0]
  change ⟪gradPhi 0 (Sobolev.vecEvalRightL ht ι x_hat), Sobolev.vecEvalRightL ht ι δx_hat⟫_ℝ +
      ∫ t in t₀..t_f, _ = _
  rw [hgradPhi0, inner_zero_left, zero_add]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change (⟪gradX lTrack t (Sobolev.vecValueLpL t₀ t_f ι x_hat t) _ +
      (fderiv ℝ _ _).adjoint (gradG lTrack t _ _), _⟫_ℝ + ⟪gradG lTrack t _ _, _⟫_ℝ) = _
  rw [gradG_const_snd, map_zero, add_zero, inner_zero_left, add_zero, hgradX]
/-- **Factor-of-Two Sensitivity Discrepancy Identity for Quadratic Tracking QoIs.** -/
theorem fderiv_trackingQoI_sub_two_mul_diff :
    let x_hat := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat
    let x_star := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_star
    let δx_hat := fderiv ℝ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2))
      g_hat (g_hat - g_star)
    fderiv ℝ (reducedQoI ht x₀ hf hl 0) g_hat (g_hat - g_star) -
        2 * (reducedQoI ht x₀ hf hl 0 g_hat - reducedQoI ht x₀ hf hl 0 g_star) = ∫ t in t₀..t_f,
      2 * (P (Sobolev.vecValueLpL t₀ t_f ι x_hat t) - P (Sobolev.vecValueLpL t₀ t_f ι x_star t)) *
        (P (Sobolev.vecValueLpL t₀ t_f ι δx_hat t) -
          (P (Sobolev.vecValueLpL t₀ t_f ι x_hat t) -
            P (Sobolev.vecValueLpL t₀ t_f ι x_star t))) := by
  intro x_hat x_star δx_hat
  have : IsFiniteMeasure (volume.restrict (Ioo t₀ t_f)) := Real.isFiniteMeasure_restrict_Ioo t₀ t_f
  let μ := volume.restrict (Ioo t₀ t_f); let d := fun t ↦ P (Sobolev.vecValueLpL t₀ t_f ι δx_hat t)
  let e := fun t ↦
    P (Sobolev.vecValueLpL t₀ t_f ι x_hat t) - P (Sobolev.vecValueLpL t₀ t_f ι x_star t)
  have he_lp : MemLp e ∞ μ :=
    (P.lipschitzWith.comp_memLp (map_zero P) (Lp.memLp (Sobolev.vecValueLpL t₀ t_f ι x_hat))).sub
      (P.lipschitzWith.comp_memLp (map_zero P) (Lp.memLp (Sobolev.vecValueLpL t₀ t_f ι x_star)))
  have hd_lp := P.lipschitzWith.comp_memLp (map_zero P)
    (Lp.memLp (Sobolev.vecValueLpL t₀ t_f ι δx_hat))
  have hint1 : IntervalIntegrable (fun t ↦ 2 * e t * d t) volume t₀ t_f := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (memLp_top_mul_real (he_lp.const_mul 2) hd_lp).integrable le_top
  have hint2 : IntervalIntegrable (fun t ↦ e t ^ 2) volume t₀ t_f := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le, integrableOn_Ioc_iff_integrableOn_Ioo,
      IntegrableOn]; simpa only [sq] using (memLp_top_mul_real he_lp he_lp).integrable le_top
  obtain ⟨-, hdiff_eq, hhat_eq⟩ := trackingQoI_self_eq_zero ht x₀ hf P g_hat g_star hl
  have hfd_eq := fderiv_trackingQoI_eq_two_mul_integral ht x₀ hf P g_hat g_star hl
  dsimp only at hfd_eq; rw [hfd_eq, hdiff_eq, hhat_eq]
  change (∫ t in t₀..t_f, 2 * e t * d t) - 2 * (∫ t in t₀..t_f, e t ^ 2) =
    ∫ t in t₀..t_f, 2 * e t * (d t - e t)
  rw [← intervalIntegral.integral_const_mul 2, ← intervalIntegral.integral_sub hint1
    (hint2.const_mul 2)]; exact intervalIntegral.integral_congr fun t _ ↦ by ring
end GeneralTracking
/-- Hodgkin–Huxley voltage-tracking specialization via `hhVoltageTrackingLagrangian`. -/
theorem hhVoltageTrackingQoI_factor_of_two (x₀ : EuclideanSpace ℝ (Fin 4))
    {f_hh : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 4)}
    (hf : HasDynamicsC1Assumptions 0 50 f_hh)
    (g_hat g_star : ComponentSpace 0 50 (Fin 4) (Fin 6) 2) :
    let ht : (0 : ℝ) < 50 := (by norm_num); let P := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0
    let x_star := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_star
    let x_hat := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat
    let δx_hat := fderiv ℝ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2))
      g_hat (g_hat - g_star)
    let V_star : ℝ → ℝ := fun t ↦ P (Sobolev.vecValueLpL 0 50 (Fin 4) x_star t)
    let hl : HasLagrangianC1Assumptions 0 50 (hhVoltageTrackingLagrangian V_star) :=
      hasLagrangianC1Assumptions_hhVoltageTrackingLagrangian (P.lipschitzWith.comp_memLp
        (map_zero P) (Lp.memLp (Sobolev.vecValueLpL 0 50 (Fin 4) x_star)))
    reducedQoI ht x₀ hf hl 0 g_star = 0 ∧
      fderiv ℝ (reducedQoI ht x₀ hf hl 0) g_hat (g_hat - g_star) -
          2 * (reducedQoI ht x₀ hf hl 0 g_hat - reducedQoI ht x₀ hf hl 0 g_star) =
        ∫ t in (0 : ℝ)..50, 2 * (P (Sobolev.vecValueLpL 0 50 (Fin 4) x_hat t) - V_star t) *
          (P (Sobolev.vecValueLpL 0 50 (Fin 4) δx_hat t) -
            (P (Sobolev.vecValueLpL 0 50 (Fin 4) x_hat t) - V_star t)) := by
  intro ht P x_star x_hat δx_hat V_star hl; clear_value hl; revert hl
  rw [hhVoltageTrackingLagrangian_def V_star]; intro hL
  exact ⟨(trackingQoI_self_eq_zero ht x₀ hf P g_hat g_star hL).1,
    fderiv_trackingQoI_sub_two_mul_diff ht x₀ hf P g_hat g_star hL⟩
end TrackingQoIFactorOfTwo
/-! ### 5. Joint intended-domain instantiation on `zermeloBoundedDynamics` and sharpness witness -/
section Witnesses
local instance instIsFiniteMeasureQoIUnitIoo :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := Real.isFiniteMeasure_restrict_Ioo 0 1
/-- **Joint Intended-Domain Instantiation on State-Coupled Zermelo Dynamics.** -/
theorem zermeloBounded_joint_qoi_error_bound_instantiation
    (x₀ : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : ε ≠ 0) :
    let ht : (0 : ℝ) < 1 := (by norm_num); let hf := hasDynamicsC1Assumptions_zermeloBoundedDynamics
    let g_star := zermeloBoundedTrueComp; let g_hat := zermeloBoundedApproxComp ε
    let x_star := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_star
    let x_hat := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat
    let P := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0; let φ : EuclideanSpace ℝ (Fin 2) → ℝ := P
    let l : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun t x _ ↦ (P x - P (Sobolev.vecValueLpL 0 1 (Fin 2) x_star t)) ^ 2
    let hl := hasLagrangianC1Assumptions_projTracking (κ := Fin 1) P x_star
    let lam_hat := qoiAdjointSol ht hf hl φ x_hat g_hat
    let w := qoiAdjointWeight zermeloBoundedDynamics l x_hat g_hat lam_hat
    let eps_traj := fun t ↦ zermeloBoundedErrorBound ε t (Sobolev.vecValueLpL 0 1 (Fin 2) x_hat t)
    g_hat ≠ g_star ∧ ContDiff ℝ 1 (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)) ∧
      ContDiff ℝ 1 (reducedQoI ht x₀ hf hl φ) ∧
      (∃! lam, IsQoIAdjointSol ht zermeloBoundedDynamics l φ x_hat g_hat lam) ∧
      lam_hat ≠ 0 ∧ IsOptimalQoILP 0 1 w eps_traj (OptimalControl.symmBoxMaximizer w eps_traj) ∧
      qoiLPObjective 0 1 w (OptimalControl.symmBoxMaximizer w eps_traj) =
        (∫ t in (0 : ℝ)..1, ∑ i : Fin 1, |w t i| * eps_traj t i) ∧
      |fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_hat (g_hat - g_star)| ≤
        ∫ t in (0 : ℝ)..1, ∑ i : Fin 1, |w t i| * eps_traj t i := by
  intro ht hf g_star g_hat x_star x_hat P φ l hl lam_hat w eps_traj
  have hε_lp := memLp_top_zermeloBoundedErrorBound_along ε
    (Lp.aestronglyMeasurable (Sobolev.vecValueLpL 0 1 (Fin 2) x_hat))
  have hε_nonneg : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ i : Fin 1, 0 ≤ eps_traj t i :=
    Eventually.of_forall fun t i ↦ by
      fin_cases i; dsimp only [eps_traj]; rw [zermeloBoundedErrorBound_def]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; positivity
  have hlam_ne : lam_hat ≠ 0 := fun h0 ↦ by
    have hr := vecEvalRightL_qoiAdjointSol ht hf hl φ x_hat g_hat
    change Sobolev.vecEvalRightL ht (Fin 2) lam_hat = _ at hr; rw [h0, map_zero] at hr
    have hip := inner_gradPhi_left φ (Sobolev.vecEvalRightL ht (Fin 2) x_hat) !₂[1, 0]
    rw [P.hasFDerivAt.fderiv, PiLp.inner_apply, Fin.sum_univ_two, ← hr] at hip; simp [P] at hip
  obtain ⟨hopt, -, hopt_val⟩ :=
    isOptimalQoILP_qoiAdjointWeight ht hf hl x_hat g_hat lam_hat hε_lp hε_nonneg
  exact ⟨zermeloBoundedApproxComp_ne_trueComp hε,
    contDiff_one_componentW1InfSol ht x₀ hf, contDiff_one_reducedQoI ht x₀ hf hl P.contDiff,
    existsUnique_isQoIAdjointSol ht hf hl φ x_hat g_hat, hlam_ne, hopt, hopt_val,
    qoi_sensitivity_error_bound_univ ht x₀ hf hl P.contDiff
      (hasComponentwiseModelErrorBound_zermeloBounded ε) hε_lp⟩
/-- **Strict Positivity and Sharpness Witness for the Adjoint QoI Sensitivity Error Bound.** -/
theorem qoi_error_bound_strict_pos_witness {ε : ℝ} (hε : 0 < ε) :
    let ht : (0 : ℝ) < 1 := (by norm_num); let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let hf := hasDynamicsC1Assumptions_embedPassDynamics
    let l : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 0
    let hl := hasLagrangianC1Assumptions_zero (t₀ := 0) (t_f := 1) (ι := Fin 2) (κ := Fin 1)
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := EuclideanSpace.proj 0
    let eps : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ !₂[ε]
    ∃ g_hat g_star : ComponentSpace 0 1 (Fin 2) (Fin 1) 2,
      let x_hat := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat
      g_hat ≠ g_star ∧ HasComponentwiseModelErrorBound 0 1 Set.univ g_hat.rep g_star.rep eps ∧
      0 < |fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_hat (g_hat - g_star)| ∧
      |fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_hat (g_hat - g_star)| = ε ∧
      (∫ t in (0 : ℝ)..1, ∑ i : Fin 1, |qoiAdjointWeight embedPassDynamics l x_hat g_hat
          (qoiAdjointSol ht hf hl φ x_hat g_hat) t i| *
        eps t (Sobolev.vecValueLpL 0 1 (Fin 2) x_hat t) i) = ε := by
  intro ht x₀ hf l hl φ eps; let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  let u_ε : EuclideanSpace ℝ (Fin 1) := !₂[ε]; let u₁ : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let hpre_u := MeasureTheory.isPreCaratheodoryCk_const (E := EuclideanSpace ℝ (Fin 2)) μ₀ 2 u_ε
  let g_hat := MeasureTheory.CaratheodoryCk.mkOfPre (fun _ _ ↦ u_ε) hpre_u
  let x_hat := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide) g_hat
  let xLp := Sobolev.vecValueLpL 0 1 (Fin 2) x_hat
  let w := qoiAdjointWeight embedPassDynamics l x_hat g_hat (qoiAdjointSol ht hf hl φ x_hat g_hat)
  have herr : HasComponentwiseModelErrorBound 0 1 Set.univ g_hat.rep
      (0 : ComponentSpace 0 1 (Fin 2) (Fin 1) 2).rep eps := by
    filter_upwards [MeasureTheory.CaratheodoryCk.rep_mkOfPre_ae _ hpre_u,
      MeasureTheory.CaratheodoryCk.rep_zero_ae
        (μ := μ₀) (E := EuclideanSpace ℝ (Fin 2)) (F := EuclideanSpace ℝ (Fin 1)) (k := 2)]
      with t hgh hg0 x _ j; rw [hgh x, hg0 x]; fin_cases j; simp [u_ε, eps, abs_of_pos hε]
  have hgradPhi (y) : gradPhi φ y = e₀ := ext_inner_right ℝ fun v ↦ by
    rw [inner_gradPhi_left, p₀.hasFDerivAt.fderiv, PiLp.inner_apply, Fin.sum_univ_two]
    simp [p₀, e₀]
  have hgradX0 (t x y) : gradX l t x y = 0 := ext_inner_right ℝ fun v ↦ by
    rw [inner_gradX_left, inner_zero_left]
    change (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) _) v = 0; simp
  have hadj : embedFin1ToFin2CLM.adjoint e₀ = u₁ := ext_inner_right ℝ fun v ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, embedFin1ToFin2CLM_def, PiLp.inner_apply,
      PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_one]; simp [e₀, u₁]
  obtain ⟨lam_c, hlam_rep, hlam_val, hlam_grad, -⟩ := Sobolev.exists_w1InfVec_of_picard ht
    (memLp_top_const (0 : EuclideanSpace ℝ (Fin 2)))
    (fun _ _ ↦ by simp : ∀ t ∈ Icc (0 : ℝ) 1, (fun _ : ℝ ↦ e₀) t = e₀ + ∫ _ in (0 : ℝ)..t, 0)
  have hlam_sol : IsQoIAdjointSol ht embedPassDynamics l φ x_hat g_hat lam_c := by
    rw [isQoIAdjointSol_iff]
    refine ⟨?_, by rw [Sobolev.vecEvalRightL_apply, hlam_rep ⟨1, by norm_num⟩, hgradPhi]⟩
    filter_upwards [Lp.coeFn_neg (Sobolev.vecDerivLpL 0 1 (Fin 2) lam_c), hlam_grad,
      MeasureTheory.CaratheodoryCk.rep_mkOfPre_ae _ hpre_u] with t hneg hlg hg_rep
    have hfx : fderiv ℝ (fun u ↦ embedPassDynamics t u (g_hat.rep t (xLp t))) (xLp t) = 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) _ _).fderiv
    have hg_fd : fderiv ℝ (g_hat.rep t) (xLp t) = 0 := by
      rw [show g_hat.rep t = fun _ ↦ u_ε from funext hg_rep]
      exact (hasFDerivAt_const (𝕜 := ℝ) u_ε _).fderiv
    have hA0 : linearizedStateCLM embedPassDynamics xLp g_hat t = 0 := by
      ext v; rw [linearizedStateCLM_apply, hfx, hg_fd, zero_apply, zero_apply, map_zero, add_zero]
    rw [hneg, Pi.neg_apply, hlg, hA0, hgradX0, gradG_const_snd (fun _ _ ↦ 0)]; simp
  have hlam_eq := ((eq_qoiAdjointSol_iff_isQoIAdjointSol ht hf hl φ).mpr hlam_sol).symm
  have hw_ae : ∀ᵐ t ∂μ₀, w t 0 = 1 := by
    filter_upwards [hlam_eq ▸ hlam_val] with t hlv; dsimp only [w]
    have hB : linearizedCompCLM embedPassDynamics xLp g_hat t = embedFin1ToFin2CLM :=
      embedFin1ToFin2CLM.hasFDerivAt.fderiv
    rw [qoiAdjointWeight_apply, hB, gradG_const_snd (fun _ _ ↦ 0), add_zero, hlv, hadj]; simp [u₁]
  have hfd_eq : |fderiv ℝ (reducedQoI ht x₀ hf hl φ) g_hat (g_hat - 0)| = ε := by
    rw [sub_zero, fderiv_reducedQoI_eq_adjoint_integral ht x₀ hf hl p₀.contDiff g_hat g_hat,
      intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    have hae_eps : (fun t ↦ ⟪w t, g_hat.rep t (xLp t)⟫_ℝ) =ᵐ[μ₀] fun _ ↦ ε := by
      filter_upwards [hw_ae, MeasureTheory.CaratheodoryCk.rep_mkOfPre_ae _ hpre_u] with t hw0 hg_rep
      rw [hg_rep, PiLp.inner_apply, Fin.sum_univ_one, hw0]; simp [u_ε]
    rw [integral_congr_ae hae_eps]; simp [μ₀, Real.volume_real_Ioo_of_le ht.le, abs_of_pos hε]
  have hrhs_eq : (∫ t in (0 : ℝ)..1, ∑ i : Fin 1, |w t i| * eps t (xLp t) i) = ε := by
    rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    have hae_rhs : (fun t ↦ ∑ i : Fin 1, |w t i| * eps t (xLp t) i) =ᵐ[μ₀] fun _ ↦ ε := by
      filter_upwards [hw_ae] with t hw0; rw [Fin.sum_univ_one, hw0]; simp [eps]
    rw [integral_congr_ae hae_rhs]; simp [μ₀, Real.volume_real_Ioo_of_le ht.le]
  refine ⟨g_hat, 0, fun h0 ↦ hε.ne' ?_, herr, by rw [hfd_eq]; exact hε, hfd_eq, hrhs_eq⟩
  rw [← hfd_eq, h0, sub_zero, map_zero, abs_zero]
end Witnesses
end Papers.arxiv_2411_09655
