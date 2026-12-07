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
public import Papers.arxiv_2411_09655.PerturbationBounds
public import Papers.arxiv_2411_09655.SolutionSensitivity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sensitivity-Based Error Estimation for ODE State Trajectories

Sensitivity-based trajectory error estimation for coupled initial value problems on
$W^{1,\infty}((t_0, t_f); \mathbb{R}^\iota)$ with component functions in
$\mathcal{G}^2((t_0, t_f); \mathbb{R}^\iota, \mathbb{R}^\kappa)$ under standard Lean axioms:
weighted $L^2$ trajectory error functionals, the Banach-space Fréchet integral Taylor remainder,
trajectory pullbacks of model-error bounds, sign-symmetric `(LQOCP0)` and `(LQOCP)` formulations
and their equivalence, state error upper bounds under box and norm constraints, and a concrete
`Fin 2` / `Fin 1` witness.

## Main declarations

* `weightedTrajectoryNormSq`, `weightedTrajectoryNorm`, `lqocpObjective`,
  `componentW1InfSol_sub_eq_fderiv_add_integral`, `isSymmBoxBounded_evalAlong_sub`.
* `IsFeasibleLQOCP0`, `IsOptimalLQOCP0`, `IsFeasibleLQOCP`, `IsOptimalLQOCP`,
  `IsFeasibleLQOCP.neg`, `IsOptimalLQOCP.neg`, `lqocp0_equiv_lqocp`.
* `isFeasibleLQOCP_modelError`, `state_sensitivity_error_bound`, `IsFeasibleNormLQOCP`,
  `IsOptimalNormLQOCP`, `state_sensitivity_error_bound_of_norm_constraints`,
  `state_sensitivity_error_bound_witness`.

## Source correspondence

* `M172956.tex`: `\label{sec:ODE_sensitivity_sol}`,
  `\label{eq:Refinement:ODE:control-constraints-norm}`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2411_09655

open OptimalControl Sobolev

/-! ### 1. Weighted trajectory $L^2$ error measure, Taylor remainder, and model-error pullback -/

/-- Squared $Q$-weighted $L^2$ trajectory error `∫ t in t₀..t_f, u(t)ᵀ Q(t) u(t)`. -/
noncomputable def weightedTrajectoryNormSq (t₀ t_f : ℝ) {ι : Type*} [Fintype ι]
    (Q : ℝ → Matrix ι ι ℝ) (u : W1InfVec t₀ t_f ι) : ℝ :=
  ∫ t in t₀..t_f, euclidQNormSq (Q t) (vecValueLpL t₀ t_f ι u t)
theorem weightedTrajectoryNormSq_def (t₀ t_f : ℝ) {ι : Type*} [Fintype ι]
    (Q : ℝ → Matrix ι ι ℝ) (u : W1InfVec t₀ t_f ι) : weightedTrajectoryNormSq t₀ t_f Q u =
      ∫ t in t₀..t_f, euclidQNormSq (Q t) (vecValueLpL t₀ t_f ι u t) := by rfl

/-- $Q$-weighted $L^2$ trajectory seminorm `√(weightedTrajectoryNormSq t₀ t_f Q u)`. -/
noncomputable def weightedTrajectoryNorm (t₀ t_f : ℝ) {ι : Type*} [Fintype ι]
    (Q : ℝ → Matrix ι ι ℝ) (u : W1InfVec t₀ t_f ι) : ℝ :=
  Real.sqrt (weightedTrajectoryNormSq t₀ t_f Q u)
theorem weightedTrajectoryNorm_def (t₀ t_f : ℝ) {ι : Type*} [Fintype ι]
    (Q : ℝ → Matrix ι ι ℝ) (u : W1InfVec t₀ t_f ι) :
    weightedTrajectoryNorm t₀ t_f Q u = Real.sqrt (weightedTrajectoryNormSq t₀ t_f Q u) := by rfl

/-- Linear-quadratic optimal control objective `(1 / 2) * ‖δx‖_Q^2`. -/
noncomputable def lqocpObjective (t₀ t_f : ℝ) {ι : Type*} [Fintype ι]
    (Q : ℝ → Matrix ι ι ℝ) (δx : W1InfVec t₀ t_f ι) : ℝ :=
  (1 / 2 : ℝ) * weightedTrajectoryNormSq t₀ t_f Q δx
theorem lqocpObjective_def (t₀ t_f : ℝ) {ι : Type*} [Fintype ι]
    (Q : ℝ → Matrix ι ι ℝ) (δx : W1InfVec t₀ t_f ι) :
    lqocpObjective t₀ t_f Q δx = (1 / 2 : ℝ) * weightedTrajectoryNormSq t₀ t_f Q δx := by rfl

@[simp, grind =] theorem weightedTrajectoryNormSq_neg {t₀ t_f : ℝ} {ι : Type*} [Fintype ι]
    (Q : ℝ → Matrix ι ι ℝ) (u : W1InfVec t₀ t_f ι) :
    weightedTrajectoryNormSq t₀ t_f Q (-u) = weightedTrajectoryNormSq t₀ t_f Q u := by
  rw [weightedTrajectoryNormSq_def, weightedTrajectoryNormSq_def]
  rcases le_or_gt t₀ t_f with ht | ht
  · rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, map_neg]
    refine integral_congr_ae ((Lp.coeFn_neg (vecValueLpL t₀ t_f ι u)).mono fun t hneg ↦ ?_)
    dsimp only; rw [hneg, Pi.neg_apply, euclidQNormSq_def, euclidQNormSq_def, WithLp.ofLp_neg,
      Matrix.qNormSq_neg]
  · have h_eq : vecValueLpL t₀ t_f ι (-u) = vecValueLpL t₀ t_f ι u := by
      apply Lp.ext; change ∀ᶠ _ in _, _; simp [Ioo_eq_empty_of_le ht.le]
    rw [h_eq]

@[simp, grind =] theorem lqocpObjective_neg {t₀ t_f : ℝ} {ι : Type*} [Fintype ι]
    (Q : ℝ → Matrix ι ι ℝ) (δx : W1InfVec t₀ t_f ι) :
    lqocpObjective t₀ t_f Q (-δx) = lqocpObjective t₀ t_f Q δx := by
  rw [lqocpObjective_def, lqocpObjective_def, weightedTrajectoryNormSq_neg]

private lemma lqocpObjective_zero_of_le {t₀ t_f : ℝ} {ι : Type*} [Fintype ι] (ht : t₀ ≤ t_f)
    (Q : ℝ → Matrix ι ι ℝ) : lqocpObjective t₀ t_f Q (0 : W1InfVec t₀ t_f ι) = 0 := by
  rw [lqocpObjective_def, weightedTrajectoryNormSq_def, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo, map_zero]
  have hae : (fun t ↦ euclidQNormSq (Q t) ((0 : StateLpTop t₀ t_f ι) t))
      =ᵐ[volume.restrict (Ioo t₀ t_f)] 0 :=
    (Lp.coeFn_zero (EuclideanSpace ℝ ι) ⊤ (volume.restrict (Ioo t₀ t_f))).mono fun _ ht0 ↦ by
      dsimp only; rw [ht0, Pi.zero_apply, euclidQNormSq_zero, Pi.zero_apply]
  rw [integral_congr_ae hae]; simp

/-- Nonnegativity of `weightedTrajectoryNormSq` when `t₀ ≤ t_f` and `Q t` is PSD a.e. -/
theorem weightedTrajectoryNormSq_nonneg {t₀ t_f : ℝ} {ι : Type*} [Fintype ι] (ht : t₀ ≤ t_f)
    {Q : ℝ → Matrix ι ι ℝ} (hQ : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), (Q t).PosSemidef)
    (u : W1InfVec t₀ t_f ι) : 0 ≤ weightedTrajectoryNormSq t₀ t_f Q u := by
  rw [weightedTrajectoryNormSq_def, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo]
  exact integral_nonneg_of_ae (hQ.mono fun _ htQ ↦ euclidQNormSq_nonneg htQ _)

/-- Nonnegativity of `lqocpObjective` when `t₀ ≤ t_f` and `Q t` is positive semidefinite a.e. -/
theorem lqocpObjective_nonneg {t₀ t_f : ℝ} {ι : Type*} [Fintype ι] (ht : t₀ ≤ t_f)
    {Q : ℝ → Matrix ι ι ℝ} (hQ : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), (Q t).PosSemidef)
    (δx : W1InfVec t₀ t_f ι) : 0 ≤ lqocpObjective t₀ t_f Q δx :=
  mul_nonneg (by positivity) (weightedTrajectoryNormSq_nonneg ht hQ _)

/-- Standard Euclidean $L^2$ specialization of `weightedTrajectoryNormSq` for `Q = fun _ ↦ 1`. -/
theorem weightedTrajectoryNormSq_const_one {t₀ t_f : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : W1InfVec t₀ t_f ι) : weightedTrajectoryNormSq t₀ t_f (fun _ ↦ (1 : Matrix ι ι ℝ)) u =
      ∫ t in t₀..t_f, ‖vecValueLpL t₀ t_f ι u t‖ ^ 2 := by simp [weightedTrajectoryNormSq_def]

section StateErrorTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {t₀ t_f : ℝ}
  {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}

private lemma banach_sub_eq_fderiv_add_integral {G X : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {sol : G → X}
    (hC1 : ContDiff ℝ 1 sol) (g_hat g_star : G) :
    sol g_hat - sol g_star = fderiv ℝ sol g_hat (g_hat - g_star) +
      ∫ s in (0 : ℝ)..1, (fderiv ℝ sol (g_star + s • (g_hat - g_star)) -
        fderiv ℝ sol g_hat) (g_hat - g_star) := by
  let δg := g_hat - g_star
  let γ : ℝ → G := fun s ↦ g_star + s • δg
  have hcomp : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ sol (γ τ)) (fderiv ℝ sol (γ s) δg) s := fun s _ ↦
    ((hC1.differentiable one_ne_zero (γ s)).hasFDerivAt).comp_hasDerivAt s
      (by simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const δg).const_add g_star)
  have hint : IntervalIntegrable (fun s : ℝ ↦ fderiv ℝ sol (γ s) δg) volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ X δg).continuous.comp ((hC1.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint
  rw [show γ 1 = g_hat by simp [γ, δg], show γ 0 = g_star by simp [γ]] at hftc
  have hsub : ∫ s in (0 : ℝ)..1, (fderiv ℝ sol (γ s) - fderiv ℝ sol g_hat) δg =
      (sol g_hat - sol g_star) - fderiv ℝ sol g_hat δg := by
    change ∫ s in (0 : ℝ)..1, (fderiv ℝ sol (γ s) δg - fderiv ℝ sol g_hat δg) = _
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const, hftc,
      intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hsub, add_sub_cancel]

/-- **Exact Banach-space integral Taylor remainder identity for the coupled IVP solution map**. -/
theorem componentW1InfSol_sub_eq_fderiv_add_integral (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) (g_hat g_star : ComponentSpace t₀ t_f ι κ 2) :
    let sol := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)
    sol g_hat - sol g_star = fderiv ℝ sol g_hat (g_hat - g_star) + ∫ s in (0 : ℝ)..1,
      (fderiv ℝ sol (g_star + s • (g_hat - g_star)) - fderiv ℝ sol g_hat) (g_hat - g_star) :=
  banach_sub_eq_fderiv_add_integral (contDiff_one_componentW1InfSol ht x₀ hf) g_hat g_star

/-- Bridge from continuous-representative membership on `Icc t₀ t_f` to a.e. `vecValueLpL`
membership on `Ioo t₀ t_f`. -/
theorem ae_vecValueLpL_mem_of_vecIntervalRepL_mem (ht : t₀ < t_f) {Ω : Set (EuclideanSpace ℝ ι)}
    {x_hat : W1InfVec t₀ t_f ι}
    (hx_rep : ∀ t (hm : t ∈ Icc t₀ t_f), vecIntervalRepL ht ι x_hat ⟨t, hm⟩ ∈ Ω) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), vecValueLpL t₀ t_f ι x_hat t ∈ Ω := by
  filter_upwards [vecValueLpL_ae_eq_vecIntervalRepL ht x_hat, ae_restrict_mem measurableSet_Ioo]
    with t hv hm
  rw [hv, Set.projIcc_of_mem ht.le (Ioo_subset_Icc_self hm)]
  exact hx_rep t (Ioo_subset_Icc_self hm)

/-- **Symmetric-box pullback bound along a nominal trajectory** valued a.e. in `Ω`. -/
theorem isSymmBoxBounded_evalAlong_sub {k : ℕ} {Ω : Set (EuclideanSpace ℝ ι)}
    {g_hat g_star : ComponentSpace t₀ t_f ι κ k}
    {eps : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {x_hat : W1InfVec t₀ t_f ι}
    (hg_err : HasComponentwiseModelErrorBound t₀ t_f Ω g_hat.rep g_star.rep eps)
    (hx_mem : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), vecValueLpL t₀ t_f ι x_hat t ∈ Ω) :
    IsSymmBoxBounded (volume.restrict (Ioo t₀ t_f)) (fun t ↦ eps t (vecValueLpL t₀ t_f ι x_hat t))
      (CaratheodoryCk.evalAlong (vecValueLpL t₀ t_f ι x_hat) (g_hat - g_star)) := by
  let xLp := vecValueLpL t₀ t_f ι x_hat; rw [isSymmBoxBounded_iff_abs_le]
  filter_upwards [CaratheodoryCk.coeFn_evalAlong xLp (g_hat - g_star),
    CaratheodoryCk.rep_sub_ae g_hat g_star, hasComponentwiseModelErrorBound_iff.mp hg_err, hx_mem]
    with t heval hsub herr hx j
  rw [heval, hsub (xLp t), PiLp.sub_apply]; exact herr (xLp t) hx j

/-- Continuous-representative specialization of `isSymmBoxBounded_evalAlong_sub`. -/
theorem isSymmBoxBounded_evalAlong_sub_of_vecIntervalRepL_mem (ht : t₀ < t_f) {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ ι)} {g_hat g_star : ComponentSpace t₀ t_f ι κ k}
    {eps : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {x_hat : W1InfVec t₀ t_f ι}
    (hg_err : HasComponentwiseModelErrorBound t₀ t_f Ω g_hat.rep g_star.rep eps)
    (hx_rep : ∀ t (hm : t ∈ Icc t₀ t_f), vecIntervalRepL ht ι x_hat ⟨t, hm⟩ ∈ Ω) :
    IsSymmBoxBounded (volume.restrict (Ioo t₀ t_f)) (fun t ↦ eps t (vecValueLpL t₀ t_f ι x_hat t))
      (CaratheodoryCk.evalAlong (vecValueLpL t₀ t_f ι x_hat) (g_hat - g_star)) :=
  isSymmBoxBounded_evalAlong_sub hg_err (ae_vecValueLpL_mem_of_vecIntervalRepL_mem ht hx_rep)

/-- **Norm-ball pullback bound along a nominal trajectory** valued a.e. in `Ω`. -/
theorem isNormBounded_evalAlong_sub {k : ℕ} {Ω : Set (EuclideanSpace ℝ ι)}
    {g_hat g_star : ComponentSpace t₀ t_f ι κ k} {eps_norm : ℝ → EuclideanSpace ℝ ι → ℝ}
    {x_hat : W1InfVec t₀ t_f ι}
    (hg_err : HasNormModelErrorBound t₀ t_f Ω g_hat.rep g_star.rep eps_norm)
    (hx_mem : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), vecValueLpL t₀ t_f ι x_hat t ∈ Ω) :
    IsNormBounded (volume.restrict (Ioo t₀ t_f))
      (fun t ↦ eps_norm t (vecValueLpL t₀ t_f ι x_hat t))
      (CaratheodoryCk.evalAlong (vecValueLpL t₀ t_f ι x_hat) (g_hat - g_star)) := by
  let xLp := vecValueLpL t₀ t_f ι x_hat; rw [isNormBounded_iff]
  filter_upwards [CaratheodoryCk.coeFn_evalAlong xLp (g_hat - g_star),
    CaratheodoryCk.rep_sub_ae g_hat g_star, hasNormModelErrorBound_iff.mp hg_err, hx_mem]
    with t heval hsub herr hx
  rw [heval, hsub (xLp t)]; exact herr (xLp t) hx

/-! ### 2. Linear-quadratic optimal control formulations, sign symmetry, and equivalence -/

/-- Feasibility predicate for the state-dependent component perturbation problem. -/
def IsFeasibleLQOCP0 (ht : t₀ < t_f)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x_hat : W1InfVec t₀ t_f ι) (g_hat : ComponentSpace t₀ t_f ι κ 2)
    (eps_traj : ℝ → EuclideanSpace ℝ κ) (δx : W1InfVec t₀ t_f ι)
    (δg : ComponentSpace t₀ t_f ι κ 2) : Prop :=
  IsStateSensitivitySol ht f x_hat g_hat δg δx ∧
    IsSymmBoxBounded (volume.restrict (Ioo t₀ t_f)) eps_traj
      (fun t ↦ δg.rep t (vecValueLpL t₀ t_f ι x_hat t))
theorem isFeasibleLQOCP0_def (ht : t₀ < t_f)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x_hat : W1InfVec t₀ t_f ι) (g_hat : ComponentSpace t₀ t_f ι κ 2)
    (eps_traj : ℝ → EuclideanSpace ℝ κ) (δx : W1InfVec t₀ t_f ι)
    (δg : ComponentSpace t₀ t_f ι κ 2) : IsFeasibleLQOCP0 ht f x_hat g_hat eps_traj δx δg =
      (IsStateSensitivitySol ht f x_hat g_hat δg δx ∧
        IsSymmBoxBounded (volume.restrict (Ioo t₀ t_f)) eps_traj
          (fun t ↦ δg.rep t (vecValueLpL t₀ t_f ι x_hat t))) := by rfl
@[simp, grind =] theorem isFeasibleLQOCP0_iff {ht : t₀ < t_f} {x_hat δx : W1InfVec t₀ t_f ι}
    {g_hat δg : ComponentSpace t₀ t_f ι κ 2} {eps_traj : ℝ → EuclideanSpace ℝ κ} :
    IsFeasibleLQOCP0 ht f x_hat g_hat eps_traj δx δg ↔
      IsStateSensitivitySol ht f x_hat g_hat δg δx ∧
        IsSymmBoxBounded (volume.restrict (Ioo t₀ t_f)) eps_traj
          (fun t ↦ δg.rep t (vecValueLpL t₀ t_f ι x_hat t)) := by rfl

/-- Optimality predicate for the state-dependent component perturbation problem. -/
def IsOptimalLQOCP0 (Q : ℝ → Matrix ι ι ℝ) (ht : t₀ < t_f)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x_hat : W1InfVec t₀ t_f ι) (g_hat : ComponentSpace t₀ t_f ι κ 2)
    (eps_traj : ℝ → EuclideanSpace ℝ κ) (δx : W1InfVec t₀ t_f ι)
    (δg : ComponentSpace t₀ t_f ι κ 2) : Prop :=
  IsFeasibleLQOCP0 ht f x_hat g_hat eps_traj δx δg ∧
    ∀ δx' δg', IsFeasibleLQOCP0 ht f x_hat g_hat eps_traj δx' δg' →
      lqocpObjective t₀ t_f Q δx' ≤ lqocpObjective t₀ t_f Q δx
theorem isOptimalLQOCP0_def (Q : ℝ → Matrix ι ι ℝ) (ht : t₀ < t_f)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x_hat : W1InfVec t₀ t_f ι) (g_hat : ComponentSpace t₀ t_f ι κ 2)
    (eps_traj : ℝ → EuclideanSpace ℝ κ) (δx : W1InfVec t₀ t_f ι)
    (δg : ComponentSpace t₀ t_f ι κ 2) : IsOptimalLQOCP0 Q ht f x_hat g_hat eps_traj δx δg =
      (IsFeasibleLQOCP0 ht f x_hat g_hat eps_traj δx δg ∧
        ∀ δx' δg', IsFeasibleLQOCP0 ht f x_hat g_hat eps_traj δx' δg' →
          lqocpObjective t₀ t_f Q δx' ≤ lqocpObjective t₀ t_f Q δx) := by rfl
@[simp, grind =] theorem isOptimalLQOCP0_iff {Q : ℝ → Matrix ι ι ℝ} {ht : t₀ < t_f}
    {x_hat δx : W1InfVec t₀ t_f ι} {g_hat δg : ComponentSpace t₀ t_f ι κ 2}
    {eps_traj : ℝ → EuclideanSpace ℝ κ} : IsOptimalLQOCP0 Q ht f x_hat g_hat eps_traj δx δg ↔
      IsFeasibleLQOCP0 ht f x_hat g_hat eps_traj δx δg ∧
        ∀ δx' δg', IsFeasibleLQOCP0 ht f x_hat g_hat eps_traj δx' δg' →
          lqocpObjective t₀ t_f Q δx' ≤ lqocpObjective t₀ t_f Q δx := by rfl

/-- Feasibility predicate for the box-constrained $L^\infty$-control linear-quadratic problem. -/
def IsFeasibleLQOCP (ht : t₀ < t_f)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x_hat : W1InfVec t₀ t_f ι) (g_hat : ComponentSpace t₀ t_f ι κ 2)
    (eps_traj : ℝ → EuclideanSpace ℝ κ) (δx : W1InfVec t₀ t_f ι) (δ : StateLpTop t₀ t_f κ) : Prop :=
  ((vecDerivLpL t₀ t_f ι δx : ℝ → EuclideanSpace ℝ ι) =ᵐ[volume.restrict (Ioo t₀ t_f)] fun t ↦
      linearizedStateCLM f (vecValueLpL t₀ t_f ι x_hat) g_hat t (vecValueLpL t₀ t_f ι δx t) +
        linearizedCompCLM f (vecValueLpL t₀ t_f ι x_hat) g_hat t (δ t)) ∧
    vecEvalLeftL ht ι δx = 0 ∧ IsSymmBoxBounded (volume.restrict (Ioo t₀ t_f)) eps_traj δ
theorem isFeasibleLQOCP_def (ht : t₀ < t_f)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x_hat : W1InfVec t₀ t_f ι) (g_hat : ComponentSpace t₀ t_f ι κ 2)
    (eps_traj : ℝ → EuclideanSpace ℝ κ) (δx : W1InfVec t₀ t_f ι) (δ : StateLpTop t₀ t_f κ) :
    IsFeasibleLQOCP ht f x_hat g_hat eps_traj δx δ =
      (((vecDerivLpL t₀ t_f ι δx : ℝ → EuclideanSpace ℝ ι) =ᵐ[volume.restrict (Ioo t₀ t_f)] fun t ↦
          linearizedStateCLM f (vecValueLpL t₀ t_f ι x_hat) g_hat t (vecValueLpL t₀ t_f ι δx t) +
            linearizedCompCLM f (vecValueLpL t₀ t_f ι x_hat) g_hat t (δ t)) ∧
        vecEvalLeftL ht ι δx = 0 ∧
        IsSymmBoxBounded (volume.restrict (Ioo t₀ t_f)) eps_traj δ) := by rfl
@[simp, grind =] theorem isFeasibleLQOCP_iff {ht : t₀ < t_f} {x_hat δx : W1InfVec t₀ t_f ι}
    {g_hat : ComponentSpace t₀ t_f ι κ 2} {eps_traj : ℝ → EuclideanSpace ℝ κ}
    {δ : StateLpTop t₀ t_f κ} : IsFeasibleLQOCP ht f x_hat g_hat eps_traj δx δ ↔
      ((vecDerivLpL t₀ t_f ι δx : ℝ → EuclideanSpace ℝ ι) =ᵐ[volume.restrict (Ioo t₀ t_f)] fun t ↦
          linearizedStateCLM f (vecValueLpL t₀ t_f ι x_hat) g_hat t (vecValueLpL t₀ t_f ι δx t) +
            linearizedCompCLM f (vecValueLpL t₀ t_f ι x_hat) g_hat t (δ t)) ∧
        vecEvalLeftL ht ι δx = 0 ∧
        IsSymmBoxBounded (volume.restrict (Ioo t₀ t_f)) eps_traj δ := by rfl

/-- Optimality predicate for the box-constrained $L^\infty$-control linear-quadratic problem. -/
def IsOptimalLQOCP (Q : ℝ → Matrix ι ι ℝ) (ht : t₀ < t_f)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x_hat : W1InfVec t₀ t_f ι) (g_hat : ComponentSpace t₀ t_f ι κ 2)
    (eps_traj : ℝ → EuclideanSpace ℝ κ) (δx : W1InfVec t₀ t_f ι) (δ : StateLpTop t₀ t_f κ) : Prop :=
  IsFeasibleLQOCP ht f x_hat g_hat eps_traj δx δ ∧
    ∀ δx' δ', IsFeasibleLQOCP ht f x_hat g_hat eps_traj δx' δ' →
      lqocpObjective t₀ t_f Q δx' ≤ lqocpObjective t₀ t_f Q δx
theorem isOptimalLQOCP_def (Q : ℝ → Matrix ι ι ℝ) (ht : t₀ < t_f)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x_hat : W1InfVec t₀ t_f ι) (g_hat : ComponentSpace t₀ t_f ι κ 2)
    (eps_traj : ℝ → EuclideanSpace ℝ κ) (δx : W1InfVec t₀ t_f ι) (δ : StateLpTop t₀ t_f κ) :
    IsOptimalLQOCP Q ht f x_hat g_hat eps_traj δx δ =
      (IsFeasibleLQOCP ht f x_hat g_hat eps_traj δx δ ∧
        ∀ δx' δ', IsFeasibleLQOCP ht f x_hat g_hat eps_traj δx' δ' →
          lqocpObjective t₀ t_f Q δx' ≤ lqocpObjective t₀ t_f Q δx) := by rfl
@[simp, grind =] theorem isOptimalLQOCP_iff {Q : ℝ → Matrix ι ι ℝ} {ht : t₀ < t_f}
    {x_hat δx : W1InfVec t₀ t_f ι} {g_hat : ComponentSpace t₀ t_f ι κ 2}
    {eps_traj : ℝ → EuclideanSpace ℝ κ} {δ : StateLpTop t₀ t_f κ} :
    IsOptimalLQOCP Q ht f x_hat g_hat eps_traj δx δ ↔
      IsFeasibleLQOCP ht f x_hat g_hat eps_traj δx δ ∧
        ∀ δx' δ', IsFeasibleLQOCP ht f x_hat g_hat eps_traj δx' δ' →
          lqocpObjective t₀ t_f Q δx' ≤ lqocpObjective t₀ t_f Q δx := by rfl

/-- Sign-flip symmetry of `IsFeasibleLQOCP`. -/
theorem IsFeasibleLQOCP.neg {ht : t₀ < t_f} {x_hat δx : W1InfVec t₀ t_f ι}
    {g_hat : ComponentSpace t₀ t_f ι κ 2} {eps_traj : ℝ → EuclideanSpace ℝ κ}
    {δ : StateLpTop t₀ t_f κ} (h : IsFeasibleLQOCP ht f x_hat g_hat eps_traj δx δ) :
    IsFeasibleLQOCP ht f x_hat g_hat eps_traj (-δx) (-δ) := by
  rcases h with ⟨hode, hleft, hbox⟩
  refine ⟨?_, by rw [map_neg, hleft, neg_zero], ?_⟩
  · rw [map_neg, map_neg]
    filter_upwards [Lp.coeFn_neg (vecDerivLpL t₀ t_f ι δx),
      Lp.coeFn_neg (vecValueLpL t₀ t_f ι δx), Lp.coeFn_neg δ, hode] with t hd hv hδ heq
    rw [hd, Pi.neg_apply, heq, hv, Pi.neg_apply, hδ, Pi.neg_apply, map_neg, map_neg, neg_add]
  · rw [isSymmBoxBounded_iff_abs_le] at hbox ⊢
    filter_upwards [Lp.coeFn_neg δ, hbox] with t hδ ht j
    rw [hδ, Pi.neg_apply, PiLp.neg_apply, abs_neg]; exact ht j
theorem isFeasibleLQOCP_neg_iff {ht : t₀ < t_f} {x_hat δx : W1InfVec t₀ t_f ι}
    {g_hat : ComponentSpace t₀ t_f ι κ 2} {eps_traj : ℝ → EuclideanSpace ℝ κ}
    {δ : StateLpTop t₀ t_f κ} : IsFeasibleLQOCP ht f x_hat g_hat eps_traj (-δx) (-δ) ↔
      IsFeasibleLQOCP ht f x_hat g_hat eps_traj δx δ :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsFeasibleLQOCP.neg⟩

/-- Sign-flip symmetry of `IsOptimalLQOCP`: if `(δx, δ)` is optimal, so is `(-δx, -δ)`. -/
theorem IsOptimalLQOCP.neg {Q : ℝ → Matrix ι ι ℝ} {ht : t₀ < t_f} {x_hat δx : W1InfVec t₀ t_f ι}
    {g_hat : ComponentSpace t₀ t_f ι κ 2} {eps_traj : ℝ → EuclideanSpace ℝ κ}
    {δ : StateLpTop t₀ t_f κ} (h : IsOptimalLQOCP Q ht f x_hat g_hat eps_traj δx δ) :
    IsOptimalLQOCP Q ht f x_hat g_hat eps_traj (-δx) (-δ) := by
  refine ⟨h.1.neg, fun δx' δ' hfeas ↦ ?_⟩; rw [lqocpObjective_neg]; exact h.2 δx' δ' hfeas
theorem isOptimalLQOCP_neg_iff {Q : ℝ → Matrix ι ι ℝ} {ht : t₀ < t_f}
    {x_hat δx : W1InfVec t₀ t_f ι} {g_hat : ComponentSpace t₀ t_f ι κ 2}
    {eps_traj : ℝ → EuclideanSpace ℝ κ} {δ : StateLpTop t₀ t_f κ} :
    IsOptimalLQOCP Q ht f x_hat g_hat eps_traj (-δx) (-δ) ↔
      IsOptimalLQOCP Q ht f x_hat g_hat eps_traj δx δ :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsOptimalLQOCP.neg⟩

/-- **Forward feasibility map** from `IsFeasibleLQOCP0` to `IsFeasibleLQOCP` via `evalAlong`. -/
theorem isFeasibleLQOCP_evalAlong_of_isFeasibleLQOCP0 {ht : t₀ < t_f}
    {x_hat δx : W1InfVec t₀ t_f ι} {g_hat δg : ComponentSpace t₀ t_f ι κ 2}
    {eps_traj : ℝ → EuclideanSpace ℝ κ} (h : IsFeasibleLQOCP0 ht f x_hat g_hat eps_traj δx δg) :
    IsFeasibleLQOCP ht f x_hat g_hat eps_traj δx
      (CaratheodoryCk.evalAlong (vecValueLpL t₀ t_f ι x_hat) δg) := by
  let xLp := vecValueLpL t₀ t_f ι x_hat; rcases h with ⟨hsens, hbox⟩
  refine ⟨?_, hsens.vecEvalLeftL_eq, ?_⟩
  · filter_upwards [hsens.vecDerivLpL_ae_eq, CaratheodoryCk.coeFn_evalAlong xLp δg]
      with t ht_ode heval
    rw [ht_ode, heval]
  · rw [isSymmBoxBounded_iff_abs_le] at hbox ⊢
    filter_upwards [hbox, CaratheodoryCk.coeFn_evalAlong xLp δg] with t ht_box heval j
    rw [heval]; exact ht_box j

/-- **Reverse feasibility map** from `IsFeasibleLQOCP` to `IsFeasibleLQOCP0` via `constX`. -/
theorem isFeasibleLQOCP0_constX_of_isFeasibleLQOCP {ht : t₀ < t_f} {x_hat δx : W1InfVec t₀ t_f ι}
    {g_hat : ComponentSpace t₀ t_f ι κ 2} {eps_traj : ℝ → EuclideanSpace ℝ κ}
    {δ : StateLpTop t₀ t_f κ} (h : IsFeasibleLQOCP ht f x_hat g_hat eps_traj δx δ) :
    IsFeasibleLQOCP0 ht f x_hat g_hat eps_traj δx
      (CaratheodoryCk.constX (EuclideanSpace ℝ ι) 2 δ) := by
  let xLp := vecValueLpL t₀ t_f ι x_hat; rcases h with ⟨hode, hleft, hbox⟩
  rw [isFeasibleLQOCP0_iff, isStateSensitivitySol_iff]; refine ⟨⟨?_, hleft⟩, ?_⟩
  · filter_upwards [hode, CaratheodoryCk.rep_constX_ae (EuclideanSpace ℝ ι) 2 δ] with t ht_ode hrep
    rw [ht_ode, hrep (xLp t)]
  · rw [isSymmBoxBounded_iff_abs_le] at hbox ⊢
    filter_upwards [hbox, CaratheodoryCk.rep_constX_ae (EuclideanSpace ℝ ι) 2 δ]
      with t ht_box hrep j
    rw [hrep (xLp t)]; exact ht_box j

/-- Optimality transfer from `IsOptimalLQOCP0` to `IsOptimalLQOCP` via `evalAlong`. -/
theorem isOptimalLQOCP_evalAlong_of_isOptimalLQOCP0 {Q : ℝ → Matrix ι ι ℝ} {ht : t₀ < t_f}
    {x_hat δx : W1InfVec t₀ t_f ι} {g_hat δg : ComponentSpace t₀ t_f ι κ 2}
    {eps_traj : ℝ → EuclideanSpace ℝ κ} (h : IsOptimalLQOCP0 Q ht f x_hat g_hat eps_traj δx δg) :
    IsOptimalLQOCP Q ht f x_hat g_hat eps_traj δx
      (CaratheodoryCk.evalAlong (vecValueLpL t₀ t_f ι x_hat) δg) :=
  ⟨isFeasibleLQOCP_evalAlong_of_isFeasibleLQOCP0 h.1,
    fun δx' _ hfeas ↦ h.2 δx' _ (isFeasibleLQOCP0_constX_of_isFeasibleLQOCP hfeas)⟩

/-- Optimality transfer from `IsOptimalLQOCP` to `IsOptimalLQOCP0` via `constX`. -/
theorem isOptimalLQOCP0_constX_of_isOptimalLQOCP {Q : ℝ → Matrix ι ι ℝ} {ht : t₀ < t_f}
    {x_hat δx : W1InfVec t₀ t_f ι} {g_hat : ComponentSpace t₀ t_f ι κ 2}
    {eps_traj : ℝ → EuclideanSpace ℝ κ} {δ : StateLpTop t₀ t_f κ}
    (h : IsOptimalLQOCP Q ht f x_hat g_hat eps_traj δx δ) :
    IsOptimalLQOCP0 Q ht f x_hat g_hat eps_traj δx
      (CaratheodoryCk.constX (EuclideanSpace ℝ ι) 2 δ) :=
  ⟨isFeasibleLQOCP0_constX_of_isFeasibleLQOCP h.1,
    fun δx' _ hfeas ↦ h.2 δx' _ (isFeasibleLQOCP_evalAlong_of_isFeasibleLQOCP0 hfeas)⟩

/-- **Equivalence of state-dependent and $L^\infty$-control formulations**: equality of feasible
state sets, achievable objective value sets, and optimal state trajectories. -/
theorem lqocp0_equiv_lqocp (Q : ℝ → Matrix ι ι ℝ) (ht : t₀ < t_f)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x_hat : W1InfVec t₀ t_f ι) (g_hat : ComponentSpace t₀ t_f ι κ 2)
    (eps_traj : ℝ → EuclideanSpace ℝ κ) :
    ({δx | ∃ δg, IsFeasibleLQOCP0 ht f x_hat g_hat eps_traj δx δg} =
      {δx | ∃ δ, IsFeasibleLQOCP ht f x_hat g_hat eps_traj δx δ}) ∧
    (lqocpObjective t₀ t_f Q '' {δx | ∃ δg, IsFeasibleLQOCP0 ht f x_hat g_hat eps_traj δx δg} =
      lqocpObjective t₀ t_f Q '' {δx | ∃ δ, IsFeasibleLQOCP ht f x_hat g_hat eps_traj δx δ}) ∧
    (∀ δx : W1InfVec t₀ t_f ι,
      (∃ δg, IsOptimalLQOCP0 Q ht f x_hat g_hat eps_traj δx δg) ↔
        (∃ δ, IsOptimalLQOCP Q ht f x_hat g_hat eps_traj δx δ)) := by
  have hset : {δx | ∃ δg, IsFeasibleLQOCP0 ht f x_hat g_hat eps_traj δx δg} =
      {δx | ∃ δ, IsFeasibleLQOCP ht f x_hat g_hat eps_traj δx δ} := Set.ext fun _ ↦
    ⟨fun ⟨_, h⟩ ↦ ⟨_, isFeasibleLQOCP_evalAlong_of_isFeasibleLQOCP0 h⟩,
      fun ⟨_, h⟩ ↦ ⟨_, isFeasibleLQOCP0_constX_of_isFeasibleLQOCP h⟩⟩
  exact ⟨hset, congrArg (Set.image (lqocpObjective t₀ t_f Q)) hset, fun _ ↦
    ⟨fun ⟨_, h⟩ ↦ ⟨_, isOptimalLQOCP_evalAlong_of_isOptimalLQOCP0 h⟩,
      fun ⟨_, h⟩ ↦ ⟨_, isOptimalLQOCP0_constX_of_isOptimalLQOCP h⟩⟩⟩

/-! ### 3. Sensitivity-based state error upper bounds under box and norm constraints -/

/-- **Feasibility of the true model-error sensitivity pair** along `x_hat` valued a.e. in `Ω`. -/
theorem isFeasibleLQOCP_modelError (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) {Ω : Set (EuclideanSpace ℝ ι)}
    {g_hat g_star : ComponentSpace t₀ t_f ι κ 2}
    {eps : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hg_err : HasComponentwiseModelErrorBound t₀ t_f Ω g_hat.rep g_star.rep eps)
    (hx_mem : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), vecValueLpL t₀ t_f ι
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat) t ∈ Ω) :
    IsFeasibleLQOCP ht f (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat) g_hat
      (fun t ↦ eps t (vecValueLpL t₀ t_f ι
        (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat) t))
      (fderiv ℝ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)) g_hat
        (g_hat - g_star))
      (CaratheodoryCk.evalAlong (vecValueLpL t₀ t_f ι
        (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat))
        (g_hat - g_star)) := by
  have hsens := isStateSensitivitySol_fderiv_componentW1InfSol ht x₀ hf g_hat (g_hat - g_star)
  refine ⟨?_, hsens.vecEvalLeftL_eq, isSymmBoxBounded_evalAlong_sub hg_err hx_mem⟩
  filter_upwards [hsens.vecDerivLpL_ae_eq, CaratheodoryCk.coeFn_evalAlong
    (vecValueLpL t₀ t_f ι (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat))
    (g_hat - g_star)] with t ht_ode heval
  rw [ht_ode, heval]

/-- **Sensitivity-based state error bound (`Ω`-localized)**: any optimal solution `(δx, δ)` of
`IsOptimalLQOCP` upper-bounds the weighted $L^2$ norm of `x_g(g_hat)(g_hat - g_star)`. -/
theorem state_sensitivity_error_bound (Q : ℝ → Matrix ι ι ℝ) (ht : t₀ < t_f)
    (x₀ : EuclideanSpace ℝ ι) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    {Ω : Set (EuclideanSpace ℝ ι)} {g_hat g_star : ComponentSpace t₀ t_f ι κ 2}
    {eps : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {δx : W1InfVec t₀ t_f ι}
    {δ : StateLpTop t₀ t_f κ}
    (hg_err : HasComponentwiseModelErrorBound t₀ t_f Ω g_hat.rep g_star.rep eps)
    (hx_mem : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), vecValueLpL t₀ t_f ι
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat) t ∈ Ω)
    (hopt : IsOptimalLQOCP Q ht f
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat) g_hat
      (fun t ↦ eps t (vecValueLpL t₀ t_f ι
        (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat) t)) δx δ) :
    (1 / 2 : ℝ) * (∫ t in t₀..t_f, euclidQNormSq (Q t) (vecValueLpL t₀ t_f ι
        (fderiv ℝ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)) g_hat
          (g_hat - g_star)) t)) ≤
      (1 / 2 : ℝ) * (∫ t in t₀..t_f, euclidQNormSq (Q t) (vecValueLpL t₀ t_f ι δx t)) := by
  simpa only [lqocpObjective_def, weightedTrajectoryNormSq_def] using
    hopt.2 _ _ (isFeasibleLQOCP_modelError ht x₀ hf hg_err hx_mem)

/-- **Whole-space (`Ω = Set.univ`) sensitivity-based state error bound**. -/
theorem state_sensitivity_error_bound_univ (Q : ℝ → Matrix ι ι ℝ) (ht : t₀ < t_f)
    (x₀ : EuclideanSpace ℝ ι) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    {g_hat g_star : ComponentSpace t₀ t_f ι κ 2}
    {eps : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {δx : W1InfVec t₀ t_f ι}
    {δ : StateLpTop t₀ t_f κ}
    (hg_err : HasComponentwiseModelErrorBound t₀ t_f Set.univ g_hat.rep g_star.rep eps)
    (hopt : IsOptimalLQOCP Q ht f
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat) g_hat
      (fun t ↦ eps t (vecValueLpL t₀ t_f ι
        (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat) t)) δx δ) :
    (1 / 2 : ℝ) * (∫ t in t₀..t_f, euclidQNormSq (Q t) (vecValueLpL t₀ t_f ι
        (fderiv ℝ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)) g_hat
          (g_hat - g_star)) t)) ≤
      (1 / 2 : ℝ) * (∫ t in t₀..t_f, euclidQNormSq (Q t) (vecValueLpL t₀ t_f ι δx t)) :=
  state_sensitivity_error_bound Q ht x₀ hf hg_err (Filter.Eventually.of_forall fun _ ↦ mem_univ _)
    hopt

/-- Feasibility predicate for the norm-constrained linear-quadratic optimal control problem. -/
def IsFeasibleNormLQOCP (ht : t₀ < t_f)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x_hat : W1InfVec t₀ t_f ι) (g_hat : ComponentSpace t₀ t_f ι κ 2)
    (eps_norm_traj : ℝ → ℝ) (δx : W1InfVec t₀ t_f ι) (δ : StateLpTop t₀ t_f κ) : Prop :=
  ((vecDerivLpL t₀ t_f ι δx : ℝ → EuclideanSpace ℝ ι) =ᵐ[volume.restrict (Ioo t₀ t_f)] fun t ↦
      linearizedStateCLM f (vecValueLpL t₀ t_f ι x_hat) g_hat t (vecValueLpL t₀ t_f ι δx t) +
        linearizedCompCLM f (vecValueLpL t₀ t_f ι x_hat) g_hat t (δ t)) ∧
    vecEvalLeftL ht ι δx = 0 ∧ IsNormBounded (volume.restrict (Ioo t₀ t_f)) eps_norm_traj δ
theorem isFeasibleNormLQOCP_def (ht : t₀ < t_f)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x_hat : W1InfVec t₀ t_f ι) (g_hat : ComponentSpace t₀ t_f ι κ 2)
    (eps_norm_traj : ℝ → ℝ) (δx : W1InfVec t₀ t_f ι) (δ : StateLpTop t₀ t_f κ) :
    IsFeasibleNormLQOCP ht f x_hat g_hat eps_norm_traj δx δ =
      (((vecDerivLpL t₀ t_f ι δx : ℝ → EuclideanSpace ℝ ι) =ᵐ[volume.restrict (Ioo t₀ t_f)] fun t ↦
          linearizedStateCLM f (vecValueLpL t₀ t_f ι x_hat) g_hat t (vecValueLpL t₀ t_f ι δx t) +
            linearizedCompCLM f (vecValueLpL t₀ t_f ι x_hat) g_hat t (δ t)) ∧
        vecEvalLeftL ht ι δx = 0 ∧
        IsNormBounded (volume.restrict (Ioo t₀ t_f)) eps_norm_traj δ) := by rfl
@[simp, grind =] theorem isFeasibleNormLQOCP_iff {ht : t₀ < t_f} {x_hat δx : W1InfVec t₀ t_f ι}
    {g_hat : ComponentSpace t₀ t_f ι κ 2} {eps_norm_traj : ℝ → ℝ} {δ : StateLpTop t₀ t_f κ} :
    IsFeasibleNormLQOCP ht f x_hat g_hat eps_norm_traj δx δ ↔
      ((vecDerivLpL t₀ t_f ι δx : ℝ → EuclideanSpace ℝ ι) =ᵐ[volume.restrict (Ioo t₀ t_f)] fun t ↦
          linearizedStateCLM f (vecValueLpL t₀ t_f ι x_hat) g_hat t (vecValueLpL t₀ t_f ι δx t) +
            linearizedCompCLM f (vecValueLpL t₀ t_f ι x_hat) g_hat t (δ t)) ∧
        vecEvalLeftL ht ι δx = 0 ∧
        IsNormBounded (volume.restrict (Ioo t₀ t_f)) eps_norm_traj δ := by rfl

/-- Optimality predicate for the norm-constrained linear-quadratic optimal control problem. -/
def IsOptimalNormLQOCP (Q : ℝ → Matrix ι ι ℝ) (ht : t₀ < t_f)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x_hat : W1InfVec t₀ t_f ι) (g_hat : ComponentSpace t₀ t_f ι κ 2)
    (eps_norm_traj : ℝ → ℝ) (δx : W1InfVec t₀ t_f ι) (δ : StateLpTop t₀ t_f κ) : Prop :=
  IsFeasibleNormLQOCP ht f x_hat g_hat eps_norm_traj δx δ ∧
    ∀ δx' δ', IsFeasibleNormLQOCP ht f x_hat g_hat eps_norm_traj δx' δ' →
      lqocpObjective t₀ t_f Q δx' ≤ lqocpObjective t₀ t_f Q δx
theorem isOptimalNormLQOCP_def (Q : ℝ → Matrix ι ι ℝ) (ht : t₀ < t_f)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι)
    (x_hat : W1InfVec t₀ t_f ι) (g_hat : ComponentSpace t₀ t_f ι κ 2)
    (eps_norm_traj : ℝ → ℝ) (δx : W1InfVec t₀ t_f ι) (δ : StateLpTop t₀ t_f κ) :
    IsOptimalNormLQOCP Q ht f x_hat g_hat eps_norm_traj δx δ =
      (IsFeasibleNormLQOCP ht f x_hat g_hat eps_norm_traj δx δ ∧
        ∀ δx' δ', IsFeasibleNormLQOCP ht f x_hat g_hat eps_norm_traj δx' δ' →
          lqocpObjective t₀ t_f Q δx' ≤ lqocpObjective t₀ t_f Q δx) := by rfl
@[simp, grind =] theorem isOptimalNormLQOCP_iff {Q : ℝ → Matrix ι ι ℝ} {ht : t₀ < t_f}
    {x_hat δx : W1InfVec t₀ t_f ι} {g_hat : ComponentSpace t₀ t_f ι κ 2}
    {eps_norm_traj : ℝ → ℝ} {δ : StateLpTop t₀ t_f κ} :
    IsOptimalNormLQOCP Q ht f x_hat g_hat eps_norm_traj δx δ ↔
      IsFeasibleNormLQOCP ht f x_hat g_hat eps_norm_traj δx δ ∧
        ∀ δx' δ', IsFeasibleNormLQOCP ht f x_hat g_hat eps_norm_traj δx' δ' →
          lqocpObjective t₀ t_f Q δx' ≤ lqocpObjective t₀ t_f Q δx := by rfl

/-- Feasibility of the true model-error sensitivity pair for `IsFeasibleNormLQOCP`. -/
theorem isFeasibleNormLQOCP_modelError (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι)
    (hf : HasDynamicsC1Assumptions t₀ t_f f) {Ω : Set (EuclideanSpace ℝ ι)}
    {g_hat g_star : ComponentSpace t₀ t_f ι κ 2} {eps_norm : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hg_err : HasNormModelErrorBound t₀ t_f Ω g_hat.rep g_star.rep eps_norm)
    (hx_mem : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), vecValueLpL t₀ t_f ι
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat) t ∈ Ω) :
    IsFeasibleNormLQOCP ht f
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat) g_hat
      (fun t ↦ eps_norm t (vecValueLpL t₀ t_f ι
        (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat) t))
      (fderiv ℝ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)) g_hat
        (g_hat - g_star))
      (CaratheodoryCk.evalAlong (vecValueLpL t₀ t_f ι
        (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat))
        (g_hat - g_star)) := by
  have hsens := isStateSensitivitySol_fderiv_componentW1InfSol ht x₀ hf g_hat (g_hat - g_star)
  refine ⟨?_, hsens.vecEvalLeftL_eq, isNormBounded_evalAlong_sub hg_err hx_mem⟩
  filter_upwards [hsens.vecDerivLpL_ae_eq, CaratheodoryCk.coeFn_evalAlong
    (vecValueLpL t₀ t_f ι (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat))
    (g_hat - g_star)] with t ht_ode heval
  rw [ht_ode, heval]

/-- **Sensitivity-based state error bound under norm control constraints (`Ω`-localized)**. -/
theorem state_sensitivity_error_bound_of_norm_constraints (Q : ℝ → Matrix ι ι ℝ) (ht : t₀ < t_f)
    (x₀ : EuclideanSpace ℝ ι) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    {Ω : Set (EuclideanSpace ℝ ι)} {g_hat g_star : ComponentSpace t₀ t_f ι κ 2}
    {eps_norm : ℝ → EuclideanSpace ℝ ι → ℝ} {δx : W1InfVec t₀ t_f ι} {δ : StateLpTop t₀ t_f κ}
    (hg_err : HasNormModelErrorBound t₀ t_f Ω g_hat.rep g_star.rep eps_norm)
    (hx_mem : ∀ᵐ t ∂volume.restrict (Ioo t₀ t_f), vecValueLpL t₀ t_f ι
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat) t ∈ Ω)
    (hopt : IsOptimalNormLQOCP Q ht f
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat) g_hat
      (fun t ↦ eps_norm t (vecValueLpL t₀ t_f ι
        (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat) t)) δx δ) :
    (1 / 2 : ℝ) * (∫ t in t₀..t_f, euclidQNormSq (Q t) (vecValueLpL t₀ t_f ι
        (fderiv ℝ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)) g_hat
          (g_hat - g_star)) t)) ≤
      (1 / 2 : ℝ) * (∫ t in t₀..t_f, euclidQNormSq (Q t) (vecValueLpL t₀ t_f ι δx t)) := by
  simpa only [lqocpObjective_def, weightedTrajectoryNormSq_def] using
    hopt.2 _ _ (isFeasibleNormLQOCP_modelError ht x₀ hf hg_err hx_mem)

/-- **Whole-space (`Ω = Set.univ`) sensitivity-based state error bound under norm constraints**. -/
theorem state_sensitivity_error_bound_of_norm_constraints_univ (Q : ℝ → Matrix ι ι ℝ)
    (ht : t₀ < t_f) (x₀ : EuclideanSpace ℝ ι) (hf : HasDynamicsC1Assumptions t₀ t_f f)
    {g_hat g_star : ComponentSpace t₀ t_f ι κ 2} {eps_norm : ℝ → EuclideanSpace ℝ ι → ℝ}
    {δx : W1InfVec t₀ t_f ι} {δ : StateLpTop t₀ t_f κ}
    (hg_err : HasNormModelErrorBound t₀ t_f Set.univ g_hat.rep g_star.rep eps_norm)
    (hopt : IsOptimalNormLQOCP Q ht f
      (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat) g_hat
      (fun t ↦ eps_norm t (vecValueLpL t₀ t_f ι
        (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2) g_hat) t)) δx δ) :
    (1 / 2 : ℝ) * (∫ t in t₀..t_f, euclidQNormSq (Q t) (vecValueLpL t₀ t_f ι
        (fderiv ℝ (componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)) g_hat
          (g_hat - g_star)) t)) ≤
      (1 / 2 : ℝ) * (∫ t in t₀..t_f, euclidQNormSq (Q t) (vecValueLpL t₀ t_f ι δx t)) :=
  state_sensitivity_error_bound_of_norm_constraints Q ht x₀ hf hg_err
    (Filter.Eventually.of_forall fun _ ↦ mem_univ _) hopt

end StateErrorTheory

/-! ### 4. Concrete non-vacuity witness on `Fin 2` and `Fin 1` over `(0, 1)` -/

section Witnesses

local instance instIsFiniteMeasureIooZeroOne : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

private lemma integral_unit_sq : ∫ t in (0 : ℝ)..1, t ^ 2 = (1 / 3 : ℝ) := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ ↦ τ ^ 3 / 3) (s ^ 2) s := fun s _ ↦ by
    simpa [pow_succ] using ((hasDerivAt_pow 3 s).div_const 3)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_pow 2).intervalIntegrable 0 1)]; norm_num

/-- Concrete `[Nontrivial]` non-vacuity witness on `Fin 2` and `Fin 1` over `(0, 1)` via
`embedPassDynamics` with `Q = fun _ ↦ 1` and `eps = 1`: exhibits `g_hat ≠ g_star` satisfying
`HasComponentwiseModelErrorBound`, an explicit optimal pair `(δx_opt, δ_opt)` solving
`IsOptimalLQOCP` with exact objective `1 / 6`, strictly positive linearized error `1 / 24 ≤ 1 / 6`,
and refutation of optimality at `(0, 0)`. -/
theorem state_sensitivity_error_bound_witness :
    let ht : (0 : ℝ) < 1 := by norm_num
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let hf := hasDynamicsC1Assumptions_embedPassDynamics
    let Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let eps : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ WithLp.toLp 2 ![1]
    ∃ (g_hat g_star : ComponentSpace 0 1 (Fin 2) (Fin 1) 2)
      (δx_opt : W1InfVec 0 1 (Fin 2)) (δ_opt : StateLpTop 0 1 (Fin 1)),
      let sol := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2)
      let x_hat := sol g_hat
      let eps_traj := fun t ↦ eps t (vecValueLpL 0 1 (Fin 2) x_hat t)
      g_hat ≠ g_star ∧ HasComponentwiseModelErrorBound 0 1 Set.univ g_hat.rep g_star.rep eps ∧
      IsOptimalLQOCP Q ht embedPassDynamics x_hat g_hat eps_traj δx_opt δ_opt ∧
      lqocpObjective 0 1 Q δx_opt = 1 / 6 ∧
      0 < lqocpObjective 0 1 Q (fderiv ℝ sol g_hat (g_hat - g_star)) ∧
      lqocpObjective 0 1 Q (fderiv ℝ sol g_hat (g_hat - g_star)) ≤ lqocpObjective 0 1 Q δx_opt ∧
      IsFeasibleLQOCP ht embedPassDynamics x_hat g_hat eps_traj 0 0 ∧
      ¬ IsOptimalLQOCP Q ht embedPassDynamics x_hat g_hat eps_traj 0 0 := by
  intro ht x₀ hf Q eps; let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  let u₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let δ_opt : StateLpTop 0 1 (Fin 1) := (memLp_top_const u₁).toLp (fun _ ↦ u₁)
  let g₁ := CaratheodoryCk.constX (EuclideanSpace ℝ (Fin 2)) 2 δ_opt; let g_hat := (1 / 2 : ℝ) • g₁
  have hg₁_rep : ∀ᵐ t ∂μ₀, ∀ x, g₁.rep t x = u₁ := by
    filter_upwards [CaratheodoryCk.rep_constX_ae (EuclideanSpace ℝ (Fin 2)) 2 δ_opt,
      (memLp_top_const u₁).coeFn_toLp (μ := μ₀)] with t hr hδ x; rw [hr x, hδ]
  have hgh_rep : ∀ᵐ t ∂μ₀, ∀ x, g_hat.rep t x = (1 / 2 : ℝ) • u₁ := by
    filter_upwards [CaratheodoryCk.rep_smul_ae (1 / 2 : ℝ) g₁, hg₁_rep] with t hs hr x
    rw [hs x, hr x]
  have hg_err : HasComponentwiseModelErrorBound 0 1 Set.univ g_hat.rep
      (0 : ComponentSpace 0 1 (Fin 2) (Fin 1) 2).rep eps := by
    rw [hasComponentwiseModelErrorBound_iff]
    filter_upwards [hgh_rep, CaratheodoryCk.rep_zero_ae (μ := μ₀) (E := EuclideanSpace ℝ (Fin 2))
      (F := EuclideanSpace ℝ (Fin 1)) (k := 2)] with t hgh hgs x _ j
    fin_cases j; rw [hgh x, hgs x]; norm_num [u₁, eps]
  let sol := componentW1InfSol ht x₀ hf.ivpAssumptions (by decide : 1 ≤ 2); let x_hat := sol g_hat
  let xLp := vecValueLpL 0 1 (Fin 2) x_hat; let eps_traj := fun t ↦ eps t (xLp t)
  let linCurve : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 0]
  have hpic : ∀ t ∈ Icc (0 : ℝ) 1, linCurve t = 0 + ∫ _ in (0 : ℝ)..t, e₀ := fun t _ ↦ by
    rw [zero_add, intervalIntegral.integral_const, sub_zero]
    exact PiLp.ext fun i ↦ by fin_cases i <;> simp [linCurve, e₀]
  obtain ⟨δx_opt, hrep_opt, _, hgrad_opt, -⟩ :=
    exists_w1InfVec_of_picard ht (memLp_top_const e₀) hpic
  have hlin_ae : ∀ᵐ t ∂μ₀, linearizedStateCLM embedPassDynamics xLp g_hat t = 0 ∧
      linearizedCompCLM embedPassDynamics xLp g_hat t = embedFin1ToFin2CLM := by
    filter_upwards [hgh_rep] with t hgh
    have hfy : fderiv ℝ (fun v ↦ embedPassDynamics t (xLp t) v) (g_hat.rep t (xLp t)) =
        embedFin1ToFin2CLM := embedFin1ToFin2CLM.hasFDerivAt.fderiv
    have hgx : fderiv ℝ (g_hat.rep t) (xLp t) = 0 := by
      rw [show g_hat.rep t = fun _ ↦ (1 / 2 : ℝ) • u₁ from funext hgh]
      exact (hasFDerivAt_const (𝕜 := ℝ) ((1 / 2 : ℝ) • u₁) _).fderiv
    exact ⟨ContinuousLinearMap.ext fun _ ↦ by simp [linearizedStateCLM_apply, hgx],
      ContinuousLinearMap.ext fun _ ↦ by rw [linearizedCompCLM_apply, hfy]⟩
  have hsol_g₁ : IsStateSensitivitySol ht embedPassDynamics x_hat g_hat g₁ δx_opt := by
    rw [isStateSensitivitySol_iff]; refine ⟨?_, ?_⟩
    · filter_upwards [hgrad_opt, hlin_ae, hg₁_rep] with t hgr ⟨hA, hB⟩ hg1
      rw [hgr, hA, hB, zero_apply, zero_add, hg1 (xLp t), embedFin1ToFin2CLM_def]
      exact PiLp.ext fun i ↦ by fin_cases i <;> simp [e₀, u₁]
    · rw [vecEvalLeftL_apply, hrep_opt ⟨0, left_mem_Icc.mpr ht.le⟩]
      exact PiLp.ext fun i ↦ by fin_cases i <;> simp [linCurve]
  have hfeas_opt : IsFeasibleLQOCP ht embedPassDynamics x_hat g_hat eps_traj δx_opt δ_opt := by
    have hbox1 : IsSymmBoxBounded μ₀ eps_traj (fun t ↦ g₁.rep t (xLp t)) := by
      rw [isSymmBoxBounded_iff_abs_le]; filter_upwards [hg₁_rep] with t hr j
      fin_cases j; rw [hr (xLp t)]; norm_num [u₁, eps_traj, eps]
    simpa only [g₁, CaratheodoryCk.evalAlong_constX] using
      isFeasibleLQOCP_evalAlong_of_isFeasibleLQOCP0 ⟨hsol_g₁, hbox1⟩
  have hsq_ae : (fun t ↦ ‖vecValueLpL 0 1 (Fin 2) δx_opt t‖ ^ 2) =ᵐ[μ₀] fun t ↦ t ^ 2 := by
    filter_upwards [vecValueLpL_ae_eq_vecIntervalRepL ht δx_opt, ae_restrict_mem measurableSet_Ioo]
      with t hv hm
    rw [hv, Set.projIcc_of_mem ht.le (Ioo_subset_Icc_self hm),
      hrep_opt ⟨t, Ioo_subset_Icc_self hm⟩, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [linCurve]
  have hobj_opt : lqocpObjective 0 1 Q δx_opt = 1 / 6 := by
    rw [lqocpObjective_def, weightedTrajectoryNormSq_const_one,
      intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hsq_ae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.le, integral_unit_sq]; norm_num
  have hopt : IsOptimalLQOCP Q ht embedPassDynamics x_hat g_hat eps_traj δx_opt δ_opt := by
    refine ⟨hfeas_opt, fun δx' δ' ⟨hode', hleft', hbox'⟩ ↦ ?_⟩
    rw [hobj_opt, lqocpObjective_def, weightedTrajectoryNormSq_const_one,
      intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    have hderiv_le : ∀ᵐ s ∂μ₀, ‖vecDerivLpL 0 1 (Fin 2) δx' s‖ ≤ 1 := by
      rw [isSymmBoxBounded_iff_abs_le] at hbox'
      filter_upwards [hode', hlin_ae, hbox'] with s hs ⟨hA, hB⟩ hb
      have hnorm : ‖embedFin1ToFin2CLM (δ' s)‖ = |δ' s 0| := by
        rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, embedFin1ToFin2CLM_def]
        simp [Real.sqrt_sq_eq_abs]
      rw [hs, hA, hB, zero_apply, zero_add, hnorm]; simpa [eps_traj, eps] using hb 0
    have hrep_le : ∀ t : Icc (0 : ℝ) 1, ‖vecIntervalRepL ht (Fin 2) δx' t‖ ≤ (t : ℝ) := fun t ↦ by
      have hsub := vecEvalAtL_sub_eq_intervalIntegral_vecDerivLpL ht δx'
        ⟨0, left_mem_Icc.mpr ht.le⟩ t
      rw [vecEvalAtL_apply, vecEvalAtL_apply, ← vecEvalLeftL_apply, hleft', sub_zero] at hsub
      rw [hsub, intervalIntegral.integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo]
      exact (norm_setIntegral_le_of_norm_le_const_ae (by rw [Real.volume_Ioo]; exact
        ENNReal.ofReal_lt_top) (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2)
        hderiv_le)).trans_eq
        (by rw [one_mul, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal t.2.1])
    have hae_val : ∀ᵐ t ∂μ₀, ‖vecValueLpL 0 1 (Fin 2) δx' t‖ ^ 2 ≤ t ^ 2 := by
      filter_upwards [vecValueLpL_ae_eq_vecIntervalRepL ht δx', ae_restrict_mem measurableSet_Ioo]
        with t hv hm
      rw [hv, Set.projIcc_of_mem ht.le (Ioo_subset_Icc_self hm)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hrep_le ⟨t, Ioo_subset_Icc_self hm⟩) 2
    have hint_l : Integrable (fun t ↦ ‖vecValueLpL 0 1 (Fin 2) δx' t‖ ^ 2) μ₀ := by
      rw [show (fun t ↦ ‖vecValueLpL 0 1 (Fin 2) δx' t‖ ^ 2) =
        fun t ↦ ⟪vecValueLpL 0 1 (Fin 2) δx' t, vecValueLpL 0 1 (Fin 2) δx' t⟫_ℝ
        from funext fun _ ↦ (@real_inner_self_eq_norm_sq _ _ _ _).symm]
      exact (intervalIntegrable_inner_lpTop ht.le (vecValueLpL 0 1 (Fin 2) δx')
        (vecValueLpL 0 1 (Fin 2) δx')).1.mono_set Ioo_subset_Ioc_self
    have hle := integral_mono_ae hint_l
      (((continuous_pow 2).intervalIntegrable 0 1).1.mono_set Ioo_subset_Ioc_self) hae_val
    have hrhs : ∫ t, t ^ 2 ∂μ₀ = 1 / 3 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le, integral_unit_sq]
    linarith
  have hfderiv_val : lqocpObjective 0 1 Q (fderiv ℝ sol g_hat (g_hat - 0)) = 1 / 24 := by
    have hfderiv_g₁ : fderiv ℝ sol g_hat g₁ = δx_opt := by
      rw [fderiv_componentW1InfSol]
      exact ((eq_stateSensitivityOp_iff_isStateSensitivitySol ht hf).mpr hsol_g₁).symm
    rw [sub_zero, show g_hat = (1 / 2 : ℝ) • g₁ from rfl, map_smul, hfderiv_g₁,
      lqocpObjective_def, weightedTrajectoryNormSq_const_one,
      intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo, map_smul]
    have hae_q : (fun t ↦ ‖((1 / 2 : ℝ) • vecValueLpL 0 1 (Fin 2) δx_opt) t‖ ^ 2) =ᵐ[μ₀]
        fun t ↦ (1 / 4 : ℝ) * t ^ 2 := by
      filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (vecValueLpL 0 1 (Fin 2) δx_opt), hsq_ae]
        with t hsm hsq
      rw [hsm, Pi.smul_apply, norm_smul, mul_pow, hsq]; norm_num
    rw [integral_congr_ae hae_q, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.le, integral_unit_sq]; norm_num
  have hg_ne : g_hat ≠ 0 := fun h0 ↦ by
    rw [h0, sub_zero, map_zero, lqocpObjective_zero_of_le ht.le] at hfderiv_val
    norm_num at hfderiv_val
  have hfeas_zero : IsFeasibleLQOCP ht embedPassDynamics x_hat g_hat eps_traj 0 0 := by
    refine ⟨?_, map_zero _, ?_⟩
    · rw [map_zero, map_zero]
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) ⊤ μ₀,
        Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) ⊤ μ₀] with t h0x h0u
      rw [h0x, h0u, Pi.zero_apply, Pi.zero_apply, map_zero, map_zero, add_zero]
    · rw [isSymmBoxBounded_iff_abs_le]
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) ⊤ μ₀] with t h0u j
      fin_cases j; rw [h0u, Pi.zero_apply, PiLp.zero_apply, abs_zero]; norm_num [eps_traj, eps]
  have hnot_opt_zero : ¬ IsOptimalLQOCP Q ht embedPassDynamics x_hat g_hat eps_traj 0 0 := by
    intro h0_opt; have hle := h0_opt.2 δx_opt δ_opt hfeas_opt
    rw [hobj_opt, lqocpObjective_zero_of_le ht.le] at hle; linarith
  refine ⟨g_hat, 0, δx_opt, δ_opt, hg_ne, hg_err, hopt, hobj_opt,
    by rw [hfderiv_val]; positivity, ?_, hfeas_zero, hnot_opt_zero⟩
  simpa only [lqocpObjective_def, weightedTrajectoryNormSq_def] using
    state_sensitivity_error_bound_univ Q ht x₀ hf hg_err hopt

end Witnesses

end Papers.arxiv_2411_09655
