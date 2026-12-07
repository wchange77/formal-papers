module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janavi Bhalala and B. Veena S. N. Rao,
   "Neural solver for sixth-order ordinary differential equations", arXiv:2509.11541 (v1),
   https://arxiv.org/abs/2509.11541. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2509_11541.Architecture

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Extrema

/-!
# Optimization Theory, Collocation Loss Calculus, Gradient Descent, and Adamax Dynamics

This module develops the optimization foundations, physics-informed collocation loss calculus,
gradient-descent solver algorithm, and Adamax moment/infinity-norm update bounds for
`arXiv:2509.11541v1`:

1. **Constrained and global minimization theory**: closedness of `C.feasibleSet` under continuous
   constraints (`isClosed_feasibleSet_of_continuous`), Weierstrass constrained minimum existence
   (`exists_isConstrainedMinimum_of_isCompact`), coercive global minimum existence on `ℝ^n`
   (`exists_isGlobalMinimum_of_tendsto_atTop`), convex local-to-global optimality
   (`isConstrainedMinimum_of_isLocalMinOn_convex`), and Fermat first-order optimality
   (`fderiv_eq_zero_of_isGlobalMinimum`, `deriv_update_eq_zero_of_isGlobalMinimum`).
2. **Physics-informed collocation loss calculus**: mean-squared residual expansion
   (`diffLoss_eq_sum_div`) and empty-grid degeneration (`diffLoss_eq_zero_of_isEmpty`); bridges
   from `lidstoneBoundaryLoss` to `6 * NeuralNetwork.boundaryLoss` on `Fin 6`
   (`lidstoneBoundaryLoss_eq_six_mul_boundaryLoss`) and from `totalLossSum` to
   `NeuralNetwork.pinnLoss 1 6` (`totalLossSum_eq_pinnLoss`); nonnegativity of all six loss
   functionals; endpoint trace bounds (`abs_sub_le_sqrt_lidstoneBoundaryLoss`,
   `abs_iteratedDeriv_two_mul_sub_le_sqrt_lidstoneBoundaryLoss`); zero-loss characterizations
   (`lidstoneBoundaryLoss_eq_zero_iff`, `diffLoss_eq_zero_iff`, `totalLossSq_eq_zero_iff`,
   `totalLossSum_eq_zero_iff`, `totalLossSq_eq_zero_iff_totalLossSum_eq_zero`); sharp quadratic
   comparison (`totalLossSum_sq_div_two_le_totalLossSq`, `totalLossSq_le_totalLossSum_sq`); global
   optimality of exact BVP solutions (`totalLoss_eq_zero_and_isMinOn_of_bvpSolution`,
   `isGlobalMinimum_paramTotalLoss_of_exact`); and the squared-loss chain rule
   (`hasDerivAt_totalLossSq_comp`, `hasDerivAt_paramTotalLossSq_update`).
3. **Gradient-descent solver loop and smooth convergence**: coordinate gradient `coordGrad`
   (`coordGrad_eq_fderiv_pi`), update `gradDescentStep`, bounded-epoch training loop
   `solverTrainLoop` and `runAlgorithm1` (epoch cap, iterate identity
   `snd_solverTrainLoop_eq_iterate`, and tolerance postcondition
   `loss_snd_solverTrainLoop_le_tol_of_lt`), monotone descent and $O(1 / N)$ min-squared-gradient
   rate (`exists_lt_norm_coordGrad_sq_le_of_smooth_descent`), and concrete verification on
   `halfSqNorm` (`halfSqNorm_smooth_descent_witness`).
4. **Adamax optimizer dynamics**: step `adamaxStep` and rollout `adamaxRollout` from
   `initAdamaxState`, step-counter and `infNorm` nonnegativity invariants, zero-gradient fixed
   point (`adamaxRollout_zero_grads`), Kingma–Ba moment dominance
   (`abs_firstMoment_le_of_beta1_lt_beta2`), scale-invariant parameter update bound
   (`abs_adamax_param_step_le`), and specialization to `defaultSolverAdamaxConfig`
   (`defaultSolverAdamaxConfig_rollout_bounds`).

## Main declarations

- **Minimization theory**: `Papers.arxiv_2509_11541.isClosed_feasibleSet_of_continuous`,
  `Papers.arxiv_2509_11541.exists_isConstrainedMinimum_of_isCompact`,
  `Papers.arxiv_2509_11541.exists_isGlobalMinimum_of_tendsto_atTop`,
  `Papers.arxiv_2509_11541.isConstrainedMinimum_of_isLocalMinOn_convex`,
  `Papers.arxiv_2509_11541.fderiv_eq_zero_of_isGlobalMinimum`,
  `Papers.arxiv_2509_11541.deriv_update_eq_zero_of_isGlobalMinimum`.
- **Collocation loss calculus**: `Papers.arxiv_2509_11541.diffLoss_eq_sum_div`,
  `Papers.arxiv_2509_11541.diffLoss_eq_zero_of_isEmpty`,
  `Papers.arxiv_2509_11541.lidstoneTraceOp`,
  `Papers.arxiv_2509_11541.lidstoneTargetFn`,
  `Papers.arxiv_2509_11541.lidstoneBoundaryLoss_eq_six_mul_boundaryLoss`,
  `Papers.arxiv_2509_11541.totalLossSum_eq_pinnLoss`,
  `Papers.arxiv_2509_11541.diffLoss_nonneg`,
  `Papers.arxiv_2509_11541.lidstoneBoundaryLoss_nonneg`,
  `Papers.arxiv_2509_11541.totalLossSq_nonneg`,
  `Papers.arxiv_2509_11541.totalLossSum_nonneg`,
  `Papers.arxiv_2509_11541.paramTotalLossSq_nonneg`,
  `Papers.arxiv_2509_11541.paramTotalLossSum_nonneg`,
  `Papers.arxiv_2509_11541.abs_sub_le_sqrt_lidstoneBoundaryLoss`,
  `Papers.arxiv_2509_11541.abs_iteratedDeriv_two_mul_sub_le_sqrt_lidstoneBoundaryLoss`,
  `Papers.arxiv_2509_11541.lidstoneBoundaryLoss_eq_zero_iff`,
  `Papers.arxiv_2509_11541.diffLoss_eq_zero_iff`,
  `Papers.arxiv_2509_11541.totalLossSq_eq_zero_iff`,
  `Papers.arxiv_2509_11541.totalLossSum_eq_zero_iff`,
  `Papers.arxiv_2509_11541.totalLossSq_eq_zero_iff_totalLossSum_eq_zero`,
  `Papers.arxiv_2509_11541.totalLossSum_sq_div_two_le_totalLossSq`,
  `Papers.arxiv_2509_11541.totalLossSq_le_totalLossSum_sq`,
  `Papers.arxiv_2509_11541.totalLoss_eq_zero_and_isMinOn_of_bvpSolution`,
  `Papers.arxiv_2509_11541.isGlobalMinimum_paramTotalLoss_of_exact`,
  `Papers.arxiv_2509_11541.hasDerivAt_totalLossSq_comp`,
  `Papers.arxiv_2509_11541.hasDerivAt_paramTotalLossSq_update`.
- **Gradient descent**: `Papers.arxiv_2509_11541.coordGrad`,
  `Papers.arxiv_2509_11541.coordGrad_eq_fderiv_pi`,
  `Papers.arxiv_2509_11541.fderiv_apply_eq_sum_coordGrad`,
  `Papers.arxiv_2509_11541.coordGrad_eq_zero_of_isGlobalMinimum`,
  `Papers.arxiv_2509_11541.coordGrad_paramTotalLossSq_apply`,
  `Papers.arxiv_2509_11541.gradDescentStep`,
  `Papers.arxiv_2509_11541.gradDescentStep_eq_self_of_coordGrad_eq_zero`,
  `Papers.arxiv_2509_11541.gradDescentStep_eq_self_iff`,
  `Papers.arxiv_2509_11541.solverTrainLoop`,
  `Papers.arxiv_2509_11541.runAlgorithm1`,
  `Papers.arxiv_2509_11541.fst_solverTrainLoop_le`,
  `Papers.arxiv_2509_11541.fst_runAlgorithm1_le`,
  `Papers.arxiv_2509_11541.snd_solverTrainLoop_eq_iterate`,
  `Papers.arxiv_2509_11541.loss_snd_solverTrainLoop_le_tol_of_lt`,
  `Papers.arxiv_2509_11541.loss_snd_runAlgorithm1_le_tol_of_lt`,
  `Papers.arxiv_2509_11541.sum_coordGrad_sq_le_of_smooth_descent`,
  `Papers.arxiv_2509_11541.exists_lt_norm_coordGrad_sq_le_of_smooth_descent`,
  `Papers.arxiv_2509_11541.halfSqNorm`,
  `Papers.arxiv_2509_11541.halfSqNorm_nonneg`,
  `Papers.arxiv_2509_11541.coordGrad_halfSqNorm`,
  `Papers.arxiv_2509_11541.halfSqNorm_smooth_descent_witness`.
- **Adamax dynamics**: `Papers.arxiv_2509_11541.adamaxStep`,
  `Papers.arxiv_2509_11541.adamaxRollout`,
  `Papers.arxiv_2509_11541.step_adamaxRollout_init`,
  `Papers.arxiv_2509_11541.infNorm_adamaxRollout_init_nonneg`,
  `Papers.arxiv_2509_11541.adamaxRollout_zero_grads`,
  `Papers.arxiv_2509_11541.params_adamaxRollout_zero_grads`,
  `Papers.arxiv_2509_11541.abs_firstMoment_adamaxStep_le`,
  `Papers.arxiv_2509_11541.abs_firstMoment_le_of_beta1_lt_beta2`,
  `Papers.arxiv_2509_11541.abs_adamax_param_step_le`,
  `Papers.arxiv_2509_11541.defaultSolverAdamaxConfig_rollout_bounds`.

## Source correspondence

From `draft-HO-ODE.tex`:

- Section 2.2, lines 240–256: `isClosed_feasibleSet_of_continuous`,
  `exists_isConstrainedMinimum_of_isCompact`, `exists_isGlobalMinimum_of_tendsto_atTop`,
  `isConstrainedMinimum_of_isLocalMinOn_convex`, `fderiv_eq_zero_of_isGlobalMinimum`,
  `deriv_update_eq_zero_of_isGlobalMinimum`.
- Section 2.2, lines 263–284 and Section 3, lines 324, 339–348:
  `diffLoss_eq_sum_div`, `diffLoss_eq_zero_of_isEmpty`, `lidstoneTraceOp`, `lidstoneTargetFn`,
  `lidstoneBoundaryLoss_eq_six_mul_boundaryLoss`, `totalLossSum_eq_pinnLoss`, `diffLoss_nonneg`,
  `lidstoneBoundaryLoss_nonneg`, `totalLossSq_nonneg`, `totalLossSum_nonneg`,
  `paramTotalLossSq_nonneg`, `paramTotalLossSum_nonneg`, `abs_sub_le_sqrt_lidstoneBoundaryLoss`,
  `abs_iteratedDeriv_two_mul_sub_le_sqrt_lidstoneBoundaryLoss`, `lidstoneBoundaryLoss_eq_zero_iff`,
  `diffLoss_eq_zero_iff`, `totalLossSq_eq_zero_iff`, `totalLossSum_eq_zero_iff`,
  `totalLossSq_eq_zero_iff_totalLossSum_eq_zero`, `totalLossSum_sq_div_two_le_totalLossSq`,
  `totalLossSq_le_totalLossSum_sq`, `totalLoss_eq_zero_and_isMinOn_of_bvpSolution`,
  `isGlobalMinimum_paramTotalLoss_of_exact`, `hasDerivAt_totalLossSq_comp`,
  `hasDerivAt_paramTotalLossSq_update`.
- Section 2.2, lines 287–306: `coordGrad`, `coordGrad_eq_fderiv_pi`,
  `gradDescentStep`, `gradDescentStep_eq_self_of_coordGrad_eq_zero`, `solverTrainLoop`,
  `runAlgorithm1`, `fst_solverTrainLoop_le`, `fst_runAlgorithm1_le`,
  `snd_solverTrainLoop_eq_iterate`, `loss_snd_solverTrainLoop_le_tol_of_lt`,
  `loss_snd_runAlgorithm1_le_tol_of_lt`, `exists_lt_norm_coordGrad_sq_le_of_smooth_descent`,
  `halfSqNorm`, `halfSqNorm_smooth_descent_witness`.
- Section 3, lines 322–326: `adamaxStep`, `adamaxRollout`, `step_adamaxRollout_init`,
  `infNorm_adamaxRollout_init_nonneg`, `adamaxRollout_zero_grads`,
  `abs_firstMoment_le_of_beta1_lt_beta2`, `abs_adamax_param_step_le`,
  `defaultSolverAdamaxConfig_rollout_bounds`.

## Formalization Notes

- Section 2.2 formulates constrained minimization over equality and inequality constraints in
  lines 240–249 (`IsConstrainedMinimum`) while stating unconstrained global optimality over `ℝ^n`
  in lines 251–256 (`IsGlobalMinimum`). Both optimality notions are analyzed here.
- Section 2.2, line 282 combines the differential and boundary losses via
  squared components `L = L_d^2 + L_{bc}^2` (`totalLossSq`), whereas Section 3, lines 324 and 347
  define the training objective additively as `𝓛 = 𝓛_d + 𝓛_b` (`totalLossSum`). Both functionals
  are proved to have identical zero sets (`totalLossSq_eq_zero_iff_totalLossSum_eq_zero`) and
  satisfy `(totalLossSum)^2 / 2 ≤ totalLossSq ≤ (totalLossSum)^2`.
- Section 2.2 (`\label{alg:solver}`, line 299) writes a constant-step gradient-descent update
  (`gradDescentStep`, `solverTrainLoop`, `runAlgorithm1`), whereas Section 3 (line 322) updates
  parameters using Adamax (`adamaxStep`, `adamaxRollout`). Both schemes are formalized.
-/

@[expose] public section

namespace Papers.arxiv_2509_11541

/-! ### 1. Constrained and Global Minimization Theory -/

section MinimizationTheory

private lemma hasDerivAt_update_coord {d : ℕ} (x : Fin d → ℝ) (k : Fin d) :
    HasDerivAt (Function.update x k) (Pi.single k 1) (x k) := by
  refine hasDerivAt_pi.mpr fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    simp only [Function.update_self, Pi.single_eq_same]
    exact hasDerivAt_id (x j)
  · simp only [Function.update_of_ne hjk, Pi.single_eq_of_ne hjk]
    exact hasDerivAt_const (x k) (x j)

private lemma hasDerivAt_comp_update {d : ℕ} {L : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hdiff : DifferentiableAt ℝ L x) (k : Fin d) :
    HasDerivAt (fun t ↦ L (Function.update x k t)) (fderiv ℝ L x (Pi.single k 1)) (x k) := by
  have hAt : HasFDerivAt L (fderiv ℝ L x) (Function.update x k (x k)) := by
    rw [Function.update_eq_self]
    exact hdiff.hasFDerivAt
  exact hAt.comp_hasDerivAt (x k) (hasDerivAt_update_coord x k)

/-- If every equality constraint `C.eqConstraint i` and every inequality constraint
`C.ineqConstraint j` is continuous on `Fin n → ℝ`, then `C.feasibleSet` is closed. -/
theorem isClosed_feasibleSet_of_continuous {n m z : ℕ} {C : NonlinearConstraints n m z}
    (heq : ∀ i : Fin m, Continuous (C.eqConstraint i))
    (hineq : ∀ j : Fin z, Continuous (C.ineqConstraint j)) :
    IsClosed C.feasibleSet := by
  have hset : C.feasibleSet =
      (⋂ i : Fin m, {x | C.eqConstraint i x = C.eqTarget i}) ∩
        (⋂ j : Fin z, {x | C.ineqBound j ≤ C.ineqConstraint j x}) := by
    ext x
    simp only [NonlinearConstraints.mem_feasibleSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [hset]
  exact (isClosed_iInter fun i ↦ isClosed_eq (heq i) continuous_const).inter
    (isClosed_iInter fun j ↦ isClosed_le continuous_const (hineq j))

/-- Weierstrass extreme value theorem for constrained minimization: if `C.feasibleSet` is compact
and nonempty and `Ltilde` is continuous on `C.feasibleSet`, then a constrained minimum exists. -/
theorem exists_isConstrainedMinimum_of_isCompact {n m z : ℕ}
    {Ltilde : (Fin n → ℝ) → ℝ} {C : NonlinearConstraints n m z}
    (hcomp : IsCompact C.feasibleSet) (hne : C.feasibleSet.Nonempty)
    (hcont : ContinuousOn Ltilde C.feasibleSet) :
    ∃ xStar : Fin n → ℝ, IsConstrainedMinimum Ltilde C xStar := by
  obtain ⟨xStar, hxStar, hmin⟩ := hcomp.exists_isMinOn hne hcont
  exact ⟨xStar, isConstrainedMinimum_iff_isMinOn.mpr ⟨hxStar, hmin⟩⟩

/-- Coercive global minimum existence on `Fin n → ℝ`: if `Ltilde` is continuous and tends to
`+∞` along `Filter.cocompact (Fin n → ℝ)`, then `Ltilde` attains a global minimum. -/
theorem exists_isGlobalMinimum_of_tendsto_atTop {n : ℕ}
    {Ltilde : (Fin n → ℝ) → ℝ} (hcont : Continuous Ltilde)
    (hcoerc : Filter.Tendsto Ltilde (Filter.cocompact (Fin n → ℝ)) Filter.atTop) :
    ∃ xStar : Fin n → ℝ, IsGlobalMinimum Ltilde xStar := by
  obtain ⟨xStar, hxStar⟩ := hcont.exists_forall_le hcoerc
  exact ⟨xStar, isGlobalMinimum_iff.mpr hxStar⟩

/-- Local-to-global optimality for convex constrained problems: if `Ltilde` is convex on
`C.feasibleSet` (`ConvexOn ℝ C.feasibleSet Ltilde`), then every feasible local minimum `xStar` on
`C.feasibleSet` satisfies `IsConstrainedMinimum Ltilde C xStar`. -/
theorem isConstrainedMinimum_of_isLocalMinOn_convex {n m z : ℕ}
    {Ltilde : (Fin n → ℝ) → ℝ} {C : NonlinearConstraints n m z} {xStar : Fin n → ℝ}
    (hconv : ConvexOn ℝ C.feasibleSet Ltilde) (hmem : xStar ∈ C.feasibleSet)
    (hloc : IsLocalMinOn Ltilde C.feasibleSet xStar) :
    IsConstrainedMinimum Ltilde C xStar :=
  isConstrainedMinimum_iff_isMinOn.mpr
    ⟨hmem, IsMinOn.of_isLocalMinOn_of_convexOn hmem hloc hconv⟩

/-- Fermat first-order optimality in Fréchet form: if `xStar` is a global minimum of `Ltilde` on
`Fin n → ℝ` and `Ltilde` is differentiable at `xStar`, then `fderiv ℝ Ltilde xStar = 0`. -/
theorem fderiv_eq_zero_of_isGlobalMinimum {n : ℕ} {Ltilde : (Fin n → ℝ) → ℝ}
    {xStar : Fin n → ℝ} (hmin : IsGlobalMinimum Ltilde xStar)
    (hdiff : DifferentiableAt ℝ Ltilde xStar) :
    fderiv ℝ Ltilde xStar = 0 := by
  have hloc : IsLocalMin Ltilde xStar :=
    Filter.Eventually.of_forall (isGlobalMinimum_iff.mp hmin)
  exact hloc.hasFDerivAt_eq_zero hdiff.hasFDerivAt

/-- Fermat first-order coordinate optimality: if `xStar` is a global minimum of `Ltilde` and
`Ltilde` is differentiable at `xStar`, then along each coordinate `k : Fin n` the path
`t ↦ Ltilde (Function.update xStar k t)` is differentiable at `xStar k` with derivative `0`. -/
theorem deriv_update_eq_zero_of_isGlobalMinimum {n : ℕ} {Ltilde : (Fin n → ℝ) → ℝ}
    {xStar : Fin n → ℝ} (hmin : IsGlobalMinimum Ltilde xStar)
    (hdiff : DifferentiableAt ℝ Ltilde xStar) (k : Fin n) :
    DifferentiableAt ℝ (fun t ↦ Ltilde (Function.update xStar k t)) (xStar k) ∧
      deriv (fun t ↦ Ltilde (Function.update xStar k t)) (xStar k) = 0 := by
  have hd := hasDerivAt_comp_update hdiff k
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv, fderiv_eq_zero_of_isGlobalMinimum hmin hdiff]
  rfl

end MinimizationTheory

/-! ### 2. Physics-Informed Collocation Loss Calculus -/

section CollocationLossCalculus

/-- Explicit mean-squared interior collocation formula for `diffLoss`:
`diffLoss L_op f pts yHat = (∑ i, (L_op (pts i) (jet6 yHat (pts i)) - f (pts i)) ^ 2) / |ι|`. -/
theorem diffLoss_eq_sum_div {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (yHat : ℝ → ℝ) :
    diffLoss L_op f pts yHat =
      (∑ i : ι, (L_op (pts i) (jet6 yHat (pts i)) - f (pts i)) ^ 2) /
        (Fintype.card ι : ℝ) := by
  rw [diffLoss_def, NeuralNetwork.physicsLoss_def]
  simp only [NeuralNetwork.physicsResidual_apply, Real.norm_eq_abs, sq_abs]

/-- Empty-grid degeneration: when `ι` is empty, `diffLoss` totalizes to `0`. -/
@[simp]
theorem diffLoss_eq_zero_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (yHat : ℝ → ℝ) :
    diffLoss L_op f pts yHat = 0 := by
  rw [diffLoss_def]
  exact NeuralNetwork.physicsLoss_eq_zero_of_isEmpty _ f pts yHat

/-- Six-slot Lidstone boundary trace operator indexing `(u(a), u''(a), u^{(4)}(a), u(b), u''(b),
u^{(4)}(b))` at tags `s = 0, 1, 2, 3, 4, 5`. -/
noncomputable def lidstoneTraceOp (a b : ℝ) (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s = 0 then u a
  else if s = 1 then iteratedDeriv 2 u a
  else if s = 2 then iteratedDeriv 4 u a
  else if s = 3 then u b
  else if s = 4 then iteratedDeriv 2 u b
  else iteratedDeriv 4 u b

lemma lidstoneTraceOp_def (a b : ℝ) (u : ℝ → ℝ) (s : ℝ) :
    lidstoneTraceOp a b u s =
      if s = 0 then u a
      else if s = 1 then iteratedDeriv 2 u a
      else if s = 2 then iteratedDeriv 4 u a
      else if s = 3 then u b
      else if s = 4 then iteratedDeriv 2 u b
      else iteratedDeriv 4 u b := rfl

/-- Target function pairing with `lidstoneTraceOp` at tags `s = 0, 1, 2, 3, 4, 5` to encode `bc`. -/
noncomputable def lidstoneTargetFn (bc : LidstoneBoundaryValues) (s : ℝ) : ℝ :=
  if s = 0 then bc.valLeft
  else if s = 1 then bc.deriv2Left
  else if s = 2 then bc.deriv4Left
  else if s = 3 then bc.valRight
  else if s = 4 then bc.deriv2Right
  else bc.deriv4Right

lemma lidstoneTargetFn_def (bc : LidstoneBoundaryValues) (s : ℝ) :
    lidstoneTargetFn bc s =
      if s = 0 then bc.valLeft
      else if s = 1 then bc.deriv2Left
      else if s = 2 then bc.deriv4Left
      else if s = 3 then bc.valRight
      else if s = 4 then bc.deriv2Right
      else bc.deriv4Right := rfl

/-- Exact bridge from `lidstoneBoundaryLoss` to `6 * NeuralNetwork.boundaryLoss` on `Fin 6`. -/
theorem lidstoneBoundaryLoss_eq_six_mul_boundaryLoss (a b : ℝ) (bc : LidstoneBoundaryValues)
    (yHat : ℝ → ℝ) :
    lidstoneBoundaryLoss a b bc yHat =
      6 * NeuralNetwork.boundaryLoss (lidstoneTraceOp a b) (lidstoneTargetFn bc)
        (fun j : Fin 6 ↦ (j : ℝ)) yHat := by
  rw [lidstoneBoundaryLoss_def, NeuralNetwork.boundaryLoss_def]
  simp only [Fin.sum_univ_six, Fintype.card_fin, Nat.cast_ofNat, Real.norm_eq_abs, sq_abs,
    lidstoneTraceOp_def, lidstoneTargetFn_def]
  norm_num
  ring

/-- Exact bridge from `totalLossSum` to `NeuralNetwork.pinnLoss 1 6`. -/
theorem totalLossSum_eq_pinnLoss {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (yHat : ℝ → ℝ) :
    totalLossSum L_op f pts a b bc yHat =
      NeuralNetwork.pinnLoss 1 6 (fun u x ↦ L_op x (jet6 u x)) f
        (lidstoneTraceOp a b) (lidstoneTargetFn bc) pts (fun j : Fin 6 ↦ (j : ℝ)) yHat := by
  rw [totalLossSum_def, diffLoss_def, lidstoneBoundaryLoss_eq_six_mul_boundaryLoss,
    NeuralNetwork.pinnLoss_def, one_mul]

/-- `diffLoss` is always nonnegative. -/
theorem diffLoss_nonneg {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (yHat : ℝ → ℝ) :
    0 ≤ diffLoss L_op f pts yHat := by
  rw [diffLoss_def]
  exact NeuralNetwork.physicsLoss_nonneg _ f pts yHat

/-- `lidstoneBoundaryLoss` is always nonnegative. -/
theorem lidstoneBoundaryLoss_nonneg (a b : ℝ) (bc : LidstoneBoundaryValues) (yHat : ℝ → ℝ) :
    0 ≤ lidstoneBoundaryLoss a b bc yHat := by
  rw [lidstoneBoundaryLoss_def]
  positivity

/-- `totalLossSq` is always nonnegative. -/
theorem totalLossSq_nonneg {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (yHat : ℝ → ℝ) :
    0 ≤ totalLossSq L_op f pts a b bc yHat := by
  rw [totalLossSq_def]
  positivity

/-- `totalLossSum` is always nonnegative. -/
theorem totalLossSum_nonneg {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (yHat : ℝ → ℝ) :
    0 ≤ totalLossSum L_op f pts a b bc yHat := by
  rw [totalLossSum_eq_pinnLoss]
  exact NeuralNetwork.pinnLoss_nonneg zero_le_one (by norm_num) _ f _ _ pts _ yHat

/-- `paramTotalLossSq` is always nonnegative. -/
theorem paramTotalLossSq_nonneg {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (θ : Fin 49 → ℝ) :
    0 ≤ paramTotalLossSq L_op f pts a b bc θ := by
  rw [paramTotalLossSq_def]
  exact totalLossSq_nonneg L_op f pts a b bc (evalParamSolverFFNN θ)

/-- `paramTotalLossSum` is always nonnegative. -/
theorem paramTotalLossSum_nonneg {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (θ : Fin 49 → ℝ) :
    0 ≤ paramTotalLossSum L_op f pts a b bc θ := by
  rw [paramTotalLossSum_def]
  exact totalLossSum_nonneg L_op f pts a b bc (evalParamSolverFFNN θ)

private lemma abs_le_sqrt_of_sq_le {t S : ℝ} (h : t ^ 2 ≤ S) : |t| ≤ Real.sqrt S := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

/-- Uniform endpoint trace error control: each of the six even-order boundary discrepancies at `a`
and `b` has absolute value at most `Real.sqrt (lidstoneBoundaryLoss a b bc yHat)`. -/
theorem abs_sub_le_sqrt_lidstoneBoundaryLoss (a b : ℝ) (bc : LidstoneBoundaryValues)
    (yHat : ℝ → ℝ) :
    |yHat a - bc.valLeft| ≤ Real.sqrt (lidstoneBoundaryLoss a b bc yHat) ∧
      |iteratedDeriv 2 yHat a - bc.deriv2Left| ≤
        Real.sqrt (lidstoneBoundaryLoss a b bc yHat) ∧
      |iteratedDeriv 4 yHat a - bc.deriv4Left| ≤
        Real.sqrt (lidstoneBoundaryLoss a b bc yHat) ∧
      |yHat b - bc.valRight| ≤ Real.sqrt (lidstoneBoundaryLoss a b bc yHat) ∧
      |iteratedDeriv 2 yHat b - bc.deriv2Right| ≤
        Real.sqrt (lidstoneBoundaryLoss a b bc yHat) ∧
      |iteratedDeriv 4 yHat b - bc.deriv4Right| ≤
        Real.sqrt (lidstoneBoundaryLoss a b bc yHat) := by
  have hdef := lidstoneBoundaryLoss_def a b bc yHat
  refine ⟨abs_le_sqrt_of_sq_le ?_, abs_le_sqrt_of_sq_le ?_, abs_le_sqrt_of_sq_le ?_,
    abs_le_sqrt_of_sq_le ?_, abs_le_sqrt_of_sq_le ?_, abs_le_sqrt_of_sq_le ?_⟩ <;>
    · rw [hdef]
      nlinarith [sq_nonneg (yHat a - bc.valLeft),
        sq_nonneg (iteratedDeriv 2 yHat a - bc.deriv2Left),
        sq_nonneg (iteratedDeriv 4 yHat a - bc.deriv4Left),
        sq_nonneg (yHat b - bc.valRight),
        sq_nonneg (iteratedDeriv 2 yHat b - bc.deriv2Right),
        sq_nonneg (iteratedDeriv 4 yHat b - bc.deriv4Right)]

/-- Indexed Lidstone trace error bound against any reference function `v` matching `bc`: for every
`k < 3`, the `(2 * k)`-th derivative errors at `a` and `b` are bounded by
`Real.sqrt (lidstoneBoundaryLoss a b bc yHat)`. -/
theorem abs_iteratedDeriv_two_mul_sub_le_sqrt_lidstoneBoundaryLoss
    {a b : ℝ} {bc : LidstoneBoundaryValues} {v : ℝ → ℝ}
    (hv : MatchesLidstoneValues a b bc v) (yHat : ℝ → ℝ) {k : ℕ} (hk : k < 3) :
    |iteratedDeriv (2 * k) yHat a - iteratedDeriv (2 * k) v a| ≤
        Real.sqrt (lidstoneBoundaryLoss a b bc yHat) ∧
      |iteratedDeriv (2 * k) yHat b - iteratedDeriv (2 * k) v b| ≤
        Real.sqrt (lidstoneBoundaryLoss a b bc yHat) := by
  obtain ⟨h0a, h2a, h4a, h0b, h2b, h4b⟩ := matchesLidstoneValues_iff.mp hv
  obtain ⟨b0a, b2a, b4a, b0b, b2b, b4b⟩ := abs_sub_le_sqrt_lidstoneBoundaryLoss a b bc yHat
  interval_cases k
  · simpa only [Nat.mul_zero, iteratedDeriv_zero, h0a, h0b] using ⟨b0a, b0b⟩
  · simpa only [Nat.mul_one, h2a, h2b] using ⟨b2a, b2b⟩
  · change |iteratedDeriv 4 yHat a - iteratedDeriv 4 v a| ≤ _ ∧
      |iteratedDeriv 4 yHat b - iteratedDeriv 4 v b| ≤ _
    rw [h4a, h4b]
    exact ⟨b4a, b4b⟩

/-- `lidstoneBoundaryLoss a b bc yHat = 0` iff `MatchesLidstoneValues a b bc yHat`. -/
theorem lidstoneBoundaryLoss_eq_zero_iff (a b : ℝ) (bc : LidstoneBoundaryValues)
    (yHat : ℝ → ℝ) :
    lidstoneBoundaryLoss a b bc yHat = 0 ↔ MatchesLidstoneValues a b bc yHat := by
  rw [lidstoneBoundaryLoss_def, matchesLidstoneValues_iff]
  constructor
  · intro h
    have s1 := sq_nonneg (yHat a - bc.valLeft)
    have s2 := sq_nonneg (iteratedDeriv 2 yHat a - bc.deriv2Left)
    have s3 := sq_nonneg (iteratedDeriv 4 yHat a - bc.deriv4Left)
    have s4 := sq_nonneg (yHat b - bc.valRight)
    have s5 := sq_nonneg (iteratedDeriv 2 yHat b - bc.deriv2Right)
    have s6 := sq_nonneg (iteratedDeriv 4 yHat b - bc.deriv4Right)
    refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [h1, h2, h3, h4, h5, h6]
    ring

/-- On a nonempty finite collocation grid, `diffLoss` vanishes iff the sixth-order differential
equation holds at every collocation point `pts i`. -/
theorem diffLoss_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (yHat : ℝ → ℝ) :
    diffLoss L_op f pts yHat = 0 ↔
      ∀ i : ι, L_op (pts i) (jet6 yHat (pts i)) = f (pts i) := by
  rw [diffLoss_def, NeuralNetwork.physicsLoss_eq_zero_iff]

/-- On a nonempty finite collocation grid, `totalLossSum` vanishes iff `yHat` satisfies both the
interior ODE equations at all `pts i` and `MatchesLidstoneValues a b bc yHat`. -/
theorem totalLossSum_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (yHat : ℝ → ℝ) :
    totalLossSum L_op f pts a b bc yHat = 0 ↔
      (∀ i : ι, L_op (pts i) (jet6 yHat (pts i)) = f (pts i)) ∧
        MatchesLidstoneValues a b bc yHat := by
  rw [totalLossSum_def,
    add_eq_zero_iff_of_nonneg (diffLoss_nonneg L_op f pts yHat)
      (lidstoneBoundaryLoss_nonneg a b bc yHat),
    diffLoss_eq_zero_iff, lidstoneBoundaryLoss_eq_zero_iff]

/-- Unconditional zero-loss equivalence between `totalLossSq` and `totalLossSum` on every finite
grid `ι` (including when `ι` is empty). -/
theorem totalLossSq_eq_zero_iff_totalLossSum_eq_zero {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (yHat : ℝ → ℝ) :
    totalLossSq L_op f pts a b bc yHat = 0 ↔
      totalLossSum L_op f pts a b bc yHat = 0 := by
  rw [totalLossSq_def, totalLossSum_def,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    add_eq_zero_iff_of_nonneg (diffLoss_nonneg L_op f pts yHat)
      (lidstoneBoundaryLoss_nonneg a b bc yHat),
    sq_eq_zero_iff, sq_eq_zero_iff]

/-- On a nonempty finite collocation grid, `totalLossSq` vanishes iff `yHat` satisfies both the
interior ODE equations at all `pts i` and `MatchesLidstoneValues a b bc yHat`. -/
theorem totalLossSq_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (yHat : ℝ → ℝ) :
    totalLossSq L_op f pts a b bc yHat = 0 ↔
      (∀ i : ι, L_op (pts i) (jet6 yHat (pts i)) = f (pts i)) ∧
        MatchesLidstoneValues a b bc yHat := by
  rw [totalLossSq_eq_zero_iff_totalLossSum_eq_zero, totalLossSum_eq_zero_iff]

/-- Sharp lower quadratic bound `(totalLossSum) ^ 2 / 2 ≤ totalLossSq`. -/
theorem totalLossSum_sq_div_two_le_totalLossSq {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (yHat : ℝ → ℝ) :
    (totalLossSum L_op f pts a b bc yHat) ^ 2 / 2 ≤
      totalLossSq L_op f pts a b bc yHat := by
  rw [totalLossSum_def, totalLossSq_def]
  nlinarith [sq_nonneg (diffLoss L_op f pts yHat - lidstoneBoundaryLoss a b bc yHat)]

/-- Sharp upper quadratic bound `totalLossSq ≤ (totalLossSum) ^ 2`. -/
theorem totalLossSq_le_totalLossSum_sq {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (yHat : ℝ → ℝ) :
    totalLossSq L_op f pts a b bc yHat ≤
      (totalLossSum L_op f pts a b bc yHat) ^ 2 := by
  rw [totalLossSum_def, totalLossSq_def]
  nlinarith [diffLoss_nonneg L_op f pts yHat, lidstoneBoundaryLoss_nonneg a b bc yHat]

/-- Global optimality of any classical BVP solution `yExact`: if `yExact` solves the sixth-order
Lidstone BVP on `(a, b)` and all collocation points lie in `(a, b)`, then both `totalLossSq` and
`totalLossSum` vanish at `yExact` and attain their global minimum over `ℝ → ℝ` at `yExact`. -/
theorem totalLoss_eq_zero_and_isMinOn_of_bvpSolution {ι : Type*} [Fintype ι]
    {L_op : ℝ → (Fin 7 → ℝ) → ℝ} {f : ℝ → ℝ} {pts : ι → ℝ}
    {a b : ℝ} {bc : LidstoneBoundaryValues} {yExact : ℝ → ℝ}
    (hy : IsSixthOrderBVPSolution L_op f a b bc yExact)
    (hpts : ∀ i : ι, pts i ∈ Set.Ioo a b) :
    totalLossSq L_op f pts a b bc yExact = 0 ∧
      totalLossSum L_op f pts a b bc yExact = 0 ∧
      IsMinOn (totalLossSq L_op f pts a b bc) Set.univ yExact ∧
      IsMinOn (totalLossSum L_op f pts a b bc) Set.univ yExact := by
  obtain ⟨hode, hbc⟩ := isSixthOrderBVPSolution_iff.mp hy
  have hpts_eq : ∀ i : ι, L_op (pts i) (jet6 yExact (pts i)) = f (pts i) :=
    fun i ↦ (isSixthOrderODESolutionOn_iff.mp hode).2.2 (pts i) (hpts i)
  have hd0 : diffLoss L_op f pts yExact = 0 := by
    rw [diffLoss_def]
    exact NeuralNetwork.physicsLoss_eq_zero_of_exact _ f pts hpts_eq
  have hb0 : lidstoneBoundaryLoss a b bc yExact = 0 :=
    (lidstoneBoundaryLoss_eq_zero_iff a b bc yExact).mpr hbc
  have hsum0 : totalLossSum L_op f pts a b bc yExact = 0 := by
    rw [totalLossSum_def, hd0, hb0, add_zero]
  have hsq0 : totalLossSq L_op f pts a b bc yExact = 0 :=
    (totalLossSq_eq_zero_iff_totalLossSum_eq_zero L_op f pts a b bc yExact).mpr hsum0
  refine ⟨hsq0, hsum0, fun v _ ↦ ?_, fun v _ ↦ ?_⟩
  · dsimp only [Set.mem_ofPred_eq]; rw [hsq0]; exact totalLossSq_nonneg L_op f pts a b bc v
  · dsimp only [Set.mem_ofPred_eq]; rw [hsum0]; exact totalLossSum_nonneg L_op f pts a b bc v

/-- Parameter-space global optimality: if `evalParamSolverFFNN θStar` solves the sixth-order BVP
on `(a, b)` and all collocation points lie in `(a, b)`, then `θStar` achieves zero loss and is a
global minimum of both `paramTotalLossSq` and `paramTotalLossSum` on `ℝ^{49}`. -/
theorem isGlobalMinimum_paramTotalLoss_of_exact {ι : Type*} [Fintype ι]
    {L_op : ℝ → (Fin 7 → ℝ) → ℝ} {f : ℝ → ℝ} {pts : ι → ℝ}
    {a b : ℝ} {bc : LidstoneBoundaryValues} {θStar : Fin 49 → ℝ}
    (hθ : IsSixthOrderBVPSolution L_op f a b bc (evalParamSolverFFNN θStar))
    (hpts : ∀ i : ι, pts i ∈ Set.Ioo a b) :
    paramTotalLossSq L_op f pts a b bc θStar = 0 ∧
      paramTotalLossSum L_op f pts a b bc θStar = 0 ∧
      IsGlobalMinimum (paramTotalLossSq L_op f pts a b bc) θStar ∧
      IsGlobalMinimum (paramTotalLossSum L_op f pts a b bc) θStar := by
  obtain ⟨hsq0, hsum0, _, _⟩ := totalLoss_eq_zero_and_isMinOn_of_bvpSolution hθ hpts
  have hp_sq0 : paramTotalLossSq L_op f pts a b bc θStar = 0 := by
    rw [paramTotalLossSq_def]; exact hsq0
  have hp_sum0 : paramTotalLossSum L_op f pts a b bc θStar = 0 := by
    rw [paramTotalLossSum_def]; exact hsum0
  refine ⟨hp_sq0, hp_sum0, isGlobalMinimum_iff.mpr fun θ ↦ ?_,
    isGlobalMinimum_iff.mpr fun θ ↦ ?_⟩
  · rw [hp_sq0]; exact paramTotalLossSq_nonneg L_op f pts a b bc θ
  · rw [hp_sum0]; exact paramTotalLossSum_nonneg L_op f pts a b bc θ

private lemma hasDerivAt_sq_add_sq {g_d g_bc : ℝ → ℝ} {g_d' g_bc' t : ℝ}
    (hd : HasDerivAt g_d g_d' t) (hbc : HasDerivAt g_bc g_bc' t) :
    HasDerivAt (fun s ↦ g_d s ^ 2 + g_bc s ^ 2)
      (2 * g_d t * g_d' + 2 * g_bc t * g_bc') t :=
  (((hasDerivAt_pow 2 (g_d t)).comp t hd).fun_add
    ((hasDerivAt_pow 2 (g_bc t)).comp t hbc)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)

/-- Chain-rule derivative formula for `totalLossSq` along any one-parameter family `φ : ℝ → ℝ → ℝ`
of candidate functions: `∂_s (L_d^2 + L_{bc}^2) = 2 L_d ∂_s L_d + 2 L_{bc} ∂_s L_{bc}`. -/
theorem hasDerivAt_totalLossSq_comp {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (φ : ℝ → ℝ → ℝ)
    {g_d' g_bc' t : ℝ}
    (hd : HasDerivAt (fun s ↦ diffLoss L_op f pts (φ s)) g_d' t)
    (hbc : HasDerivAt (fun s ↦ lidstoneBoundaryLoss a b bc (φ s)) g_bc' t) :
    HasDerivAt (fun s ↦ totalLossSq L_op f pts a b bc (φ s))
      (2 * diffLoss L_op f pts (φ t) * g_d' +
        2 * lidstoneBoundaryLoss a b bc (φ t) * g_bc') t := by
  have heq : (fun s ↦ totalLossSq L_op f pts a b bc (φ s)) =
      fun s ↦ diffLoss L_op f pts (φ s) ^ 2 + lidstoneBoundaryLoss a b bc (φ s) ^ 2 :=
    funext fun s ↦ totalLossSq_def L_op f pts a b bc (φ s)
  rw [heq]
  exact hasDerivAt_sq_add_sq hd hbc

/-- Coordinate partial derivative of `paramTotalLossSq` along `Function.update θ k`. -/
theorem hasDerivAt_paramTotalLossSq_update {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (θ : Fin 49 → ℝ) (k : Fin 49)
    {g_d' g_bc' : ℝ}
    (hd : HasDerivAt
      (fun s ↦ diffLoss L_op f pts (evalParamSolverFFNN (Function.update θ k s)))
      g_d' (θ k))
    (hbc : HasDerivAt
      (fun s ↦ lidstoneBoundaryLoss a b bc (evalParamSolverFFNN (Function.update θ k s)))
      g_bc' (θ k)) :
    HasDerivAt (fun s ↦ paramTotalLossSq L_op f pts a b bc (Function.update θ k s))
      (2 * diffLoss L_op f pts (evalParamSolverFFNN θ) * g_d' +
        2 * lidstoneBoundaryLoss a b bc (evalParamSolverFFNN θ) * g_bc') (θ k) := by
  have heq : (fun s ↦ paramTotalLossSq L_op f pts a b bc (Function.update θ k s)) =
      fun s ↦ totalLossSq L_op f pts a b bc (evalParamSolverFFNN (Function.update θ k s)) :=
    funext fun s ↦ paramTotalLossSq_def L_op f pts a b bc (Function.update θ k s)
  rw [heq]
  have hcomp := hasDerivAt_totalLossSq_comp L_op f pts a b bc
    (fun s ↦ evalParamSolverFFNN (Function.update θ k s)) hd hbc
  simpa only [Function.update_eq_self] using hcomp

end CollocationLossCalculus

/-! ### 3. Gradient-Descent Solver Loop and Smooth Convergence Rate -/

section GradientDescent

/-- Coordinate gradient `∂L / ∂θ` on `Fin d → ℝ` via partial derivatives along `Function.update`. -/
noncomputable def coordGrad {d : ℕ} (L : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ deriv (fun t ↦ L (Function.update θ k t)) (θ k)

lemma coordGrad_def {d : ℕ} (L : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    coordGrad L θ = fun k ↦ deriv (fun t ↦ L (Function.update θ k t)) (θ k) := rfl

@[simp, grind =]
lemma coordGrad_apply {d : ℕ} (L : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) (k : Fin d) :
    coordGrad L θ k = deriv (fun t ↦ L (Function.update θ k t)) (θ k) := rfl

/-- When `L` is differentiable at `θ`, `coordGrad L θ k = fderiv ℝ L θ (Pi.single k 1)`. -/
theorem coordGrad_eq_fderiv_pi {d : ℕ} {L : (Fin d → ℝ) → ℝ} {θ : Fin d → ℝ}
    (hdiff : DifferentiableAt ℝ L θ) (k : Fin d) :
    coordGrad L θ k = fderiv ℝ L θ (Pi.single k 1) :=
  (hasDerivAt_comp_update hdiff k).deriv

/-- When `L` is differentiable at `θ`, `fderiv ℝ L θ v = ∑ k, coordGrad L θ k * v k`. -/
theorem fderiv_apply_eq_sum_coordGrad {d : ℕ} {L : (Fin d → ℝ) → ℝ} {θ : Fin d → ℝ}
    (hdiff : DifferentiableAt ℝ L θ) (v : Fin d → ℝ) :
    fderiv ℝ L θ v = ∑ k : Fin d, coordGrad L θ k * v k := by
  have hv : v = ∑ k : Fin d, v k • Pi.single k (1 : ℝ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, coordGrad_eq_fderiv_pi hdiff k, mul_comm]

/-- At any differentiable global minimizer `θStar` of `L`, `coordGrad L θStar = 0`. -/
theorem coordGrad_eq_zero_of_isGlobalMinimum {d : ℕ} {L : (Fin d → ℝ) → ℝ}
    {θStar : Fin d → ℝ} (hmin : IsGlobalMinimum L θStar)
    (hdiff : DifferentiableAt ℝ L θStar) :
    coordGrad L θStar = 0 := by
  ext k
  exact (deriv_update_eq_zero_of_isGlobalMinimum hmin hdiff k).2

/-- Chain-rule decomposition of `coordGrad (paramTotalLossSq ...)` along coordinate `k`. -/
theorem coordGrad_paramTotalLossSq_apply {ι : Type*} [Fintype ι]
    (L_op : ℝ → (Fin 7 → ℝ) → ℝ) (f : ℝ → ℝ) (pts : ι → ℝ)
    (a b : ℝ) (bc : LidstoneBoundaryValues) (θ : Fin 49 → ℝ) (k : Fin 49)
    (hd : DifferentiableAt ℝ
      (fun s ↦ diffLoss L_op f pts (evalParamSolverFFNN (Function.update θ k s))) (θ k))
    (hbc : DifferentiableAt ℝ
      (fun s ↦ lidstoneBoundaryLoss a b bc (evalParamSolverFFNN (Function.update θ k s))) (θ k)) :
    coordGrad (paramTotalLossSq L_op f pts a b bc) θ k =
      2 * diffLoss L_op f pts (evalParamSolverFFNN θ) *
          coordGrad (fun p ↦ diffLoss L_op f pts (evalParamSolverFFNN p)) θ k +
        2 * lidstoneBoundaryLoss a b bc (evalParamSolverFFNN θ) *
          coordGrad (fun p ↦ lidstoneBoundaryLoss a b bc (evalParamSolverFFNN p)) θ k :=
  (hasDerivAt_paramTotalLossSq_update L_op f pts a b bc θ k hd.hasDerivAt hbc.hasDerivAt).deriv

/-- Single gradient-descent parameter update `θ ↦ θ - η • coordGrad L θ`. -/
noncomputable def gradDescentStep {d : ℕ} (η : ℝ) (L : (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ) : Fin d → ℝ :=
  θ - η • coordGrad L θ

lemma gradDescentStep_def {d : ℕ} (η : ℝ) (L : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    gradDescentStep η L θ = θ - η • coordGrad L θ := rfl

@[simp, grind =]
lemma gradDescentStep_apply {d : ℕ} (η : ℝ) (L : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ)
    (k : Fin d) :
    gradDescentStep η L θ k = θ k - η * coordGrad L θ k := rfl

/-- Every stationary point `θStar` with `coordGrad L θStar = 0` is a fixed point of
`gradDescentStep η L`. -/
theorem gradDescentStep_eq_self_of_coordGrad_eq_zero {d : ℕ} (η : ℝ)
    {L : (Fin d → ℝ) → ℝ} {θStar : Fin d → ℝ} (hgrad : coordGrad L θStar = 0) :
    gradDescentStep η L θStar = θStar := by
  rw [gradDescentStep_def, hgrad, smul_zero, sub_zero]

/-- For `η ≠ 0`, `gradDescentStep η L θ = θ` iff `coordGrad L θ = 0`. -/
theorem gradDescentStep_eq_self_iff {d : ℕ} {η : ℝ} (hη : η ≠ 0)
    (L : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    gradDescentStep η L θ = θ ↔ coordGrad L θ = 0 := by
  rw [gradDescentStep_def, sub_eq_self, smul_eq_zero, or_iff_right hη]

/-- Bounded-fuel early-stopping solver training loop: stops when `fuel = 0` or `L θ ≤ cfg.tol`,
and otherwise takes one `gradDescentStep cfg.learningRate L` step, returning
`(epochsRun, θ_out)`. -/
noncomputable def solverTrainLoop {d : ℕ} (cfg : SolverStopConfig)
    (L : (Fin d → ℝ) → ℝ) : ℕ → (Fin d → ℝ) → ℕ × (Fin d → ℝ)
  | 0, θ => (0, θ)
  | fuel + 1, θ =>
    if L θ ≤ cfg.tol then (0, θ)
    else
      let res := solverTrainLoop cfg L fuel (gradDescentStep cfg.learningRate L θ)
      (res.1 + 1, res.2)

@[simp, grind =]
lemma solverTrainLoop_zero {d : ℕ} (cfg : SolverStopConfig) (L : (Fin d → ℝ) → ℝ)
    (θ : Fin d → ℝ) :
    solverTrainLoop cfg L 0 θ = (0, θ) := rfl

lemma solverTrainLoop_succ {d : ℕ} (cfg : SolverStopConfig) (L : (Fin d → ℝ) → ℝ)
    (fuel : ℕ) (θ : Fin d → ℝ) :
    solverTrainLoop cfg L (fuel + 1) θ =
      if L θ ≤ cfg.tol then (0, θ)
      else
        let res := solverTrainLoop cfg L fuel (gradDescentStep cfg.learningRate L θ)
        (res.1 + 1, res.2) := rfl

/-- Solver training entry point running `solverTrainLoop` with `cfg.maxEpochs` from `θ₀`. -/
noncomputable def runAlgorithm1 {d : ℕ} (cfg : SolverStopConfig)
    (L : (Fin d → ℝ) → ℝ) (θ₀ : Fin d → ℝ) : ℕ × (Fin d → ℝ) :=
  solverTrainLoop cfg L cfg.maxEpochs θ₀

lemma runAlgorithm1_def {d : ℕ} (cfg : SolverStopConfig) (L : (Fin d → ℝ) → ℝ)
    (θ₀ : Fin d → ℝ) :
    runAlgorithm1 cfg L θ₀ = solverTrainLoop cfg L cfg.maxEpochs θ₀ := rfl

/-- Epoch cap: `(solverTrainLoop cfg L fuel θ₀).1 ≤ fuel`. -/
theorem fst_solverTrainLoop_le {d : ℕ} (cfg : SolverStopConfig) (L : (Fin d → ℝ) → ℝ)
    (fuel : ℕ) (θ₀ : Fin d → ℝ) :
    (solverTrainLoop cfg L fuel θ₀).1 ≤ fuel := by
  induction fuel generalizing θ₀ with
  | zero => simp
  | succ fuel ih =>
    rw [solverTrainLoop_succ]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

/-- Epoch cap for `runAlgorithm1`: `(runAlgorithm1 cfg L θ₀).1 ≤ cfg.maxEpochs`. -/
theorem fst_runAlgorithm1_le {d : ℕ} (cfg : SolverStopConfig) (L : (Fin d → ℝ) → ℝ)
    (θ₀ : Fin d → ℝ) :
    (runAlgorithm1 cfg L θ₀).1 ≤ cfg.maxEpochs :=
  fst_solverTrainLoop_le cfg L cfg.maxEpochs θ₀

/-- Exact iterate identity: `(solverTrainLoop cfg L fuel θ₀).2` equals the `.1`-th iterate of
`gradDescentStep cfg.learningRate L` applied to `θ₀`. -/
theorem snd_solverTrainLoop_eq_iterate {d : ℕ} (cfg : SolverStopConfig)
    (L : (Fin d → ℝ) → ℝ) (fuel : ℕ) (θ₀ : Fin d → ℝ) :
    (solverTrainLoop cfg L fuel θ₀).2 =
      (gradDescentStep cfg.learningRate L)^[(solverTrainLoop cfg L fuel θ₀).1] θ₀ := by
  induction fuel generalizing θ₀ with
  | zero => simp
  | succ fuel ih =>
    rw [solverTrainLoop_succ]
    split_ifs
    · simp
    · dsimp only
      rw [Function.iterate_succ_apply, ih]

/-- Tolerance postcondition: if `solverTrainLoop` terminates in strictly fewer than `fuel` epochs,
then `L (solverTrainLoop cfg L fuel θ₀).2 ≤ cfg.tol`. -/
theorem loss_snd_solverTrainLoop_le_tol_of_lt {d : ℕ} (cfg : SolverStopConfig)
    (L : (Fin d → ℝ) → ℝ) (fuel : ℕ) (θ₀ : Fin d → ℝ)
    (hlt : (solverTrainLoop cfg L fuel θ₀).1 < fuel) :
    L (solverTrainLoop cfg L fuel θ₀).2 ≤ cfg.tol := by
  induction fuel generalizing θ₀ with
  | zero =>
    rw [solverTrainLoop_zero] at hlt
    exact (Nat.not_lt_zero 0 hlt).elim
  | succ fuel ih =>
    rw [solverTrainLoop_succ] at hlt ⊢
    split_ifs at hlt ⊢ with htol
    · exact htol
    · exact ih _ (Nat.lt_of_succ_lt_succ hlt)

/-- Tolerance postcondition for `runAlgorithm1` upon early stopping before `cfg.maxEpochs`. -/
theorem loss_snd_runAlgorithm1_le_tol_of_lt {d : ℕ} (cfg : SolverStopConfig)
    (L : (Fin d → ℝ) → ℝ) (θ₀ : Fin d → ℝ)
    (hlt : (runAlgorithm1 cfg L θ₀).1 < cfg.maxEpochs) :
    L (runAlgorithm1 cfg L θ₀).2 ≤ cfg.tol :=
  loss_snd_solverTrainLoop_le_tol_of_lt cfg L cfg.maxEpochs θ₀ hlt

/-- Telescoping squared-gradient sum bound under per-step smooth descent. -/
theorem sum_coordGrad_sq_le_of_smooth_descent {d : ℕ}
    {η c : ℝ} {L : (Fin d → ℝ) → ℝ} {θ : ℕ → Fin d → ℝ}
    (hstep : ∀ t : ℕ, θ (t + 1) = gradDescentStep η L (θ t))
    (hdesc : ∀ t : ℕ,
      L (gradDescentStep η L (θ t)) ≤ L (θ t) - c * ∑ k : Fin d, (coordGrad L (θ t) k) ^ 2)
    (N : ℕ) :
    c * (∑ t ∈ Finset.range N, ∑ k : Fin d, (coordGrad L (θ t) k) ^ 2) ≤
      L (θ 0) - L (θ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hstepN : L (θ (N + 1)) ≤ L (θ N) - c * ∑ k : Fin d, (coordGrad L (θ N) k) ^ 2 := by
      rw [hstep N]
      exact hdesc N
    linarith

/-- Monotone descent and $O(1 / N)$ minimum squared-gradient rate: if
`θ (t + 1) = gradDescentStep η L (θ t)` satisfies per-step descent with constant `c > 0` and lower
bound `L_inf ≤ L (θ t)`, then `t ↦ L (θ t)` is antitone and for every `N > 0` there exists `t < N`
with `∑ k, (coordGrad L (θ t) k) ^ 2 ≤ (L (θ 0) - L_inf) / (N * c)`. -/
theorem exists_lt_norm_coordGrad_sq_le_of_smooth_descent {d : ℕ}
    {η c L_inf : ℝ} {L : (Fin d → ℝ) → ℝ} {θ : ℕ → Fin d → ℝ}
    (hstep : ∀ t : ℕ, θ (t + 1) = gradDescentStep η L (θ t))
    (hc : 0 < c)
    (hdesc : ∀ t : ℕ,
      L (gradDescentStep η L (θ t)) ≤ L (θ t) - c * ∑ k : Fin d, (coordGrad L (θ t) k) ^ 2)
    (hbdd : ∀ t : ℕ, L_inf ≤ L (θ t)) :
    Antitone (fun t ↦ L (θ t)) ∧
      ∀ N : ℕ, 0 < N →
        ∃ t < N,
          ∑ k : Fin d, (coordGrad L (θ t) k) ^ 2 ≤
            (L (θ 0) - L_inf) / ((N : ℝ) * c) := by
  refine ⟨antitone_nat_of_succ_le fun t ↦ ?_, fun N hN ↦ ?_⟩
  · have hnn : 0 ≤ c * ∑ k : Fin d, (coordGrad L (θ t) k) ^ 2 :=
      mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have ht := hdesc t
    rw [← hstep t] at ht
    linarith
  · let g : ℕ → ℝ := fun t ↦ ∑ k : Fin d, (coordGrad L (θ t) k) ^ 2
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      Finset.exists_min_image (Finset.range N) g (Finset.nonempty_range_iff.mpr hN.ne')
    refine ⟨t₀, Finset.mem_range.mp ht₀_mem, ?_⟩
    have hsum_ge : (N : ℝ) * g t₀ ≤ ∑ t ∈ Finset.range N, g t := by
      calc
        (N : ℝ) * g t₀ = ∑ _t ∈ Finset.range N, g t₀ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.range N, g t := Finset.sum_le_sum fun t ht ↦ ht₀_min t ht
    have htel := sum_coordGrad_sq_le_of_smooth_descent hstep hdesc N
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [le_div_iff₀ (mul_pos hNpos hc)]
    have hmul : g t₀ * ((N : ℝ) * c) = c * ((N : ℝ) * g t₀) := by ring
    have hcg : c * ((N : ℝ) * g t₀) ≤ c * ∑ t ∈ Finset.range N, g t :=
      mul_le_mul_of_nonneg_left hsum_ge hc.le
    linarith [hbdd N]

/-- Canonical `1`-smooth quadratic objective `(1 / 2) ∑ k, (θ k) ^ 2` on `Fin d → ℝ`. -/
noncomputable def halfSqNorm {d : ℕ} (θ : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin d, (θ k) ^ 2

lemma halfSqNorm_def {d : ℕ} (θ : Fin d → ℝ) :
    halfSqNorm θ = (1 / 2 : ℝ) * ∑ k : Fin d, (θ k) ^ 2 := rfl

/-- `halfSqNorm` is nonnegative everywhere on `Fin d → ℝ`. -/
theorem halfSqNorm_nonneg {d : ℕ} (θ : Fin d → ℝ) : 0 ≤ halfSqNorm θ := by
  rw [halfSqNorm_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The coordinate gradient of `halfSqNorm` at `θ` is `θ`. -/
@[simp, grind =]
theorem coordGrad_halfSqNorm {d : ℕ} (θ : Fin d → ℝ) :
    coordGrad halfSqNorm θ = θ := by
  ext k
  rw [coordGrad_apply]
  have hsum : HasDerivAt
      (fun t ↦ ∑ j : Fin d, (Function.update θ k t j) ^ 2)
      (∑ j ∈ (Finset.univ : Finset (Fin d)), if j = k then 2 * θ k else 0) (θ k) := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      simp only [Function.update_self, ↓reduceIte]
      exact (hasDerivAt_pow 2 (θ j)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    · simp only [Function.update_of_ne hjk, ite_eq_right_iff.mpr fun h ↦ (hjk h).elim]
      exact hasDerivAt_const (θ k) ((θ j) ^ 2)
  have hhalf : HasDerivAt (fun t ↦ halfSqNorm (Function.update θ k t)) (θ k) (θ k) := by
    have hmul : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ∑ j : Fin d, (Function.update θ k t j) ^ 2)
        ((1 / 2 : ℝ) * ∑ j ∈ (Finset.univ : Finset (Fin d)), if j = k then 2 * θ k else 0)
        (θ k) := HasDerivAt.const_mul (1 / 2 : ℝ) hsum
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hmul
    have hval : (1 / 2 : ℝ) * (2 * θ k) = θ k := by ring
    rwa [hval] at hmul
  exact hhalf.deriv

/-- Concrete non-vacuity verification of smooth gradient-descent convergence on `ℝ^d`: for every
`η ∈ (0, 2)` and `θ₀ : Fin d → ℝ`, `θ t = (gradDescentStep η halfSqNorm)^[t] θ₀` satisfies exact
per-step descent with `c = η * (1 - η / 2) > 0` and lower bound `0`. -/
theorem halfSqNorm_smooth_descent_witness {d : ℕ} {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 2)
    (θ₀ : Fin d → ℝ) :
    let θ : ℕ → Fin d → ℝ := fun t ↦ (gradDescentStep η halfSqNorm)^[t] θ₀
    let c : ℝ := η * (1 - η / 2)
    0 < c ∧
      (∀ t : ℕ, θ (t + 1) = gradDescentStep η halfSqNorm (θ t)) ∧
      (∀ t : ℕ,
        halfSqNorm (gradDescentStep η halfSqNorm (θ t)) =
          halfSqNorm (θ t) - c * ∑ k : Fin d, (coordGrad halfSqNorm (θ t) k) ^ 2) ∧
      Antitone (fun t ↦ halfSqNorm (θ t)) ∧
      ∀ N : ℕ, 0 < N →
        ∃ t < N,
          ∑ k : Fin d, (coordGrad halfSqNorm (θ t) k) ^ 2 ≤
            halfSqNorm θ₀ / ((N : ℝ) * c) := by
  intro θ c
  have hc : 0 < c := mul_pos hη.1 (by linarith [hη.2])
  have hstep : ∀ t : ℕ, θ (t + 1) = gradDescentStep η halfSqNorm (θ t) :=
    fun t ↦ Function.iterate_succ_apply' (gradDescentStep η halfSqNorm) t θ₀
  have hdesc_eq : ∀ t : ℕ,
      halfSqNorm (gradDescentStep η halfSqNorm (θ t)) =
        halfSqNorm (θ t) - c * ∑ k : Fin d, (coordGrad halfSqNorm (θ t) k) ^ 2 := by
    intro t
    simp only [halfSqNorm_def, gradDescentStep_apply, coordGrad_halfSqNorm, c]
    have hterm : ∀ k : Fin d,
        (θ t k - η * θ t k) ^ 2 = (1 - η) ^ 2 * (θ t k) ^ 2 := fun k ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  obtain ⟨hanti, hrate⟩ := exists_lt_norm_coordGrad_sq_le_of_smooth_descent hstep hc
    (fun t ↦ (hdesc_eq t).le) (fun t ↦ halfSqNorm_nonneg (θ t))
  refine ⟨hc, hstep, hdesc_eq, hanti, fun N hN ↦ ?_⟩
  simpa only [θ, Function.iterate_zero_apply, sub_zero] using hrate N hN

end GradientDescent

/-! ### 4. Adamax Optimizer Dynamics and Scale-Invariant Update Bounds -/

section AdamaxOptimizer

/-- Single-step Adamax update `(t, θ, m, u) ↦ (t + 1, θ', m', u')` on `ℝ^d` with gradient `g`. -/
noncomputable def adamaxStep {d : ℕ} (cfg : AdamaxConfig) (g : Fin d → ℝ)
    (st : AdamaxState d) : AdamaxState d where
  step := st.step + 1
  params := fun k ↦
    let t' := st.step + 1
    let m' := cfg.beta1 * st.firstMoment k + (1 - cfg.beta1) * g k
    let u' := max (cfg.beta2 * st.infNorm k) |g k|
    st.params k - (cfg.lr / (1 - cfg.beta1 ^ t')) * (m' / (u' + cfg.eps))
  firstMoment := fun k ↦ cfg.beta1 * st.firstMoment k + (1 - cfg.beta1) * g k
  infNorm := fun k ↦ max (cfg.beta2 * st.infNorm k) |g k|

lemma adamaxStep_def {d : ℕ} (cfg : AdamaxConfig) (g : Fin d → ℝ) (st : AdamaxState d) :
    adamaxStep cfg g st =
      ⟨st.step + 1,
        fun k ↦
          st.params k -
            (cfg.lr / (1 - cfg.beta1 ^ (st.step + 1))) *
              ((cfg.beta1 * st.firstMoment k + (1 - cfg.beta1) * g k) /
                (max (cfg.beta2 * st.infNorm k) |g k| + cfg.eps)),
        fun k ↦ cfg.beta1 * st.firstMoment k + (1 - cfg.beta1) * g k,
        fun k ↦ max (cfg.beta2 * st.infNorm k) |g k|⟩ := rfl

@[simp, grind =]
lemma step_adamaxStep {d : ℕ} (cfg : AdamaxConfig) (g : Fin d → ℝ) (st : AdamaxState d) :
    (adamaxStep cfg g st).step = st.step + 1 := rfl

@[simp, grind =]
lemma firstMoment_adamaxStep {d : ℕ} (cfg : AdamaxConfig) (g : Fin d → ℝ)
    (st : AdamaxState d) (k : Fin d) :
    (adamaxStep cfg g st).firstMoment k =
      cfg.beta1 * st.firstMoment k + (1 - cfg.beta1) * g k := rfl

@[simp, grind =]
lemma infNorm_adamaxStep {d : ℕ} (cfg : AdamaxConfig) (g : Fin d → ℝ)
    (st : AdamaxState d) (k : Fin d) :
    (adamaxStep cfg g st).infNorm k = max (cfg.beta2 * st.infNorm k) |g k| := rfl

@[simp, grind =]
lemma params_adamaxStep {d : ℕ} (cfg : AdamaxConfig) (g : Fin d → ℝ)
    (st : AdamaxState d) (k : Fin d) :
    (adamaxStep cfg g st).params k =
      st.params k -
        (cfg.lr / (1 - cfg.beta1 ^ (st.step + 1))) *
          ((adamaxStep cfg g st).firstMoment k /
            ((adamaxStep cfg g st).infNorm k + cfg.eps)) := rfl

/-- Multi-step Adamax rollout applying `grads 0, ..., grads (N - 1)` from initial state `st`. -/
noncomputable def adamaxRollout {d : ℕ} (cfg : AdamaxConfig)
    (grads : ℕ → Fin d → ℝ) : ℕ → AdamaxState d → AdamaxState d
  | 0, st => st
  | n + 1, st => adamaxStep cfg (grads n) (adamaxRollout cfg grads n st)

@[simp, grind =]
lemma adamaxRollout_zero {d : ℕ} (cfg : AdamaxConfig) (grads : ℕ → Fin d → ℝ)
    (st : AdamaxState d) :
    adamaxRollout cfg grads 0 st = st := rfl

@[simp, grind =]
lemma adamaxRollout_succ {d : ℕ} (cfg : AdamaxConfig) (grads : ℕ → Fin d → ℝ)
    (n : ℕ) (st : AdamaxState d) :
    adamaxRollout cfg grads (n + 1) st =
      adamaxStep cfg (grads n) (adamaxRollout cfg grads n st) := rfl

/-- Starting from `initAdamaxState θ₀`, the step counter after `N` Adamax iterations is `N`. -/
@[simp, grind =]
theorem step_adamaxRollout_init {d : ℕ} (cfg : AdamaxConfig) (grads : ℕ → Fin d → ℝ)
    (N : ℕ) (θ₀ : Fin d → ℝ) :
    (adamaxRollout cfg grads N (initAdamaxState θ₀)).step = N := by
  induction N with
  | zero => simp
  | succ n ih => simp [ih]

/-- Every coordinate of `infNorm` is nonnegative at every rollout step from `initAdamaxState θ₀`. -/
theorem infNorm_adamaxRollout_init_nonneg {d : ℕ} (cfg : AdamaxConfig)
    (grads : ℕ → Fin d → ℝ) (N : ℕ) (θ₀ : Fin d → ℝ) (k : Fin d) :
    0 ≤ (adamaxRollout cfg grads N (initAdamaxState θ₀)).infNorm k := by
  cases N with
  | zero => simp
  | succ n =>
    rw [adamaxRollout_succ, infNorm_adamaxStep]
    exact (abs_nonneg _).trans (le_max_right _ _)

/-- Zero-gradient fixed point: under `grads = 0`, `adamaxRollout` from `initAdamaxState θ₀` keeps
`params = θ₀`, `firstMoment = 0`, and `infNorm = 0` while advancing `step` to `N`. -/
theorem adamaxRollout_zero_grads {d : ℕ} (cfg : AdamaxConfig) (N : ℕ) (θ₀ : Fin d → ℝ) :
    adamaxRollout cfg 0 N (initAdamaxState θ₀) = ⟨N, θ₀, 0, 0⟩ := by
  induction N with
  | zero => exact initAdamaxState_def θ₀
  | succ n ih =>
    rw [adamaxRollout_succ, ih]
    ext <;> simp

/-- Under zero gradients from `initAdamaxState θ₀`, the parameter vector stays equal to `θ₀`. -/
@[simp]
theorem params_adamaxRollout_zero_grads {d : ℕ} (cfg : AdamaxConfig) (N : ℕ)
    (θ₀ : Fin d → ℝ) :
    (adamaxRollout cfg 0 N (initAdamaxState θ₀)).params = θ₀ := by
  rw [adamaxRollout_zero_grads]

/-- Single-step preservation of the Kingma–Ba infinity-norm moment dominance bound
`|m_k| ≤ ((1 - β₁) / (1 - β₁ / β₂)) * u_k` when `β₁, β₂ ∈ (0, 1)` and `β₁ < β₂`. -/
theorem abs_firstMoment_adamaxStep_le {d : ℕ} {cfg : AdamaxConfig}
    (hbeta1 : cfg.beta1 ∈ Set.Ioo 0 1) (hbeta2 : cfg.beta2 ∈ Set.Ioo 0 1)
    (hlt : cfg.beta1 < cfg.beta2) (g : Fin d → ℝ) {st : AdamaxState d} {k : Fin d}
    (hinv : |st.firstMoment k| ≤
      ((1 - cfg.beta1) / (1 - cfg.beta1 / cfg.beta2)) * st.infNorm k) :
    |(adamaxStep cfg g st).firstMoment k| ≤
      ((1 - cfg.beta1) / (1 - cfg.beta1 / cfg.beta2)) *
        (adamaxStep cfg g st).infNorm k := by
  set C := (1 - cfg.beta1) / (1 - cfg.beta1 / cfg.beta2)
  set u' := (adamaxStep cfg g st).infNorm k
  have hb1_pos : 0 < cfg.beta1 := hbeta1.1
  have hb1_sub : 0 < 1 - cfg.beta1 := sub_pos.mpr hbeta1.2
  have hb2_pos : 0 < cfg.beta2 := hbeta2.1
  have hden_pos : 0 < 1 - cfg.beta1 / cfg.beta2 :=
    sub_pos.mpr ((div_lt_one hb2_pos).mpr hlt)
  have hC_pos : 0 < C := div_pos hb1_sub hden_pos
  have hu_le : cfg.beta2 * st.infNorm k ≤ u' := le_max_left _ _
  have hg_le : |g k| ≤ u' := le_max_right _ _
  have hCu : cfg.beta2 * (C * st.infNorm k) ≤ C * u' := by
    calc
      cfg.beta2 * (C * st.infNorm k) = C * (cfg.beta2 * st.infNorm k) := by ring
      _ ≤ C * u' := mul_le_mul_of_nonneg_left hu_le hC_pos.le
  have hCu_div : C * st.infNorm k ≤ (C / cfg.beta2) * u' := by
    have h1 : C * st.infNorm k ≤ (C * u') / cfg.beta2 :=
      (le_div_iff₀ hb2_pos).mpr (by linarith)
    linarith [show (C * u') / cfg.beta2 = (C / cfg.beta2) * u' by ring]
  have hrec : (cfg.beta1 / cfg.beta2) * C + (1 - cfg.beta1) = C := by
    have hmul : C * (1 - cfg.beta1 / cfg.beta2) = 1 - cfg.beta1 :=
      div_mul_cancel₀ (1 - cfg.beta1) hden_pos.ne'
    linarith
  rw [firstMoment_adamaxStep]
  calc
    |cfg.beta1 * st.firstMoment k + (1 - cfg.beta1) * g k|
        ≤ |cfg.beta1 * st.firstMoment k| + |(1 - cfg.beta1) * g k| := abs_add_le _ _
    _ = cfg.beta1 * |st.firstMoment k| + (1 - cfg.beta1) * |g k| := by
        rw [abs_mul, abs_mul, abs_of_pos hb1_pos, abs_of_pos hb1_sub]
    _ ≤ cfg.beta1 * (C * st.infNorm k) + (1 - cfg.beta1) * u' :=
        add_le_add (mul_le_mul_of_nonneg_left hinv hb1_pos.le)
          (mul_le_mul_of_nonneg_left hg_le hb1_sub.le)
    _ ≤ cfg.beta1 * ((C / cfg.beta2) * u') + (1 - cfg.beta1) * u' :=
        add_le_add_left (mul_le_mul_of_nonneg_left hCu_div hb1_pos.le) _
    _ = ((cfg.beta1 / cfg.beta2) * C + (1 - cfg.beta1)) * u' := by ring
    _ = C * u' := by rw [hrec]

/-- Kingma–Ba infinity-norm moment bound across any rollout from `initAdamaxState θ₀` when
`cfg.beta1 ∈ (0, 1)`, `cfg.beta2 ∈ (0, 1)`, and `cfg.beta1 < cfg.beta2`. -/
theorem abs_firstMoment_le_of_beta1_lt_beta2 {d : ℕ} {cfg : AdamaxConfig}
    (hbeta1 : cfg.beta1 ∈ Set.Ioo 0 1) (hbeta2 : cfg.beta2 ∈ Set.Ioo 0 1)
    (hlt : cfg.beta1 < cfg.beta2) (grads : ℕ → Fin d → ℝ) (N : ℕ)
    (θ₀ : Fin d → ℝ) (k : Fin d) :
    |(adamaxRollout cfg grads N (initAdamaxState θ₀)).firstMoment k| ≤
      ((1 - cfg.beta1) / (1 - cfg.beta1 / cfg.beta2)) *
        (adamaxRollout cfg grads N (initAdamaxState θ₀)).infNorm k := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [adamaxRollout_succ]
    exact abs_firstMoment_adamaxStep_le hbeta1 hbeta2 hlt (grads n) ih

/-- Scale-invariant Adamax parameter step bound: at every rollout state
`st_N = adamaxRollout cfg grads N (initAdamaxState θ₀)` and for every gradient `g`, each coordinate
update is bounded independently of gradient magnitude by
`(cfg.lr / (1 - cfg.beta1 ^ (st_N.step + 1))) * ((1 - cfg.beta1) / (1 - cfg.beta1 / cfg.beta2))`. -/
theorem abs_adamax_param_step_le {d : ℕ} {cfg : AdamaxConfig}
    (hlr : 0 < cfg.lr) (hbeta1 : cfg.beta1 ∈ Set.Ioo 0 1)
    (hbeta2 : cfg.beta2 ∈ Set.Ioo 0 1) (hlt : cfg.beta1 < cfg.beta2)
    (heps : 0 < cfg.eps) (grads : ℕ → Fin d → ℝ) (N : ℕ)
    (θ₀ g : Fin d → ℝ) (k : Fin d) :
    let st_N := adamaxRollout cfg grads N (initAdamaxState θ₀)
    |(adamaxStep cfg g st_N).params k - st_N.params k| ≤
      (cfg.lr / (1 - cfg.beta1 ^ (st_N.step + 1))) *
        ((1 - cfg.beta1) / (1 - cfg.beta1 / cfg.beta2)) := by
  intro st_N
  set C := (1 - cfg.beta1) / (1 - cfg.beta1 / cfg.beta2)
  set m' := (adamaxStep cfg g st_N).firstMoment k
  set u' := (adamaxStep cfg g st_N).infNorm k
  have hm_N := abs_firstMoment_le_of_beta1_lt_beta2 hbeta1 hbeta2 hlt grads N θ₀ k
  have hm' : |m'| ≤ C * u' := abs_firstMoment_adamaxStep_le hbeta1 hbeta2 hlt g hm_N
  have hC_pos : 0 < C :=
    div_pos (sub_pos.mpr hbeta1.2) (sub_pos.mpr ((div_lt_one hbeta2.1).mpr hlt))
  have hdenom_pos : 0 < u' + cfg.eps :=
    add_pos_of_nonneg_of_pos ((abs_nonneg (g k)).trans (le_max_right _ _)) heps
  have hstep_lr_pos : 0 < cfg.lr / (1 - cfg.beta1 ^ (st_N.step + 1)) :=
    div_pos hlr (sub_pos.mpr (pow_lt_one₀ hbeta1.1.le hbeta1.2 (Nat.succ_ne_zero _)))
  have hratio_le : |m'| / (u' + cfg.eps) ≤ C := by
    rw [div_le_iff₀ hdenom_pos]
    exact hm'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right heps.le) hC_pos.le)
  have hsub_eq :
      (adamaxStep cfg g st_N).params k - st_N.params k =
        -((cfg.lr / (1 - cfg.beta1 ^ (st_N.step + 1))) * (m' / (u' + cfg.eps))) := by
    rw [params_adamaxStep]
    ring
  rw [hsub_eq, abs_neg, abs_mul, abs_of_pos hstep_lr_pos, abs_div, abs_of_pos hdenom_pos]
  exact mul_le_mul_of_nonneg_left hratio_le hstep_lr_pos.le

/-- Concrete instantiation of the Adamax rollout invariants and scale-invariant step bound for
`defaultSolverAdamaxConfig` (`lr = 10⁻³`, `β₁ = 9 / 10`, `β₂ = 999 / 1000`, `ε = 10⁻⁷`, where
`(1 - β₁) / (1 - β₁ / β₂) = 111 / 110`). -/
theorem defaultSolverAdamaxConfig_rollout_bounds {d : ℕ}
    (grads : ℕ → Fin d → ℝ) (N : ℕ) (θ₀ g : Fin d → ℝ) (k : Fin d) :
    let cfg := defaultSolverAdamaxConfig
    let st_N := adamaxRollout cfg grads N (initAdamaxState θ₀)
    cfg.beta1 < cfg.beta2 ∧
      st_N.step = N ∧
      0 ≤ st_N.infNorm k ∧
      (adamaxRollout cfg 0 N (initAdamaxState θ₀)).params = θ₀ ∧
      |st_N.firstMoment k| ≤ (111 / 110 : ℝ) * st_N.infNorm k ∧
      |(adamaxStep cfg g st_N).params k - st_N.params k| ≤
        ((1 / 1000 : ℝ) / (1 - (9 / 10 : ℝ) ^ (N + 1))) * (111 / 110 : ℝ) := by
  intro cfg st_N
  obtain ⟨hlr, hb1, hb2, heps⟩ := defaultSolverAdamaxConfig_valid_bounds
  have hlt : cfg.beta1 < cfg.beta2 := by
    simp only [cfg, beta1_defaultSolverAdamaxConfig, beta2_defaultSolverAdamaxConfig]
    norm_num
  have hC_val : (1 - cfg.beta1) / (1 - cfg.beta1 / cfg.beta2) = (111 / 110 : ℝ) := by
    simp only [cfg, beta1_defaultSolverAdamaxConfig, beta2_defaultSolverAdamaxConfig]
    norm_num
  have hm := abs_firstMoment_le_of_beta1_lt_beta2 hb1 hb2 hlt grads N θ₀ k
  have hp := abs_adamax_param_step_le hlr hb1 hb2 hlt heps grads N θ₀ g k
  refine ⟨hlt, step_adamaxRollout_init cfg grads N θ₀,
    infNorm_adamaxRollout_init_nonneg cfg grads N θ₀ k,
    params_adamaxRollout_zero_grads cfg N θ₀, ?_, ?_⟩
  · simpa only [cfg, st_N, hC_val] using hm
  · dsimp only [st_N] at hp ⊢
    rw [step_adamaxRollout_init, hC_val] at hp
    simpa only [cfg, lr_defaultSolverAdamaxConfig, beta1_defaultSolverAdamaxConfig] using hp

end AdamaxOptimizer

end Papers.arxiv_2509_11541
