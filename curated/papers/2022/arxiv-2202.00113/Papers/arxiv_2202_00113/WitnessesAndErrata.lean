module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Corbett, Dmitry Kangin, "Imbedding
   Deep Neural Networks", arXiv:2202.00113 (v1), https://arxiv.org/abs/2202.00113. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00113.CalculusAndBolza
public import Papers.arxiv_2202_00113.ForwardImbedding
public import Papers.arxiv_2202_00113.BackwardAdjoint
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Joint Non-Vacuity Witnesses, Projectile Motion Benchmark, and Source Discrepancy Counterexamples

This module formalizes concrete non-vacuity witnesses, the projectile motion regression benchmark,
and compiling counterexamples to mathematical discrepancies in `arXiv:2202.00113v1` (*Imbedding
Deep Neural Networks*, Andrew Corbett and Dmitry Kangin) under standard Lean axioms.

## Main declarations

- `lqOptState`, `lqOptState_def`, `lqOptState_apply`, `lqOptAdjoint`, `lqOptAdjoint_def`,
  `lqOptAdjoint_apply`, `lqOptControl`, `lqOptControl_def`, `lqOptControl_apply`: closed-form
  optimal state, adjoint, and `(t, p, x)`-dependent control for the linear-quadratic Bolza
  problem `\dot{z} = z + u`, `R(t, z, u) = \frac{1}{2} \|u\|^2`,
  `T(z) = \frac{1}{2} \|z\|^2` in arbitrary dimension `N` (`[NeZero N]` for
  `lqOpt_nondegenerate_witness`).
- `lqOptState_isStateTrajectory`, `lqOpt_isFlowConsistent`, `lqOptAdjoint_isAdjointTrajectory`,
  `lqOpt_satisfies_thm_forward`, `lqOpt_satisfies_thm_forward_closedForm`,
  `lqOpt_satisfies_control_imbedding`, `lqOpt_satisfies_control_imbedding_closedForm`,
  `lqOpt_satisfies_thm_backward`, `lqOpt_imbeddedAdjoint_terminal`, `lqOpt_satisfies_thm_optimal`,
  `lqOpt_global_bolza_minimizer`, `lqOpt_nondegenerate_witness`: joint verification of the state
  ODE, flow consistency, backward adjoint ODE, forward imbedding PDE, control imbedding PDE,
  backward imbedding PDE, terminal condition, first-order optimality condition, and global Bolza
  optimality for the linear-quadratic witness.
- `projectileDrift`, `projectileDrift_def`, `projectileDrift_apply`, `projectileState`,
  `projectileState_def`, `projectileState_apply`, `projectileState_isStateTrajectory`,
  `projectileState_isFlowConsistent`, `projectileState_thm_forward`,
  `projectileState_thm_forward_closedForm`: projectile motion regression dynamics
  `\dot{z} = [v, -9.81]` and closed-form solution on `[0, 1]`.
- `erratum_1a_non_flow_consistent_counterexample`: counterexample showing that without flow
  consistency, smooth state and adjoint trajectories can violate the forward state PDE, the
  control imbedding identity, and the backward adjoint PDE simultaneously.
- `erratum_1b_piecewise_control_jump_counterexample`: counterexample showing that at a jump
  discontinuity of a piecewise-continuous control, the state trajectory fails to be
  differentiable with respect to the initial depth `p`.
- `erratum_2_nonoptimal_control_counterexample`: counterexample showing that a smooth
  flow-consistent state-control-adjoint triple need not satisfy the first-order optimality
  equation when the control is non-optimal.
- `erratum_3_augmented_depth_pde_counterexample`: counterexample showing that the augmented depth
  adjoint PDE double-counts `(\nabla_x \Phi \cdot \Phi)^{\mathrm{T}} \cdot \Lambda^{(z)}`,
  together with verification of the repaired PDE for all `(p, x)`.

## Source correspondence

Corresponds to `inimnet-camera-ready.tex`:
- Section 2:
  `JointLQBolzaWitness` and `erratum_1a_non_flow_consistent_counterexample`,
  `erratum_1b_piecewise_control_jump_counterexample`,
  `erratum_2_nonoptimal_control_counterexample`.
- Appendix D.2:
  `erratum_3_augmented_depth_pde_counterexample`.
- Appendix F.2 (lines 1111–1130): `ProjectileMotionWitness`.

## Formalization Notes

- **Erratum 1a (omitted flow-consistency hypothesis in Theorems 1–2 and control imbedding)**:
  When `\theta(t; p, x)` depends explicitly on `p` without flow consistency
  `z(t; r, z(r; p, x)) = z(t; p, x)` and `\theta(t; r, z(r; p, x)) = \theta(t; p, x)`,
  `erratum_1a_non_flow_consistent_counterexample` satisfies both the state and adjoint ODEs on
  `[p, 1]` for all `p \le 1` yet violates , , and
   at `(p, t, x) = (0, 1, 0)`.
- **Erratum 1b (non-differentiability at control discontinuities in Theorem 1)**:
  Theorem 1 allows piecewise-continuous controls `\theta(t)` while asserting differentiability in
  `p` everywhere; `erratum_1b_piecewise_control_jump_counterexample` exhibits a smooth dynamics
  and piecewise-continuous control with a jump at `t = 0` whose state `r \mapsto z(1; r, 0)` is
  not differentiable at `r = 0`.
- **Erratum 2 (omitted optimality hypothesis in Theorem 3)**:
  Theorem 3 states  assuming only the hypotheses of Theorem 1 and the Bolza
  problem setup without requiring `\theta` to minimize (or be stationary for) `\mathcal{J}`;
  `erratum_2_nonoptimal_control_counterexample` satisfies flow consistency and both the state and
  adjoint ODEs while violating .
- **Erratum 3 (double-counted drift term in the augmented depth adjoint PDE)**:
  Appendix D.2 ( of `arXiv:2202.00113v1`) adds
  `(\nabla_x \Phi(p, x) \cdot \Phi(p, x))^{\mathrm{T}} \cdot \Lambda^{(z)}(p, x)` to
  `-\nabla_p \Lambda^{(t)}(p, x)`, even though `\nabla_x \Lambda^{(t)}(p, x) \cdot \Phi(p, x)`
  already contains that term via the product rule on
  `\Lambda^{(t)}(p, x) = \langle \Lambda^{(z)}(p, x), \Phi(p, x) \rangle`; witnessed by
  `erratum_3_augmented_depth_pde_counterexample`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2202_00113

/-! ### Private Euclidean calculus helpers -/

section PrivateHelpers

private lemma gradient_half_norm_sq {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) :
    gradient (fun z : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) y = y := by
  refine ext_inner_right ℝ fun w ↦ ?_
  have hfderiv := ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).const_mul (1 / 2 : ℝ)
  have hT : (fun v : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * inner ℝ (id v) (id v)) =
      fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    ext v
    simp
  rw [inner_gradient_eq_fderiv, ← hT, hfderiv.fderiv]
  simp [fderivInnerCLM_apply, real_inner_comm]
  ring

private lemma gradient_const_real {N : ℕ} (c : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    gradient (fun _ : EuclideanSpace ℝ (Fin N) ↦ c) y = 0 := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_gradient_eq_fderiv, (hasFDerivAt_const c y).fderiv]
  simp

private lemma half_norm_sq_sub_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) :
    (1 / 2 : ℝ) * ‖a‖ ^ 2 + inner ℝ a (b - a) ≤ (1 / 2 : ℝ) * ‖b‖ ^ 2 := by
  have hsq : ‖b‖ ^ 2 = ‖a + (b - a)‖ ^ 2 := by
    congr 1
    abel_nf
  rw [hsq, norm_add_sq_real]
  linarith [sq_nonneg ‖b - a‖]

end PrivateHelpers

/-! ### Joint Intended-Domain LQ Bolza Witness -/

section JointLQBolzaWitness

/-- Closed-form optimal state trajectory `z^*(t; p, x)` on `[p, q]` for the linear-quadratic
Bolza problem `\dot{z} = z + u`, `R(t, z, u) = \frac{1}{2} \|u\|^2`,
`T(z) = \frac{1}{2} \|z\|^2`. -/
noncomputable def lqOptState {N : ℕ} (q t p : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ((Real.exp (t - p) + Real.exp (2 * q - p - t)) /
    (1 + Real.exp (2 * (q - p)))) • x

/-- Definitional unfolding of `lqOptState`. -/
lemma lqOptState_def {N : ℕ} (q : ℝ) :
    lqOptState (N := N) q = fun t p x ↦
      ((Real.exp (t - p) + Real.exp (2 * q - p - t)) /
        (1 + Real.exp (2 * (q - p)))) • x :=
  rfl

/-- Pointwise evaluation of `lqOptState`. -/
@[simp, grind =]
lemma lqOptState_apply {N : ℕ} (q t p : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    lqOptState q t p x =
      ((Real.exp (t - p) + Real.exp (2 * q - p - t)) /
        (1 + Real.exp (2 * (q - p)))) • x :=
  rfl

/-- Closed-form optimal adjoint trajectory `\lambda^*(t; p, x)` on `[p, q]` for the
linear-quadratic Bolza problem. -/
noncomputable def lqOptAdjoint {N : ℕ} (q t p : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ((2 * Real.exp (2 * q - p - t)) / (1 + Real.exp (2 * (q - p)))) • x

/-- Definitional unfolding of `lqOptAdjoint`. -/
lemma lqOptAdjoint_def {N : ℕ} (q : ℝ) :
    lqOptAdjoint (N := N) q = fun t p x ↦
      ((2 * Real.exp (2 * q - p - t)) / (1 + Real.exp (2 * (q - p)))) • x :=
  rfl

/-- Pointwise evaluation of `lqOptAdjoint`. -/
@[simp, grind =]
lemma lqOptAdjoint_apply {N : ℕ} (q t p : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    lqOptAdjoint q t p x =
      ((2 * Real.exp (2 * q - p - t)) / (1 + Real.exp (2 * (q - p)))) • x :=
  rfl

/-- Closed-form optimal `(t, p, x)`-dependent control `\theta^*(t; p, x) = -\lambda^*(t; p, x)`
for the linear-quadratic Bolza problem. -/
noncomputable def lqOptControl {N : ℕ} (q t p : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  -lqOptAdjoint q t p x

/-- Definitional unfolding of `lqOptControl`. -/
lemma lqOptControl_def {N : ℕ} (q : ℝ) :
    lqOptControl (N := N) q = fun t p x ↦ -lqOptAdjoint q t p x :=
  rfl

/-- Pointwise evaluation of `lqOptControl`. -/
@[simp, grind =]
lemma lqOptControl_apply {N : ℕ} (q t p : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    lqOptControl q t p x = -lqOptAdjoint q t p x :=
  rfl

private lemma lqDenom_ne_zero (a : ℝ) : 1 + Real.exp a ≠ 0 :=
  ne_of_gt (by positivity)

private lemma hasDerivAt_lqOptState {N : ℕ} (q t p : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    HasDerivAt (fun s ↦ lqOptState q s p x)
      (((Real.exp (t - p) - Real.exp (2 * q - p - t)) /
        (1 + Real.exp (2 * (q - p)))) • x) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (s - p)) (Real.exp (t - p)) t := by
    simpa using ((hasDerivAt_id t).sub_const p).exp
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * q - p - s))
      (-Real.exp (2 * q - p - t)) t := by
    simpa using ((hasDerivAt_id t).const_sub (2 * q - p)).exp
  have hdiv : HasDerivAt
      (fun s : ℝ ↦ (Real.exp (s - p) + Real.exp (2 * q - p - s)) /
        (1 + Real.exp (2 * (q - p))))
      ((Real.exp (t - p) - Real.exp (2 * q - p - t)) /
        (1 + Real.exp (2 * (q - p)))) t := by
    simpa [sub_eq_add_neg] using (h1.add h2).div_const (1 + Real.exp (2 * (q - p)))
  simpa [lqOptState_apply] using hdiv.smul_const x

private lemma hasDerivAt_lqOptAdjoint {N : ℕ} (q t p : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    HasDerivAt (fun s ↦ lqOptAdjoint q s p x) (-lqOptAdjoint q t p x) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * q - p - s))
      (-Real.exp (2 * q - p - t)) t := by
    simpa using ((hasDerivAt_id t).const_sub (2 * q - p)).exp
  have hdiv : HasDerivAt
      (fun s : ℝ ↦ (2 * Real.exp (2 * q - p - s)) / (1 + Real.exp (2 * (q - p))))
      (-((2 * Real.exp (2 * q - p - t)) / (1 + Real.exp (2 * (q - p))))) t := by
    convert (h2.const_mul 2).div_const (1 + Real.exp (2 * (q - p))) using 1
    ring
  simpa [lqOptAdjoint_apply, neg_smul] using hdiv.smul_const x

private lemma differentiableAt_lqOptState_prod {N : ℕ} (q t p : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ lqOptState q t q'.1 q'.2) (p, x) := by
  have hnum : Differentiable ℝ (fun r : ℝ ↦ Real.exp (t - r) + Real.exp (2 * q - r - t)) :=
    ((differentiable_const t).sub differentiable_id).exp.add
      (((differentiable_const (2 * q)).sub differentiable_id).sub_const t).exp
  have hden : Differentiable ℝ (fun r : ℝ ↦ 1 + Real.exp (2 * (q - r))) :=
    (differentiable_const 1).add
      (((differentiable_const q).sub differentiable_id).const_mul 2).exp
  have hsc : Differentiable ℝ (fun r : ℝ ↦
      (Real.exp (t - r) + Real.exp (2 * q - r - t)) / (1 + Real.exp (2 * (q - r)))) :=
    hnum.div hden fun r ↦ lqDenom_ne_zero (2 * (q - r))
  exact (hsc.differentiableAt.comp (p, x) differentiableAt_fst).smul differentiableAt_snd

private lemma differentiableAt_lqOptAdjoint_prod {N : ℕ} (q t p : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ lqOptAdjoint q t q'.1 q'.2) (p, x) := by
  have hnum : Differentiable ℝ (fun r : ℝ ↦ 2 * Real.exp (2 * q - r - t)) :=
    (((differentiable_const (2 * q)).sub differentiable_id).sub_const t).exp.const_mul 2
  have hden : Differentiable ℝ (fun r : ℝ ↦ 1 + Real.exp (2 * (q - r))) :=
    (differentiable_const 1).add
      (((differentiable_const q).sub differentiable_id).const_mul 2).exp
  have hsc : Differentiable ℝ (fun r : ℝ ↦
      (2 * Real.exp (2 * q - r - t)) / (1 + Real.exp (2 * (q - r)))) :=
    hnum.div hden fun r ↦ lqDenom_ne_zero (2 * (q - r))
  exact (hsc.differentiableAt.comp (p, x) differentiableAt_fst).smul differentiableAt_snd

private lemma differentiableAt_lqOptControl_prod {N : ℕ} (q t p : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ lqOptControl q t q'.1 q'.2) (p, x) := by
  simpa [lqOptControl_def] using (differentiableAt_lqOptAdjoint_prod q t p x).neg

/-- `lqOptState q` and `lqOptControl q` solve the state ODE `\dot{z} = z + u` on `[p, q]`. -/
theorem lqOptState_isStateTrajectory {N : ℕ} (q p q' : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    IsStateTrajectory (fun _ z u ↦ z + u) (lqOptState q) (lqOptControl q) p q' x := by
  rw [isStateTrajectory_iff]
  refine ⟨?_, fun t _ ↦ ?_⟩
  · simp only [lqOptState_apply, sub_self, Real.exp_zero]
    have h2 : 2 * q - p - p = 2 * (q - p) := by ring
    rw [h2, div_self (lqDenom_ne_zero (2 * (q - p))), one_smul]
  · convert (hasDerivAt_lqOptState q t p x).hasDerivWithinAt using 1
    rw [lqOptState_apply, lqOptControl_apply, lqOptAdjoint_apply, ← sub_eq_add_neg, ← sub_smul]
    congr 1
    ring

/-- `lqOptState q` and `lqOptControl q` satisfy `IsFlowConsistent` on `[p₀, q']`. -/
theorem lqOpt_isFlowConsistent {N : ℕ} (q p₀ q' : ℝ) :
    IsFlowConsistent (lqOptState (N := N) q) (lqOptControl (N := N) q) p₀ q' := by
  rw [isFlowConsistent_iff]
  intro p r _ _ _ x t _ _
  have hden_r : 1 + Real.exp (2 * (q - r)) ≠ 0 := lqDenom_ne_zero _
  refine ⟨?_, ?_⟩
  · rw [lqOptState_apply, lqOptState_apply, lqOptState_apply, smul_smul]
    congr 1
    have hnum : (Real.exp (t - r) + Real.exp (2 * q - r - t)) *
        (Real.exp (r - p) + Real.exp (2 * q - p - r)) =
        (Real.exp (t - p) + Real.exp (2 * q - p - t)) * (1 + Real.exp (2 * (q - r))) := by
      rw [add_mul, mul_add, mul_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add, mul_add, mul_one, add_mul, ← Real.exp_add, ← Real.exp_add]
      have e1 : t - r + (r - p) = t - p := by ring
      have e2 : t - r + (2 * q - p - r) = t - p + 2 * (q - r) := by ring
      have e3 : 2 * q - r - t + (r - p) = 2 * q - p - t := by ring
      have e4 : 2 * q - r - t + (2 * q - p - r) = 2 * q - p - t + 2 * (q - r) := by ring
      rw [e1, e2, e3, e4]
      ring
    rw [div_mul_div_comm, hnum, mul_comm (1 + Real.exp (2 * (q - r))),
      mul_div_mul_right _ _ hden_r]
  · rw [lqOptControl_apply, lqOptAdjoint_apply, lqOptState_apply,
      lqOptControl_apply, lqOptAdjoint_apply, smul_smul, neg_inj]
    congr 1
    have hnum : (2 * Real.exp (2 * q - r - t)) *
        (Real.exp (r - p) + Real.exp (2 * q - p - r)) =
        (2 * Real.exp (2 * q - p - t)) * (1 + Real.exp (2 * (q - r))) := by
      rw [mul_add, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add,
        mul_add, mul_one, mul_assoc, ← Real.exp_add]
      have e1 : 2 * q - r - t + (r - p) = 2 * q - p - t := by ring
      have e2 : 2 * q - r - t + (2 * q - p - r) = 2 * q - p - t + 2 * (q - r) := by ring
      rw [e1, e2]
    rw [div_mul_div_comm, hnum, mul_comm (1 + Real.exp (2 * (q - r))),
      mul_div_mul_right _ _ hden_r]

/-- `lqOptAdjoint q` satisfies `IsAdjointTrajectory` for the LQ Bolza problem on `[p, q]`. -/
theorem lqOptAdjoint_isAdjointTrajectory {N : ℕ} (q p : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    IsAdjointTrajectory
      (fun _ z u ↦ z + u) (fun _ _ u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
      (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (lqOptState q) (lqOptControl q) (lqOptAdjoint q) p q x := by
  rw [isAdjointTrajectory_iff]
  refine ⟨?_, fun t _ ↦ ?_⟩
  · rw [gradient_half_norm_sq, lqOptAdjoint_apply, lqOptState_apply]
    congr 1
    have h1 : 2 * q - p - q = q - p := by ring
    rw [h1]
    ring
  · have hfd : fderiv ℝ (fun z' : EuclideanSpace ℝ (Fin N) ↦ z' + lqOptControl q t p x)
        (lqOptState q t p x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) :=
      ((hasFDerivAt_id (lqOptState q t p x)).add_const (lqOptControl q t p x)).fderiv
    have hgr : gradient (fun _ : EuclideanSpace ℝ (Fin N) ↦
        (1 / 2 : ℝ) * ‖lqOptControl q t p x‖ ^ 2) (lqOptState q t p x) = 0 :=
      gradient_const_real _ _
    have hrhs : adjointRhs (fun _ z u ↦ z + u) (fun _ _ u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
        (lqOptState q) (lqOptControl q) t p x (lqOptAdjoint q t p x) =
        -lqOptAdjoint q t p x := by
      rw [adjointRhs_apply, hfd, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
        hgr, add_zero]
    rw [hrhs]
    exact (hasDerivAt_lqOptAdjoint q t p x).hasDerivWithinAt

/-- Forward invariant imbedding PDE (`Theorem 1`) for `lqOptState q`, derived via
`thm_forward_interior_matrix`. -/
theorem lqOpt_satisfies_thm_forward {N : ℕ} {p₀ p q t : ℝ}
    (hp₀ : p₀ ≤ p) (hpt : p < t) (htq : t ≤ q) (x : EuclideanSpace ℝ (Fin N)) :
    HasDerivAt (fun r ↦ lqOptState q t r x)
      (-Matrix.toEuclideanLin (jacobian (fun y ↦ lqOptState q t p y) x)
        (inimDrift (fun _ z u ↦ z + u) (lqOptControl q) p x)) p :=
  thm_forward_interior_matrix hp₀ hpt htq
    (lqOpt_isFlowConsistent q p₀ q)
    (lqOptState_isStateTrajectory q p q x)
    (differentiableAt_lqOptState_prod q t p x)

/-- Explicit closed-form verification of the forward invariant imbedding PDE for `lqOptState q`
across all `(q, t, p, x)` without interval restrictions. -/
theorem lqOpt_satisfies_thm_forward_closedForm {N : ℕ} (q t p : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasDerivAt (fun r ↦ lqOptState q t r x)
      (-Matrix.toEuclideanLin (jacobian (fun y ↦ lqOptState q t p y) x)
        (inimDrift (fun _ z u ↦ z + u) (lqOptControl q) p x)) p := by
  let c : ℝ → ℝ := fun r ↦
    (Real.exp (t - r) + Real.exp (2 * q - r - t)) / (1 + Real.exp (2 * (q - r)))
  have hnum : HasDerivAt (fun r : ℝ ↦ Real.exp (t - r) + Real.exp (2 * q - r - t))
      (-Real.exp (t - p) - Real.exp (2 * q - p - t)) p := by
    have ha : HasDerivAt (fun r : ℝ ↦ Real.exp (t - r)) (-Real.exp (t - p)) p := by
      simpa using ((hasDerivAt_id p).const_sub t).exp
    have hb : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * q - r - t))
        (-Real.exp (2 * q - p - t)) p := by
      have hlin : HasDerivAt (fun r : ℝ ↦ 2 * q - r - t) (-1) p := by
        simpa using ((hasDerivAt_id p).const_sub (2 * q)).sub_const t
      simpa using hlin.exp
    convert ha.add hb using 1
  have hden : HasDerivAt (fun r : ℝ ↦ 1 + Real.exp (2 * (q - r)))
      (-2 * Real.exp (2 * (q - p))) p := by
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * (q - r)) (-2) p := by
      simpa using ((hasDerivAt_id p).const_sub q).const_mul 2
    convert (hlin.exp).const_add 1 using 1
    ring
  have hdiv : HasDerivAt c
      (((-Real.exp (t - p) - Real.exp (2 * q - p - t)) * (1 + Real.exp (2 * (q - p))) -
        (Real.exp (t - p) + Real.exp (2 * q - p - t)) * (-2 * Real.exp (2 * (q - p)))) /
        (1 + Real.exp (2 * (q - p))) ^ 2) p :=
    hnum.div hden (lqDenom_ne_zero (2 * (q - p)))
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦ lqOptState q t p y) x =
      c p • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) :=
    ((hasFDerivAt_id x).const_smul (c p)).fderiv
  have hrhs : -Matrix.toEuclideanLin (jacobian (fun y ↦ lqOptState q t p y) x)
      (inimDrift (fun _ z u ↦ z + u) (lqOptControl q) p x) =
      (((-Real.exp (t - p) - Real.exp (2 * q - p - t)) * (1 + Real.exp (2 * (q - p))) -
        (Real.exp (t - p) + Real.exp (2 * q - p - t)) * (-2 * Real.exp (2 * (q - p)))) /
        (1 + Real.exp (2 * (q - p))) ^ 2) • x := by
    rw [toEuclideanLin_jacobian_apply, hfd, inimDrift_apply]
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      lqOptControl_apply, lqOptAdjoint_apply, c]
    set a := (Real.exp (t - p) + Real.exp (2 * q - p - t)) / (1 + Real.exp (2 * (q - p)))
    set b := (2 * Real.exp (2 * q - p - p)) / (1 + Real.exp (2 * (q - p)))
    have hvec : -(a • (x + -(b • x))) = (-(a - a * b)) • x := by module
    rw [hvec]
    congr 1
    have h2 : 2 * q - p - p = 2 * (q - p) := by ring
    have hne : 1 + Real.exp (2 * (q - p)) ≠ 0 := lqDenom_ne_zero _
    dsimp only [a, b]
    rw [h2]
    field_simp [hne]
    ring
  rw [hrhs]
  simpa [c, lqOptState_apply] using hdiv.smul_const x

/-- Control invariant imbedding PDE (`Eq. (7)`) for `lqOptControl q`, derived via
`control_invariant_imbedding_interior_matrix`. -/
theorem lqOpt_satisfies_control_imbedding {N : ℕ} {p₀ p q t : ℝ}
    (hp₀ : p₀ ≤ p) (hpt : p < t) (htq : t ≤ q) (x : EuclideanSpace ℝ (Fin N)) :
    HasDerivAt (fun r ↦ lqOptControl q t r x)
      (-Matrix.toEuclideanLin (jacobian (fun y ↦ lqOptControl q t p y) x)
        (inimDrift (fun _ z u ↦ z + u) (lqOptControl q) p x)) p :=
  control_invariant_imbedding_interior_matrix hp₀ hpt htq
    (lqOpt_isFlowConsistent q p₀ q)
    (lqOptState_isStateTrajectory q p q x)
    (differentiableAt_lqOptControl_prod q t p x)

/-- Explicit closed-form verification of the control invariant imbedding PDE for `lqOptControl q`
across all `(q, t, p, x)`. -/
theorem lqOpt_satisfies_control_imbedding_closedForm {N : ℕ} (q t p : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasDerivAt (fun r ↦ lqOptControl q t r x)
      (-Matrix.toEuclideanLin (jacobian (fun y ↦ lqOptControl q t p y) x)
        (inimDrift (fun _ z u ↦ z + u) (lqOptControl q) p x)) p := by
  let d : ℝ → ℝ := fun r ↦ -(2 * Real.exp (2 * q - r - t)) / (1 + Real.exp (2 * (q - r)))
  have hnum : HasDerivAt (fun r : ℝ ↦ -(2 * Real.exp (2 * q - r - t)))
      (2 * Real.exp (2 * q - p - t)) p := by
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * q - r - t) (-1) p := by
      simpa using ((hasDerivAt_id p).const_sub (2 * q)).sub_const t
    convert (hlin.exp.const_mul 2).neg using 1
    ring
  have hden : HasDerivAt (fun r : ℝ ↦ 1 + Real.exp (2 * (q - r)))
      (-2 * Real.exp (2 * (q - p))) p := by
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * (q - r)) (-2) p := by
      simpa using ((hasDerivAt_id p).const_sub q).const_mul 2
    convert (hlin.exp).const_add 1 using 1
    ring
  have hdiv : HasDerivAt d
      (((2 * Real.exp (2 * q - p - t)) * (1 + Real.exp (2 * (q - p))) -
        (-(2 * Real.exp (2 * q - p - t))) * (-2 * Real.exp (2 * (q - p)))) /
        (1 + Real.exp (2 * (q - p))) ^ 2) p :=
    hnum.div hden (lqDenom_ne_zero (2 * (q - p)))
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦ lqOptControl q t p y) x =
      d p • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin N) ↦ lqOptControl q t p y) =
        fun y ↦ d p • y := by
      ext y i
      simp [d, lqOptControl_apply, lqOptAdjoint_apply, neg_div]
    rw [hfun]
    exact ((hasFDerivAt_id x).const_smul (d p)).fderiv
  have hrhs : -Matrix.toEuclideanLin (jacobian (fun y ↦ lqOptControl q t p y) x)
      (inimDrift (fun _ z u ↦ z + u) (lqOptControl q) p x) =
      (((2 * Real.exp (2 * q - p - t)) * (1 + Real.exp (2 * (q - p))) -
        (-(2 * Real.exp (2 * q - p - t))) * (-2 * Real.exp (2 * (q - p)))) /
        (1 + Real.exp (2 * (q - p))) ^ 2) • x := by
    rw [toEuclideanLin_jacobian_apply, hfd, inimDrift_apply]
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      lqOptControl_apply, lqOptAdjoint_apply, d]
    set a := -(2 * Real.exp (2 * q - p - t)) / (1 + Real.exp (2 * (q - p)))
    set b := (2 * Real.exp (2 * q - p - p)) / (1 + Real.exp (2 * (q - p)))
    have hvec : -(a • (x + -(b • x))) = (-(a - a * b)) • x := by module
    rw [hvec]
    congr 1
    have h2 : 2 * q - p - p = 2 * (q - p) := by ring
    have hne : 1 + Real.exp (2 * (q - p)) ≠ 0 := lqDenom_ne_zero _
    dsimp only [a, b]
    rw [h2]
    field_simp [hne]
    ring
  have hlhs : (fun r ↦ lqOptControl q t r x) = fun r ↦ d r • x := by
    ext r i
    simp [d, lqOptControl_apply, lqOptAdjoint_apply, neg_div]
  rw [hlhs, hrhs]
  exact hdiv.smul_const x

/-- Backward invariant imbedding PDE (`Theorem 2`) for `lqOptAdjoint q`, derived via
`thm_backward_matrix`. -/
theorem lqOpt_satisfies_thm_backward {N : ℕ} {p₀ p q : ℝ}
    (hp₀ : p₀ ≤ p) (hpq : p < q) (x : EuclideanSpace ℝ (Fin N)) :
    -derivWithin (fun r ↦ imbeddedAdjoint (lqOptAdjoint q) r x) (Icc p q) p =
      Matrix.toEuclideanLin (jacobian (fun y ↦ imbeddedAdjoint (lqOptAdjoint q) p y) x)
        (inimDrift (fun _ z u ↦ z + u) (lqOptControl q) p x) +
      Matrix.toEuclideanLin
        (jacobian (fun z' ↦ z' + inimControlInit (lqOptControl q) p x) x)ᵀ
        (imbeddedAdjoint (lqOptAdjoint q) p x) +
      gradient (fun _ : EuclideanSpace ℝ (Fin N) ↦
        (1 / 2 : ℝ) * ‖inimControlInit (lqOptControl q) p x‖ ^ 2) x := by
  let f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin N) := fun _ z u ↦ z + u
  have hDf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun y ↦ f q'.1 y (lqOptControl q q'.1 p x)) q'.2)
      (Icc p q ×ˢ univ) := by
    have hfun : (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun y ↦ f q'.1 y (lqOptControl q q'.1 p x)) q'.2) =
        fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
      funext q'
      exact ((hasFDerivAt_id q'.2).add_const (lqOptControl q q'.1 p x)).fderiv
    rw [hfun]
    exact continuousOn_const
  have hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ imbeddedAdjoint (lqOptAdjoint q) q'.1 q'.2)
      (Icc p q ×ˢ univ) (p, x) := by
    have hnum : Differentiable ℝ (fun r : ℝ ↦ 2 * Real.exp (2 * q - r - r)) :=
      (((differentiable_const (2 * q)).sub differentiable_id).sub differentiable_id).exp.const_mul 2
    have hden : Differentiable ℝ (fun r : ℝ ↦ 1 + Real.exp (2 * (q - r))) :=
      (differentiable_const 1).add
        (((differentiable_const q).sub differentiable_id).const_mul 2).exp
    have hsc : Differentiable ℝ (fun r : ℝ ↦
        (2 * Real.exp (2 * q - r - r)) / (1 + Real.exp (2 * (q - r)))) :=
      hnum.div hden fun r ↦ lqDenom_ne_zero (2 * (q - r))
    have hfun : (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦
        imbeddedAdjoint (lqOptAdjoint q) q'.1 q'.2) =
        fun q' ↦ ((2 * Real.exp (2 * q - q'.1 - q'.1)) /
          (1 + Real.exp (2 * (q - q'.1)))) • q'.2 := by
      funext q'
      simp [imbeddedAdjoint_apply, lqOptAdjoint_apply]
    rw [hfun]
    exact ((hsc.differentiableAt.comp (p, x) differentiableAt_fst).smul
      differentiableAt_snd).differentiableWithinAt
  exact thm_backward_matrix hp₀ hpq
    (lqOpt_isFlowConsistent q p₀ q)
    (lqOptState_isStateTrajectory q p q x)
    (fun r _ ↦ lqOptAdjoint_isAdjointTrajectory q r (lqOptState q r p x))
    hDf_cont hdiff

/-- Terminal condition `\Lambda(q, x) = \nabla_z T(x)` (`Theorem 2`) for `lqOptAdjoint q`,
derived via `imbeddedAdjoint_terminal`. -/
theorem lqOpt_imbeddedAdjoint_terminal {N : ℕ} (q : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    imbeddedAdjoint (lqOptAdjoint q) q x =
      gradient (fun z : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x :=
  imbeddedAdjoint_terminal (lqOptState_isStateTrajectory q q q x)
    (lqOptAdjoint_isAdjointTrajectory q q x)

/-- First-order optimality condition (`Theorem 3`, Eq. (9)) for `lqOptControl q` and
`lqOptAdjoint q` at `(p, x)`. -/
theorem lqOpt_satisfies_thm_optimal {N : ℕ} (q p : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    gradient (fun u' : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖u'‖ ^ 2)
        (inimControlInit (lqOptControl q) p x) +
      Matrix.toEuclideanLin
        (jacobian (fun u' : EuclideanSpace ℝ (Fin N) ↦ x + u')
          (inimControlInit (lqOptControl q) p x))ᵀ
        (imbeddedAdjoint (lqOptAdjoint q) p x) = 0 := by
  let u₀ := inimControlInit (lqOptControl q) p x
  have hfd : fderiv ℝ (fun u' : EuclideanSpace ℝ (Fin N) ↦ x + u') u₀ =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) :=
    ((hasFDerivAt_id u₀).const_add x).fderiv
  rw [gradient_half_norm_sq, toEuclideanLin_jacobian_transpose, hfd,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  simp [inimControlInit_apply, imbeddedAdjoint_apply, lqOptControl_apply]

/-- **Global Bolza Optimality of `(lqOptState q, lqOptControl q)`**: for any `p ≤ q`,
`x : EuclideanSpace ℝ (Fin N)`, and any alternative state-control pair `(zAlt, thetaAlt)`
solving `\dot{z} = z + u` from `zAlt p p x = x` with continuous `t ↦ thetaAlt t p x` on
`Icc p q`, `(lqOptState q, lqOptControl q)` achieves the global minimum of `bolzaLoss`. -/
theorem lqOpt_global_bolza_minimizer {N : ℕ} {p q : ℝ} (hpq : p ≤ q)
    (x : EuclideanSpace ℝ (Fin N))
    {zAlt : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {thetaAlt : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hzAlt : IsStateTrajectory (fun _ z u ↦ z + u) zAlt thetaAlt p q x)
    (hthetaAlt : ContinuousOn (fun t ↦ thetaAlt t p x) (Icc p q)) :
    bolzaLoss (fun _ _ u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        (lqOptState q) (lqOptControl q) p q x ≤
      bolzaLoss (fun _ _ u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        zAlt thetaAlt p q x := by
  let E := EuclideanSpace ℝ (Fin N)
  let zStar : ℝ → E := fun t ↦ lqOptState q t p x
  let lamStar : ℝ → E := fun t ↦ lqOptAdjoint q t p x
  let uStar : ℝ → E := fun t ↦ lqOptControl q t p x
  let zA : ℝ → E := fun t ↦ zAlt t p x
  let uA : ℝ → E := fun t ↦ thetaAlt t p x
  let δz : ℝ → E := fun t ↦ zA t - zStar t
  let δu : ℝ → E := fun t ↦ uA t - uStar t
  have hzStar : IsStateTrajectory (fun _ z u ↦ z + u) (lqOptState q) (lqOptControl q) p q x :=
    lqOptState_isStateTrajectory q p q x
  have hlamStar : IsAdjointTrajectory (fun _ z u ↦ z + u)
      (fun _ _ u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (lqOptState q) (lqOptControl q) (lqOptAdjoint q) p q x :=
    lqOptAdjoint_isAdjointTrajectory q p x
  have hlam_cont : Continuous lamStar := by
    have hnum : Continuous (fun t : ℝ ↦ 2 * Real.exp (2 * q - p - t)) :=
      (Real.continuous_exp.comp (continuous_const.sub continuous_id)).const_mul 2
    exact (hnum.div_const (1 + Real.exp (2 * (q - p)))).smul continuous_const
  have huStar_cont : Continuous uStar := hlam_cont.neg
  have hδz_cont : ContinuousOn δz (Icc p q) := hzAlt.continuousOn.sub hzStar.continuousOn
  have hpairing_cont : ContinuousOn (fun t ↦ inner ℝ (lamStar t) (δz t)) (Icc p q) :=
    hlam_cont.continuousOn.inner hδz_cont
  have hdu_int : IntervalIntegrable (fun t ↦ inner ℝ (lamStar t) (δu t)) volume p q := by
    have hcont : ContinuousOn (fun t ↦ inner ℝ (lamStar t) (δu t)) (Icc p q) :=
      hlam_cont.continuousOn.inner (hthetaAlt.sub huStar_cont.continuousOn)
    exact hcont.intervalIntegrable_of_Icc hpq
  have hderiv : ∀ t ∈ Ioo p q,
      HasDerivAt (fun s ↦ inner ℝ (lamStar s) (δz s)) (inner ℝ (lamStar t) (δu t)) t := by
    intro t ht
    have h1 : HasDerivAt lamStar (-lamStar t) t := hasDerivAt_lqOptAdjoint q t p x
    have h2 : HasDerivAt δz (δz t + δu t) t := by
      have hzA_d := hzAlt.hasDerivAt_of_mem_Ioo ht
      have hzS_d := hzStar.hasDerivAt_of_mem_Ioo ht
      have hsub : (zA t + uA t) - (zStar t + uStar t) = δz t + δu t := by
        simp only [δz, δu]
        abel
      rw [← hsub]
      exact hzA_d.sub hzS_d
    have hinn := h1.inner ℝ h2
    have hid : inner ℝ (lamStar t) (δz t + δu t) + inner ℝ (-lamStar t) (δz t) =
        inner ℝ (lamStar t) (δu t) := by
      rw [inner_neg_left, inner_add_right]
      ring
    rwa [hid] at hinn
  have hftc : ∫ t in p..q, inner ℝ (lamStar t) (δu t) =
      inner ℝ (lamStar q) (δz q) - inner ℝ (lamStar p) (δz p) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq hpairing_cont hderiv hdu_int
  have hδzp : δz p = 0 := by
    simp only [δz, zA, zStar, hzAlt.init, hzStar.init, sub_self]
  have hlamq : lamStar q = zStar q := by
    have ht := hlamStar.terminal
    rw [gradient_half_norm_sq] at ht
    exact ht
  have hint_eq : ∫ t in p..q, inner ℝ (lamStar t) (δu t) = inner ℝ (zStar q) (δz q) := by
    rw [hftc, hδzp, inner_zero_right, sub_zero, hlamq]
  have huStar_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ‖uStar t‖ ^ 2) volume p q :=
    ((continuous_const.mul (huStar_cont.norm.pow 2)).continuousOn).intervalIntegrable_of_Icc hpq
  have huA_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * ‖uA t‖ ^ 2) volume p q :=
    ((continuousOn_const.mul (hthetaAlt.norm.pow 2))).intervalIntegrable_of_Icc hpq
  have hptwise : ∀ t ∈ Icc p q,
      (1 / 2 : ℝ) * ‖uStar t‖ ^ 2 - inner ℝ (lamStar t) (δu t) ≤ (1 / 2 : ℝ) * ‖uA t‖ ^ 2 := by
    intro t _
    have hquad := half_norm_sq_sub_ge (uStar t) (uA t)
    have hneg : inner ℝ (uStar t) (uA t - uStar t) = -inner ℝ (lamStar t) (δu t) := by
      simp [uStar, δu, lqOptControl_apply, lamStar, inner_neg_left]
    linarith
  have hint_le :
      ∫ t in p..q, ((1 / 2 : ℝ) * ‖uStar t‖ ^ 2 - inner ℝ (lamStar t) (δu t)) ≤
        ∫ t in p..q, (1 / 2 : ℝ) * ‖uA t‖ ^ 2 :=
    intervalIntegral.integral_mono_on hpq (huStar_int.sub hdu_int) huA_int hptwise
  rw [intervalIntegral.integral_sub huStar_int hdu_int, hint_eq] at hint_le
  have hterm_le : (1 / 2 : ℝ) * ‖zStar q‖ ^ 2 + inner ℝ (zStar q) (δz q) ≤
      (1 / 2 : ℝ) * ‖zA q‖ ^ 2 :=
    half_norm_sq_sub_ge (zStar q) (zA q)
  rw [bolzaLoss_apply, bolzaLoss_apply]
  change (∫ t in p..q, (1 / 2 : ℝ) * ‖uStar t‖ ^ 2) + (1 / 2 : ℝ) * ‖zStar q‖ ^ 2 ≤
    (∫ t in p..q, (1 / 2 : ℝ) * ‖uA t‖ ^ 2) + (1 / 2 : ℝ) * ‖zA q‖ ^ 2
  linarith

/-- Non-degenerate joint witness instantiating `lqOptState`, `lqOptControl`, and `lqOptAdjoint`
at `x = EuclideanSpace.single 0 1` on `[0, 1]` for any `[NeZero N]`, confirming strictly
nonzero state, control, adjoint, drift, and strictly positive Bolza loss. -/
theorem lqOpt_nondegenerate_witness {N : ℕ} [NeZero N] :
    let f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →
        EuclideanSpace ℝ (Fin N) := fun _ z u ↦ z + u
    let R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ :=
      fun _ _ u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    let T : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single 0 (1 : ℝ)
    IsFlowConsistent (lqOptState (N := N) 1) (lqOptControl (N := N) 1) 0 1 ∧
      IsStateTrajectory f (lqOptState 1) (lqOptControl 1) 0 1 x₀ ∧
      IsAdjointTrajectory f R T (lqOptState 1) (lqOptControl 1) (lqOptAdjoint 1) 0 1 x₀ ∧
      imbeddedAdjoint (lqOptAdjoint 1) 0 x₀ ≠ 0 ∧
      inimDrift f (lqOptControl 1) 0 x₀ ≠ 0 ∧
      0 < bolzaLoss R T (lqOptState 1) (lqOptControl 1) 0 1 x₀ := by
  intro f R T x₀
  have hx₀ : x₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v 0) h
    simp [x₀] at h0
  have hden : 0 < 1 + Real.exp (2 * ((1 : ℝ) - 0)) := by positivity
  have hlam : imbeddedAdjoint (lqOptAdjoint 1) 0 x₀ ≠ 0 := by
    rw [imbeddedAdjoint_apply, lqOptAdjoint_apply]
    have hcoeff : (2 * Real.exp (2 * 1 - 0 - 0)) / (1 + Real.exp (2 * (1 - 0))) ≠ 0 := by
      positivity
    exact smul_ne_zero hcoeff hx₀
  have hdrift : inimDrift f (lqOptControl 1) 0 x₀ ≠ 0 := by
    rw [inimDrift_apply, lqOptControl_apply, lqOptAdjoint_apply]
    have hcomb : f 0 x₀ (-(((2 * Real.exp (2 * 1 - 0 - 0)) /
        (1 + Real.exp (2 * (1 - 0)))) • x₀)) =
        ((1 - Real.exp 2) / (1 + Real.exp 2)) • x₀ := by
      dsimp only [f]
      set c := (2 * Real.exp (2 * (1 : ℝ) - 0 - 0)) / (1 + Real.exp (2 * (1 - 0)))
      have hvec : x₀ + -(c • x₀) = (1 - c) • x₀ := by module
      rw [hvec]
      congr 1
      have hc : c = (2 * Real.exp 2) / (1 + Real.exp 2) := by
        dsimp only [c]
        ring_nf
      have hne : 1 + Real.exp 2 ≠ 0 := by positivity
      rw [hc]
      field_simp [hne]
      ring
    rw [hcomb]
    have hexp : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    have hcoeff : (1 - Real.exp 2) / (1 + Real.exp 2) ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr hexp.ne) (by positivity)
    exact smul_ne_zero hcoeff hx₀
  have hloss : 0 < bolzaLoss R T (lqOptState 1) (lqOptControl 1) 0 1 x₀ := by
    rw [bolzaLoss_apply]
    dsimp only [R, T]
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..1,
        (1 / 2 : ℝ) * ‖lqOptControl 1 t 0 x₀‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ by positivity
    have hz1 : lqOptState 1 1 0 x₀ ≠ 0 := by
      rw [lqOptState_apply]
      have hcoeff : (Real.exp (1 - 0) + Real.exp (2 * 1 - 0 - 1)) /
          (1 + Real.exp (2 * (1 - 0))) ≠ 0 := by
        positivity
      exact smul_ne_zero hcoeff hx₀
    have hterm_pos : 0 < (1 / 2 : ℝ) * ‖lqOptState 1 1 0 x₀‖ ^ 2 := by
      positivity
    linarith
  exact ⟨lqOpt_isFlowConsistent 1 0 1, lqOptState_isStateTrajectory 1 0 1 x₀,
    lqOptAdjoint_isAdjointTrajectory 1 0 x₀, hlam, hdrift, hloss⟩

end JointLQBolzaWitness

/-! ### Projectile Motion Regression Witness (Appendix F.2) -/

section ProjectileMotionWitness

/-- Projectile motion ODE drift `\dot{z}(t) = [v(t), -g]` with `g = 9.81` on
`EuclideanSpace ℝ (Fin 2)`, where `z 0` is vertical height and `z 1` is vertical velocity. -/
noncomputable def projectileDrift {M : ℕ} (_ : ℝ) (z : EuclideanSpace ℝ (Fin 2))
    (_ : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[z 1, -(9.81 : ℝ)]

/-- Definitional unfolding of `projectileDrift`. -/
lemma projectileDrift_def {M : ℕ} :
    projectileDrift (M := M) = fun _ z _ ↦ !₂[z 1, -(9.81 : ℝ)] :=
  rfl

/-- Pointwise evaluation of `projectileDrift`. -/
@[simp, grind =]
lemma projectileDrift_apply {M : ℕ} (t : ℝ) (z : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin M)) :
    projectileDrift t z u = !₂[z 1, -(9.81 : ℝ)] :=
  rfl

/-- Closed-form projectile trajectory `z(t; p, x) = [x_0 + x_1 (t - p) - \frac{9.81}{2} (t - p)^2,
x_1 - 9.81 (t - p)]` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def projectileState (t p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0 + x 1 * (t - p) - (9.81 / 2 : ℝ) * (t - p) ^ 2, x 1 - (9.81 : ℝ) * (t - p)]

/-- Definitional unfolding of `projectileState`. -/
lemma projectileState_def :
    projectileState = fun t p (x : EuclideanSpace ℝ (Fin 2)) ↦
      !₂[x 0 + x 1 * (t - p) - (9.81 / 2 : ℝ) * (t - p) ^ 2, x 1 - (9.81 : ℝ) * (t - p)] :=
  rfl

/-- Pointwise evaluation of `projectileState`. -/
@[simp, grind =]
lemma projectileState_apply (t p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    projectileState t p x =
      !₂[x 0 + x 1 * (t - p) - (9.81 / 2 : ℝ) * (t - p) ^ 2, x 1 - (9.81 : ℝ) * (t - p)] :=
  rfl

private lemma vec2_eq_smul_add_smul (a b : ℝ) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) =
      a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

private lemma hasDerivAt_projectileState_time (t p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ projectileState s p x)
      (!₂[(projectileState t p x) 1, -(9.81 : ℝ)]) t := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have h1 : HasDerivAt (fun s : ℝ ↦ x 0 + x 1 * (s - p)) (x 1) t := by
    simpa using (((hasDerivAt_id t).sub_const p).const_mul (x 1)).const_add (x 0)
  have h2 : HasDerivAt (fun s : ℝ ↦ (9.81 / 2 : ℝ) * (s - p) ^ 2)
      ((9.81 : ℝ) * (t - p)) t := by
    have hpow : HasDerivAt (fun s : ℝ ↦ (s - p) ^ 2) (2 * (t - p) ^ (2 - 1) * 1) t :=
      ((hasDerivAt_id t).sub_const p).pow 2
    convert hpow.const_mul (9.81 / 2 : ℝ) using 1
    ring
  have hf₀ : HasDerivAt (fun s : ℝ ↦ x 0 + x 1 * (s - p) - (9.81 / 2 : ℝ) * (s - p) ^ 2)
      (x 1 - (9.81 : ℝ) * (t - p)) t :=
    h1.sub h2
  have hf₁ : HasDerivAt (fun s : ℝ ↦ x 1 - (9.81 : ℝ) * (s - p)) (-(9.81 : ℝ)) t := by
    simpa using (((hasDerivAt_id t).sub_const p).const_mul (9.81 : ℝ)).const_sub (x 1)
  have hfun : (fun s ↦ projectileState s p x) =
      fun s ↦ (x 0 + x 1 * (s - p) - (9.81 / 2 : ℝ) * (s - p) ^ 2) • e₀ +
        (x 1 - (9.81 : ℝ) * (s - p)) • e₁ := by
    ext s i
    fin_cases i <;> simp [e₀, e₁, projectileState_apply]
  have hval : (!₂[(projectileState t p x) 1, -(9.81 : ℝ)] : EuclideanSpace ℝ (Fin 2)) =
      (x 1 - (9.81 : ℝ) * (t - p)) • e₀ + (-(9.81 : ℝ)) • e₁ := by
    ext i
    fin_cases i <;> simp [e₀, e₁, projectileState_apply]
  rw [hfun, hval]
  exact (hf₀.smul_const e₀).add (hf₁.smul_const e₁)

private lemma differentiableAt_projectileState_prod (t p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin 2) ↦ projectileState t q'.1 q'.2) (p, x) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hfst : DifferentiableAt ℝ (Prod.fst : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (p, x) :=
    differentiableAt_fst
  have hsnd : DifferentiableAt ℝ
      (Prod.snd : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p, x) :=
    differentiableAt_snd
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hx0 : DifferentiableAt ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q'.2 0) (p, x) :=
    π₀.differentiableAt.comp (p, x) hsnd
  have hx1 : DifferentiableAt ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q'.2 1) (p, x) :=
    π₁.differentiableAt.comp (p, x) hsnd
  have hdt : DifferentiableAt ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin 2) ↦ t - q'.1) (p, x) :=
    (differentiableAt_const t).sub hfst
  have hf₀ : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        q'.2 0 + q'.2 1 * (t - q'.1) - (9.81 / 2 : ℝ) * (t - q'.1) ^ 2) (p, x) :=
    (hx0.add (hx1.mul hdt)).sub ((hdt.pow 2).const_mul (9.81 / 2 : ℝ))
  have hf₁ : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q'.2 1 - (9.81 : ℝ) * (t - q'.1)) (p, x) :=
    hx1.sub (hdt.const_mul (9.81 : ℝ))
  have hfun : (fun q' : ℝ × EuclideanSpace ℝ (Fin 2) ↦ projectileState t q'.1 q'.2) =
      fun q' ↦ (q'.2 0 + q'.2 1 * (t - q'.1) - (9.81 / 2 : ℝ) * (t - q'.1) ^ 2) • e₀ +
        (q'.2 1 - (9.81 : ℝ) * (t - q'.1)) • e₁ := by
    ext q' i
    fin_cases i <;> simp [e₀, e₁, projectileState_apply]
  rw [hfun]
  exact (hf₀.smul_const e₀).add (hf₁.smul_const e₁)

/-- `projectileState` solves the projectile motion ODE `\dot{z} = [v, -9.81]` on `[p, q]`
for any control `theta`. -/
theorem projectileState_isStateTrajectory {M : ℕ}
    (theta : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin M))
    (p q : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    IsStateTrajectory projectileDrift projectileState theta p q x := by
  rw [isStateTrajectory_iff]
  refine ⟨?_, fun t _ ↦ ?_⟩
  · ext i
    fin_cases i <;> simp [projectileState_apply]
  · rw [projectileDrift_apply]
    exact (hasDerivAt_projectileState_time t p x).hasDerivWithinAt

/-- `projectileState` satisfies `IsFlowConsistent` on `[0, 1]` for any `t`-dependent control `u`. -/
theorem projectileState_isFlowConsistent {M : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin M)) :
    IsFlowConsistent projectileState (fun t _ _ ↦ u t) 0 1 := by
  rw [isFlowConsistent_iff]
  intro p r _ _ _ x t _ _
  refine ⟨?_, rfl⟩
  ext i
  fin_cases i <;> simp [projectileState_apply] <;> ring

/-- Forward invariant imbedding PDE for `projectileState` on `[0, 1]`, derived via
`thm_forward_interior_matrix`. -/
theorem projectileState_thm_forward {M : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin M))
    {p t : ℝ} (hp : 0 ≤ p) (hpt : p < t) (ht : t ≤ 1) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun r ↦ projectileState t r x)
      (-Matrix.toEuclideanLin (jacobian (fun y ↦ projectileState t p y) x)
        (inimDrift projectileDrift (fun s _ _ ↦ u s) p x)) p :=
  thm_forward_interior_matrix hp hpt ht
    (projectileState_isFlowConsistent u)
    (projectileState_isStateTrajectory (fun s _ _ ↦ u s) p 1 x)
    (differentiableAt_projectileState_prod t p x)

/-- Explicit closed-form verification of the forward invariant imbedding PDE for
`projectileState`, showing both sides equal `[-x_1 + 9.81 (t - p), 9.81]`. -/
theorem projectileState_thm_forward_closedForm {M : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin M))
    (t p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun r ↦ projectileState t r x)
      (!₂[-x 1 + (9.81 : ℝ) * (t - p), (9.81 : ℝ)]) p ∧
      -Matrix.toEuclideanLin (jacobian (fun y ↦ projectileState t p y) x)
        (inimDrift projectileDrift (fun s _ _ ↦ u s) p x) =
      !₂[-x 1 + (9.81 : ℝ) * (t - p), (9.81 : ℝ)] := by
  refine ⟨?_, ?_⟩
  · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    have h1 : HasDerivAt (fun r : ℝ ↦ x 0 + x 1 * (t - r)) (-x 1) p := by
      simpa using (((hasDerivAt_id p).const_sub t).const_mul (x 1)).const_add (x 0)
    have h2 : HasDerivAt (fun r : ℝ ↦ (9.81 / 2 : ℝ) * (t - r) ^ 2)
        (-(9.81 : ℝ) * (t - p)) p := by
      have hpow : HasDerivAt (fun r : ℝ ↦ (t - r) ^ 2) (2 * (t - p) ^ (2 - 1) * (-1)) p :=
        ((hasDerivAt_id p).const_sub t).pow 2
      convert hpow.const_mul (9.81 / 2 : ℝ) using 1
      ring
    have hf₀ : HasDerivAt (fun r : ℝ ↦ x 0 + x 1 * (t - r) - (9.81 / 2 : ℝ) * (t - r) ^ 2)
        (-x 1 + (9.81 : ℝ) * (t - p)) p := by
      convert h1.sub h2 using 1
      ring
    have hf₁ : HasDerivAt (fun r : ℝ ↦ x 1 - (9.81 : ℝ) * (t - r)) (9.81 : ℝ) p := by
      simpa using (((hasDerivAt_id p).const_sub t).const_mul (9.81 : ℝ)).const_sub (x 1)
    have hfun : (fun r ↦ projectileState t r x) =
        fun r ↦ (x 0 + x 1 * (t - r) - (9.81 / 2 : ℝ) * (t - r) ^ 2) • e₀ +
          (x 1 - (9.81 : ℝ) * (t - r)) • e₁ := by
      ext r i
      fin_cases i <;> simp [e₀, e₁, projectileState_apply]
    rw [hfun, vec2_eq_smul_add_smul]
    exact (hf₀.smul_const e₀).add (hf₁.smul_const e₁)
  · let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (EuclideanSpace.proj (1 : Fin 2)).smulRight !₂[t - p, (1 : ℝ)]
    let c : EuclideanSpace ℝ (Fin 2) :=
      !₂[-(9.81 / 2 : ℝ) * (t - p) ^ 2, -(9.81 : ℝ) * (t - p)]
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ projectileState t p y) = fun y ↦ L y + c := by
      ext y i
      fin_cases i <;> simp [L, c, projectileState_apply] <;> ring
    have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ projectileState t p y) x = L := by
      rw [hfun]
      exact (L.hasFDerivAt.add_const c).fderiv
    rw [toEuclideanLin_jacobian_apply, hfd, inimDrift_apply, projectileDrift_apply]
    ext i
    fin_cases i <;> simp [L]
    ring

end ProjectileMotionWitness

/-! ### Compiling Counterexamples for Verified `README.md#formalization-notes` Discrepancies -/

section ErrataCounterexamples

/-- **Erratum 1a Counterexample**: On `EuclideanSpace ℝ (Fin 1)` over `[0, 1]`, with smooth
`f _ _ u := u`, smooth control `theta t p _ := p • e₀`, `R := 0`, `T z := \frac{1}{2} \|z\|^2`,
`z t p x := x + ((t - p) * p) • e₀`, and `lam t p x := x + ((1 - p) * p) • e₀`:
- `(z, theta)` and `lam` satisfy `IsStateTrajectory` and `IsAdjointTrajectory` on `[p, 1]` for all
  `p ≤ 1` and `x`,
- flow consistency `IsFlowConsistent z theta 0 1` fails, and
- at `(p, t, x) = (0, 1, 0)`, Theorem 1, Eq. (7),
  and Theorem 2 all fail. -/
theorem erratum_1a_non_flow_consistent_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) := fun _ _ u ↦ u
    let theta : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ p _ ↦ p • e₀
    let R : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 0
    let T : EuclideanSpace ℝ (Fin 1) → ℝ := fun z' ↦ (1 / 2 : ℝ) * ‖z'‖ ^ 2
    let z : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t p x ↦ x + ((t - p) * p) • e₀
    let lam : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ p x ↦ x + ((1 - p) * p) • e₀
    (∀ p ≤ (1 : ℝ), ∀ x,
      IsStateTrajectory f z theta p 1 x ∧ IsAdjointTrajectory f R T z theta lam p 1 x) ∧
    ¬ IsFlowConsistent z theta 0 1 ∧
    derivWithin (fun r ↦ z 1 r 0) (Icc 0 1) 0 ≠
      -Matrix.toEuclideanLin (jacobian (fun y ↦ z 1 0 y) 0) (inimDrift f theta 0 0) ∧
    deriv (fun r ↦ z 1 r 0) 0 ≠
      -Matrix.toEuclideanLin (jacobian (fun y ↦ z 1 0 y) 0) (inimDrift f theta 0 0) ∧
    derivWithin (fun r ↦ theta 1 r 0) (Icc 0 1) 0 ≠
      -Matrix.toEuclideanLin (jacobian (fun y ↦ theta 1 0 y) 0) (inimDrift f theta 0 0) ∧
    deriv (fun r ↦ theta 1 r 0) 0 ≠
      -Matrix.toEuclideanLin (jacobian (fun y ↦ theta 1 0 y) 0) (inimDrift f theta 0 0) ∧
    -derivWithin (fun r ↦ imbeddedAdjoint lam r 0) (Icc 0 1) 0 ≠
      Matrix.toEuclideanLin (jacobian (fun y ↦ imbeddedAdjoint lam 0 y) 0)
        (inimDrift f theta 0 0) +
      Matrix.toEuclideanLin
        (jacobian (fun z' ↦ f 0 z' (inimControlInit theta 0 0)) 0)ᵀ
        (imbeddedAdjoint lam 0 0) +
      gradient (fun z' ↦ R 0 z' (inimControlInit theta 0 0)) 0 ∧
    -deriv (fun r ↦ imbeddedAdjoint lam r 0) 0 ≠
      Matrix.toEuclideanLin (jacobian (fun y ↦ imbeddedAdjoint lam 0 y) 0)
        (inimDrift f theta 0 0) +
      Matrix.toEuclideanLin
        (jacobian (fun z' ↦ f 0 z' (inimControlInit theta 0 0)) 0)ᵀ
        (imbeddedAdjoint lam 0 0) +
      gradient (fun z' ↦ R 0 z' (inimControlInit theta 0 0)) 0 := by
  intro e₀ f theta R T z lam
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [e₀] at h0
  have htraj : ∀ p ≤ (1 : ℝ), ∀ x,
      IsStateTrajectory f z theta p 1 x ∧ IsAdjointTrajectory f R T z theta lam p 1 x := by
    intro p _ x
    refine ⟨?_, ?_⟩
    · rw [isStateTrajectory_iff]
      refine ⟨by simp [z], fun t _ ↦ ?_⟩
      have hlin : HasDerivAt (fun s : ℝ ↦ (s - p) * p) p t := by
        simpa using ((hasDerivAt_id t).sub_const p).mul_const p
      have hd : HasDerivAt (fun s ↦ z s p x) (p • e₀) t := by
        simpa [z] using (hlin.smul_const e₀).const_add x
      simpa [f, theta] using hd.hasDerivWithinAt
    · rw [isAdjointTrajectory_iff]
      refine ⟨?_, fun t _ ↦ ?_⟩
      · simp only [T]
        rw [gradient_half_norm_sq]
      · have hfd : fderiv ℝ (fun z' : EuclideanSpace ℝ (Fin 1) ↦ f t z' (theta t p x))
            (z t p x) = 0 :=
          (hasFDerivAt_const (theta t p x) (z t p x)).fderiv
        have hgr : gradient (fun z' : EuclideanSpace ℝ (Fin 1) ↦ R t z' (theta t p x))
            (z t p x) = 0 :=
          gradient_const_real 0 (z t p x)
        have hrhs : adjointRhs f R z theta t p x (lam t p x) = 0 := by
          rw [adjointRhs_apply, hfd, hgr]
          simp
        rw [hrhs]
        exact (hasDerivAt_const t (lam t p x)).hasDerivWithinAt
  have hncons : ¬ IsFlowConsistent z theta 0 1 := by
    rw [isFlowConsistent_iff]
    intro h
    have h1 := (h 0 (1 / 2) le_rfl (by norm_num) (by norm_num) 0 1 (by norm_num) le_rfl).1
    have h0 : (((1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ)) • e₀) = 0 := by
      simpa [z] using h1
    exact smul_ne_zero (by norm_num) he₀ h0
  have hud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)).uniqueDiffWithinAt ⟨le_rfl, by norm_num⟩
  have hpoly : HasDerivAt (fun r : ℝ ↦ (1 - r) * r) 1 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    have h2 : HasDerivAt (fun r : ℝ ↦ r) 1 0 := hasDerivAt_id 0
    convert h1.mul h2 using 1
    ring
  have hz_d : HasDerivAt (fun r ↦ z 1 r 0) e₀ 0 := by
    simpa [z] using hpoly.smul_const e₀
  have hth_d : HasDerivAt (fun r ↦ theta 1 r 0) e₀ 0 := by
    simpa [theta] using (hasDerivAt_id (0 : ℝ)).smul_const e₀
  have hlam_d : HasDerivAt (fun r ↦ imbeddedAdjoint lam r 0) e₀ 0 := by
    simpa [imbeddedAdjoint_apply, lam] using hpoly.smul_const e₀
  have hdrift0 : inimDrift f theta 0 0 = 0 := by
    simp [inimDrift_apply, f, theta]
  have hlam0 : imbeddedAdjoint lam 0 0 = 0 := by
    simp [imbeddedAdjoint_apply, lam]
  have hgrad0 : gradient (fun z' : EuclideanSpace ℝ (Fin 1) ↦
      R 0 z' (inimControlInit theta 0 0)) 0 = 0 :=
    gradient_const_real 0 0
  refine ⟨htraj, hncons, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz_d.hasDerivWithinAt.derivWithin hud, toEuclideanLin_jacobian_apply, hdrift0,
      map_zero, neg_zero]
    exact he₀
  · rw [hz_d.deriv, toEuclideanLin_jacobian_apply, hdrift0, map_zero, neg_zero]
    exact he₀
  · rw [hth_d.hasDerivWithinAt.derivWithin hud, toEuclideanLin_jacobian_apply, hdrift0,
      map_zero, neg_zero]
    exact he₀
  · rw [hth_d.deriv, toEuclideanLin_jacobian_apply, hdrift0, map_zero, neg_zero]
    exact he₀
  · rw [hlam_d.hasDerivWithinAt.derivWithin hud, toEuclideanLin_jacobian_apply,
      toEuclideanLin_jacobian_transpose, hdrift0, hlam0, hgrad0, map_zero, map_zero,
      add_zero, add_zero]
    exact neg_ne_zero.mpr he₀
  · rw [hlam_d.deriv, toEuclideanLin_jacobian_apply, toEuclideanLin_jacobian_transpose,
      hdrift0, hlam0, hgrad0, map_zero, map_zero, add_zero, add_zero]
    exact neg_ne_zero.mpr he₀

/-- **Erratum 1b Counterexample**: On `EuclideanSpace ℝ (Fin 1)`, with smooth `f _ _ u := u`,
piecewise-continuous `(p, x)`-independent control `theta t _ _ := (if 0 ≤ t then 1 else 0) • e₀`,
and continuous state `z t p x := x + (max t 0 - max p 0) • e₀`:
- `z` satisfies the integral ODE `z t p x = x + \int_p^t f(s, z(s; p, x), \theta(s; p, x))\,ds`
  for all `p ≤ t` and `x`, and is flow-consistent on `[-1, 1]`,
- yet `r \mapsto z(1; r, 0)` fails to be differentiable at the jump point `r = 0` of `theta`. -/
theorem erratum_1b_piecewise_control_jump_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) := fun _ _ u ↦ u
    let theta : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t _ _ ↦ (if 0 ≤ t then (1 : ℝ) else 0) • e₀
    let z : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t p x ↦ x + (max t 0 - max p 0) • e₀
    (∀ p t x, p ≤ t → z t p x = x + ∫ s in p..t, f s (z s p x) (theta s p x)) ∧
    IsFlowConsistent z theta (-1) 1 ∧
    ¬ DifferentiableAt ℝ (fun r ↦ z 1 r 0) 0 := by
  intro e₀ f theta z
  let g : ℝ → ℝ := fun s ↦ if 0 ≤ s then (1 : ℝ) else 0
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := by
    intro a b
    have hm : AEStronglyMeasurable g volume :=
      (measurable_const.ite measurableSet_Ici measurable_const).aestronglyMeasurable
    have hb : ∀ s, ‖g s‖ ≤ (1 : ℝ) := fun s ↦ by
      dsimp [g]
      split_ifs <;> norm_num
    rcases le_total a b with hab | hba
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact IntegrableOn.of_bound measure_Ioc_lt_top hm.restrict 1 (ae_of_all _ hb)
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hba).mpr
        (IntegrableOn.of_bound measure_Ioc_lt_top hm.restrict 1 (ae_of_all _ hb))).symm
  have hint_nonpos : ∀ a b : ℝ, a ≤ b → b ≤ 0 → ∫ s in a..b, g s = 0 := by
    intro a b hab hb
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun _ : ℝ ↦ (0 : ℝ))
      (f' := g) hab continuousOn_const (fun s hs ↦ ?_) (hg_int a b)
    · simpa using hftc
    · have hlt : ¬ (0 ≤ s) := not_le.mpr (lt_of_lt_of_le hs.2 hb)
      have hgs : g s = 0 := by simp [g, hlt]
      rw [hgs]
      exact hasDerivAt_const s (0 : ℝ)
  have hint_nonneg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∫ s in a..b, g s = b - a := by
    intro a b ha hab
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s : ℝ ↦ s)
      (f' := g) hab continuousOn_id (fun s hs ↦ ?_) (hg_int a b)
    · simpa using hftc
    · have hle : 0 ≤ s := le_trans ha hs.1.le
      have hgs : g s = 1 := by simp [g, hle]
      rw [hgs]
      exact hasDerivAt_id s
  have hint_g : ∀ p t : ℝ, p ≤ t → ∫ s in p..t, g s = max t 0 - max p 0 := by
    intro p t hpt
    rcases le_total 0 p with hp | hp
    · rw [hint_nonneg p t hp hpt, max_eq_left (hp.trans hpt), max_eq_left hp]
    · rcases le_total t 0 with ht | ht
      · rw [hint_nonpos p t hpt ht, max_eq_right ht, max_eq_right hp, sub_self]
      · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
          (hg_int p 0) (hg_int 0 t)).symm
        rw [hsplit, hint_nonpos p 0 hp le_rfl, hint_nonneg 0 t le_rfl ht,
          max_eq_left ht, max_eq_right hp]
        ring
  refine ⟨?_, ?_, ?_⟩
  · intro p t x hpt
    have hsmul : ∫ s in p..t, f s (z s p x) (theta s p x) = (∫ s in p..t, g s) • e₀ := by
      simpa [f, theta, g] using intervalIntegral.integral_smul_const g e₀
    rw [hsmul, hint_g p t hpt]
  · rw [isFlowConsistent_iff]
    intro p r _ _ _ x t _ _
    refine ⟨?_, rfl⟩
    simp only [z, add_assoc, ← add_smul]
    congr 2
    ring
  · intro hdiff
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ e₀
    have hL_e₀ : L e₀ = 1 := by
      simp [L, e₀]
    have hmax : DifferentiableAt ℝ (fun r : ℝ ↦ max r 0) 0 := by
      have hcomp : DifferentiableAt ℝ (fun r : ℝ ↦ L (z 1 r 0)) 0 :=
        L.differentiableAt.comp 0 hdiff
      have hsub : (fun r : ℝ ↦ 1 - max r 0) = fun r : ℝ ↦ L (z 1 r 0) := by
        ext r
        simp [z, hL_e₀]
      rw [← hsub] at hcomp
      simpa using (differentiableAt_const (1 : ℝ)).sub hcomp
    have hpos : HasDerivWithinAt (fun r : ℝ ↦ max r 0) 1 (Ici 0) 0 := by
      have hid : HasDerivWithinAt (fun r : ℝ ↦ r) 1 (Ici 0) 0 :=
        (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
      exact hid.congr (fun r (hr : 0 ≤ r) ↦ max_eq_left hr)
        (max_eq_left (le_refl (0 : ℝ)))
    have hneg : HasDerivWithinAt (fun r : ℝ ↦ max r 0) 0 (Iic 0) 0 := by
      have hc : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Iic 0) 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt
      exact hc.congr (fun r (hr : r ≤ 0) ↦ max_eq_right hr)
        (max_eq_right (le_refl (0 : ℝ)))
    have hd1 : deriv (fun r : ℝ ↦ max r 0) 0 = 1 :=
      (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0)
        hmax.hasDerivAt.hasDerivWithinAt hpos
    have hd0 : deriv (fun r : ℝ ↦ max r 0) 0 = 0 :=
      (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv (Iic 0)
        hmax.hasDerivAt.hasDerivWithinAt hneg
    linarith

/-- **Erratum 2 Counterexample**: On `EuclideanSpace ℝ (Fin 1)` over `[0, 1]`, with `f _ _ u := u`,
`R _ _ u := \frac{1}{2} \|u\|^2`, `T _ := 0`, smooth constant control `theta _ _ _ := e₀`,
`z t p x := x + (t - p) • e₀`, and `lam _ _ _ := 0`:
- `IsFlowConsistent z theta 0 1` holds,
- `IsStateTrajectory f z theta p 1 x` and `IsAdjointTrajectory f R T z theta lam p 1 x` hold for all
  `p ≤ 1` and `x`,
- yet the first-order optimality equation (`Theorem 3`, Eq. (9)) fails at `(p, x) = (0, 0)`. -/
theorem erratum_2_nonoptimal_control_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) := fun _ _ u ↦ u
    let R : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ _ u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    let T : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let theta : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ ↦ e₀
    let z : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t p x ↦ x + (t - p) • e₀
    let lam : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ _ ↦ 0
    IsFlowConsistent z theta 0 1 ∧
    (∀ p ≤ (1 : ℝ), ∀ x,
      IsStateTrajectory f z theta p 1 x ∧ IsAdjointTrajectory f R T z theta lam p 1 x) ∧
    gradient (fun u' ↦ R 0 0 u') (inimControlInit theta 0 0) +
      Matrix.toEuclideanLin
        (jacobian (fun u' ↦ f 0 0 u') (inimControlInit theta 0 0))ᵀ
        (imbeddedAdjoint lam 0 0) ≠ 0 := by
  intro e₀ f R T theta z lam
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [e₀] at h0
  refine ⟨?_, ?_, ?_⟩
  · rw [isFlowConsistent_iff]
    intro p r _ _ _ x t _ _
    refine ⟨?_, rfl⟩
    simp only [z, add_assoc, ← add_smul]
    congr 2
    ring
  · intro p _ x
    refine ⟨?_, ?_⟩
    · rw [isStateTrajectory_iff]
      refine ⟨by simp [z], fun t _ ↦ ?_⟩
      have hlin : HasDerivAt (fun s : ℝ ↦ s - p) 1 t := (hasDerivAt_id t).sub_const p
      have hd : HasDerivAt (fun s ↦ z s p x) e₀ t := by
        simpa [z] using (hlin.smul_const e₀).const_add x
      simpa [f, theta] using hd.hasDerivWithinAt
    · rw [isAdjointTrajectory_iff]
      refine ⟨(gradient_const_real 0 (z 1 p x)).symm, fun t _ ↦ ?_⟩
      have hfd : fderiv ℝ (fun z' : EuclideanSpace ℝ (Fin 1) ↦ f t z' (theta t p x))
          (z t p x) = 0 :=
        (hasFDerivAt_const (theta t p x) (z t p x)).fderiv
      have hgr : gradient (fun z' : EuclideanSpace ℝ (Fin 1) ↦ R t z' (theta t p x))
          (z t p x) = 0 :=
        gradient_const_real _ _
      have hrhs : adjointRhs f R z theta t p x (lam t p x) = 0 := by
        rw [adjointRhs_apply, hfd, hgr]
        simp
      rw [hrhs]
      exact (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1))).hasDerivWithinAt
  · rw [inimControlInit_apply, imbeddedAdjoint_apply, toEuclideanLin_jacobian_transpose]
    simp only [R, lam, map_zero, add_zero]
    rw [gradient_half_norm_sq]
    exact he₀

/-- **Erratum 3 Counterexample**: On `EuclideanSpace ℝ (Fin 1)` over `[0, 1]`, with autonomous
`f _ z _ := z`, `R _ _ _ := 0`, `T z := \frac{1}{2} \|z\|^2`, constant `theta _ _ _ := 0`,
`z t p x := \exp(t - p) • x`, `LamZ p x := \exp(2 (1 - p)) • x`, and
`LamT p x := \langle \Lambda^{(z)}(p, x), \Phi(p, x) \rangle`:
- `LamT 1 x = \langle \Lambda^{(z)}(1, x), \Phi(1, x) \rangle` holds,
- at `p = 0, x = e₀`, the literal  right-hand side differs from
  `-\partial_p \Lambda^{(t)}(0, e₀)` (`3 \exp(2) \ne 2 \exp(2)`),
- whereas the repaired PDE without the extra
  `(\nabla_x \Phi \cdot \Phi)^{\mathrm{T}} \cdot \Lambda^{(z)}` term holds for all `p` and `x`. -/
theorem erratum_3_augmented_depth_pde_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) := fun _ z _ ↦ z
    let R : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 0
    let T : EuclideanSpace ℝ (Fin 1) → ℝ := fun z' ↦ (1 / 2 : ℝ) * ‖z'‖ ^ 2
    let theta : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
    let z : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t p x ↦ Real.exp (t - p) • x
    let lam : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t p x ↦ Real.exp (2 - p - t) • x
    let LamZ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun p x ↦ Real.exp (2 * (1 - p)) • x
    let LamT : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun p x ↦ inner ℝ (LamZ p x) (inimDrift f theta p x)
    (∀ p ≤ (1 : ℝ), ∀ x,
      IsStateTrajectory f z theta p 1 x ∧ IsAdjointTrajectory f R T z theta lam p 1 x) ∧
    (∀ p x, imbeddedAdjoint lam p x = LamZ p x) ∧
    (∀ x, LamT 1 x = inner ℝ (LamZ 1 x) (inimDrift f theta 1 x)) ∧
    (∀ p x, -deriv (fun r ↦ LamZ r x) p =
      fderiv ℝ (fun y ↦ LamZ p y) x (inimDrift f theta p x) +
      Matrix.toEuclideanLin (jacobian (fun y ↦ inimDrift f theta p y) x)ᵀ (LamZ p x) +
      gradient (fun z' ↦ R p z' (inimControlInit theta p x)) x) ∧
    (-deriv (fun r ↦ LamT r e₀) 0 ≠
      fderiv ℝ (fun y ↦ LamT 0 y) e₀ (inimDrift f theta 0 e₀) +
      inner ℝ
        (Matrix.toEuclideanLin (jacobian (fun y ↦ inimDrift f theta 0 y) e₀)
          (inimDrift f theta 0 e₀))
        (LamZ 0 e₀) +
      inner ℝ (gradient (fun z' ↦ R 0 z' (inimControlInit theta 0 e₀)) e₀)
        (inimDrift f theta 0 e₀)) ∧
    (∀ p x, -deriv (fun r ↦ LamT r x) p =
      fderiv ℝ (fun y ↦ LamT p y) x (inimDrift f theta p x) +
      inner ℝ (gradient (fun z' ↦ R p z' (inimControlInit theta p x)) x)
        (inimDrift f theta p x)) := by
  intro e₀ f R T theta z lam LamZ LamT
  have hPhi : ∀ p (y : EuclideanSpace ℝ (Fin 1)), inimDrift f theta p y = y := fun p y ↦ rfl
  have hLamT_eq : ∀ p (y : EuclideanSpace ℝ (Fin 1)),
      LamT p y = Real.exp (2 * (1 - p)) * inner ℝ y y := by
    intro p y
    simp only [LamT, LamZ, hPhi, inner_smul_left, RCLike.conj_to_real]
  have hLamT_deriv : ∀ p (x : EuclideanSpace ℝ (Fin 1)),
      -deriv (fun r ↦ LamT r x) p = 2 * Real.exp (2 * (1 - p)) * ‖x‖ ^ 2 := by
    intro p x
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * (1 - r)) (-2) p := by
      simpa using ((hasDerivAt_id p).const_sub 1).const_mul 2
    have hd : HasDerivAt (fun r ↦ LamT r x)
        ((-2 * Real.exp (2 * (1 - p))) * ‖x‖ ^ 2) p := by
      have hfn : (fun r ↦ LamT r x) = fun r ↦ Real.exp (2 * (1 - r)) * ‖x‖ ^ 2 := by
        ext r
        rw [hLamT_eq, real_inner_self_eq_norm_sq]
      rw [hfn]
      convert hlin.exp.mul_const (‖x‖ ^ 2) using 1
      ring
    rw [hd.deriv]
    ring
  have hLamT_fderiv : ∀ p (x : EuclideanSpace ℝ (Fin 1)),
      fderiv ℝ (fun y ↦ LamT p y) x (inimDrift f theta p x) =
        2 * Real.exp (2 * (1 - p)) * ‖x‖ ^ 2 := by
    intro p x
    have hfn : (fun y : EuclideanSpace ℝ (Fin 1) ↦ LamT p y) =
        fun y ↦ Real.exp (2 * (1 - p)) * inner ℝ (id y) (id y) := by
      ext y
      exact hLamT_eq p y
    have hfderiv := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul
      (Real.exp (2 * (1 - p)))
    rw [hfn, hfderiv.fderiv, hPhi]
    simp [fderivInnerCLM_apply]
    ring
  refine ⟨?_, ?_, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro p _ x
    refine ⟨?_, ?_⟩
    · rw [isStateTrajectory_iff]
      refine ⟨by simp [z], fun t _ ↦ ?_⟩
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (s - p) • x) (Real.exp (t - p) • x) t := by
        simpa using ((hasDerivAt_id t).sub_const p).exp.smul_const x
      simpa [f, z] using hd.hasDerivWithinAt
    · rw [isAdjointTrajectory_iff]
      refine ⟨?_, fun t _ ↦ ?_⟩
      · simp only [T]
        rw [gradient_half_norm_sq]
        simp only [lam, z]
        congr 2
        ring
      · have hfd : fderiv ℝ (fun z' : EuclideanSpace ℝ (Fin 1) ↦ f t z' (theta t p x))
            (z t p x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
          (hasFDerivAt_id (z t p x)).fderiv
        have hgr : gradient (fun z' : EuclideanSpace ℝ (Fin 1) ↦ R t z' (theta t p x))
            (z t p x) = 0 :=
          gradient_const_real 0 (z t p x)
        have hrhs : adjointRhs f R z theta t p x (lam t p x) = -lam t p x := by
          rw [adjointRhs_apply, hfd, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
            hgr, add_zero]
        have hlin : HasDerivAt (fun s : ℝ ↦ 2 - p - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (2 - p)
        have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (2 - p - s) • x) (-lam t p x) t := by
          simpa [lam, neg_smul] using hlin.exp.smul_const x
        rw [hrhs]
        exact hd.hasDerivWithinAt
  · intro p x
    simp only [imbeddedAdjoint_apply, lam, LamZ]
    congr 2
    ring
  · intro p x
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * (1 - r)) (-2) p := by
      simpa using ((hasDerivAt_id p).const_sub 1).const_mul 2
    have hd : HasDerivAt (fun r ↦ LamZ r x) ((-2 * Real.exp (2 * (1 - p))) • x) p := by
      convert hlin.exp.smul_const x using 1
      module
    have hfdZ : fderiv ℝ (fun y ↦ LamZ p y) x =
        Real.exp (2 * (1 - p)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      ((hasFDerivAt_id x).const_smul (Real.exp (2 * (1 - p)))).fderiv
    have hfdPhi : fderiv ℝ (fun y ↦ inimDrift f theta p y) x =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      (hasFDerivAt_id x).fderiv
    have hgr : gradient (fun z' : EuclideanSpace ℝ (Fin 1) ↦
        R p z' (inimControlInit theta p x)) x = 0 :=
      gradient_const_real 0 x
    rw [hd.deriv, hfdZ, toEuclideanLin_jacobian_transpose, hfdPhi,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hgr, hPhi]
    simp only [smul_apply, ContinuousLinearMap.id_apply, LamZ, add_zero]
    module
  · have hfdPhi : fderiv ℝ (fun y ↦ inimDrift f theta 0 y) e₀ =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      (hasFDerivAt_id e₀).fderiv
    have hgr : gradient (fun z' : EuclideanSpace ℝ (Fin 1) ↦
        R 0 z' (inimControlInit theta 0 e₀)) e₀ = 0 :=
      gradient_const_real 0 e₀
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    rw [hLamT_deriv 0 e₀, hLamT_fderiv 0 e₀, toEuclideanLin_jacobian_apply, hfdPhi, hgr,
      inner_zero_left, add_zero, ContinuousLinearMap.id_apply, hPhi]
    simp only [LamZ, inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]
    have hexp_eq : Real.exp (2 * ((1 : ℝ) - 0)) = Real.exp 2 := by
      congr 1
      ring
    rw [hexp_eq]
    have hexp : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
    linarith
  · intro p x
    have hgr : gradient (fun z' : EuclideanSpace ℝ (Fin 1) ↦
        R p z' (inimControlInit theta p x)) x = 0 :=
      gradient_const_real 0 x
    rw [hLamT_deriv p x, hLamT_fderiv p x, hgr, inner_zero_left, add_zero]

end ErrataCounterexamples

end Papers.arxiv_2202_00113

end
