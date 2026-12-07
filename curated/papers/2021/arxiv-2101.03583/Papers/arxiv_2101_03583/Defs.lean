module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changxin Qiu, Aaron Bendickson, Joshua
   Kalyanapu, Jue Yan, "Accuracy and Architecture Studies of Residual Neural Network solving
   Ordinary Differential Equations", arXiv:2101.03583, https://arxiv.org/abs/2101.03583.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import TauCeti.Dynamics.Flow.OfLipschitz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Residual Neural Network ODE Solvers, One-Step Targets, and Evaluation Metrics

This module formalizes the foundational definitions, structural invariants, integral ODE
identities, residual neural network architectures, explicit one-step training targets, and
architecture/target study evaluation metrics from Sections 2.1, 2.2, 3.1, and 3.2 of Changxin
Qiu, Aaron Bendickson, Joshua Kalyanapu, and Jue Yan, *Accuracy and Architecture Studies of
Residual Neural Network solving Ordinary Differential Equations* (`arXiv:2101.03583v1`,
`Accuracy_and_architecture_studies_of_DNN.tex`). All results in
this module are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- State-space norms on `EuclideanSpace ℝ (Fin n)`: `norm_sq_eq_sum`, `linfNorm`,
  `linfNorm_nonneg`, `linfNorm_triangle`, `abs_apply_le_linfNorm`, `linfNorm_le_iff`,
  `linfNorm_le_norm`.
- Autonomous and non-autonomous ODE initial value problems and integral formulations:
  `toNonauto`, `toTimeFirst`, `IsAutonomousIVPSolution`, `IsNonautoIVPSolutionOn`,
  `IsNonautoIVPSolution`, `autonomous_ode_integral_eq`, `nonauto_ode_integral_eq_on`,
  `nonauto_ode_integral_eq`, `isAutonomousIVPSolution_flowOfLipschitz`,
  `eq_shifted_flowOfLipschitz`, `existsUnique_isAutonomousIVPSolution`.
- One-step ReLU residual neural networks (`ResNet`) and discrete rollout trajectories: `ResNet`,
  `ResNet.three_le_layerCount`, `ResNet.HasRectArch`, `ResNet.zeroRect`, `ResNet.evalResidual`,
  `ResNet.step`, `ResNet.continuous_evalResidual`, `ResNet.continuous_step`,
  `ResNet.exists_lipschitzWith_evalResidual`, `ResNet.exists_lipschitzWith_step`,
  `ResNet.trajectory`, `ResNet.pairSqLoss`, `ResNet.meanSqLoss`.
- General explicit one-step training targets, local truncation error, and Forward Euler, `RK2`,
  and `3/8`-rule `RK4` schemes: `oneStepTarget`, `localTruncationError`,
  `exact_eq_oneStep_add_localTruncationError`, `forwardEulerIncrement`, `forwardEulerTarget`,
  `rk2Stage1`, `rk2Stage2`, `rk2Increment`, `rk2Target`, `rk4Stage1`, `rk4Stage2`, `rk4Stage3`,
  `rk4Stage4`, `rk4Increment`, `rk4Target`.
- Architecture and target study error norms: `maxLinfError`, `meanL2Error`, `targetMeanL2Error`.

## Source correspondence

From `Accuracy_and_architecture_studies_of_DNN.tex`:

- Section 1 (``, ``) and Section 2.1
  (``, ``, ``):
  `IsAutonomousIVPSolution`, `autonomous_ode_integral_eq`,
  `isAutonomousIVPSolution_flowOfLipschitz`, `eq_shifted_flowOfLipschitz`,
  `existsUnique_isAutonomousIVPSolution`.
- Section 2.2 (``, ``,
  ``, ``, ``): `ResNet`,
  `ResNet.three_le_layerCount`, `ResNet.HasRectArch`, `ResNet.zeroRect`, `ResNet.evalResidual`,
  `ResNet.step`, `ResNet.trajectory`, `ResNet.pairSqLoss`, `ResNet.meanSqLoss`.
- Section 3.1 (``, ``,
  ``, ``, ``,
  ``): `toNonauto`, `toTimeFirst`, `IsNonautoIVPSolutionOn`,
  `IsNonautoIVPSolution`, `nonauto_ode_integral_eq_on`, `nonauto_ode_integral_eq`,
  `oneStepTarget`, `localTruncationError`, `exact_eq_oneStep_add_localTruncationError`,
  `forwardEulerIncrement`, `forwardEulerTarget`, `forwardEulerTarget_eq_explicitStepNonauto`,
  `rk2Stage1`, `rk2Stage2`, `rk2Increment`, `rk2Target`, `rk2Target_eq_explicitStepNonauto`,
  `rk4Stage1`, `rk4Stage2`, `rk4Stage3`, `rk4Stage4`, `rk4Increment`, `rk4Target`.
- Section 3.2 (``, ``, ``):
  `linfNorm`, `maxLinfError`, `meanL2Error`, `targetMeanL2Error`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_03583

/-! ### State Space and Coordinatewise Supremum Norm -/

/-- Squared Euclidean `L²` norm on `EuclideanSpace ℝ (Fin n)` as a sum of squared coordinates. -/
theorem norm_sq_eq_sum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x

/-- Coordinatewise supremum (`L^∞`) norm on the state space `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def linfNorm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ := ‖WithLp.toLp ⊤ x.ofLp‖
theorem linfNorm_def {n : ℕ} : linfNorm (n := n) = fun x ↦ ‖WithLp.toLp ⊤ x.ofLp‖ := by rfl
@[grind =] theorem linfNorm_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    linfNorm x = ‖WithLp.toLp ⊤ x.ofLp‖ := by rfl
@[simp, grind =] theorem linfNorm_zero {n : ℕ} : linfNorm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [linfNorm_apply]
@[simp, grind =] theorem linfNorm_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    linfNorm (-x) = linfNorm x := by exact norm_neg (WithLp.toLp ⊤ x.ofLp)
theorem linfNorm_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ linfNorm x := by
  exact norm_nonneg (WithLp.toLp ⊤ x.ofLp)
theorem linfNorm_triangle {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    linfNorm (x + y) ≤ linfNorm x + linfNorm y := by
  exact norm_add_le (WithLp.toLp ⊤ x.ofLp) (WithLp.toLp ⊤ y.ofLp)
theorem linfNorm_sub_le {n : ℕ} (x y z : EuclideanSpace ℝ (Fin n)) :
    linfNorm (x - z) ≤ linfNorm (x - y) + linfNorm (y - z) := by
  simpa [sub_add_sub_cancel] using linfNorm_triangle (x - y) (y - z)

/-- Every coordinate magnitude `|x i|` is bounded above by `linfNorm x`. -/
theorem abs_apply_le_linfNorm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ linfNorm x := by
  simpa [linfNorm_apply, Real.norm_eq_abs] using norm_le_pi_norm x.ofLp i

/-- Characterization of upper bounds on `linfNorm x` in terms of coordinate bounds. -/
theorem linfNorm_le_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} (hc : 0 ≤ c) :
    linfNorm x ≤ c ↔ ∀ i : Fin n, |x i| ≤ c := by
  simpa [linfNorm_apply, Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg hc (x := x.ofLp))

/-- On `EuclideanSpace ℝ (Fin n)`, the `L^∞` norm is bounded above by the Euclidean `L²` norm. -/
theorem linfNorm_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : linfNorm x ≤ ‖x‖ := by
  rw [linfNorm_le_iff (norm_nonneg x)]
  exact fun i ↦ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-! ### Autonomous and Non-Autonomous ODE IVPs and Integral Formulations -/

/-- View an autonomous vector field `F : ℝ^n → ℝ^n` as `(x, t) ↦ F x`. -/
def toNonauto {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) := fun x _ ↦ F x
theorem toNonauto_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    toNonauto F = fun x _ ↦ F x := by rfl
@[simp, grind =] theorem toNonauto_apply {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (t : ℝ) : toNonauto F x t = F x := by rfl

/-- Swap state-first `(x, t) ↦ F x t` to time-first `(t, x) ↦ F x t` argument order. -/
def toTimeFirst {E : Type*} (F : E → ℝ → E) : ℝ → E → E := fun t x ↦ F x t
theorem toTimeFirst_def {E : Type*} (F : E → ℝ → E) : toTimeFirst F = fun t x ↦ F x t := by rfl
@[simp, grind =] theorem toTimeFirst_apply {E : Type*} (F : E → ℝ → E) (t : ℝ) (x : E) :
    toTimeFirst F t x = F x t := by rfl
@[grind =] theorem toTimeFirst_toNonauto {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    toTimeFirst (toNonauto F) = fun _ ↦ F := by rfl

section ODEIVP
variable {n : ℕ}

/-- Global classical solution of `x'(t) = F(x(t))` with `x(t₀) = x₀`. -/
def IsAutonomousIVPSolution (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  x t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt x (F (x t)) t
theorem isAutonomousIVPSolution_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsAutonomousIVPSolution F t₀ x₀ x = (x t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt x (F (x t)) t) := by rfl
@[simp, grind =] theorem isAutonomousIVPSolution_iff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsAutonomousIVPSolution F t₀ x₀ x ↔ x t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt x (F (x t)) t := by rfl

/-- Local classical solution of `x'(t) = F(x(t), t)` on `Set.uIcc t₀ (t₀ + Δ)` at `(t₀, x₀)`. -/
def IsNonautoIVPSolutionOn (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t₀ Δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  x t₀ = x₀ ∧ ∀ t ∈ Set.uIcc t₀ (t₀ + Δ), HasDerivWithinAt x (F (x t) t) (Set.uIcc t₀ (t₀ + Δ)) t
theorem isNonautoIVPSolutionOn_def (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t₀ Δ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsNonautoIVPSolutionOn F t₀ Δ x₀ x = (x t₀ = x₀ ∧ ∀ t ∈ Set.uIcc t₀ (t₀ + Δ),
      HasDerivWithinAt x (F (x t) t) (Set.uIcc t₀ (t₀ + Δ)) t) := by rfl
@[simp, grind =] theorem isNonautoIVPSolutionOn_iff
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {t₀ Δ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsNonautoIVPSolutionOn F t₀ Δ x₀ x ↔ x t₀ = x₀ ∧ ∀ t ∈ Set.uIcc t₀ (t₀ + Δ),
      HasDerivWithinAt x (F (x t) t) (Set.uIcc t₀ (t₀ + Δ)) t := by rfl

/-- Global classical solution of `x'(t) = F(x(t), t)` with `x(t₀) = x₀`. -/
def IsNonautoIVPSolution (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  x t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt x (F (x t) t) t
theorem isNonautoIVPSolution_def (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsNonautoIVPSolution F t₀ x₀ x = (x t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt x (F (x t) t) t) := by rfl
@[simp, grind =] theorem isNonautoIVPSolution_iff
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsNonautoIVPSolution F t₀ x₀ x ↔ x t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt x (F (x t) t) t := by rfl
@[grind =] theorem isNonautoIVPSolution_toNonauto_iff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsNonautoIVPSolution (toNonauto F) t₀ x₀ x ↔ IsAutonomousIVPSolution F t₀ x₀ x := by rfl

theorem IsAutonomousIVPSolution.continuous
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsAutonomousIVPSolution F t₀ x₀ x) : Continuous x :=
  continuous_iff_continuousAt.mpr fun t ↦ ((isAutonomousIVPSolution_iff.mp hx).2 t).continuousAt
theorem IsNonautoIVPSolution.continuous
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsNonautoIVPSolution F t₀ x₀ x) : Continuous x :=
  continuous_iff_continuousAt.mpr fun t ↦ ((isNonautoIVPSolution_iff.mp hx).2 t).continuousAt
theorem IsNonautoIVPSolution.isNonautoIVPSolutionOn
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsNonautoIVPSolution F t₀ x₀ x) (Δ : ℝ) : IsNonautoIVPSolutionOn F t₀ Δ x₀ x := by
  rcases isNonautoIVPSolution_iff.mp hx with ⟨h0, hd⟩
  exact isNonautoIVPSolutionOn_iff.mpr ⟨h0, fun t _ ↦ (hd t).hasDerivWithinAt⟩
theorem IsAutonomousIVPSolution.isNonautoIVPSolutionOn
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsAutonomousIVPSolution F t₀ x₀ x) (Δ : ℝ) :
    IsNonautoIVPSolutionOn (toNonauto F) t₀ Δ x₀ x :=
  (isNonautoIVPSolution_toNonauto_iff.mpr hx).isNonautoIVPSolutionOn Δ

/-- Integral formulation of a non-autonomous ODE solution on `Set.uIcc t₀ (t₀ + Δ)`. -/
theorem nonauto_ode_integral_eq_on
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {t₀ Δ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsNonautoIVPSolutionOn F t₀ Δ x₀ x)
    (hcont : ContinuousOn (fun t ↦ F (x t) t) (Set.uIcc t₀ (t₀ + Δ))) :
    x (t₀ + Δ) - x t₀ = ∫ t in t₀..(t₀ + Δ), F (x t) t := by
  rw [isNonautoIVPSolutionOn_iff] at hx
  have hx_c : ContinuousOn x (Set.uIcc t₀ (t₀ + Δ)) := fun t ht ↦ (hx.2 t ht).continuousWithinAt
  have hIoo {a b : ℝ} (hab : Set.uIcc t₀ (t₀ + Δ) = Set.Icc a b) :
      ∀ t ∈ Set.Ioo a b, HasDerivAt x (F (x t) t) t := fun t ht ↦
    (hx.2 t (hab.symm ▸ Set.Ioo_subset_Icc_self ht)).hasDerivAt
      (hab.symm ▸ Icc_mem_nhds ht.1 ht.2)
  rcases le_total t₀ (t₀ + Δ) with hle | hle
  · have hIcc := Set.uIcc_of_le hle
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle (hIcc ▸ hx_c) (hIoo hIcc)
      hcont.intervalIntegrable).symm
  · have hIcc := Set.uIcc_of_ge hle
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      (hIcc ▸ hx_c) (hIoo hIcc) hcont.intervalIntegrable.symm, neg_sub]

/-- Integral formulation of a global non-autonomous ODE solution. -/
theorem nonauto_ode_integral_eq
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsNonautoIVPSolution F t₀ x₀ x) (hcont : Continuous fun t ↦ F (x t) t) (Δ : ℝ) :
    x (t₀ + Δ) - x t₀ = ∫ t in t₀..(t₀ + Δ), F (x t) t :=
  nonauto_ode_integral_eq_on (hx.isNonautoIVPSolutionOn Δ) hcont.continuousOn

/-- Integral formulation of a global autonomous ODE solution. -/
theorem autonomous_ode_integral_eq
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hF : Continuous F) (hx : IsAutonomousIVPSolution F t₀ x₀ x) (Δ : ℝ) :
    x (t₀ + Δ) - x t₀ = ∫ t in t₀..(t₀ + Δ), F (x t) :=
  nonauto_ode_integral_eq (F := toNonauto F) (isNonautoIVPSolution_toNonauto_iff.mpr hx)
    (by simpa [Function.comp_def, toNonauto_apply] using hF.comp hx.continuous) Δ

/-- Time-shifted global Lipschitz flow solves the autonomous IVP starting at `(t₀, x₀)`. -/
theorem isAutonomousIVPSolution_flowOfLipschitz
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : NNReal}
    (hf : LipschitzWith K F) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsAutonomousIVPSolution F t₀ x₀ (fun t ↦ TauCeti.flowOfLipschitz F hf (t - t₀) x₀) := by
  rw [isAutonomousIVPSolution_iff]; refine ⟨by simp, fun t ↦ ?_⟩
  simpa [Function.comp_def] using (TauCeti.hasDerivAt_flowOfLipschitz hf x₀ (t - t₀)).scomp t
    ((hasDerivAt_id' t).sub_const t₀)

/-- Every global solution of a Lipschitz autonomous IVP agrees with the time-shifted flow. -/
theorem eq_shifted_flowOfLipschitz
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : NNReal}
    (hf : LipschitzWith K F) {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsAutonomousIVPSolution F t₀ x₀ x) (t : ℝ) :
    x t = TauCeti.flowOfLipschitz F hf (t - t₀) x₀ := by
  rw [isAutonomousIVPSolution_iff] at hx
  have hγ : ∀ s : ℝ, HasDerivAt (fun s ↦ x (s + t₀)) (F (x (s + t₀))) s := fun s ↦ by
    simpa [Function.comp_def] using (hx.2 (s + t₀)).scomp s ((hasDerivAt_id' s).add_const t₀)
  simpa [sub_add_cancel, hx.1] using TauCeti.eq_flowOfLipschitz hf hγ (t - t₀)

/-- Global existence and uniqueness (`∃!`) of solutions to a Lipschitz autonomous ODE IVP. -/
theorem existsUnique_isAutonomousIVPSolution
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : NNReal}
    (hf : LipschitzWith K F) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃! x : ℝ → EuclideanSpace ℝ (Fin n), IsAutonomousIVPSolution F t₀ x₀ x :=
  ⟨fun t ↦ TauCeti.flowOfLipschitz F hf (t - t₀) x₀,
    isAutonomousIVPSolution_flowOfLipschitz hf t₀ x₀,
    fun _ hx ↦ funext (eq_shifted_flowOfLipschitz hf hx)⟩

end ODEIVP

/-! ### One-Step ReLU Residual Neural Network (`ResNet`) -/

private lemma exists_lipschitzWith_affineEval {m k : ℕ} (L : NeuralNetwork.AffineLayer m k) :
    ∃ K : NNReal, LipschitzWith K L.eval := by
  let C : ℝ := ∑ i : Fin k, ∑ j : Fin m, |L.weight i j|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨C.toNNReal, lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ ?_⟩
  rw [Real.coe_toNNReal C hC]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).mpr fun i ↦ ?_
  have hsub : (L.eval x - L.eval y) i = ∑ j : Fin m, L.weight i j * (x j - y j) := by
    simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, ← mul_sub,
      ← Finset.sum_sub_distrib]
  rw [Real.norm_eq_abs, hsub]
  calc
    |∑ j : Fin m, L.weight i j * (x j - y j)|
      ≤ ∑ j : Fin m, |L.weight i j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin m, |L.weight i j| * |x j - y j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : Fin m, |L.weight i j| * ‖x - y‖ := Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) j)
        (abs_nonneg _)
    _ = (∑ j : Fin m, |L.weight i j|) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ C * ‖x - y‖ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i' : Fin k ↦ ∑ j : Fin m, |L.weight i' j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) (norm_nonneg _)

private lemma lipschitzWith_multidimAct_relu {d : ℕ} :
    LipschitzWith 1 (NeuralNetwork.multidimAct NeuralNetwork.relu (d := d)) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ ?_; rw [NNReal.coe_one, one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  exact (lipschitzWith_iff_norm_sub_le.mp NeuralNetwork.lipschitzWith_relu (x i) (y i)).trans
    (by simpa using norm_le_pi_norm (x - y) i)

private lemma exists_lipschitzWith_chain_realize {m k : ℕ} (c : NeuralNetwork.ANNChain m k) :
    ∃ K : NNReal, LipschitzWith K (c.realize NeuralNetwork.relu) := by
  induction c with
  | single L =>
      obtain ⟨K, hK⟩ := exists_lipschitzWith_affineEval L
      exact ⟨K, (by ext x i; simp :
        (NeuralNetwork.ANNChain.single L).realize NeuralNetwork.relu = L.eval) ▸ hK⟩
  | cons head tail ih =>
      obtain ⟨K₁, hK₁⟩ := exists_lipschitzWith_affineEval head; obtain ⟨K₂, hK₂⟩ := ih
      have hfn : (NeuralNetwork.ANNChain.cons head tail).realize NeuralNetwork.relu =
          (tail.realize NeuralNetwork.relu) ∘
            ((NeuralNetwork.multidimAct NeuralNetwork.relu) ∘ head.eval) := by ext x i; simp
      exact ⟨K₂ * (1 * K₁), hfn ▸ hK₂.comp (lipschitzWith_multidimAct_relu.comp hK₁)⟩

private lemma lipschitzWith_castVec {m k : ℕ} (h : m = k) :
    LipschitzWith 1 (NeuralNetwork.castVec h) := by subst h; exact LipschitzWith.id

private lemma lipschitzWith_ofLp {n : ℕ} :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ ?_; rw [NNReal.coe_one, one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i

private lemma lipschitzWith_toLp_two {n : ℕ} :
    LipschitzWith (Real.sqrt n).toNNReal
      (fun u : Fin n → ℝ ↦ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun u v ↦ ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg n)]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg _))
  rw [norm_sq_eq_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc
    ∑ i : Fin n, (u i - v i) ^ 2 ≤ ∑ _ : Fin n, ‖u - v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) i) 2
    _ = (n : ℝ) * ‖u - v‖ ^ 2 := by simp

private def zeroRectTail (w n : ℕ) : ℕ → NeuralNetwork.ANNChain w n
  | 0 => NeuralNetwork.ANNChain.single ⟨0, 0⟩
  | k + 1 => NeuralNetwork.ANNChain.cons ⟨0, 0⟩ (zeroRectTail w n k)
private lemma length_zeroRectTail (w n k : ℕ) : (zeroRectTail w n k).length = k + 1 := by
  induction k with | zero => rfl | succ k ih => simp [zeroRectTail, ih]
private lemma dims_zeroRectTail (w n k : ℕ) :
    (zeroRectTail w n k).dims = List.replicate (k + 1) w ++ [n] := by
  induction k with | zero => rfl | succ k ih => simp [zeroRectTail, List.replicate_succ, ih]
private lemma realize_zeroRectTail (w n k : ℕ) (x : Fin w → ℝ) :
    (zeroRectTail w n k).realize NeuralNetwork.relu x = 0 := by
  induction k generalizing x with
  | zero => ext i; simp [zeroRectTail]
  | succ k ih => simp [zeroRectTail, ih]

/-- Feedforward residual neural network on `EuclideanSpace ℝ (Fin n)` with ReLU hidden
activations, identity output activation, matching input/output dimension `n`, and at least one
hidden layer (at least three total layers counting input and output). -/
@[ext]
structure ResNet (n : ℕ) where
  /-- Underlying feedforward artificial neural network parameterizing the residual map. -/
  core : NeuralNetwork.ANN
  /-- Input layer dimension equals the ODE state dimension `n`. -/
  inDim_eq : core.inDim = n
  /-- Output layer dimension equals the ODE state dimension `n`. -/
  outDim_eq : core.outDim = n
  /-- At least one hidden layer is present (`M ≥ 3` total layers). -/
  one_le_hiddenLength : 1 ≤ core.hiddenLength

namespace ResNet

/-- Every `ResNet n` has at least two affine transformations (`2 ≤ core.length`). -/
theorem two_le_length {n : ℕ} (Θ : ResNet n) : 2 ≤ Θ.core.length := by
  have h := Θ.one_le_hiddenLength; rw [NeuralNetwork.ANN.hiddenLength_def] at h; omega

/-- Every `ResNet n` has at least three layers `M = core.dims.length ≥ 3`. -/
theorem three_le_layerCount {n : ℕ} (Θ : ResNet n) : 3 ≤ Θ.core.dims.length := by
  rw [NeuralNetwork.ANN.length_dims]; have h := Θ.two_le_length; omega

/-- Rectangular hidden-layer architecture with `numHidden` layers of `neuronsPerLayer` neurons. -/
def HasRectArch {n : ℕ} (Θ : ResNet n) (numHidden neuronsPerLayer : ℕ) : Prop :=
  Θ.core.hiddenDim = List.replicate numHidden neuronsPerLayer
theorem hasRectArch_def {n : ℕ} (Θ : ResNet n) (numHidden neuronsPerLayer : ℕ) :
    Θ.HasRectArch numHidden neuronsPerLayer =
      (Θ.core.hiddenDim = List.replicate numHidden neuronsPerLayer) := by rfl
@[simp, grind =] theorem hasRectArch_iff {n : ℕ} {Θ : ResNet n} {numHidden neuronsPerLayer : ℕ} :
    Θ.HasRectArch numHidden neuronsPerLayer ↔
      Θ.core.hiddenDim = List.replicate numHidden neuronsPerLayer := by rfl

/-- Canonical zero-parameterized rectangular `ResNet n` with `numHidden ≥ 1` hidden layers. -/
def zeroRect (n numHidden neuronsPerLayer : ℕ) (hL : 1 ≤ numHidden) : ResNet n where
  core := NeuralNetwork.ANN.mk n n
    (NeuralNetwork.ANNChain.cons ⟨0, 0⟩ (zeroRectTail neuronsPerLayer n (numHidden - 1)))
  inDim_eq := rfl
  outDim_eq := rfl
  one_le_hiddenLength := by simp [length_zeroRectTail, Nat.sub_add_cancel hL, hL]
theorem hasRectArch_zeroRect (n numHidden neuronsPerLayer : ℕ) (hL : 1 ≤ numHidden) :
    (zeroRect n numHidden neuronsPerLayer hL).HasRectArch numHidden neuronsPerLayer := by
  simp [hasRectArch_iff, zeroRect, dims_zeroRectTail,
    List.dropLast_append_of_ne_nil (List.cons_ne_nil n []), Nat.sub_add_cancel hL]

/-- Residual network branch `pIn ↦ N(pIn; Θ)` realized under `NeuralNetwork.relu`. -/
noncomputable def evalResidual {n : ℕ} (Θ : ResNet n) (pIn : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  Θ.core.realizeEuclidVec NeuralNetwork.relu Θ.inDim_eq Θ.outDim_eq pIn
theorem evalResidual_def {n : ℕ} (Θ : ResNet n) : Θ.evalResidual =
    fun pIn ↦ Θ.core.realizeEuclidVec NeuralNetwork.relu Θ.inDim_eq Θ.outDim_eq pIn := by rfl
@[simp, grind =] theorem evalResidual_apply {n : ℕ} (Θ : ResNet n)
    (pIn : EuclideanSpace ℝ (Fin n)) : Θ.evalResidual pIn =
      Θ.core.realizeEuclidVec NeuralNetwork.relu Θ.inDim_eq Θ.outDim_eq pIn := by rfl
@[grind =] theorem evalResidual_zeroRect (n numHidden neuronsPerLayer : ℕ) (hL : 1 ≤ numHidden)
    (pIn : EuclideanSpace ℝ (Fin n)) :
    (zeroRect n numHidden neuronsPerLayer hL).evalResidual pIn = 0 := by
  ext i; simp [evalResidual_apply, zeroRect, NeuralNetwork.ANN.realizeEuclidVec_apply,
    realize_zeroRectTail]

/-- One-step residual neural network map `pOut = pIn + N(pIn; Θ)`. -/
noncomputable def step {n : ℕ} (Θ : ResNet n) (pIn : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := pIn + Θ.evalResidual pIn
theorem step_def {n : ℕ} (Θ : ResNet n) : Θ.step = fun pIn ↦ pIn + Θ.evalResidual pIn := by rfl
@[simp, grind =] theorem step_apply {n : ℕ} (Θ : ResNet n) (pIn : EuclideanSpace ℝ (Fin n)) :
    Θ.step pIn = pIn + Θ.evalResidual pIn := by rfl
@[grind =] theorem step_zeroRect (n numHidden neuronsPerLayer : ℕ) (hL : 1 ≤ numHidden)
    (pIn : EuclideanSpace ℝ (Fin n)) :
    (zeroRect n numHidden neuronsPerLayer hL).step pIn = pIn := by
  rw [step_apply, evalResidual_zeroRect, add_zero]

/-- Continuity of the residual branch `Θ.evalResidual` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_evalResidual {n : ℕ} (Θ : ResNet n) : Continuous Θ.evalResidual := by
  rw [evalResidual_def]
  exact Θ.core.continuous_realizeEuclidVec NeuralNetwork.continuous_relu Θ.inDim_eq Θ.outDim_eq
/-- Continuity of the one-step ResNet operator `Θ.step` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_step {n : ℕ} (Θ : ResNet n) : Continuous Θ.step := by
  rw [step_def]; exact continuous_id.add Θ.continuous_evalResidual

/-- Global Lipschitz continuity of the ReLU residual branch `Θ.evalResidual`. -/
theorem exists_lipschitzWith_evalResidual {n : ℕ} (Θ : ResNet n) :
    ∃ K : NNReal, LipschitzWith K Θ.evalResidual := by
  obtain ⟨Kc, hKc⟩ := exists_lipschitzWith_chain_realize Θ.core.chain
  have hcore : LipschitzWith Kc (Θ.core.realize NeuralNetwork.relu) := hKc
  have hfn1 : Θ.core.realizeAt NeuralNetwork.relu Θ.inDim_eq Θ.outDim_eq =
      (NeuralNetwork.castVec Θ.outDim_eq.symm) ∘
        ((Θ.core.realize NeuralNetwork.relu) ∘ (NeuralNetwork.castVec Θ.inDim_eq)) := by
    ext x i; simp
  have hrealize := hfn1 ▸ (lipschitzWith_castVec Θ.outDim_eq.symm).comp
    (hcore.comp (lipschitzWith_castVec Θ.inDim_eq))
  have hfn2 : Θ.evalResidual =
      (fun u : Fin n → ℝ ↦ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))) ∘
        ((Θ.core.realizeAt NeuralNetwork.relu Θ.inDim_eq Θ.outDim_eq) ∘
          (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp)) := by
    ext x i; simp [evalResidual_apply, NeuralNetwork.ANN.realizeEuclidVec_apply]
  exact ⟨_, hfn2 ▸ lipschitzWith_toLp_two.comp (hrealize.comp lipschitzWith_ofLp)⟩
/-- Global Lipschitz continuity of the one-step ResNet solver map `Θ.step`. -/
theorem exists_lipschitzWith_step {n : ℕ} (Θ : ResNet n) :
    ∃ K : NNReal, LipschitzWith K Θ.step := by
  obtain ⟨K, hK⟩ := Θ.exists_lipschitzWith_evalResidual
  rw [step_def]; exact ⟨1 + K, LipschitzWith.id.add hK⟩

/-- Discrete multi-step trajectory `p^{k+1} = p^k + N(p^k; Θ)` generated from `p^0 = x₀`. -/
noncomputable def trajectory {n : ℕ} (Θ : ResNet n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => Θ.step (Θ.trajectory x₀ k)
theorem trajectory_def {n : ℕ} (Θ : ResNet n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Θ.trajectory x₀ = fun k ↦ Nat.rec x₀ (fun _ p ↦ Θ.step p) k := by
  funext k; induction k with | zero => rfl | succ k ih => simp [trajectory, ih]
@[simp, grind =] theorem trajectory_zero {n : ℕ} (Θ : ResNet n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Θ.trajectory x₀ 0 = x₀ := by rfl
@[simp, grind =] theorem trajectory_succ {n : ℕ} (Θ : ResNet n) (x₀ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) : Θ.trajectory x₀ (k + 1) = Θ.step (Θ.trajectory x₀ k) := by rfl
/-- The `k`-th trajectory state equals the `k`-fold iterate `Θ.step^[k] x₀`. -/
theorem trajectory_eq_iterate {n : ℕ} (Θ : ResNet n) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Θ.trajectory x₀ k = Θ.step^[k] x₀ := by
  induction k with
  | zero => rw [trajectory_zero]; rfl
  | succ k ih => rw [trajectory_succ, ih, Function.iterate_succ_apply']

/-- Per-pair squared Euclidean training loss `‖Θ.step y₁ - y₂‖²`. -/
noncomputable def pairSqLoss {n : ℕ} (Θ : ResNet n) (y₁ y₂ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖Θ.step y₁ - y₂‖ ^ 2
theorem pairSqLoss_def {n : ℕ} (Θ : ResNet n) :
    Θ.pairSqLoss = fun y₁ y₂ ↦ ‖Θ.step y₁ - y₂‖ ^ 2 := by rfl
@[simp, grind =] theorem pairSqLoss_apply {n : ℕ} (Θ : ResNet n)
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) : Θ.pairSqLoss y₁ y₂ = ‖Θ.step y₁ - y₂‖ ^ 2 := by rfl
theorem pairSqLoss_nonneg {n : ℕ} (Θ : ResNet n) (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ Θ.pairSqLoss y₁ y₂ := by rw [pairSqLoss_apply]; exact sq_nonneg _
/-- Dataset mean squared training loss `J⁻¹ * ∑ j, ‖Θ.step (y₁ j) - y₂ j‖²`. -/
noncomputable def meanSqLoss {n J : ℕ} (Θ : ResNet n)
    (y₁ y₂ : Fin J → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (J : ℝ)⁻¹ * ∑ j : Fin J, Θ.pairSqLoss (y₁ j) (y₂ j)
theorem meanSqLoss_def {n J : ℕ} (Θ : ResNet n) : Θ.meanSqLoss (J := J) =
    fun y₁ y₂ ↦ (J : ℝ)⁻¹ * ∑ j : Fin J, Θ.pairSqLoss (y₁ j) (y₂ j) := by rfl
@[simp, grind =] theorem meanSqLoss_apply {n J : ℕ} (Θ : ResNet n)
    (y₁ y₂ : Fin J → EuclideanSpace ℝ (Fin n)) :
    Θ.meanSqLoss y₁ y₂ = (J : ℝ)⁻¹ * ∑ j : Fin J, Θ.pairSqLoss (y₁ j) (y₂ j) := by rfl
theorem meanSqLoss_nonneg {n J : ℕ} (Θ : ResNet n)
    (y₁ y₂ : Fin J → EuclideanSpace ℝ (Fin n)) : 0 ≤ Θ.meanSqLoss y₁ y₂ := by
  rw [meanSqLoss_apply]; exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg J))
    (Finset.sum_nonneg fun j _ ↦ Θ.pairSqLoss_nonneg (y₁ j) (y₂ j))

end ResNet

/-! ### Explicit One-Step Targets, Local Truncation Error, and Euler / RK2 / RK4 Schemes -/

section OneStepSchemes
variable {n : ℕ}

section GeneralOneStep
variable (Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
/-- General explicit one-step training target `y₂ = y₁ + Δ • Φ(t₀, y₁, Δ)`. -/
def oneStepTarget (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  y₁ + Δ • Φ t₀ y₁ Δ
theorem oneStepTarget_def (t₀ Δ : ℝ) :
    oneStepTarget Φ t₀ Δ = fun y₁ ↦ y₁ + Δ • Φ t₀ y₁ Δ := by rfl
@[simp, grind =] theorem oneStepTarget_apply (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    oneStepTarget Φ t₀ Δ y₁ = y₁ + Δ • Φ t₀ y₁ Δ := by rfl
/-- Local truncation error vector `τ(Δ) = Δ⁻¹ • (x(t₀ + Δ) - x(t₀)) - Φ(t₀, x(t₀), Δ)`. -/
noncomputable def localTruncationError (x : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ Δ : ℝ) :
    EuclideanSpace ℝ (Fin n) := Δ⁻¹ • (x (t₀ + Δ) - x t₀) - Φ t₀ (x t₀) Δ
theorem localTruncationError_def (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    localTruncationError Φ x = fun t₀ Δ ↦ Δ⁻¹ • (x (t₀ + Δ) - x t₀) - Φ t₀ (x t₀) Δ := by rfl
@[simp, grind =] theorem localTruncationError_apply
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ Δ : ℝ) :
    localTruncationError Φ x t₀ Δ = Δ⁻¹ • (x (t₀ + Δ) - x t₀) - Φ t₀ (x t₀) Δ := by rfl
/-- Exact decomposition `x(t₀ + Δ) = x(t₀) + Δ • Φ(t₀, x(t₀), Δ) + Δ • τ(Δ)` for `Δ ≠ 0`. -/
theorem exact_eq_oneStep_add_localTruncationError (x : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
    {Δ : ℝ} (hΔ : Δ ≠ 0) :
    x (t₀ + Δ) = x t₀ + Δ • Φ t₀ (x t₀) Δ + Δ • localTruncationError Φ x t₀ Δ := by
  rw [localTruncationError_apply, smul_sub, smul_smul, mul_inv_cancel₀ hΔ, one_smul]; abel
/-- Difference between the one-step target at `x(t₀)` and `x(t₀ + Δ)` equals `-Δ • τ(Δ)`. -/
theorem oneStepTarget_sub_exact_eq_neg_smul_localTruncationError
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    oneStepTarget Φ t₀ Δ (x t₀) - x (t₀ + Δ) = -(Δ • localTruncationError Φ x t₀ Δ) := by
  rw [exact_eq_oneStep_add_localTruncationError Φ x t₀ hΔ, oneStepTarget_apply]; abel
end GeneralOneStep

section NonautoSchemes
variable (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
/-- Forward Euler increment function `(t₀, y₁, Δ) ↦ F(y₁, t₀)`. -/
def forwardEulerIncrement (t₀ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) (_Δ : ℝ) :
    EuclideanSpace ℝ (Fin n) := F y₁ t₀
theorem forwardEulerIncrement_def : forwardEulerIncrement F = fun t₀ y₁ _Δ ↦ F y₁ t₀ := by rfl
@[simp, grind =] theorem forwardEulerIncrement_apply (t₀ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n))
    (Δ : ℝ) : forwardEulerIncrement F t₀ y₁ Δ = F y₁ t₀ := by rfl
/-- First-order Forward Euler training target `y₂ = y₁ + Δ • F(y₁, t₀)`. -/
def forwardEulerTarget (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  y₁ + Δ • F y₁ t₀
theorem forwardEulerTarget_def (t₀ Δ : ℝ) :
    forwardEulerTarget F t₀ Δ = fun y₁ ↦ y₁ + Δ • F y₁ t₀ := by rfl
@[simp, grind =] theorem forwardEulerTarget_apply (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    forwardEulerTarget F t₀ Δ y₁ = y₁ + Δ • F y₁ t₀ := by rfl
theorem forwardEulerTarget_eq_oneStepTarget (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    forwardEulerTarget F t₀ Δ y₁ = oneStepTarget (forwardEulerIncrement F) t₀ Δ y₁ := by rfl
/-- `forwardEulerTarget` coincides with `forwardEulerTableau.explicitStepNonauto`. -/
theorem forwardEulerTarget_eq_explicitStepNonauto (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    forwardEulerTarget F t₀ Δ y₁ =
      forwardEulerTableau.explicitStepNonauto (toTimeFirst F) t₀ Δ y₁ := by
  rw [ButcherTableau.explicitStepNonauto_eq_add_smul, Fin.sum_univ_one]
  simp [forwardEulerTarget_apply, ButcherTableau.explicitStagesNonauto_zero]

/-- First stage slope `k₁ = F(y₁, t₀)` of the second-order Runge–Kutta (`RK2` / Heun) method. -/
def rk2Stage1 (t₀ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := F y₁ t₀
theorem rk2Stage1_def : rk2Stage1 F = fun t₀ y₁ ↦ F y₁ t₀ := by rfl
@[simp, grind =] theorem rk2Stage1_apply (t₀ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk2Stage1 F t₀ y₁ = F y₁ t₀ := by rfl
/-- Second stage slope `k₂ = F(y₁ + Δ • k₁, t₀ + Δ)` of the `RK2` method. -/
def rk2Stage2 (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  F (y₁ + Δ • rk2Stage1 F t₀ y₁) (t₀ + Δ)
theorem rk2Stage2_def (t₀ Δ : ℝ) :
    rk2Stage2 F t₀ Δ = fun y₁ ↦ F (y₁ + Δ • rk2Stage1 F t₀ y₁) (t₀ + Δ) := by rfl
@[simp, grind =] theorem rk2Stage2_apply (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk2Stage2 F t₀ Δ y₁ = F (y₁ + Δ • rk2Stage1 F t₀ y₁) (t₀ + Δ) := by rfl
/-- Weighted increment `(1 / 2) • k₁ + (1 / 2) • k₂` of the `RK2` method. -/
noncomputable def rk2Increment (t₀ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / 2 : ℝ) • rk2Stage1 F t₀ y₁ + (1 / 2 : ℝ) • rk2Stage2 F t₀ Δ y₁
theorem rk2Increment_def : rk2Increment F =
    fun t₀ y₁ Δ ↦ (1 / 2 : ℝ) • rk2Stage1 F t₀ y₁ + (1 / 2 : ℝ) • rk2Stage2 F t₀ Δ y₁ := by rfl
@[simp, grind =] theorem rk2Increment_apply (t₀ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    rk2Increment F t₀ y₁ Δ =
      (1 / 2 : ℝ) • rk2Stage1 F t₀ y₁ + (1 / 2 : ℝ) • rk2Stage2 F t₀ Δ y₁ := by rfl
/-- Second-order Runge–Kutta (`RK2`) training target `y₂ = y₁ + Δ • ((1/2) k₁ + (1/2) k₂)`. -/
noncomputable def rk2Target (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := y₁ + Δ • rk2Increment F t₀ y₁ Δ
theorem rk2Target_def (t₀ Δ : ℝ) :
    rk2Target F t₀ Δ = fun y₁ ↦ y₁ + Δ • rk2Increment F t₀ y₁ Δ := by rfl
@[simp, grind =] theorem rk2Target_apply (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk2Target F t₀ Δ y₁ = y₁ + Δ • rk2Increment F t₀ y₁ Δ := by rfl
theorem rk2Target_eq_oneStepTarget (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk2Target F t₀ Δ y₁ = oneStepTarget (rk2Increment F) t₀ Δ y₁ := by rfl
theorem rk2Target_eq_div_two (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk2Target F t₀ Δ y₁ = y₁ + (Δ / 2 : ℝ) • (rk2Stage1 F t₀ y₁ + rk2Stage2 F t₀ Δ y₁) := by
  have hhalf : Δ * (1 / 2 : ℝ) = Δ / 2 := by ring
  rw [rk2Target_apply, rk2Increment_apply, smul_add, smul_add, smul_smul, smul_smul, hhalf]
/-- `rk2Target` coincides with the non-autonomous explicit Butcher step of `heunTableau`. -/
theorem rk2Target_eq_explicitStepNonauto (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk2Target F t₀ Δ y₁ = heunTableau.explicitStepNonauto (toTimeFirst F) t₀ Δ y₁ := by
  have hstage1 : heunTableau.explicitStagesNonauto (toTimeFirst F) t₀ Δ y₁ 1 =
      y₁ + Δ • F y₁ t₀ := by
    rw [ButcherTableau.explicitStagesNonauto_apply, Fin.sum_univ_two]
    simp [ButcherTableau.explicitStagesNonauto_zero, heunTableau_matrix_one_zero,
      heunTableau_nodes_zero]
  rw [ButcherTableau.explicitStepNonauto_eq_add_smul, Fin.sum_univ_two, hstage1]
  simp [ButcherTableau.explicitStagesNonauto_zero, heunTableau_weights_apply,
    heunTableau_nodes_zero, heunTableau_nodes_one, rk2Target_apply, rk2Increment_apply]

/-- First stage slope `k₁ = F(y₁, t₀)` of Kutta's `3/8`-rule `RK4` method. -/
def rk4Stage1 (t₀ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := F y₁ t₀
theorem rk4Stage1_def : rk4Stage1 F = fun t₀ y₁ ↦ F y₁ t₀ := by rfl
@[simp, grind =] theorem rk4Stage1_apply (t₀ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk4Stage1 F t₀ y₁ = F y₁ t₀ := by rfl
/-- Second stage slope `k₂ = F(y₁ + (Δ / 3) • k₁, t₀ + Δ / 3)` of the `3/8`-rule `RK4` method. -/
noncomputable def rk4Stage2 (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := F (y₁ + (Δ / 3) • rk4Stage1 F t₀ y₁) (t₀ + Δ / 3)
theorem rk4Stage2_def (t₀ Δ : ℝ) :
    rk4Stage2 F t₀ Δ = fun y₁ ↦ F (y₁ + (Δ / 3) • rk4Stage1 F t₀ y₁) (t₀ + Δ / 3) := by rfl
@[simp, grind =] theorem rk4Stage2_apply (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk4Stage2 F t₀ Δ y₁ = F (y₁ + (Δ / 3) • rk4Stage1 F t₀ y₁) (t₀ + Δ / 3) := by rfl
/-- Third stage slope `k₃ = F(y₁ - (Δ / 3) • k₁ + Δ • k₂, t₀ + 2 * Δ / 3)` of `3/8`-rule `RK4`. -/
noncomputable def rk4Stage3 (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  F (y₁ - (Δ / 3) • rk4Stage1 F t₀ y₁ + Δ • rk4Stage2 F t₀ Δ y₁) (t₀ + 2 * Δ / 3)
theorem rk4Stage3_def (t₀ Δ : ℝ) : rk4Stage3 F t₀ Δ = fun y₁ ↦
    F (y₁ - (Δ / 3) • rk4Stage1 F t₀ y₁ + Δ • rk4Stage2 F t₀ Δ y₁) (t₀ + 2 * Δ / 3) := by rfl
@[simp, grind =] theorem rk4Stage3_apply (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk4Stage3 F t₀ Δ y₁ =
      F (y₁ - (Δ / 3) • rk4Stage1 F t₀ y₁ + Δ • rk4Stage2 F t₀ Δ y₁) (t₀ + 2 * Δ / 3) := by rfl
/-- Fourth stage slope `k₄ = F(y₁ + Δ • k₁ - Δ • k₂ + Δ • k₃, t₀ + Δ)` of `3/8`-rule `RK4`. -/
noncomputable def rk4Stage4 (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  F (y₁ + Δ • rk4Stage1 F t₀ y₁ - Δ • rk4Stage2 F t₀ Δ y₁ + Δ • rk4Stage3 F t₀ Δ y₁) (t₀ + Δ)
theorem rk4Stage4_def (t₀ Δ : ℝ) : rk4Stage4 F t₀ Δ = fun y₁ ↦ F (y₁ + Δ • rk4Stage1 F t₀ y₁ -
    Δ • rk4Stage2 F t₀ Δ y₁ + Δ • rk4Stage3 F t₀ Δ y₁) (t₀ + Δ) := by rfl
@[simp, grind =] theorem rk4Stage4_apply (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk4Stage4 F t₀ Δ y₁ = F (y₁ + Δ • rk4Stage1 F t₀ y₁ - Δ • rk4Stage2 F t₀ Δ y₁ +
      Δ • rk4Stage3 F t₀ Δ y₁) (t₀ + Δ) := by rfl
/-- Weighted increment `(1 / 8) • (k₁ + 3 • k₂ + 3 • k₃ + k₄)` of Kutta's `3/8`-rule `RK4`. -/
noncomputable def rk4Increment (t₀ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    EuclideanSpace ℝ (Fin n) := (1 / 8 : ℝ) • (rk4Stage1 F t₀ y₁ + (3 : ℝ) • rk4Stage2 F t₀ Δ y₁ +
      (3 : ℝ) • rk4Stage3 F t₀ Δ y₁ + rk4Stage4 F t₀ Δ y₁)
theorem rk4Increment_def : rk4Increment F = fun t₀ y₁ Δ ↦ (1 / 8 : ℝ) • (rk4Stage1 F t₀ y₁ +
    (3 : ℝ) • rk4Stage2 F t₀ Δ y₁ + (3 : ℝ) • rk4Stage3 F t₀ Δ y₁ + rk4Stage4 F t₀ Δ y₁) := by rfl
@[simp, grind =] theorem rk4Increment_apply (t₀ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    rk4Increment F t₀ y₁ Δ = (1 / 8 : ℝ) • (rk4Stage1 F t₀ y₁ + (3 : ℝ) • rk4Stage2 F t₀ Δ y₁ +
      (3 : ℝ) • rk4Stage3 F t₀ Δ y₁ + rk4Stage4 F t₀ Δ y₁) := by rfl
/-- Fourth-order `3/8`-rule Runge–Kutta (`RK4`) training target. -/
noncomputable def rk4Target (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := y₁ + Δ • rk4Increment F t₀ y₁ Δ
theorem rk4Target_def (t₀ Δ : ℝ) :
    rk4Target F t₀ Δ = fun y₁ ↦ y₁ + Δ • rk4Increment F t₀ y₁ Δ := by rfl
@[simp, grind =] theorem rk4Target_apply (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk4Target F t₀ Δ y₁ = y₁ + Δ • rk4Increment F t₀ y₁ Δ := by rfl
theorem rk4Target_eq_oneStepTarget (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk4Target F t₀ Δ y₁ = oneStepTarget (rk4Increment F) t₀ Δ y₁ := by rfl
theorem rk4Target_eq_div_eight (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk4Target F t₀ Δ y₁ = y₁ + (Δ / 8 : ℝ) • (rk4Stage1 F t₀ y₁ + (3 : ℝ) • rk4Stage2 F t₀ Δ y₁ +
      (3 : ℝ) • rk4Stage3 F t₀ Δ y₁ + rk4Stage4 F t₀ Δ y₁) := by
  have h8 : Δ * (1 / 8 : ℝ) = Δ / 8 := by ring
  rw [rk4Target_apply, rk4Increment_apply, smul_smul, h8]
end NonautoSchemes

/-- On an autonomous field `toNonauto F`, `forwardEulerTarget` equals `forwardEulerStep`. -/
theorem forwardEulerTarget_toNonauto_eq_forwardEulerStep
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t₀ Δ : ℝ)
    (y₁ : EuclideanSpace ℝ (Fin n)) :
    forwardEulerTarget (toNonauto F) t₀ Δ y₁ = forwardEulerStep F Δ y₁ := by
  simp [forwardEulerTarget_apply, forwardEulerStep_apply]
/-- On an autonomous vector field `toNonauto F`, `rk2Target` reduces to `heunStep F Δ y₁`. -/
theorem rk2Target_toNonauto_eq_heunStep
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t₀ Δ : ℝ)
    (y₁ : EuclideanSpace ℝ (Fin n)) : rk2Target (toNonauto F) t₀ Δ y₁ = heunStep F Δ y₁ := by
  rw [rk2Target_eq_explicitStepNonauto, toTimeFirst_toNonauto,
    ButcherTableau.explicitStepNonauto_const, heunTableau_explicitStep_eq_heunStep]
end OneStepSchemes

/-! ### Architecture and Target Study Evaluation Metrics -/

/-- Worst-case coordinatewise supremum (`Max(L_∞)`) error across `J ≥ 1` evaluation pairs. -/
noncomputable def maxLinfError {n J : ℕ} [NeZero J] (Θ : ResNet n)
    (z₁ z₂ : Fin J → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin J ↦ linfNorm (Θ.step (z₁ i) - z₂ i)
theorem maxLinfError_def {n J : ℕ} [NeZero J] (Θ : ResNet n) :
    maxLinfError (J := J) Θ = fun z₁ z₂ ↦ Finset.univ.sup' Finset.univ_nonempty
      fun i : Fin J ↦ linfNorm (Θ.step (z₁ i) - z₂ i) := by rfl
@[simp, grind =] theorem maxLinfError_apply {n J : ℕ} [NeZero J] (Θ : ResNet n)
    (z₁ z₂ : Fin J → EuclideanSpace ℝ (Fin n)) : maxLinfError Θ z₁ z₂ =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ linfNorm (Θ.step (z₁ i) - z₂ i) := by rfl
theorem linfNorm_step_sub_le_maxLinfError {n J : ℕ} [NeZero J] (Θ : ResNet n)
    (z₁ z₂ : Fin J → EuclideanSpace ℝ (Fin n)) (i : Fin J) :
    linfNorm (Θ.step (z₁ i) - z₂ i) ≤ maxLinfError Θ z₁ z₂ := by
  rw [maxLinfError_apply]
  exact Finset.le_sup' (fun j : Fin J ↦ linfNorm (Θ.step (z₁ j) - z₂ j)) (Finset.mem_univ i)
theorem maxLinfError_nonneg {n J : ℕ} [NeZero J] (Θ : ResNet n)
    (z₁ z₂ : Fin J → EuclideanSpace ℝ (Fin n)) : 0 ≤ maxLinfError Θ z₁ z₂ :=
  (linfNorm_nonneg _).trans (linfNorm_step_sub_le_maxLinfError Θ z₁ z₂ 0)
theorem maxLinfError_le_iff {n J : ℕ} [NeZero J] (Θ : ResNet n)
    (z₁ z₂ : Fin J → EuclideanSpace ℝ (Fin n)) {c : ℝ} :
    maxLinfError Θ z₁ z₂ ≤ c ↔ ∀ i : Fin J, linfNorm (Θ.step (z₁ i) - z₂ i) ≤ c := by
  simp [maxLinfError_apply]

/-- Average Euclidean (`Mean(L_2)`) error of `Θ.step` across `J` evaluation pairs. -/
noncomputable def meanL2Error {n J : ℕ} (Θ : ResNet n)
    (z₁ z₂ : Fin J → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (J : ℝ)⁻¹ * ∑ i : Fin J, ‖Θ.step (z₁ i) - z₂ i‖
theorem meanL2Error_def {n J : ℕ} (Θ : ResNet n) :
    meanL2Error (J := J) Θ = fun z₁ z₂ ↦ (J : ℝ)⁻¹ * ∑ i : Fin J, ‖Θ.step (z₁ i) - z₂ i‖ := by rfl
@[simp, grind =] theorem meanL2Error_apply {n J : ℕ} (Θ : ResNet n)
    (z₁ z₂ : Fin J → EuclideanSpace ℝ (Fin n)) :
    meanL2Error Θ z₁ z₂ = (J : ℝ)⁻¹ * ∑ i : Fin J, ‖Θ.step (z₁ i) - z₂ i‖ := by rfl
theorem meanL2Error_nonneg {n J : ℕ} (Θ : ResNet n)
    (z₁ z₂ : Fin J → EuclideanSpace ℝ (Fin n)) : 0 ≤ meanL2Error Θ z₁ z₂ := by
  rw [meanL2Error_apply]; exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg J))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Average Euclidean (`Target Mean(L_2)`) error between `y₂` and reference states `z₂`. -/
noncomputable def targetMeanL2Error {n J : ℕ}
    (y₂ z₂ : Fin J → EuclideanSpace ℝ (Fin n)) : ℝ := (J : ℝ)⁻¹ * ∑ i : Fin J, ‖y₂ i - z₂ i‖
theorem targetMeanL2Error_def {n J : ℕ} : targetMeanL2Error (n := n) (J := J) =
    fun y₂ z₂ ↦ (J : ℝ)⁻¹ * ∑ i : Fin J, ‖y₂ i - z₂ i‖ := by rfl
@[simp, grind =] theorem targetMeanL2Error_apply {n J : ℕ}
    (y₂ z₂ : Fin J → EuclideanSpace ℝ (Fin n)) :
    targetMeanL2Error y₂ z₂ = (J : ℝ)⁻¹ * ∑ i : Fin J, ‖y₂ i - z₂ i‖ := by rfl
theorem targetMeanL2Error_nonneg {n J : ℕ} (y₂ z₂ : Fin J → EuclideanSpace ℝ (Fin n)) :
    0 ≤ targetMeanL2Error y₂ z₂ := by
  rw [targetMeanL2Error_apply]; exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg J))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
theorem targetMeanL2Error_self {n J : ℕ} (z₂ : Fin J → EuclideanSpace ℝ (Fin n)) :
    targetMeanL2Error z₂ z₂ = 0 := by simp [targetMeanL2Error_apply]
theorem targetMeanL2Error_comm {n J : ℕ} (y₂ z₂ : Fin J → EuclideanSpace ℝ (Fin n)) :
    targetMeanL2Error y₂ z₂ = targetMeanL2Error z₂ y₂ := by
  simp only [targetMeanL2Error_apply, norm_sub_rev]

end Papers.arxiv_2101_03583
