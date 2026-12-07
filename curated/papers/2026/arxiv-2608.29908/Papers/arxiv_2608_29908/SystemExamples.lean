module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negin Musavi, Ziyao Guo, Geir E. Dullerud,
   Yingying Li, "Finite Sample Identification of Analytic Nonlinear Systems", arXiv:2608.29908
   (v1), https://arxiv.org/abs/2608.29908. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_29908.AnalyticBMSB
public import Papers.arxiv_2608_29908.ProblemFormulation

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Covariance

/-!
# Pendulum Example, Uniform Disturbances, and Joint Non-Vacuity

This module formalizes the discrete-time pendulum linearly parameterized nonlinear (LPN) system,
its globally stabilizing real-analytic proportional-derivative (PD) controller, an explicit
infinite-horizon i.i.d. $\mathrm{Uniform}([-1, 1])$ process and exploration disturbance model, and
a joint non-vacuity verification of all standing assumptions and the open-loop BMSB theorem from
Negin Musavi, Ziyao Guo, Geir E. Dullerud, and Yingying Li, *Finite Sample Identification of
Analytic Nonlinear Systems* (`arXiv:2608.29908v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.29908».pendulumFeatures`,
  `Papers.«arxiv-2608.29908».linearIndependent_pendulumFeatures`,
  `Papers.«arxiv-2608.29908».hasRealAnalyticFeatures_pendulumFeatures`,
  `Papers.«arxiv-2608.29908».pendulumLPNSystem`,
  `Papers.«arxiv-2608.29908».pendulumPDPolicy`,
  `Papers.«arxiv-2608.29908».isStabilizingAnalyticPolicy_pendulumPDPolicy`: discrete-time pendulum
  LPN formulation, real-analytic linearly independent features, coordinate step equations, and a
  globally stabilizing real-analytic proportional-derivative controller.
* `Papers.«arxiv-2608.29908».uniformIntervalMeasure`,
  `Papers.«arxiv-2608.29908».uniformBoxMeasure`,
  `Papers.«arxiv-2608.29908».uniformNoiseMeasure`,
  `Papers.«arxiv-2608.29908».satisfiesNoiseAssumptions_uniformNoise`,
  `Papers.«arxiv-2608.29908».pendulum_joint_satisfies_all_assumptions`: canonical infinite-horizon
  i.i.d. $\mathrm{Uniform}([-1, 1])$ process and exploration noise model and joint satisfaction of
  all standing assumptions and the open-loop BMSB theorem on the controlled pendulum.

## Source correspondence

* Section 2 (`Problem_Formulation.tex:69-82`): Example 1 (`\label{ex:pendulum}`).
* Section 6 (`Numerical_Examples.tex:8-22`): pendulum parameterization and i.i.d.
  $\mathrm{Uniform}([-1, 1])$ disturbance model.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal InnerProductSpace Matrix MatrixOrder intervalIntegral

namespace Papers.arxiv_2608_29908

/-! ### 1. Example 1: Discrete-Time Pendulum and Stabilizing Analytic Controller -/

section Pendulum

/-- Feature map $\phi((\alpha, \omega), u) = (\alpha, \omega, \sin \alpha, u)^\intercal$ for the
discrete-time pendulum system. -/
def pendulumFeatures
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![z.1.ofLp 0, z.1.ofLp 1, Real.sin (z.1.ofLp 0), z.2.ofLp 0]

/-- Unapplied definitional unfolding of `pendulumFeatures`. -/
theorem pendulumFeatures_def :
    pendulumFeatures = fun z ↦
      WithLp.toLp 2 ![z.1.ofLp 0, z.1.ofLp 1, Real.sin (z.1.ofLp 0), z.2.ofLp 0] := by rfl

/-- First component $\phi_0((\alpha, \omega), u) = \alpha$ of `pendulumFeatures`. -/
@[simp, grind =] theorem pendulumFeatures_ofLp_zero
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    (pendulumFeatures z).ofLp 0 = z.1.ofLp 0 := by rfl

/-- Second component $\phi_1((\alpha, \omega), u) = \omega$ of `pendulumFeatures`. -/
@[simp, grind =] theorem pendulumFeatures_ofLp_one
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    (pendulumFeatures z).ofLp 1 = z.1.ofLp 1 := by rfl

/-- Third component $\phi_2((\alpha, \omega), u) = \sin \alpha$ of `pendulumFeatures`. -/
@[simp, grind =] theorem pendulumFeatures_ofLp_two
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    (pendulumFeatures z).ofLp 2 = Real.sin (z.1.ofLp 0) := by rfl

/-- Fourth component $\phi_3((\alpha, \omega), u) = u$ of `pendulumFeatures`. -/
@[simp, grind =] theorem pendulumFeatures_ofLp_three
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    (pendulumFeatures z).ofLp 3 = z.2.ofLp 0 := by rfl

/-- `pendulumFeatures` vanishes at the origin $(0, 0)$. -/
@[simp, grind =] theorem pendulumFeatures_zero : pendulumFeatures 0 = 0 := by
  ext i; fin_cases i <;> simp [pendulumFeatures]

/-- The four scalar feature functions $(\alpha, \omega, \sin \alpha, u)$ of `pendulumFeatures` are
linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_pendulumFeatures :
    LinearIndependent ℝ (fun (i : Fin 4) z ↦ (pendulumFeatures z).ofLp i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have eval_at : ∀ α ω u : ℝ,
      c 0 * α + c 1 * ω + c 2 * Real.sin α + c 3 * u = 0 := fun α ω u ↦ by
    have h := congrFun hc (WithLp.toLp 2 ![α, ω], WithLp.toLp 2 ![u])
    simp [Fin.sum_univ_four] at h
    linarith
  have hc3 : c 3 = 0 := by
    have h := eval_at 0 0 1
    simp only [Real.sin_zero, mul_zero, mul_one, zero_add] at h
    exact h
  have hc1 : c 1 = 0 := by
    have h := eval_at 0 1 0
    simp only [Real.sin_zero, mul_zero, mul_one, zero_add, add_zero] at h
    exact h
  have hc0 : c 0 = 0 := by
    have h := eval_at Real.pi 0 0
    simp only [Real.sin_pi, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right Real.pi_ne_zero
  have hc2 : c 2 = 0 := by
    have h := eval_at (Real.pi / 2) 0 0
    simp only [hc0, hc1, hc3, Real.sin_pi_div_two, zero_mul, mul_one, zero_add, add_zero] at h
    exact h
  intro i; fin_cases i <;> assumption

/-- Every component of `pendulumFeatures` is globally real-analytic on
$\mathbb{R}^2 \times \mathbb{R}^1$. -/
theorem hasRealAnalyticFeatures_pendulumFeatures : HasRealAnalyticFeatures pendulumFeatures := by
  rw [hasRealAnalyticFeatures_iff]
  intro i z _
  let pα : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
  let pω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (1 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
  let pu : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
  fin_cases i
  · exact pα.analyticAt z
  · exact pω.analyticAt z
  · exact (Real.analyticAt_sin (x := pα z)).comp (pα.analyticAt z)
  · exact pu.analyticAt z

/-- Parameter matrix $\Theta_* \in \mathbb{R}^{2 \times 4}$ of the discrete-time pendulum with
discretization step $\Delta_T$, gravitational constant $g$, rod length $l$, and mass $M$. -/
def pendulumThetaStar (Δ_T g l M : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![1, Δ_T, 0, 0], ![0, 1, -g * Δ_T / l, Δ_T / (M * l ^ 2)]]

/-- Definitional unfolding of `pendulumThetaStar`. -/
theorem pendulumThetaStar_def (Δ_T g l M : ℝ) :
    pendulumThetaStar Δ_T g l M =
      Matrix.of ![![1, Δ_T, 0, 0], ![0, 1, -g * Δ_T / l, Δ_T / (M * l ^ 2)]] := by rfl

/-- Discrete-time pendulum LPN system (`Example 1`) with state $x = (\alpha, \omega) \in
\mathbb{R}^2$, torque input $u \in \mathbb{R}^1$, and feature vector
$\phi(x, u) = (\alpha, \omega, \sin \alpha, u)^\intercal \in \mathbb{R}^4$. -/
def pendulumLPNSystem (Δ_T g l M : ℝ) : LPNSystem 2 1 4 where
  Θ_star := pendulumThetaStar Δ_T g l M
  φ := pendulumFeatures
  equilibrium := by simp
  features_linIndep := linearIndependent_pendulumFeatures

/-- Parameter matrix of `pendulumLPNSystem`. -/
@[simp, grind =] theorem pendulumLPNSystem_Θ_star (Δ_T g l M : ℝ) :
    (pendulumLPNSystem Δ_T g l M).Θ_star = pendulumThetaStar Δ_T g l M := by rfl

/-- Feature map of `pendulumLPNSystem`. -/
@[simp, grind =] theorem pendulumLPNSystem_φ (Δ_T g l M : ℝ) :
    (pendulumLPNSystem Δ_T g l M).φ = pendulumFeatures := by rfl

/-- Angle update equation $\alpha_{t+1} = \alpha_t + \Delta_T \omega_t + w_{t,0}$ of
`pendulumLPNSystem`. -/
theorem pendulumLPNSystem_step_ofLp_zero (Δ_T g l M : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 2)) :
    ((pendulumLPNSystem Δ_T g l M).step x u w).ofLp 0 =
      x.ofLp 0 + Δ_T * x.ofLp 1 + w.ofLp 0 := by
  simp only [LPNSystem.step_apply, pendulumLPNSystem_Θ_star, pendulumLPNSystem_φ,
    WithLp.ofLp_add, Pi.add_apply]
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp [pendulumThetaStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Angular-velocity update equation
$\omega_{t+1} = \omega_t - \frac{g \Delta_T}{l} \sin(\alpha_t) + \frac{\Delta_T}{M l^2} u_t +
w_{t,1}$ of `pendulumLPNSystem`. -/
theorem pendulumLPNSystem_step_ofLp_one (Δ_T g l M : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 2)) :
    ((pendulumLPNSystem Δ_T g l M).step x u w).ofLp 1 =
      x.ofLp 1 - (g * Δ_T / l) * Real.sin (x.ofLp 0) +
        (Δ_T / (M * l ^ 2)) * u.ofLp 0 + w.ofLp 1 := by
  simp only [LPNSystem.step_apply, pendulumLPNSystem_Θ_star, pendulumLPNSystem_φ,
    WithLp.ofLp_add, Pi.add_apply]
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp [pendulumThetaStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- With process disturbance $w_t = (w_{t,1}, \Delta_T w_{t,2})^\intercal$, `pendulumLPNSystem`
reproduces the exact discrete-time pendulum equations in Example 1. -/
theorem pendulumLPNSystem_step_scaled_noise (Δ_T g l M : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) (w₁ w₂ : ℝ) :
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w₁, Δ_T * w₂]
    ((pendulumLPNSystem Δ_T g l M).step x u w).ofLp 0 =
        x.ofLp 0 + Δ_T * x.ofLp 1 + w₁ ∧
      ((pendulumLPNSystem Δ_T g l M).step x u w).ofLp 1 =
        x.ofLp 1 - (g * Δ_T / l) * Real.sin (x.ofLp 0) +
          (Δ_T / (M * l ^ 2)) * u.ofLp 0 + Δ_T * w₂ := by
  intro w
  exact ⟨pendulumLPNSystem_step_ofLp_zero Δ_T g l M x u w,
    pendulumLPNSystem_step_ofLp_one Δ_T g l M x u w⟩

/-- Real-analytic linear proportional-derivative feedback policy
$\pi(\alpha, \omega) = -\alpha - 2 \omega$ for the discrete-time pendulum. -/
def pendulumPDPolicy (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![-x.ofLp 0 - 2 * x.ofLp 1]

/-- Unapplied definitional unfolding of `pendulumPDPolicy`. -/
theorem pendulumPDPolicy_def :
    pendulumPDPolicy = fun x ↦ WithLp.toLp 2 ![-x.ofLp 0 - 2 * x.ofLp 1] := by rfl

/-- Scalar evaluation of `pendulumPDPolicy`. -/
@[simp, grind =] theorem pendulumPDPolicy_ofLp_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (pendulumPDPolicy x).ofLp 0 = -x.ofLp 0 - 2 * x.ofLp 1 := by rfl

/-- `pendulumPDPolicy` maps $0$ to $0$. -/
@[simp, grind =] theorem pendulumPDPolicy_zero : pendulumPDPolicy 0 = 0 := by
  ext i; fin_cases i; simp

/-- `pendulumPDPolicy` is globally real-analytic on $\mathbb{R}^2$. -/
theorem analyticOnNhd_pendulumPDPolicy : AnalyticOnNhd ℝ pendulumPDPolicy Set.univ := by
  rw [analyticOnNhd_euclidean_iff_coord]
  intro i x _
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  fin_cases i
  simp only [Fin.zero_eta, pendulumPDPolicy_ofLp_zero]
  exact (p0.analyticAt x).neg.sub (analyticAt_const.mul (p1.analyticAt x))

private def pendulumLyapEmbed (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1, x.ofLp 0 + x.ofLp 1]

private lemma pendulumLyapEmbed_add (x y : EuclideanSpace ℝ (Fin 2)) :
    pendulumLyapEmbed (x + y) = pendulumLyapEmbed x + pendulumLyapEmbed y := by
  ext i
  fin_cases i
  · simp [pendulumLyapEmbed]
  · simp [pendulumLyapEmbed]
  · simp [pendulumLyapEmbed]; ring

private lemma norm_pendulumLyapEmbed_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖pendulumLyapEmbed x‖ ^ 2 =
      2 * (x.ofLp 0) ^ 2 + 2 * (x.ofLp 0) * (x.ofLp 1) + 2 * (x.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, pendulumLyapEmbed, sq_abs]
  ring

private lemma norm_le_norm_pendulumLyapEmbed (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ≤ ‖pendulumLyapEmbed x‖ := by
  have hsq : ‖x‖ ^ 2 ≤ ‖pendulumLyapEmbed x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, norm_pendulumLyapEmbed_sq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1)]
  nlinarith [norm_nonneg x, norm_nonneg (pendulumLyapEmbed x)]

private lemma norm_pendulumLyapEmbed_le_two_mul (x : EuclideanSpace ℝ (Fin 2)) :
    ‖pendulumLyapEmbed x‖ ≤ 2 * ‖x‖ := by
  have hsq : ‖pendulumLyapEmbed x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    rw [norm_pendulumLyapEmbed_sq, mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x.ofLp 0 - x.ofLp 1)]
  nlinarith [norm_nonneg x, norm_nonneg (pendulumLyapEmbed x)]

private lemma pendulum_closedLoop_step_lyap_le
    (x : EuclideanSpace ℝ (Fin 2)) (η : EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 2)) :
    ‖pendulumLyapEmbed
        ((pendulumLPNSystem (1 / 2) (1 / 20) 1 1).step x (pendulumPDPolicy x + η) w)‖ ≤
      (19 / 20 : ℝ) * ‖pendulumLyapEmbed x‖ + 4 * ‖(combineDisturbance η w).ofLp‖ := by
  let xLin : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![x.ofLp 0 + (1 / 2 : ℝ) * x.ofLp 1, -(1 / 2 : ℝ) * x.ofLp 0]
  let xNl : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![0, -(1 / 40 : ℝ) * Real.sin (x.ofLp 0)]
  let xDist : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![w.ofLp 0, (1 / 2 : ℝ) * η.ofLp 0 + w.ofLp 1]
  have hdecomp : (pendulumLPNSystem (1 / 2) (1 / 20) 1 1).step x (pendulumPDPolicy x + η) w =
      xLin + xNl + xDist := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, pendulumLPNSystem_step_ofLp_zero, WithLp.ofLp_add, Pi.add_apply,
        xLin, xNl, xDist, Matrix.cons_val_zero]
      ring
    · simp only [Fin.mk_one, pendulumLPNSystem_step_ofLp_one, WithLp.ofLp_add, Pi.add_apply,
        pendulumPDPolicy_ofLp_zero, xLin, xNl, xDist, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  have hlin : ‖pendulumLyapEmbed xLin‖ ≤ (9 / 10 : ℝ) * ‖pendulumLyapEmbed x‖ := by
    have hsq : ‖pendulumLyapEmbed xLin‖ ^ 2 ≤ ((9 / 10 : ℝ) * ‖pendulumLyapEmbed x‖) ^ 2 := by
      rw [norm_pendulumLyapEmbed_sq, mul_pow, norm_pendulumLyapEmbed_sq]
      simp only [xLin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 0 + x.ofLp 1)]
    nlinarith [norm_nonneg (pendulumLyapEmbed xLin), norm_nonneg (pendulumLyapEmbed x)]
  have hnl : ‖pendulumLyapEmbed xNl‖ ≤ (1 / 20 : ℝ) * ‖pendulumLyapEmbed x‖ := by
    have hsin_sq : (Real.sin (x.ofLp 0)) ^ 2 ≤ (x.ofLp 0) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs (x.ofLp 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    have hsq : ‖pendulumLyapEmbed xNl‖ ^ 2 ≤ ((1 / 20 : ℝ) * ‖pendulumLyapEmbed x‖) ^ 2 := by
      rw [norm_pendulumLyapEmbed_sq, mul_pow, norm_pendulumLyapEmbed_sq]
      simp only [xNl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1), sq_nonneg (x.ofLp 1)]
    nlinarith [norm_nonneg (pendulumLyapEmbed xNl), norm_nonneg (pendulumLyapEmbed x)]
  let D : ℝ := ‖(combineDisturbance η w).ofLp‖
  have hD_nonneg : 0 ≤ D := norm_nonneg _
  have hη0 : |η.ofLp 0| ≤ D := by
    have h1 : ‖η.ofLp 0‖ ≤ ‖η.ofLp‖ := norm_le_pi_norm η.ofLp 0
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((le_max_left _ _).trans_eq (norm_ofLp_combineDisturbance η w).symm)
  have hw0 : |w.ofLp 0| ≤ D := by
    have h1 : ‖w.ofLp 0‖ ≤ ‖w.ofLp‖ := norm_le_pi_norm w.ofLp 0
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((le_max_right _ _).trans_eq (norm_ofLp_combineDisturbance η w).symm)
  have hw1 : |w.ofLp 1| ≤ D := by
    have h1 : ‖w.ofLp 1‖ ≤ ‖w.ofLp‖ := norm_le_pi_norm w.ofLp 1
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((le_max_right _ _).trans_eq (norm_ofLp_combineDisturbance η w).symm)
  have hdist : ‖pendulumLyapEmbed xDist‖ ≤ 4 * D := by
    have h0_sq : (w.ofLp 0) ^ 2 ≤ D ^ 2 := by
      rw [← sq_abs (w.ofLp 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hw0 2
    have h1_abs : |(1 / 2 : ℝ) * η.ofLp 0 + w.ofLp 1| ≤ (3 / 2 : ℝ) * D := by
      calc |(1 / 2 : ℝ) * η.ofLp 0 + w.ofLp 1|
          ≤ |(1 / 2 : ℝ) * η.ofLp 0| + |w.ofLp 1| := abs_add_le _ _
        _ = (1 / 2 : ℝ) * |η.ofLp 0| + |w.ofLp 1| := by rw [abs_mul]; norm_num
        _ ≤ (3 / 2 : ℝ) * D := by linarith
    have h1_sq : ((1 / 2 : ℝ) * η.ofLp 0 + w.ofLp 1) ^ 2 ≤ ((3 / 2 : ℝ) * D) ^ 2 := by
      rw [← sq_abs ((1 / 2 : ℝ) * η.ofLp 0 + w.ofLp 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1_abs 2
    have h2_abs : |w.ofLp 0 + ((1 / 2 : ℝ) * η.ofLp 0 + w.ofLp 1)| ≤ (5 / 2 : ℝ) * D := by
      calc |w.ofLp 0 + ((1 / 2 : ℝ) * η.ofLp 0 + w.ofLp 1)|
          ≤ |w.ofLp 0| + |(1 / 2 : ℝ) * η.ofLp 0 + w.ofLp 1| := abs_add_le _ _
        _ ≤ (5 / 2 : ℝ) * D := by linarith
    have h2_sq : (w.ofLp 0 + ((1 / 2 : ℝ) * η.ofLp 0 + w.ofLp 1)) ^ 2 ≤
        ((5 / 2 : ℝ) * D) ^ 2 := by
      rw [← sq_abs (w.ofLp 0 + ((1 / 2 : ℝ) * η.ofLp 0 + w.ofLp 1))]
      exact pow_le_pow_left₀ (abs_nonneg _) h2_abs 2
    have hsq : ‖pendulumLyapEmbed xDist‖ ^ 2 ≤ (4 * D) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, pendulumLyapEmbed, xDist, sq_abs]
      nlinarith
    nlinarith [norm_nonneg (pendulumLyapEmbed xDist)]
  rw [hdecomp, pendulumLyapEmbed_add, pendulumLyapEmbed_add]
  have htri1 := norm_add_le (pendulumLyapEmbed xLin + pendulumLyapEmbed xNl)
    (pendulumLyapEmbed xDist)
  have htri2 := norm_add_le (pendulumLyapEmbed xLin) (pendulumLyapEmbed xNl)
  linarith

/-- For physical parameters $\Delta_T = 1/2$, $g = 1/20$, $l = 1$, $M = 1$, the linear PD policy
`pendulumPDPolicy` satisfies `IsStabilizingAnalyticPolicy` for all disturbance bounds
$\eta_{\max}, w_{\max} \in \mathbb{R}$. -/
theorem isStabilizingAnalyticPolicy_pendulumPDPolicy (η_max w_max : ℝ) :
    IsStabilizingAnalyticPolicy (pendulumLPNSystem (1 / 2) (1 / 20) 1 1)
      pendulumPDPolicy η_max w_max := by
  rw [isStabilizingAnalyticPolicy_iff]
  refine ⟨analyticOnNhd_pendulumPDPolicy, 1, max (max η_max w_max) 1,
    fun r t ↦ 2 * r * Real.exp (-(1 / 20 : ℝ) * t), fun r ↦ 80 * r,
    zero_lt_one, lt_of_lt_of_le zero_lt_one (le_max_right _ _), le_max_left _ _,
    ODE.isClassKL_mul_exp (by norm_num) (by norm_num), ODE.isClassK_mul_left (by norm_num),
    fun x₀ η w _ hd t ↦ ?_⟩
  let sys := pendulumLPNSystem (1 / 2) (1 / 20) 1 1
  let Dsup : ℝ := ⨆ s : ℕ, ‖(combineDisturbance (η s) (w s)).ofLp‖
  have hbdd : BddAbove (Set.range fun s : ℕ ↦ ‖(combineDisturbance (η s) (w s)).ofLp‖) :=
    ⟨max (max η_max w_max) 1, by rintro _ ⟨s, rfl⟩; exact hd s⟩
  have hDsup_nonneg : 0 ≤ Dsup := (norm_nonneg _).trans (le_ciSup hbdd 0)
  have hlyap : ‖pendulumLyapEmbed (sys.closedLoopTrajectoryFrom pendulumPDPolicy x₀ w η t)‖ ≤
      (19 / 20 : ℝ) ^ t * ‖pendulumLyapEmbed x₀‖ + 80 * Dsup := by
    induction t with
    | zero =>
      simp only [LPNSystem.closedLoopTrajectoryFrom_zero, pow_zero, one_mul]
      linarith
    | succ t ih =>
      rw [LPNSystem.closedLoopTrajectoryFrom_succ]
      have hstep := pendulum_closedLoop_step_lyap_le
        (sys.closedLoopTrajectoryFrom pendulumPDPolicy x₀ w η t) (η t) (w t)
      have hDs : ‖(combineDisturbance (η t) (w t)).ofLp‖ ≤ Dsup := le_ciSup hbdd t
      calc ‖pendulumLyapEmbed (sys.step
            (sys.closedLoopTrajectoryFrom pendulumPDPolicy x₀ w η t)
            (pendulumPDPolicy (sys.closedLoopTrajectoryFrom pendulumPDPolicy x₀ w η t) + η t)
            (w t))‖
          ≤ (19 / 20 : ℝ) *
              ‖pendulumLyapEmbed (sys.closedLoopTrajectoryFrom pendulumPDPolicy x₀ w η t)‖ +
              4 * ‖(combineDisturbance (η t) (w t)).ofLp‖ := hstep
        _ ≤ (19 / 20 : ℝ) * ((19 / 20 : ℝ) ^ t * ‖pendulumLyapEmbed x₀‖ + 80 * Dsup) +
              4 * Dsup := by linarith
        _ = (19 / 20 : ℝ) ^ (t + 1) * ‖pendulumLyapEmbed x₀‖ + 80 * Dsup := by ring
  have hpow_le_exp : (19 / 20 : ℝ) ^ t ≤ Real.exp (-(1 / 20 : ℝ) * (t : ℝ)) := by
    have hbase : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 20 : ℝ))]
    calc (19 / 20 : ℝ) ^ t
        ≤ (Real.exp (-(1 / 20 : ℝ))) ^ t := pow_le_pow_left₀ (by norm_num) hbase t
      _ = Real.exp ((t : ℝ) * (-(1 / 20 : ℝ))) := (Real.exp_nat_mul _ t).symm
      _ = Real.exp (-(1 / 20 : ℝ) * (t : ℝ)) := by ring_nf
  calc ‖sys.closedLoopTrajectoryFrom pendulumPDPolicy x₀ w η t‖
      ≤ ‖pendulumLyapEmbed (sys.closedLoopTrajectoryFrom pendulumPDPolicy x₀ w η t)‖ :=
        norm_le_norm_pendulumLyapEmbed _
    _ ≤ (19 / 20 : ℝ) ^ t * ‖pendulumLyapEmbed x₀‖ + 80 * Dsup := hlyap
    _ ≤ Real.exp (-(1 / 20 : ℝ) * (t : ℝ)) * (2 * ‖x₀‖) + 80 * Dsup := by
        have h1 := mul_le_mul hpow_le_exp (norm_pendulumLyapEmbed_le_two_mul x₀)
          (norm_nonneg _) (Real.exp_nonneg _)
        linarith
    _ = 2 * ‖x₀‖ * Real.exp (-(1 / 20 : ℝ) * (t : ℝ)) + 80 * Dsup := by ring

end Pendulum

/-! ### 2. Canonical i.i.d. Uniform Disturbances and Joint Non-Vacuity -/

section UniformNoiseAndNonVacuity

/-- Uniform probability distribution on $[-1, 1] \subseteq \mathbb{R}$, defined as Lebesgue
measure conditioned on $[-1, 1]$. -/
def uniformIntervalMeasure : Measure ℝ := (volume : Measure ℝ)[|Set.Icc (-1 : ℝ) 1]

/-- Definitional unfolding of `uniformIntervalMeasure`. -/
theorem uniformIntervalMeasure_def :
    uniformIntervalMeasure = (volume : Measure ℝ)[|Set.Icc (-1 : ℝ) 1] := by rfl

private lemma volume_Icc_neg_one_one : (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) = 2 := by
  rw [Real.volume_Icc]
  norm_num

/-- `uniformIntervalMeasure` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureUniformIntervalMeasure :
    IsProbabilityMeasure uniformIntervalMeasure := by
  rw [uniformIntervalMeasure_def]
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by rw [volume_Icc_neg_one_one]; norm_num)
    (by rw [volume_Icc_neg_one_one]; simp)

private lemma uniformIntervalMeasure_eq_smul_restrict :
    uniformIntervalMeasure =
      (2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1) := by
  ext s hs
  rw [uniformIntervalMeasure_def, ProbabilityTheory.cond_apply measurableSet_Icc,
    volume_Icc_neg_one_one, smul_apply, smul_eq_mul, Measure.restrict_apply hs, Set.inter_comm]

private lemma ae_mem_Icc_uniformIntervalMeasure :
    ∀ᵐ x ∂uniformIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [ae_iff, uniformIntervalMeasure_eq_smul_restrict, smul_apply, smul_eq_mul]
  change (2 : ℝ≥0∞)⁻¹ *
      ((volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)) (Set.Icc (-1 : ℝ) 1)ᶜ = 0
  rw [Measure.restrict_apply measurableSet_Icc.compl]
  simp

private lemma integral_id_uniformIntervalMeasure :
    ∫ x, x ∂uniformIntervalMeasure = 0 := by
  rw [uniformIntervalMeasure_eq_smul_restrict, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]
  norm_num

private lemma integral_sq_uniformIntervalMeasure :
    ∫ x, x ^ 2 ∂uniformIntervalMeasure = 1 / 3 := by
  rw [uniformIntervalMeasure_eq_smul_restrict, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  norm_num

/-- Product uniform probability measure on
$[-1, 1]^n \subseteq \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ n)$. -/
def uniformBoxMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi fun _ : Fin n ↦ uniformIntervalMeasure).map (MeasurableEquiv.toLp 2 (Fin n → ℝ))

/-- Definitional unfolding of `uniformBoxMeasure`. -/
theorem uniformBoxMeasure_def (n : ℕ) :
    uniformBoxMeasure n =
      (Measure.pi fun _ : Fin n ↦ uniformIntervalMeasure).map
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)) := by rfl

/-- `uniformBoxMeasure n` is a probability measure on `EuclideanSpace ℝ (Fin n)`. -/
instance instIsProbabilityMeasureUniformBoxMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformBoxMeasure n) := by
  rw [uniformBoxMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable).mpr inferInstance

private lemma pi_uniformIntervalMeasure_eq_smul_restrict (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ uniformIntervalMeasure) =
      ((2 : ℝ≥0∞)⁻¹ ^ n) •
        (volume : Measure (Fin n → ℝ)).restrict
          (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) := by
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [smul_apply, smul_eq_mul]
  change (2 : ℝ≥0∞)⁻¹ ^ n *
      ((Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1)) (Set.univ.pi s) =
    ∏ i : Fin n, uniformIntervalMeasure (s i)
  rw [Measure.restrict_pi_pi, Measure.pi_pi]
  simp_rw [uniformIntervalMeasure_eq_smul_restrict, smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

private lemma isSemiContinuous_uniformBoxMeasure (n : ℕ) :
    (uniformBoxMeasure n).IsSemiContinuous (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ uniformIntervalMeasure) :=
    inferInstance
  have hpi_sc : (Measure.pi fun _ : Fin n ↦ uniformIntervalMeasure).IsSemiContinuous
      (volume : Measure (Fin n → ℝ)) := by
    refine Measure.IsSemiContinuous.of_absolutelyContinuous hprob.ne_zero ?_
    rw [pi_uniformIntervalMeasure_eq_smul_restrict]
    exact Measure.restrict_le_self.absolutelyContinuous.smul_left _
  rw [uniformBoxMeasure_def]
  exact hpi_sc.map_measurableEquiv (MeasurableEquiv.toLp 2 (Fin n → ℝ))
    (PiLp.volume_preserving_toLp (Fin n))

private lemma isClosed_norm_ofLp_le_one (n : ℕ) :
    IsClosed {z : EuclideanSpace ℝ (Fin n) | ‖z.ofLp‖ ≤ 1} :=
  isClosed_le (continuous_norm.comp (PiLp.continuous_ofLp 2 _)) continuous_const

private lemma norm_le_sqrt_of_norm_ofLp_le_one {n : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : ‖z.ofLp‖ ≤ 1) : ‖z‖ ≤ Real.sqrt n := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin n, ‖z.ofLp i‖ ^ 2 ≤ (Real.sqrt n) ^ 2 := by
    calc ∑ i : Fin n, ‖z.ofLp i‖ ^ 2
        ≤ ∑ _ : Fin n, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z.ofLp i).trans hz) 2
      _ = (n : ℝ) := by simp
      _ = (Real.sqrt n) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg n))

private lemma ae_norm_ofLp_le_one_uniformBoxMeasure (n : ℕ) :
    ∀ᵐ z ∂(uniformBoxMeasure n), ‖z.ofLp‖ ≤ 1 := by
  rw [uniformBoxMeasure_def,
    ae_map_iff (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable
      (isClosed_norm_ofLp_le_one n).measurableSet]
  have hall : ∀ i : Fin n, ∀ᵐ x : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ uniformIntervalMeasure),
      ‖x i‖ ≤ 1 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ uniformIntervalMeasure) i
    have hclosed_i : IsClosed {r : ℝ | ‖r‖ ≤ 1} := isClosed_le continuous_norm continuous_const
    have hae_i : ∀ᵐ r ∂uniformIntervalMeasure, ‖r‖ ≤ 1 :=
      ae_mem_Icc_uniformIntervalMeasure.mono fun r hr ↦ by
        rw [Real.norm_eq_abs, abs_le]; exact hr
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable hclosed_i.measurableSet).mp
      (by rwa [hmp.map_eq])
  rw [← eventually_all] at hall
  exact hall.mono fun x hx ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr hx

private lemma memLp_coord_uniformBoxMeasure (n : ℕ) (i : Fin n) :
    MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) 2 (uniformBoxMeasure n) := by
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
  refine MemLp.of_bound hcont.aestronglyMeasurable 1 ?_
  exact (ae_norm_ofLp_le_one_uniformBoxMeasure n).mono fun z hz ↦
    (norm_le_pi_norm z.ofLp i).trans hz

private lemma map_coord_uniformBoxMeasure (n : ℕ) (i : Fin n) :
    (uniformBoxMeasure n).map (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) =
      uniformIntervalMeasure := by
  have hmeas_i : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.measurable
  rw [uniformBoxMeasure_def,
    Measure.map_map hmeas_i (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable]
  exact (measurePreserving_eval (fun _ : Fin n ↦ uniformIntervalMeasure) i).map_eq

private lemma integrable_id_uniformBoxMeasure (n : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ z) (uniformBoxMeasure n) :=
  Integrable.of_bound continuous_id.aestronglyMeasurable (Real.sqrt n)
    ((ae_norm_ofLp_le_one_uniformBoxMeasure n).mono fun _ hz ↦
      norm_le_sqrt_of_norm_ofLp_le_one hz)

private lemma integral_coord_uniformBoxMeasure (n : ℕ) (i : Fin n) :
    ∫ z : EuclideanSpace ℝ (Fin n), z.ofLp i ∂(uniformBoxMeasure n) = 0 := by
  have hmeas_i : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.measurable
  have hmap := map_coord_uniformBoxMeasure n i
  have hint_id : Integrable (fun r : ℝ ↦ r)
      ((uniformBoxMeasure n).map (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i)) := by
    rw [hmap]
    exact Integrable.of_bound continuous_id.aestronglyMeasurable 1
      (ae_mem_Icc_uniformIntervalMeasure.mono fun r hr ↦ by
        rw [Real.norm_eq_abs, abs_le]; exact hr)
  have hint_eq := integral_map hmeas_i.aemeasurable hint_id.aestronglyMeasurable
  rw [hmap, integral_id_uniformIntervalMeasure] at hint_eq
  exact hint_eq.symm

private lemma integral_id_uniformBoxMeasure (n : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin n), z ∂(uniformBoxMeasure n) = 0 := by
  ext i
  let pi_i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcomm := pi_i.integral_comp_comm (integrable_id_uniformBoxMeasure n)
  change pi_i (∫ z, z ∂(uniformBoxMeasure n)) = 0
  rw [← hcomm]
  exact integral_coord_uniformBoxMeasure n i

private lemma covMatrix_uniformBoxMeasure (n : ℕ) :
    TauCeti.covMatrix (uniformBoxMeasure n) =
      (1 / 3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  rw [TauCeti.covMatrix_apply]
  by_cases hij : i = j
  · subst hij
    let pi_i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hmeas_i : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) :=
      pi_i.continuous.measurable
    rw [ProbabilityTheory.covariance_self hmeas_i.aemeasurable,
      ProbabilityTheory.variance_eq_integral hmeas_i.aemeasurable,
      integral_coord_uniformBoxMeasure n i]
    simp only [sub_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hmap := map_coord_uniformBoxMeasure n i
    have hsq_eq := integral_map hmeas_i.aemeasurable
      ((continuous_pow 2).aestronglyMeasurable (μ := (uniformBoxMeasure n).map fun z ↦ z.ofLp i))
    rw [hmap, integral_sq_uniformIntervalMeasure] at hsq_eq
    exact hsq_eq.symm
  · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
    let pi_i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    let pi_j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hind_pi : ProbabilityTheory.iIndepFun (fun (k : Fin n) (x : Fin n → ℝ) ↦ x k)
        (Measure.pi fun _ : Fin n ↦ uniformIntervalMeasure) :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    have hind_ij_pi : ProbabilityTheory.IndepFun (fun x : Fin n → ℝ ↦ x i)
        (fun x : Fin n → ℝ ↦ x j) (Measure.pi fun _ : Fin n ↦ uniformIntervalMeasure) :=
      hind_pi.indepFun hij
    have hind_ij : ProbabilityTheory.IndepFun (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i)
        (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp j) (uniformBoxMeasure n) := by
      rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t hs ht
      have hsi : MeasurableSet ((fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) ⁻¹' s) :=
        hs.preimage pi_i.continuous.measurable
      have htj : MeasurableSet ((fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp j) ⁻¹' t) :=
        ht.preimage pi_j.continuous.measurable
      rw [uniformBoxMeasure_def,
        Measure.map_apply (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable (hsi.inter htj),
        Measure.map_apply (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable hsi,
        Measure.map_apply (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable htj]
      exact ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind_ij_pi s t hs ht
    exact hind_ij.covariance_eq_zero (memLp_coord_uniformBoxMeasure n i)
      (memLp_coord_uniformBoxMeasure n j)

private lemma quarter_smul_one_le_covMatrix_uniformBoxMeasure (n : ℕ) :
    ((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
      TauCeti.covMatrix (uniformBoxMeasure n) := by
  rw [covMatrix_uniformBoxMeasure, Matrix.le_iff]
  have hdiff : (1 / 3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      ((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (1 / 12 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← sub_smul]; norm_num
  rw [hdiff]
  exact Matrix.PosSemidef.one.smul (by norm_num)

/-- Canonical sample space
$\Omega = (\mathbb{N} \to \mathbb{R}^{n_x}) \times (\mathbb{N} \to \mathbb{R}^{n_u})$ for
independent infinite-horizon process and exploration disturbances. -/
abbrev UniformNoiseSampleSpace (nx nu : ℕ) : Type :=
  (ℕ → EuclideanSpace ℝ (Fin nx)) × (ℕ → EuclideanSpace ℝ (Fin nu))

/-- Infinite-horizon product probability measure of i.i.d. $\mathrm{Uniform}([-1, 1])$ process and
exploration noises on `UniformNoiseSampleSpace nx nu`. -/
def uniformNoiseMeasure (nx nu : ℕ) : Measure (UniformNoiseSampleSpace nx nu) :=
  (Measure.infinitePi fun _ : ℕ ↦ uniformBoxMeasure nx).prod
    (Measure.infinitePi fun _ : ℕ ↦ uniformBoxMeasure nu)

/-- Definitional unfolding of `uniformNoiseMeasure`. -/
theorem uniformNoiseMeasure_def (nx nu : ℕ) :
    uniformNoiseMeasure nx nu =
      (Measure.infinitePi fun _ : ℕ ↦ uniformBoxMeasure nx).prod
        (Measure.infinitePi fun _ : ℕ ↦ uniformBoxMeasure nu) := by rfl

/-- Canonical process noise coordinate $w_t(\omega) = \omega_1(t)$ on `UniformNoiseSampleSpace`. -/
def uniformProcessNoise (nx nu : ℕ) (t : ℕ) (ω : UniformNoiseSampleSpace nx nu) :
    EuclideanSpace ℝ (Fin nx) := ω.1 t

/-- Unapplied definitional unfolding of `uniformProcessNoise`. -/
theorem uniformProcessNoise_def (nx nu : ℕ) :
    uniformProcessNoise nx nu = fun t ω ↦ ω.1 t := by rfl

/-- Evaluation of `uniformProcessNoise`. -/
@[simp, grind =] theorem uniformProcessNoise_apply (nx nu : ℕ) (t : ℕ)
    (ω : UniformNoiseSampleSpace nx nu) : uniformProcessNoise nx nu t ω = ω.1 t := by rfl

/-- Canonical exploration noise coordinate $\eta_t(\omega) = \omega_2(t)$ on
`UniformNoiseSampleSpace`. -/
def uniformExplorationNoise (nx nu : ℕ) (t : ℕ) (ω : UniformNoiseSampleSpace nx nu) :
    EuclideanSpace ℝ (Fin nu) := ω.2 t

/-- Unapplied definitional unfolding of `uniformExplorationNoise`. -/
theorem uniformExplorationNoise_def (nx nu : ℕ) :
    uniformExplorationNoise nx nu = fun t ω ↦ ω.2 t := by rfl

/-- Evaluation of `uniformExplorationNoise`. -/
@[simp, grind =] theorem uniformExplorationNoise_apply (nx nu : ℕ) (t : ℕ)
    (ω : UniformNoiseSampleSpace nx nu) : uniformExplorationNoise nx nu t ω = ω.2 t := by rfl

/-- `uniformNoiseMeasure nx nu` is a probability measure for all dimensions `nx, nu : ℕ`. -/
instance instIsProbabilityMeasureUniformNoiseMeasure (nx nu : ℕ) :
    IsProbabilityMeasure (uniformNoiseMeasure nx nu) := by
  rw [uniformNoiseMeasure_def]
  infer_instance

private lemma iIndepFun_pullback_measurePreserving {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    {n : ℕ} {f : ℕ → Ω' → EuclideanSpace ℝ (Fin n)} {g : Ω → Ω'}
    (hg : MeasurePreserving g μ ν) (hf_meas : ∀ t, Measurable (f t))
    (hind : ProbabilityTheory.iIndepFun f ν) :
    ProbabilityTheory.iIndepFun (fun t ω ↦ f t (g ω)) μ := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hpre : (⋂ i ∈ S, (fun ω ↦ f i (g ω)) ⁻¹' sets i) =
      g ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by
    ext ω; simp
  have hm_inter : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ (hf_meas i) (hsets i hi)
  rw [hpre, hg.measure_preimage hm_inter.nullMeasurableSet,
    ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  exact (hg.measure_preimage ((hf_meas i) (hsets i hi)).nullMeasurableSet).symm

private lemma integral_eq_zero_of_map_uniformBox {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_meas : Measurable X) (hmap : μ.map X = uniformBoxMeasure n) :
    ∫ ω, X ω ∂μ = 0 := by
  have hid_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ z) (μ.map X) := by
    rw [hmap]; exact integrable_id_uniformBoxMeasure n
  have hm := integral_map hX_meas.aemeasurable hid_int.aestronglyMeasurable
  rw [hmap, integral_id_uniformBoxMeasure] at hm
  exact hm.symm

private lemma hasSubgaussianMGF_inner_of_map_uniformBox {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : Measurable X)
    (hmap : μ.map X = uniformBoxMeasure n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪u, X ω⟫_ℝ)
      ⟨(Real.sqrt n) ^ 2, sq_nonneg (Real.sqrt n)⟩ μ := by
  let B : ℝ := Real.sqrt n
  have hB0 : 0 ≤ B := Real.sqrt_nonneg n
  have hae_box : ∀ᵐ ω ∂μ, ‖(X ω).ofLp‖ ≤ 1 :=
    (ae_map_iff hX_meas.aemeasurable (isClosed_norm_ofLp_le_one n).measurableSet).mp
      (by rw [hmap]; exact ae_norm_ofLp_le_one_uniformBoxMeasure n)
  have hae_Icc : ∀ᵐ ω ∂μ, ⟪u, X ω⟫_ℝ ∈ Set.Icc (-B) B := by
    refine hae_box.mono fun ω hω ↦ ?_
    have habs : |⟪u, X ω⟫_ℝ| ≤ B := by
      calc |⟪u, X ω⟫_ℝ|
          ≤ ‖u‖ * ‖X ω‖ := abs_real_inner_le_norm u (X ω)
        _ = ‖X ω‖ := by rw [hu, one_mul]
        _ ≤ B := norm_le_sqrt_of_norm_ofLp_le_one hω
    exact abs_le.mp habs
  have hmean : ∫ ω, ⟪u, X ω⟫_ℝ ∂μ = 0 := by
    have hX_int : Integrable X μ :=
      Integrable.of_bound hX_meas.aestronglyMeasurable B
        (hae_box.mono fun _ hω ↦ norm_le_sqrt_of_norm_ofLp_le_one hω)
    have hcomm := (innerSL ℝ u).integral_comp_comm hX_int
    change ∫ ω, (innerSL ℝ u) (X ω) ∂μ = 0
    rw [hcomm, integral_eq_zero_of_map_uniformBox hX_meas hmap, map_zero]
  have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    ((innerSL ℝ u).continuous.measurable.comp hX_meas).aemeasurable hae_Icc hmean
  have hparam : ((‖B - -B‖₊ / 2) ^ 2 : ℝ≥0) = ⟨(Real.sqrt n) ^ 2, sq_nonneg (Real.sqrt n)⟩ := by
    refine Subtype.ext ?_
    change (((‖B - -B‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = B ^ 2
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, sub_neg_eq_add,
      Real.norm_eq_abs]
    have h2B : |B + B| = 2 * B := by rw [abs_of_nonneg (by linarith)]; ring
    rw [h2B]
    ring
  rwa [hparam] at hsub

/-- For all state and input dimensions `nx, nu : ℕ`, the canonical i.i.d. $\mathrm{Uniform}([-1,
1])$ disturbance processes `uniformProcessNoise nx nu` and `uniformExplorationNoise nx nu` satisfy
`SatisfiesNoiseAssumptions` with covariance lower bounds $\sigma_w = \sigma_\eta = 1/2$,
sub-Gaussian proxies $\kappa_w = \sqrt{n_x}$, $\kappa_\eta = \sqrt{n_u}$, and almost-sure
$\ell^\infty$ bounds $w_{\max} = \eta_{\max} = 1$. -/
theorem satisfiesNoiseAssumptions_uniformNoise (nx nu : ℕ) :
    SatisfiesNoiseAssumptions (uniformNoiseMeasure nx nu)
      (uniformProcessNoise nx nu) (uniformExplorationNoise nx nu)
      (1 / 2) (1 / 2) (Real.sqrt nx) (Real.sqrt nu) 1 1 := by
  have hmp_fst : MeasurePreserving Prod.fst (uniformNoiseMeasure nx nu)
      (Measure.infinitePi fun _ : ℕ ↦ uniformBoxMeasure nx) := by
    rw [uniformNoiseMeasure_def]; exact measurePreserving_fst
  have hmp_snd : MeasurePreserving Prod.snd (uniformNoiseMeasure nx nu)
      (Measure.infinitePi fun _ : ℕ ↦ uniformBoxMeasure nu) := by
    rw [uniformNoiseMeasure_def]; exact measurePreserving_snd
  have hw_meas : ∀ t, Measurable (uniformProcessNoise nx nu t) :=
    fun t ↦ (measurable_pi_apply t).comp measurable_fst
  have hη_meas : ∀ t, Measurable (uniformExplorationNoise nx nu t) :=
    fun t ↦ (measurable_pi_apply t).comp measurable_snd
  have hmap_w : ∀ t, (uniformNoiseMeasure nx nu).map (uniformProcessNoise nx nu t) =
      uniformBoxMeasure nx := fun t ↦ by
    have hcomp : uniformProcessNoise nx nu t =
        (fun f : ℕ → EuclideanSpace ℝ (Fin nx) ↦ f t) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply t) measurable_fst, hmp_fst.map_eq,
      Measure.infinitePi_map_eval]
  have hmap_η : ∀ t, (uniformNoiseMeasure nx nu).map (uniformExplorationNoise nx nu t) =
      uniformBoxMeasure nu := fun t ↦ by
    have hcomp : uniformExplorationNoise nx nu t =
        (fun f : ℕ → EuclideanSpace ℝ (Fin nu) ↦ f t) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply t) measurable_snd, hmp_snd.map_eq,
      Measure.infinitePi_map_eval]
  rw [satisfiesNoiseAssumptions_iff]
  refine ⟨⟨hw_meas, hη_meas⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨iIndepFun_pullback_measurePreserving (g := Prod.fst)
      (f := fun t (p : ℕ → EuclideanSpace ℝ (Fin nx)) ↦ p t) hmp_fst
      (fun t ↦ measurable_pi_apply t)
      (ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id), fun t ↦
      { aemeasurable_fst := (hw_meas t).aemeasurable
        aemeasurable_snd := (hw_meas 0).aemeasurable
        map_eq := by rw [hmap_w t, hmap_w 0] }⟩
  · refine ⟨iIndepFun_pullback_measurePreserving (g := Prod.snd)
      (f := fun t (p : ℕ → EuclideanSpace ℝ (Fin nu)) ↦ p t) hmp_snd
      (fun t ↦ measurable_pi_apply t)
      (ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id), fun t ↦
      { aemeasurable_fst := (hη_meas t).aemeasurable
        aemeasurable_snd := (hη_meas 0).aemeasurable
        map_eq := by rw [hmap_η t, hmap_η 0] }⟩
  · change ProbabilityTheory.IndepFun Prod.fst Prod.snd (uniformNoiseMeasure nx nu)
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hprod_eq : Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t := rfl
    rw [hmp_fst.measure_preimage hs.nullMeasurableSet,
      hmp_snd.measure_preimage ht.nullMeasurableSet, hprod_eq,
      uniformNoiseMeasure_def, Measure.prod_prod]
  · exact ⟨by norm_num, by norm_num, Real.sqrt_nonneg nx, Real.sqrt_nonneg nu⟩
  · exact ⟨fun t ↦ integral_eq_zero_of_map_uniformBox (hw_meas t) (hmap_w t),
      fun t ↦ integral_eq_zero_of_map_uniformBox (hη_meas t) (hmap_η t)⟩
  · intro t; rw [hmap_w t]; exact quarter_smul_one_le_covMatrix_uniformBoxMeasure nx
  · intro t; rw [hmap_η t]; exact quarter_smul_one_le_covMatrix_uniformBoxMeasure nu
  · intro t u hu; exact hasSubgaussianMGF_inner_of_map_uniformBox (hw_meas t) (hmap_w t) hu
  · intro t v hv; exact hasSubgaussianMGF_inner_of_map_uniformBox (hη_meas t) (hmap_η t) hv
  · refine ⟨zero_le_one, zero_le_one, fun t ↦ ?_, fun t ↦ ?_⟩
    · exact (ae_map_iff (hw_meas t).aemeasurable
        (isClosed_norm_ofLp_le_one nx).measurableSet).mp
        (by rw [hmap_w t]; exact ae_norm_ofLp_le_one_uniformBoxMeasure nx)
    · exact (ae_map_iff (hη_meas t).aemeasurable
        (isClosed_norm_ofLp_le_one nu).measurableSet).mp
        (by rw [hmap_η t]; exact ae_norm_ofLp_le_one_uniformBoxMeasure nu)
  · refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [hmap_w t]; exact isSemiContinuous_uniformBoxMeasure nx
    · rw [hmap_η t]; exact isSemiContinuous_uniformBoxMeasure nu

/-- Joint non-vacuity of all standing hypotheses and the open-loop BMSB theorem on an explicit
nonlinear physical system: the discrete-time pendulum (`nx = 2, nu = 1, nφ = 4`) under the
real-analytic PD policy `pendulumPDPolicy` and i.i.d. $\mathrm{Uniform}([-1, 1])$ process and
exploration noises simultaneously satisfies `HasRealAnalyticFeatures`,
`IsStabilizingAnalyticPolicy`, `SatisfiesNoiseAssumptions`, `SatisfiesOpenLoopLISS`, and
`IsBlockMartingaleSmallBall`. -/
theorem pendulum_joint_satisfies_all_assumptions :
    let sys := pendulumLPNSystem (1 / 2) (1 / 20) 1 1
    let hπ := isStabilizingAnalyticPolicy_pendulumPDPolicy 1 1
    let sys_cl := sys.toClosedLoop pendulumPDPolicy hπ
    let μ := uniformNoiseMeasure 2 1
    let w := uniformProcessNoise 2 1
    let η := uniformExplorationNoise 2 1
    let x : ℕ → UniformNoiseSampleSpace 2 1 → EuclideanSpace ℝ (Fin 2) :=
      fun t ω ↦ sys_cl.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) t
    HasRealAnalyticFeatures sys.φ ∧
      IsStabilizingAnalyticPolicy sys pendulumPDPolicy 1 1 ∧
      HasRealAnalyticFeatures sys_cl.φ ∧
      SatisfiesNoiseAssumptions μ w η (1 / 2) (1 / 2) (Real.sqrt 2) 1 1 1 ∧
      SatisfiesOpenLoopLISS sys_cl 1 1 ∧
      ∃ (s_φ p_φ : ℝ), 0 < s_φ ∧ 0 < p_φ ∧ p_φ < 1 ∧
        ProbabilityTheory.IsBlockMartingaleSmallBall
          (fun t ω ↦ sys_cl.φ (x t ω, η t ω))
          (sysFiltration x w η) μ 1
          ((s_φ ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) p_φ := by
  intro sys hπ sys_cl μ w η x
  have hφ : HasRealAnalyticFeatures sys.φ := hasRealAnalyticFeatures_pendulumFeatures
  have hφ_cl : HasRealAnalyticFeatures sys_cl.φ :=
    sys.hasRealAnalyticFeatures_toClosedLoop pendulumPDPolicy hφ hπ
  have hnoise : SatisfiesNoiseAssumptions μ w η (1 / 2) (1 / 2) (Real.sqrt 2) 1 1 1 := by
    simpa [μ, w, η] using satisfiesNoiseAssumptions_uniformNoise 2 1
  have hliss_cl : SatisfiesOpenLoopLISS sys_cl 1 1 :=
    sys.satisfiesOpenLoopLISS_toClosedLoop pendulumPDPolicy hπ
  exact ⟨hφ, hπ, hφ_cl, hnoise, hliss_cl, lpn_openLoop_bmsb sys_cl hφ_cl hnoise hliss_cl⟩

end UniformNoiseAndNonVacuity

end Papers.arxiv_2608_29908
