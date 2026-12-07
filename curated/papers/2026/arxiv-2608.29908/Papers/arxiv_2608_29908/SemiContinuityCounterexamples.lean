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

public import Papers.arxiv_2608_29908.Counterexamples
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.CovarianceBilin

/-!
# Counterexample for Semi-Continuity of Process Disturbance Distributions

This module formalizes the shared Section 6.2 real-analytic open-loop LISS system and
Counterexample 1 (non-semi-continuous process disturbances $w_t$) from Negin Musavi, Ziyao Guo,
Geir E. Dullerud, and Yingying Li, *Finite Sample Identification of Analytic Nonlinear Systems*
(`arXiv:2608.29908v1`), verified under standard Lean axioms. Counterexample 2 (non-semi-continuous
control inputs $u_t = \eta_t$) is formalized in
`Papers.«arxiv-2608.29908».SemiContInputCounterexample`.

## Main declarations

* `Papers.«arxiv-2608.29908».semiContCounterexampleFeatures`,
  `Papers.«arxiv-2608.29908».semiContCounterexampleTheta`,
  `Papers.«arxiv-2608.29908».semiContCounterexampleSys`,
  `Papers.«arxiv-2608.29908».hasRealAnalyticFeatures_semiContCounterexampleFeatures`,
  `Papers.«arxiv-2608.29908».satisfiesOpenLoopLISS_semiContCounterexampleSys`: two-state
  one-input real-analytic open-loop LISS system
  $(\alpha_{t+1}, \beta_{t+1})^\intercal =
  \Theta_* (\sin \alpha_t, \beta_t, \sin u_t)^\intercal + w_t$
  with $(a_*, b_*, c_*, d_*) = (1/2, 1/2, 1/2, 1)$.
* `Papers.«arxiv-2608.29908».rademacherPiMeasure`: uniform probability measure on $\{-\pi, \pi\}$.
* `Papers.«arxiv-2608.29908».semiContDistNoiseMeasure`,
  `Papers.«arxiv-2608.29908».semiContDistProcessNoise`,
  `Papers.«arxiv-2608.29908».semiContDistExplorationNoise`,
  `Papers.«arxiv-2608.29908».semiContDist_satisfies_all_except_semiContinuous_w`,
  `Papers.«arxiv-2608.29908».not_isSemiContinuous_semiContDistProcessNoise`,
  `Papers.«arxiv-2608.29908».semiContDist_lse_unidentifiable`,
  `Papers.«arxiv-2608.29908».semiContDist_sme_unidentifiable`: non-semi-continuous disturbance
  counterexample with $\epsilon_t \sim \mathrm{Uniform}(\{-\pi, \pi\})$ and
  $\nu_t, u_t \sim \mathrm{Uniform}([-1, 1])$, where $\alpha_t \in \{-\pi, \pi\}$ for all $t \ge 1$
  and $(a_*, b_*)$ cannot be identified by either LSE or SME.

## Source correspondence

* Section 6.2 (`CounterExample.tex:66-92`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius
open scoped intervalIntegral

namespace Papers.arxiv_2608_29908

/-! ### 1. Shared Analytic LISS System for Section 6.2 -/

section SemiContSystem

/-- Feature map $\phi((\alpha, \beta), u) = (\sin \alpha, \beta, \sin u)^\intercal \in \mathbb{R}^3$
for the Section 6.2 semi-continuity counterexamples. -/
def semiContCounterexampleFeatures
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin (z.1.ofLp 0), z.1.ofLp 1, Real.sin (z.2.ofLp 0)]

/-- Unapplied definitional unfolding of `semiContCounterexampleFeatures`. -/
theorem semiContCounterexampleFeatures_def :
    semiContCounterexampleFeatures = fun z ↦
      WithLp.toLp 2 ![Real.sin (z.1.ofLp 0), z.1.ofLp 1, Real.sin (z.2.ofLp 0)] := by rfl

/-- First component $\phi_0((\alpha, \beta), u) = \sin \alpha$. -/
@[simp, grind =] theorem semiContCounterexampleFeatures_ofLp_zero
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    (semiContCounterexampleFeatures z).ofLp 0 = Real.sin (z.1.ofLp 0) := by rfl

/-- Second component $\phi_1((\alpha, \beta), u) = \beta$. -/
@[simp, grind =] theorem semiContCounterexampleFeatures_ofLp_one
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    (semiContCounterexampleFeatures z).ofLp 1 = z.1.ofLp 1 := by rfl

/-- Third component $\phi_2((\alpha, \beta), u) = \sin u$. -/
@[simp, grind =] theorem semiContCounterexampleFeatures_ofLp_two
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    (semiContCounterexampleFeatures z).ofLp 2 = Real.sin (z.2.ofLp 0) := by rfl

/-- `semiContCounterexampleFeatures` vanishes at $(0, 0)$. -/
@[simp, grind =] theorem semiContCounterexampleFeatures_zero :
    semiContCounterexampleFeatures 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- The three scalar feature functions $(\sin \alpha, \beta, \sin u)$ are linearly independent over
$\mathbb{R}$. -/
theorem linearIndependent_semiContCounterexampleFeatures :
    LinearIndependent ℝ (fun (i : Fin 3) z ↦ (semiContCounterexampleFeatures z).ofLp i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have eval_at : ∀ α β u : ℝ,
      c 0 * Real.sin α + c 1 * β + c 2 * Real.sin u = 0 := fun α β u ↦ by
    have h := congrFun hc (WithLp.toLp 2 ![α, β], WithLp.toLp 2 ![u])
    simp [Fin.sum_univ_three] at h
    linarith
  have hc1 : c 1 = 0 := by
    have h := eval_at 0 1 0
    simp only [Real.sin_zero, mul_zero, mul_one, zero_add, add_zero] at h
    exact h
  have hc0 : c 0 = 0 := by
    have h := eval_at (Real.pi / 2) 0 0
    simp only [Real.sin_pi_div_two, Real.sin_zero, mul_one, mul_zero, add_zero] at h
    exact h
  have hc2 : c 2 = 0 := by
    have h := eval_at 0 0 (Real.pi / 2)
    simp only [Real.sin_zero, Real.sin_pi_div_two, mul_zero, mul_one, zero_add] at h
    exact h
  intro i; fin_cases i <;> assumption

/-- Every component of `semiContCounterexampleFeatures` is globally real-analytic on
$\mathbb{R}^2 \times \mathbb{R}^1$. -/
theorem hasRealAnalyticFeatures_semiContCounterexampleFeatures :
    HasRealAnalyticFeatures semiContCounterexampleFeatures := by
  rw [hasRealAnalyticFeatures_iff]
  intro i z _
  let pα : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
  let pβ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (1 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
  let pu : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
  fin_cases i
  · exact (Real.analyticAt_sin (x := pα z)).comp (pα.analyticAt z)
  · exact pβ.analyticAt z
  · exact (Real.analyticAt_sin (x := pu z)).comp (pu.analyticAt z)

/-- Parameter matrix $\Theta(a, b, c, d) = \begin{pmatrix} a & 0 & 0 \\ b & c & d \end{pmatrix} \in
\mathbb{R}^{2 \times 3}$ for the Section 6.2 counterexamples. -/
def semiContCounterexampleTheta (a b c d : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![a, 0, 0], ![b, c, d]]

/-- Definitional unfolding of `semiContCounterexampleTheta`. -/
theorem semiContCounterexampleTheta_def (a b c d : ℝ) :
    semiContCounterexampleTheta a b c d = Matrix.of ![![a, 0, 0], ![b, c, d]] := by rfl

/-- Two-state LPN system for Section 6.2 with $(a_*, b_*, c_*, d_*) = (1/2, 1/2, 1/2, 1)$ and
feature map $(\sin \alpha_t, \beta_t, \sin u_t)^\intercal$. -/
def semiContCounterexampleSys : LPNSystem 2 1 3 where
  Θ_star := semiContCounterexampleTheta (1 / 2) (1 / 2) (1 / 2) 1
  φ := semiContCounterexampleFeatures
  equilibrium := by simp
  features_linIndep := linearIndependent_semiContCounterexampleFeatures

/-- Parameter matrix of `semiContCounterexampleSys`. -/
@[simp, grind =] theorem semiContCounterexampleSys_Θ_star :
    semiContCounterexampleSys.Θ_star =
      semiContCounterexampleTheta (1 / 2) (1 / 2) (1 / 2) 1 := by rfl

/-- Feature map of `semiContCounterexampleSys`. -/
@[simp, grind =] theorem semiContCounterexampleSys_φ :
    semiContCounterexampleSys.φ = semiContCounterexampleFeatures := by rfl

/-- First state update $\alpha_{t+1} = \frac{1}{2} \sin \alpha_t + w_{t,0}$ of
`semiContCounterexampleSys`. -/
theorem semiContCounterexampleSys_step_ofLp_zero
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 2)) :
    (semiContCounterexampleSys.step x u w).ofLp 0 =
      (1 / 2 : ℝ) * Real.sin (x.ofLp 0) + w.ofLp 0 := by
  simp only [LPNSystem.step_apply, semiContCounterexampleSys_Θ_star, semiContCounterexampleSys_φ,
    WithLp.ofLp_add, Pi.add_apply]
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp [semiContCounterexampleTheta, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Second state update $\beta_{t+1} = \frac{1}{2} \sin \alpha_t + \frac{1}{2} \beta_t + \sin u_t +
w_{t,1}$ of `semiContCounterexampleSys`. -/
theorem semiContCounterexampleSys_step_ofLp_one
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 2)) :
    (semiContCounterexampleSys.step x u w).ofLp 1 =
      (1 / 2 : ℝ) * Real.sin (x.ofLp 0) + (1 / 2 : ℝ) * x.ofLp 1 + Real.sin (u.ofLp 0) +
        w.ofLp 1 := by
  simp only [LPNSystem.step_apply, semiContCounterexampleSys_Θ_star, semiContCounterexampleSys_φ,
    WithLp.ofLp_add, Pi.add_apply]
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp [semiContCounterexampleTheta, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private def semiContLyap (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * |x.ofLp 0| + |x.ofLp 1|

private lemma norm_le_semiContLyap (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ≤ semiContLyap x := by
  have hsq : ‖x‖ ^ 2 ≤ (semiContLyap x) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, semiContLyap]
    nlinarith [abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1), sq_abs (x.ofLp 0), sq_abs (x.ofLp 1)]
  have hlyap : 0 ≤ semiContLyap x := by dsimp only [semiContLyap]; positivity
  nlinarith [norm_nonneg x]

private lemma semiContLyap_le_three_mul_norm (x : EuclideanSpace ℝ (Fin 2)) :
    semiContLyap x ≤ 3 * ‖x‖ := by
  have h0 : |x.ofLp 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have h1 : |x.ofLp 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
  dsimp only [semiContLyap]
  linarith

private lemma semiCont_step_lyap_le
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 2)) :
    semiContLyap (semiContCounterexampleSys.step x u w) ≤
      (3 / 4 : ℝ) * semiContLyap x + 4 * ‖(combineDisturbance u w).ofLp‖ := by
  let D : ℝ := ‖(combineDisturbance u w).ofLp‖
  have hu0 : |u.ofLp 0| ≤ D := by
    have h1 : ‖u.ofLp 0‖ ≤ ‖u.ofLp‖ := norm_le_pi_norm u.ofLp 0
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((le_max_left _ _).trans_eq (norm_ofLp_combineDisturbance u w).symm)
  have hw0 : |w.ofLp 0| ≤ D := by
    have h1 : ‖w.ofLp 0‖ ≤ ‖w.ofLp‖ := norm_le_pi_norm w.ofLp 0
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((le_max_right _ _).trans_eq (norm_ofLp_combineDisturbance u w).symm)
  have hw1 : |w.ofLp 1| ≤ D := by
    have h1 : ‖w.ofLp 1‖ ≤ ‖w.ofLp‖ := norm_le_pi_norm w.ofLp 1
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((le_max_right _ _).trans_eq (norm_ofLp_combineDisturbance u w).symm)
  have hsin_x : |Real.sin (x.ofLp 0)| ≤ |x.ofLp 0| := Real.abs_sin_le_abs
  have hsin_u : |Real.sin (u.ofLp 0)| ≤ D := Real.abs_sin_le_abs.trans hu0
  have ha : |(semiContCounterexampleSys.step x u w).ofLp 0| ≤
      (1 / 2 : ℝ) * |x.ofLp 0| + D := by
    rw [semiContCounterexampleSys_step_ofLp_zero]
    calc |(1 / 2 : ℝ) * Real.sin (x.ofLp 0) + w.ofLp 0|
        ≤ |(1 / 2 : ℝ) * Real.sin (x.ofLp 0)| + |w.ofLp 0| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |Real.sin (x.ofLp 0)| + |w.ofLp 0| := by rw [abs_mul]; norm_num
      _ ≤ (1 / 2 : ℝ) * |x.ofLp 0| + D := by linarith
  have hb : |(semiContCounterexampleSys.step x u w).ofLp 1| ≤
      (1 / 2 : ℝ) * |x.ofLp 0| + (1 / 2 : ℝ) * |x.ofLp 1| + 2 * D := by
    rw [semiContCounterexampleSys_step_ofLp_one]
    have h1 : |(1 / 2 : ℝ) * Real.sin (x.ofLp 0) + (1 / 2 : ℝ) * x.ofLp 1 + Real.sin (u.ofLp 0) +
        w.ofLp 1| ≤
        |(1 / 2 : ℝ) * Real.sin (x.ofLp 0) + (1 / 2 : ℝ) * x.ofLp 1| +
          |Real.sin (u.ofLp 0) + w.ofLp 1| := by
      rw [add_assoc ((1 / 2 : ℝ) * Real.sin (x.ofLp 0) + (1 / 2 : ℝ) * x.ofLp 1)]
      exact abs_add_le _ _
    have h2 : |(1 / 2 : ℝ) * Real.sin (x.ofLp 0) + (1 / 2 : ℝ) * x.ofLp 1| ≤
        (1 / 2 : ℝ) * |x.ofLp 0| + (1 / 2 : ℝ) * |x.ofLp 1| := by
      calc |(1 / 2 : ℝ) * Real.sin (x.ofLp 0) + (1 / 2 : ℝ) * x.ofLp 1|
          ≤ |(1 / 2 : ℝ) * Real.sin (x.ofLp 0)| + |(1 / 2 : ℝ) * x.ofLp 1| := abs_add_le _ _
        _ = (1 / 2 : ℝ) * |Real.sin (x.ofLp 0)| + (1 / 2 : ℝ) * |x.ofLp 1| := by
            rw [abs_mul, abs_mul]; norm_num
        _ ≤ (1 / 2 : ℝ) * |x.ofLp 0| + (1 / 2 : ℝ) * |x.ofLp 1| := by linarith
    have h3 : |Real.sin (u.ofLp 0) + w.ofLp 1| ≤ 2 * D := (abs_add_le _ _).trans (by linarith)
    linarith
  dsimp only [D] at ha hb
  change 2 * |(semiContCounterexampleSys.step x u w).ofLp 0| +
      |(semiContCounterexampleSys.step x u w).ofLp 1| ≤
    (3 / 4 : ℝ) * (2 * |x.ofLp 0| + |x.ofLp 1|) + 4 * ‖(combineDisturbance u w).ofLp‖
  linarith [abs_nonneg (x.ofLp 1)]

/-- `semiContCounterexampleSys` satisfies `SatisfiesOpenLoopLISS` for all disturbance bounds
$\eta_{\max}, w_{\max} \in \mathbb{R}$. -/
theorem satisfiesOpenLoopLISS_semiContCounterexampleSys (η_max w_max : ℝ) :
    SatisfiesOpenLoopLISS semiContCounterexampleSys η_max w_max := by
  rw [satisfiesOpenLoopLISS_iff]
  refine ⟨1, max (max η_max w_max) 1,
    fun r t ↦ 3 * r * Real.exp (-(1 / 4 : ℝ) * t), fun r ↦ 16 * r,
    zero_lt_one, lt_of_lt_of_le zero_lt_one (le_max_right _ _), le_max_left _ _,
    ODE.isClassKL_mul_exp (by norm_num) (by norm_num), ODE.isClassK_mul_left (by norm_num),
    fun x₀ η w _ hd t ↦ ?_⟩
  let Dsup : ℝ := ⨆ s : ℕ, ‖(combineDisturbance (η s) (w s)).ofLp‖
  have hbdd : BddAbove (Set.range fun s : ℕ ↦ ‖(combineDisturbance (η s) (w s)).ofLp‖) :=
    ⟨max (max η_max w_max) 1, by rintro _ ⟨s, rfl⟩; exact hd s⟩
  have hDsup_nonneg : 0 ≤ Dsup := (norm_nonneg _).trans (le_ciSup hbdd 0)
  have hlyap : semiContLyap (semiContCounterexampleSys.trajectory x₀ η w t) ≤
      (3 / 4 : ℝ) ^ t * semiContLyap x₀ + 16 * Dsup := by
    induction t with
    | zero => simp only [LPNSystem.trajectory_zero, pow_zero, one_mul]; linarith
    | succ t ih =>
      rw [LPNSystem.trajectory_succ]
      have hstep := semiCont_step_lyap_le
        (semiContCounterexampleSys.trajectory x₀ η w t) (η t) (w t)
      have hDs : ‖(combineDisturbance (η t) (w t)).ofLp‖ ≤ Dsup := le_ciSup hbdd t
      calc semiContLyap (semiContCounterexampleSys.step
            (semiContCounterexampleSys.trajectory x₀ η w t) (η t) (w t))
          ≤ (3 / 4 : ℝ) * semiContLyap (semiContCounterexampleSys.trajectory x₀ η w t) +
              4 * ‖(combineDisturbance (η t) (w t)).ofLp‖ := hstep
        _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ t * semiContLyap x₀ + 16 * Dsup) + 4 * Dsup := by
            linarith
        _ = (3 / 4 : ℝ) ^ (t + 1) * semiContLyap x₀ + 16 * Dsup := by ring
  have hpow_le_exp : (3 / 4 : ℝ) ^ t ≤ Real.exp (-(1 / 4 : ℝ) * (t : ℝ)) := by
    have hbase : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    calc (3 / 4 : ℝ) ^ t
        ≤ (Real.exp (-(1 / 4 : ℝ))) ^ t := pow_le_pow_left₀ (by norm_num) hbase t
      _ = Real.exp ((t : ℝ) * (-(1 / 4 : ℝ))) := (Real.exp_nat_mul _ t).symm
      _ = Real.exp (-(1 / 4 : ℝ) * (t : ℝ)) := by ring_nf
  calc ‖semiContCounterexampleSys.trajectory x₀ η w t‖
      ≤ semiContLyap (semiContCounterexampleSys.trajectory x₀ η w t) := norm_le_semiContLyap _
    _ ≤ (3 / 4 : ℝ) ^ t * semiContLyap x₀ + 16 * Dsup := hlyap
    _ ≤ Real.exp (-(1 / 4 : ℝ) * (t : ℝ)) * (3 * ‖x₀‖) + 16 * Dsup := by
        have h1 := mul_le_mul hpow_le_exp (semiContLyap_le_three_mul_norm x₀)
          (by dsimp only [semiContLyap]; positivity) (Real.exp_nonneg _)
        linarith
    _ = 3 * ‖x₀‖ * Real.exp (-(1 / 4 : ℝ) * (t : ℝ)) + 16 * Dsup := by ring

end SemiContSystem

/-! ### 2. Scaled Rademacher Distribution on $\{-\pi, \pi\}$ and Product Helpers -/

section MeasureHelpers

/-- Uniform discrete probability measure on $\{-\pi, \pi\} \subseteq \mathbb{R}$, obtained by
pushing forward `TauCeti.Probability.rademacherMeasure` under $x \mapsto \pi x$. -/
def rademacherPiMeasure : Measure ℝ :=
  TauCeti.Probability.rademacherMeasure.map (fun x : ℝ ↦ Real.pi * x)

/-- Definitional unfolding of `rademacherPiMeasure`. -/
theorem rademacherPiMeasure_def :
    rademacherPiMeasure = TauCeti.Probability.rademacherMeasure.map (fun x : ℝ ↦ Real.pi * x) := by
  rfl

/-- `rademacherPiMeasure` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureRademacherPiMeasure :
    IsProbabilityMeasure rademacherPiMeasure := by
  rw [rademacherPiMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_const_mul Real.pi).aemeasurable).mpr inferInstance

/-- Almost surely under `rademacherPiMeasure`, a sample lies in $\{-\pi, \pi\}$. -/
lemma ae_mem_neg_pi_or_pi_rademacherPiMeasure :
    ∀ᵐ y ∂rademacherPiMeasure, y = -Real.pi ∨ y = Real.pi := by
  have hae_rad : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, x = 1 ∨ x = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
  have hmeas_mul : Measurable (fun x : ℝ ↦ Real.pi * x) := measurable_const_mul Real.pi
  have hmset : MeasurableSet ({y : ℝ | y = -Real.pi ∨ y = Real.pi}) :=
    (measurableSet_singleton (-Real.pi)).union (measurableSet_singleton Real.pi)
  have hpre : (fun x : ℝ ↦ Real.pi * x) ⁻¹' {y : ℝ | y = -Real.pi ∨ y = Real.pi}ᶜ =
      {x : ℝ | x = 1 ∨ x = -1}ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h ↦ h2 (by rw [h]; ring), fun h ↦ h1 (by rw [h]; ring)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h ↦ h2 (mul_left_cancel₀ Real.pi_ne_zero (by linarith)),
        fun h ↦ h1 (mul_left_cancel₀ Real.pi_ne_zero (by linarith))⟩
  rw [ae_iff, rademacherPiMeasure_def]
  change (TauCeti.Probability.rademacherMeasure.map (fun x : ℝ ↦ Real.pi * x))
    ({y : ℝ | y = -Real.pi ∨ y = Real.pi}ᶜ) = 0
  rw [Measure.map_apply hmeas_mul hmset.compl, hpre]
  exact ae_iff.mp hae_rad

/-- `rademacherPiMeasure` has mean zero. -/
lemma integral_id_rademacherPiMeasure :
    ∫ y, y ∂rademacherPiMeasure = 0 := by
  have hmeas_mul : Measurable (fun x : ℝ ↦ Real.pi * x) := measurable_const_mul Real.pi
  have hm := integral_map_of_stronglyMeasurable (μ := TauCeti.Probability.rademacherMeasure)
    hmeas_mul continuous_id.stronglyMeasurable
  rw [← rademacherPiMeasure_def] at hm
  simp only [id_eq] at hm
  rw [hm, integral_const_mul, TauCeti.Probability.integral_id_rademacherMeasure, mul_zero]

/-- `rademacherPiMeasure` has second moment $\pi^2$. -/
lemma integral_sq_rademacherPiMeasure :
    ∫ y, y ^ 2 ∂rademacherPiMeasure = Real.pi ^ 2 := by
  have hmeas_mul : Measurable (fun x : ℝ ↦ Real.pi * x) := measurable_const_mul Real.pi
  rw [rademacherPiMeasure_def,
    integral_map_of_stronglyMeasurable (μ := TauCeti.Probability.rademacherMeasure)
      hmeas_mul (continuous_pow 2).stronglyMeasurable]
  simp only [mul_pow, integral_const_mul,
    TauCeti.Probability.integral_pow_rademacherMeasure 2]
  simp

private lemma ae_mem_Icc_uniformIntervalMeasure :
    ∀ᵐ x ∂uniformIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [ae_iff, uniformIntervalMeasure_def]
  change ((volume : Measure ℝ)[|Set.Icc (-1 : ℝ) 1]) {x : ℝ | x ∉ Set.Icc (-1 : ℝ) 1} = 0
  rw [ProbabilityTheory.cond_apply measurableSet_Icc]
  have hinter : Set.Icc (-1 : ℝ) 1 ∩ {x : ℝ | x ∉ Set.Icc (-1 : ℝ) 1} = ∅ := by ext x; simp
  rw [hinter, measure_empty, mul_zero]

private lemma integral_id_uniformIntervalMeasure :
    ∫ x, x ∂uniformIntervalMeasure = 0 := by
  have hvol : (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) = 2 := by rw [Real.volume_Icc]; norm_num
  have heq : uniformIntervalMeasure =
      (2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1) := by
    ext s hs
    rw [uniformIntervalMeasure_def, ProbabilityTheory.cond_apply measurableSet_Icc, hvol,
      smul_apply, smul_eq_mul, Measure.restrict_apply hs, Set.inter_comm]
  rw [heq, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]
  norm_num

private lemma integral_sq_uniformIntervalMeasure :
    ∫ x, x ^ 2 ∂uniformIntervalMeasure = 1 / 3 := by
  have hvol : (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) = 2 := by rw [Real.volume_Icc]; norm_num
  have heq : uniformIntervalMeasure =
      (2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1) := by
    ext s hs
    rw [uniformIntervalMeasure_def, ProbabilityTheory.cond_apply measurableSet_Icc, hvol,
      smul_apply, smul_eq_mul, Measure.restrict_apply hs, Set.inter_comm]
  rw [heq, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  norm_num

private lemma iIndepFun_pullback_mp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {n : ℕ} {f : ℕ → Ω' → EuclideanSpace ℝ (Fin n)}
    {g : Ω → Ω'} (hg : MeasurePreserving g μ ν) (hf_meas : ∀ t, Measurable (f t))
    (hind : ProbabilityTheory.iIndepFun f ν) :
    ProbabilityTheory.iIndepFun (fun t ω ↦ f t (g ω)) μ := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hpre : (⋂ i ∈ S, (fun ω ↦ f i (g ω)) ⁻¹' sets i) =
      g ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by ext ω; simp
  have hm_inter : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ (hf_meas i) (hsets i hi)
  rw [hpre, hg.measure_preimage hm_inter.nullMeasurableSet,
    ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  exact (hg.measure_preimage ((hf_meas i) (hsets i hi)).nullMeasurableSet).symm

/-- Coordinate projections `Prod.fst` and `Prod.snd` are independent under a product probability
measure. -/
lemma indepFun_fst_snd_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    ProbabilityTheory.IndepFun (Prod.fst : Ω₁ × Ω₂ → Ω₁) (Prod.snd : Ω₁ × Ω₂ → Ω₂)
      (μ₁.prod μ₂) := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hpre : Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t := rfl
  rw [hpre, Measure.prod_prod,
    (measurePreserving_fst (μ := μ₁) (ν := μ₂)).measure_preimage hs.nullMeasurableSet,
    (measurePreserving_snd (μ := μ₁) (ν := μ₂)).measure_preimage ht.nullMeasurableSet]

private lemma isClosed_norm_ofLp_le (n : ℕ) (b : ℝ) :
    IsClosed {z : EuclideanSpace ℝ (Fin n) | ‖z.ofLp‖ ≤ b} :=
  isClosed_le (continuous_norm.comp (PiLp.continuous_ofLp 2 _)) continuous_const

private lemma norm_le_sqrt_two_mul_of_norm_ofLp_le {z : EuclideanSpace ℝ (Fin 2)} {b : ℝ}
    (hb : 0 ≤ b) (hz : ‖z.ofLp‖ ≤ b) : ‖z‖ ≤ Real.sqrt 2 * b := by
  have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt 2 * b) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin 2, ‖z.ofLp i‖ ^ 2
        ≤ ∑ _ : Fin 2, b ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z.ofLp i).trans hz) 2
      _ = 2 * b ^ 2 := by simp
      _ = (Real.sqrt 2 * b) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hrhs : 0 ≤ Real.sqrt 2 * b := by positivity
  nlinarith [norm_nonneg z]

/-- The $\ell_\infty$ coordinate norm is bounded by the Euclidean norm on
`EuclideanSpace ℝ (Fin n)`. -/
lemma norm_ofLp_le_norm {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : ‖z.ofLp‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
  intro i; exact PiLp.norm_apply_le z i

/-- On `EuclideanSpace ℝ (Fin 1)`, an $\ell_\infty$ norm bound implies the same Euclidean norm
bound. -/
lemma norm_le_of_fin_one {u : EuclideanSpace ℝ (Fin 1)} {b : ℝ}
    (hu : ‖u.ofLp‖ ≤ b) : ‖u‖ ≤ b := by
  rw [EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have h0 : ‖u.ofLp 0‖ ≤ ‖u.ofLp‖ := norm_le_pi_norm u.ofLp 0
  rw [Real.norm_eq_abs] at h0
  exact h0.trans hu

/-- Pullback of an almost-everywhere measurable-set membership along a measure-preserving map. -/
lemma ae_of_map_mem {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : Measurable f) (hmap : μ.map f = ν)
    {S : Set β} (hS : MeasurableSet S) (h : ∀ᵐ y ∂ν, y ∈ S) : ∀ᵐ x ∂μ, f x ∈ S := by
  rw [ae_iff]
  change μ (f ⁻¹' Sᶜ) = 0
  rw [← Measure.map_apply hf hS.compl, hmap]
  exact ae_iff.mp h

/-- Coordinatewise measurability, marginal law, i.i.d. independence, zero mean, covariance lower
bound, sub-Gaussian MGF, and almost-sure $\ell_\infty$ norm bound for a process pushed forward from
an infinite product measure. -/
lemma infinitePi_coord_properties {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    {g : Ω → (ℕ → EuclideanSpace ℝ (Fin n))}
    (hg_meas : Measurable g) (hg_mp : MeasurePreserving g μ (Measure.infinitePi fun _ : ℕ ↦ P))
    {σ κ b : ℝ} (hκ : 0 ≤ κ)
    (hmean : ∫ z : EuclideanSpace ℝ (Fin n), z ∂P = 0)
    (hcov : (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ TauCeti.covMatrix P)
    (hbnd_l2 : ∀ᵐ z ∂P, ‖z‖ ≤ κ)
    (hbnd_linf : ∀ᵐ z ∂P, ‖z.ofLp‖ ≤ b) :
    (∀ t, Measurable (fun ω ↦ g ω t)) ∧
    (∀ t, μ.map (fun ω ↦ g ω t) = P) ∧
    (ProbabilityTheory.iIndepFun (fun t ω ↦ g ω t) μ ∧
      ∀ t, ProbabilityTheory.IdentDistrib (fun ω ↦ g ω t) (fun ω ↦ g ω 0) μ μ) ∧
    (∀ t, ∫ ω, g ω t ∂μ = 0) ∧
    (∀ t, (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
      TauCeti.covMatrix (μ.map (fun ω ↦ g ω t))) ∧
    (∀ t (u : EuclideanSpace ℝ (Fin n)), ‖u‖ = 1 →
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪u, g ω t⟫_ℝ) ⟨κ ^ 2, sq_nonneg κ⟩ μ) ∧
    (∀ t, ∀ᵐ ω ∂μ, ‖(g ω t).ofLp‖ ≤ b) := by
  have hmeas : ∀ t, Measurable (fun ω ↦ g ω t) := fun t ↦ (measurable_pi_apply t).comp hg_meas
  have hmap : ∀ t, μ.map (fun ω ↦ g ω t) = P := fun t ↦ by
    have hcomp : (fun ω ↦ g ω t) = (fun f : ℕ → EuclideanSpace ℝ (Fin n) ↦ f t) ∘ g := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply t) hg_meas, hg_mp.map_eq]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ P) t
  have hmean_X : ∀ t, ∫ ω, g ω t ∂μ = 0 := fun t ↦ by
    have hm := integral_map_of_stronglyMeasurable (μ := μ) (hmeas t)
      continuous_id.stronglyMeasurable
    simpa [hmap t, hmean] using hm.symm
  have hbnd_l2_X : ∀ t, ∀ᵐ ω ∂μ, ‖g ω t‖ ≤ κ := fun t ↦
    ae_of_map_mem (hmeas t) (hmap t) (isClosed_le continuous_norm continuous_const).measurableSet
      hbnd_l2
  refine ⟨hmeas, hmap,
    ⟨iIndepFun_pullback_mp hg_mp (fun t ↦ measurable_pi_apply t)
      (ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id), fun t ↦
      { aemeasurable_fst := (hmeas t).aemeasurable
        aemeasurable_snd := (hmeas 0).aemeasurable
        map_eq := by rw [hmap t, hmap 0] }⟩,
    hmean_X, fun t ↦ by rw [hmap t]; exact hcov, fun t u hu ↦ ?_, fun t ↦ ?_⟩
  · have hae_Icc : ∀ᵐ ω ∂μ, ⟪u, g ω t⟫_ℝ ∈ Set.Icc (-κ) κ := by
      refine (hbnd_l2_X t).mono fun ω hω ↦ abs_le.mp ?_
      exact (abs_real_inner_le_norm u _).trans (by rw [hu, one_mul]; exact hω)
    have hinner_mean : ∫ ω, ⟪u, g ω t⟫_ℝ ∂μ = 0 := by
      have hX_int : Integrable (fun ω ↦ g ω t) μ :=
        Integrable.of_bound (hmeas t).aemeasurable.aestronglyMeasurable κ (hbnd_l2_X t)
      have hcomm := (innerSL ℝ u).integral_comp_comm hX_int
      change ∫ ω, (innerSL ℝ u) (g ω t) ∂μ = 0
      rw [hcomm, hmean_X t, map_zero]
    have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      ((innerSL ℝ u).continuous.measurable.comp (hmeas t)).aemeasurable hae_Icc hinner_mean
    have hparam : ((‖κ - -κ‖₊ / 2) ^ 2 : ℝ≥0) = ⟨κ ^ 2, sq_nonneg κ⟩ := by
      refine Subtype.ext ?_
      change (((‖κ - -κ‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = κ ^ 2
      simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, sub_neg_eq_add,
        Real.norm_eq_abs]
      have h2κ : |κ + κ| = 2 * κ := by rw [abs_of_nonneg (by linarith)]; ring
      rw [h2κ]; ring
    rwa [hparam] at hsub
  · exact ae_of_map_mem (hmeas t) (hmap t) (isClosed_norm_ofLp_le n b).measurableSet hbnd_linf

private lemma uniformBoxMeasure_one_props :
    ∫ z : EuclideanSpace ℝ (Fin 1), z ∂uniformBoxMeasure 1 = 0 ∧
    ((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤
      TauCeti.covMatrix (uniformBoxMeasure 1) ∧
    (∀ᵐ z ∂uniformBoxMeasure 1, ‖z‖ ≤ 1) ∧
    (∀ᵐ z ∂uniformBoxMeasure 1, ‖z.ofLp‖ ≤ 1) ∧
    (uniformBoxMeasure 1).IsSemiContinuous volume := by
  have hunif := satisfiesNoiseAssumptions_uniformNoise 1 1
  have hmp_fst : MeasurePreserving Prod.fst (uniformNoiseMeasure 1 1)
      (Measure.infinitePi fun _ : ℕ ↦ uniformBoxMeasure 1) := by
    rw [uniformNoiseMeasure_def]; exact measurePreserving_fst
  have hmap0 : (uniformNoiseMeasure 1 1).map (uniformProcessNoise 1 1 0) =
      uniformBoxMeasure 1 := by
    have hcomp : uniformProcessNoise 1 1 0 =
        (fun f : ℕ → EuclideanSpace ℝ (Fin 1) ↦ f 0) ∘ Prod.fst := by
      ext ω; simp
    rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) measurable_fst, hmp_fst.map_eq,
      Measure.infinitePi_map_eval]
  have hae_linf : ∀ᵐ z ∂uniformBoxMeasure 1, ‖z.ofLp‖ ≤ 1 := by
    rw [ae_iff, ← hmap0]
    change (Measure.map (uniformProcessNoise 1 1 0) (uniformNoiseMeasure 1 1))
      {z : EuclideanSpace ℝ (Fin 1) | ‖z.ofLp‖ ≤ 1}ᶜ = 0
    rw [Measure.map_apply (hunif.measurable_w 0) (isClosed_norm_ofLp_le 1 1).measurableSet.compl]
    exact ae_iff.mp (hunif.ae_norm_w_le 0)
  have hae_l2 : ∀ᵐ z ∂uniformBoxMeasure 1, ‖z‖ ≤ 1 :=
    hae_linf.mono fun _ hz ↦ norm_le_of_fin_one hz
  have hmean : ∫ z : EuclideanSpace ℝ (Fin 1), z ∂uniformBoxMeasure 1 = 0 := by
    have hm := integral_map_of_stronglyMeasurable (μ := uniformNoiseMeasure 1 1)
      (hunif.measurable_w 0) continuous_id.stronglyMeasurable
    rw [hmap0] at hm
    simp only [id_eq] at hm
    rw [hm, hunif.integral_w_eq_zero 0]
  have hcov := hunif.covMatrix_w_ge 0
  rw [hmap0] at hcov
  have hsc := hunif.isSemiContinuous_w 0
  rw [hmap0] at hsc
  exact ⟨hmean, hcov, hae_l2, hae_linf, hsc⟩

end MeasureHelpers

/-! ### 3. Counterexample 1: Non-Semi-Continuous Process Disturbance $w_t$ -/

section NonSemiContinuousDisturbance

/-- Single-step product law on $\mathbb{R}^2$ for $w_t = (\epsilon_t, \nu_t)^\intercal$ with
$\epsilon_t \sim \mathrm{Uniform}(\{-\pi, \pi\})$ and $\nu_t \sim \mathrm{Uniform}([-1, 1])$. -/
def semiContDistStepMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (Measure.pi fun i : Fin 2 ↦ if i = 0 then rademacherPiMeasure else uniformIntervalMeasure).map
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

/-- Definitional unfolding of `semiContDistStepMeasure`. -/
theorem semiContDistStepMeasure_def :
    semiContDistStepMeasure =
      (Measure.pi fun i : Fin 2 ↦ if i = 0 then rademacherPiMeasure else uniformIntervalMeasure).map
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) := by rfl

/-- `semiContDistStepMeasure` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance instIsProbabilityMeasureSemiContDistStepMeasure :
    IsProbabilityMeasure semiContDistStepMeasure := by
  rw [semiContDistStepMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.aemeasurable).mpr inferInstance

/-- Sample space for the non-semi-continuous disturbance counterexample. -/
abbrev SemiContDistSampleSpace : Type :=
  (ℕ → EuclideanSpace ℝ (Fin 2)) × (ℕ → EuclideanSpace ℝ (Fin 1))

/-- Product probability measure for the non-semi-continuous disturbance counterexample, with
$w_t \sim \mathrm{semiContDistStepMeasure}$ and $u_t = \eta_t \sim \mathrm{Uniform}([-1, 1])$. -/
def semiContDistNoiseMeasure : Measure SemiContDistSampleSpace :=
  (Measure.infinitePi fun _ : ℕ ↦ semiContDistStepMeasure).prod
    (Measure.infinitePi fun _ : ℕ ↦ uniformBoxMeasure 1)

/-- Definitional unfolding of `semiContDistNoiseMeasure`. -/
theorem semiContDistNoiseMeasure_def :
    semiContDistNoiseMeasure =
      (Measure.infinitePi fun _ : ℕ ↦ semiContDistStepMeasure).prod
        (Measure.infinitePi fun _ : ℕ ↦ uniformBoxMeasure 1) := by rfl

/-- `semiContDistNoiseMeasure` is a probability measure on `SemiContDistSampleSpace`. -/
instance instIsProbabilityMeasureSemiContDistNoiseMeasure :
    IsProbabilityMeasure semiContDistNoiseMeasure := by
  rw [semiContDistNoiseMeasure_def]
  infer_instance

/-- Process disturbance coordinate $w_t(\omega) = \omega_1(t)$ on `SemiContDistSampleSpace`. -/
def semiContDistProcessNoise (t : ℕ) (ω : SemiContDistSampleSpace) :
    EuclideanSpace ℝ (Fin 2) := ω.1 t

/-- Unapplied definitional unfolding of `semiContDistProcessNoise`. -/
theorem semiContDistProcessNoise_def :
    semiContDistProcessNoise = fun t ω ↦ ω.1 t := by rfl

/-- Evaluation of `semiContDistProcessNoise`. -/
@[simp, grind =] theorem semiContDistProcessNoise_apply (t : ℕ) (ω : SemiContDistSampleSpace) :
    semiContDistProcessNoise t ω = ω.1 t := by rfl

/-- Exploration control input coordinate $u_t(\omega) = \eta_t(\omega) = \omega_2(t)$ on
`SemiContDistSampleSpace`. -/
def semiContDistExplorationNoise (t : ℕ) (ω : SemiContDistSampleSpace) :
    EuclideanSpace ℝ (Fin 1) := ω.2 t

/-- Unapplied definitional unfolding of `semiContDistExplorationNoise`. -/
theorem semiContDistExplorationNoise_def :
    semiContDistExplorationNoise = fun t ω ↦ ω.2 t := by rfl

/-- Evaluation of `semiContDistExplorationNoise`. -/
@[simp, grind =] theorem semiContDistExplorationNoise_apply (t : ℕ)
    (ω : SemiContDistSampleSpace) : semiContDistExplorationNoise t ω = ω.2 t := by rfl

private lemma ae_semiContDistStepMeasure :
    ∀ᵐ z ∂semiContDistStepMeasure,
      (z.ofLp 0 = -Real.pi ∨ z.ofLp 0 = Real.pi) ∧ z.ofLp 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  let piLaw : Measure (Fin 2 → ℝ) :=
    Measure.pi fun i : Fin 2 ↦ if i = 0 then rademacherPiMeasure else uniformIntervalMeasure
  have hae0 : ∀ᵐ x : Fin 2 → ℝ ∂piLaw, x 0 = -Real.pi ∨ x 0 = Real.pi := by
    have hmp := measurePreserving_eval
      (fun i : Fin 2 ↦ if i = 0 then rademacherPiMeasure else uniformIntervalMeasure) 0
    have hmap0 : piLaw.map (fun f : Fin 2 → ℝ ↦ f 0) = rademacherPiMeasure := hmp.map_eq
    have hset : MeasurableSet ({y : ℝ | y = -Real.pi ∨ y = Real.pi}) :=
      (measurableSet_singleton (-Real.pi)).union (measurableSet_singleton Real.pi)
    exact ae_of_map_mem (measurable_pi_apply 0) hmap0 hset ae_mem_neg_pi_or_pi_rademacherPiMeasure
  have hae1 : ∀ᵐ x : Fin 2 → ℝ ∂piLaw, x 1 ∈ Set.Icc (-1 : ℝ) 1 := by
    have hmp := measurePreserving_eval
      (fun i : Fin 2 ↦ if i = 0 then rademacherPiMeasure else uniformIntervalMeasure) 1
    have hmap1 : piLaw.map (fun f : Fin 2 → ℝ ↦ f 1) = uniformIntervalMeasure := hmp.map_eq
    exact ae_of_map_mem (measurable_pi_apply 1) hmap1 measurableSet_Icc
      ae_mem_Icc_uniformIntervalMeasure
  have hmeas_target : MeasurableSet
      {z : EuclideanSpace ℝ (Fin 2) |
        ¬((z.ofLp 0 = -Real.pi ∨ z.ofLp 0 = Real.pi) ∧ z.ofLp 1 ∈ Set.Icc (-1 : ℝ) 1)} :=
    ((((measurableSet_singleton (-Real.pi)).union (measurableSet_singleton Real.pi)).preimage
        (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable).inter
      (measurableSet_Icc.preimage
        (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable)).compl
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ⁻¹'
      {z : EuclideanSpace ℝ (Fin 2) |
        ¬((z.ofLp 0 = -Real.pi ∨ z.ofLp 0 = Real.pi) ∧ z.ofLp 1 ∈ Set.Icc (-1 : ℝ) 1)} =
      {x : Fin 2 → ℝ | ¬((x 0 = -Real.pi ∨ x 0 = Real.pi) ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.toLp_apply]
  rw [ae_iff, semiContDistStepMeasure_def,
    Measure.map_apply (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable hmeas_target, hpre]
  exact ae_iff.mp (hae0.and hae1)

private lemma ae_norm_ofLp_le_pi_semiContDistStepMeasure :
    ∀ᵐ z ∂semiContDistStepMeasure, ‖z.ofLp‖ ≤ Real.pi := by
  refine ae_semiContDistStepMeasure.mono fun z ⟨hz0, hz1⟩ ↦ ?_
  rw [pi_norm_le_iff_of_nonneg Real.pi_pos.le]
  intro i
  fin_cases i
  · rcases hz0 with h | h <;> simp [h, abs_of_pos Real.pi_pos]
  · have h1 : |z.ofLp 1| ≤ 1 := abs_le.mpr hz1
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    simpa [Real.norm_eq_abs] using h1.trans hpi

private lemma map_coord_semiContDistStepMeasure (i : Fin 2) :
    semiContDistStepMeasure.map (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp i) =
      if i = 0 then rademacherPiMeasure else uniformIntervalMeasure := by
  have hmeas_i : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable
  rw [semiContDistStepMeasure_def,
    Measure.map_map hmeas_i (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable]
  exact (measurePreserving_eval
    (fun j : Fin 2 ↦ if j = 0 then rademacherPiMeasure else uniformIntervalMeasure) i).map_eq

private lemma integral_id_semiContDistStepMeasure :
    ∫ z : EuclideanSpace ℝ (Fin 2), z ∂semiContDistStepMeasure = 0 := by
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z) semiContDistStepMeasure :=
    Integrable.of_bound continuous_id.aestronglyMeasurable (Real.sqrt 2 * Real.pi)
      (ae_norm_ofLp_le_pi_semiContDistStepMeasure.mono fun _ hz ↦
        norm_le_sqrt_two_mul_of_norm_ofLp_le Real.pi_pos.le hz)
  ext i
  let pi_i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcomm := pi_i.integral_comp_comm hint
  change pi_i (∫ z, z ∂semiContDistStepMeasure) = 0
  rw [← hcomm]
  have hm := integral_map_of_stronglyMeasurable (μ := semiContDistStepMeasure)
    pi_i.continuous.measurable continuous_id.stronglyMeasurable
  have hmap := map_coord_semiContDistStepMeasure i
  change semiContDistStepMeasure.map pi_i =
    if i = 0 then rademacherPiMeasure else uniformIntervalMeasure at hmap
  rw [hmap] at hm
  simp only [id_eq] at hm
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, integral_id_rademacherPiMeasure] at hm
    exact hm.symm
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
      integral_id_uniformIntervalMeasure] at hm
    exact hm.symm

private lemma covMatrix_semiContDistStepMeasure :
    ((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      TauCeti.covMatrix semiContDistStepMeasure := by
  have hm_all : ∀ i : Fin 2,
      MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp i) 2 semiContDistStepMeasure := fun i ↦
    MemLp.of_bound
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.aestronglyMeasurable
      Real.pi (ae_norm_ofLp_le_pi_semiContDistStepMeasure.mono fun z hz ↦
        (norm_le_pi_norm z.ofLp i).trans hz)
  have hcov_eq : TauCeti.covMatrix semiContDistStepMeasure =
      Matrix.diagonal ![Real.pi ^ 2, (1 / 3 : ℝ)] := by
    ext i j
    rw [TauCeti.covMatrix_apply]
    fin_cases i <;> fin_cases j
    · change cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0,
          fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0; semiContDistStepMeasure] = Real.pi ^ 2
      have hm0 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) :=
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable
      have hmean0 : ∫ z : EuclideanSpace ℝ (Fin 2), z.ofLp 0 ∂semiContDistStepMeasure = 0 := by
        have hm := integral_map_of_stronglyMeasurable (μ := semiContDistStepMeasure)
          hm0 continuous_id.stronglyMeasurable
        rw [map_coord_semiContDistStepMeasure] at hm
        simpa [integral_id_rademacherPiMeasure] using hm.symm
      rw [ProbabilityTheory.covariance_self hm0.aemeasurable,
        ProbabilityTheory.variance_eq_integral hm0.aemeasurable, hmean0]
      simp only [sub_zero]
      have hsq := integral_map_of_stronglyMeasurable (μ := semiContDistStepMeasure)
        hm0 (continuous_pow 2).stronglyMeasurable
      rw [map_coord_semiContDistStepMeasure] at hsq
      simpa [integral_sq_rademacherPiMeasure] using hsq.symm
    · have hind_pi : ProbabilityTheory.iIndepFun (fun (k : Fin 2) (x : Fin 2 → ℝ) ↦ x k)
          (Measure.pi fun k : Fin 2 ↦
            if k = 0 then rademacherPiMeasure else uniformIntervalMeasure) :=
        ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
      have hind_01 : ProbabilityTheory.IndepFun
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0)
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) semiContDistStepMeasure := by
        rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
        intro s t hs ht
        have hsi : MeasurableSet ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) ⁻¹' s) :=
          hs.preimage (EuclideanSpace.proj (0 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable
        have htj : MeasurableSet ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) ⁻¹' t) :=
          ht.preimage (EuclideanSpace.proj (1 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable
        rw [semiContDistStepMeasure_def,
          Measure.map_apply (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable (hsi.inter htj),
          Measure.map_apply (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable hsi,
          Measure.map_apply (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable htj]
        exact ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp
          (hind_pi.indepFun (by decide : (0 : Fin 2) ≠ 1)) s t hs ht
      simpa using hind_01.covariance_eq_zero (hm_all 0) (hm_all 1)
    · have hind_pi : ProbabilityTheory.iIndepFun (fun (k : Fin 2) (x : Fin 2 → ℝ) ↦ x k)
          (Measure.pi fun k : Fin 2 ↦
            if k = 0 then rademacherPiMeasure else uniformIntervalMeasure) :=
        ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
      have hind_10 : ProbabilityTheory.IndepFun
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1)
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) semiContDistStepMeasure := by
        rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
        intro s t hs ht
        have hsi : MeasurableSet ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) ⁻¹' s) :=
          hs.preimage (EuclideanSpace.proj (1 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable
        have htj : MeasurableSet ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) ⁻¹' t) :=
          ht.preimage (EuclideanSpace.proj (0 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable
        rw [semiContDistStepMeasure_def,
          Measure.map_apply (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable (hsi.inter htj),
          Measure.map_apply (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable hsi,
          Measure.map_apply (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable htj]
        exact ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp
          (hind_pi.indepFun (by decide : (1 : Fin 2) ≠ 0)) s t hs ht
      simpa using hind_10.covariance_eq_zero (hm_all 1) (hm_all 0)
    · change cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1,
          fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1; semiContDistStepMeasure] = (1 / 3 : ℝ)
      have hm1 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) :=
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable
      have hmean1 : ∫ z : EuclideanSpace ℝ (Fin 2), z.ofLp 1 ∂semiContDistStepMeasure = 0 := by
        have hm := integral_map_of_stronglyMeasurable (μ := semiContDistStepMeasure)
          hm1 continuous_id.stronglyMeasurable
        rw [map_coord_semiContDistStepMeasure] at hm
        simpa [integral_id_uniformIntervalMeasure] using hm.symm
      rw [ProbabilityTheory.covariance_self hm1.aemeasurable,
        ProbabilityTheory.variance_eq_integral hm1.aemeasurable, hmean1]
      simp only [sub_zero]
      have hsq := integral_map_of_stronglyMeasurable (μ := semiContDistStepMeasure)
        hm1 (continuous_pow 2).stronglyMeasurable
      rw [map_coord_semiContDistStepMeasure] at hsq
      simpa [integral_sq_uniformIntervalMeasure] using hsq.symm
  rw [hcov_eq, Matrix.le_iff]
  have hdiff : Matrix.diagonal ![Real.pi ^ 2, (1 / 3 : ℝ)] -
      ((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![Real.pi ^ 2 - 1 / 4, (1 / 12 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [hdiff]
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  fin_cases i
  · change 0 ≤ Real.pi ^ 2 - 1 / 4
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    nlinarith
  · change 0 ≤ (1 / 12 : ℝ)
    norm_num

/-- **Counterexample 1 (non-semi-continuous disturbance)**: `semiContDistProcessNoise` and
`semiContDistExplorationNoise` under `semiContDistNoiseMeasure` satisfy all conditions of
`SatisfiesNoiseAssumptions` (with $\sigma_w = \sigma_\eta = 1/2$, $\kappa_w = \sqrt{2}\pi$,
$\kappa_\eta = 1$, $w_{\max} = \pi$, $\eta_{\max} = 1$, including semi-continuity of $\eta_t$),
except that $w_t$ is not semi-continuous. -/
theorem semiContDist_satisfies_all_except_semiContinuous_w :
    ((∀ t, Measurable (semiContDistProcessNoise t)) ∧
      (∀ t, Measurable (semiContDistExplorationNoise t))) ∧
    (ProbabilityTheory.iIndepFun semiContDistProcessNoise semiContDistNoiseMeasure ∧
      (∀ t, ProbabilityTheory.IdentDistrib
        (semiContDistProcessNoise t) (semiContDistProcessNoise 0)
        semiContDistNoiseMeasure semiContDistNoiseMeasure)) ∧
    (ProbabilityTheory.iIndepFun semiContDistExplorationNoise semiContDistNoiseMeasure ∧
      (∀ t, ProbabilityTheory.IdentDistrib
        (semiContDistExplorationNoise t) (semiContDistExplorationNoise 0)
        semiContDistNoiseMeasure semiContDistNoiseMeasure)) ∧
    ProbabilityTheory.IndepFun
      (fun ω (t : ℕ) ↦ semiContDistProcessNoise t ω)
      (fun ω (t : ℕ) ↦ semiContDistExplorationNoise t ω) semiContDistNoiseMeasure ∧
    (0 < (1 / 2 : ℝ) ∧ 0 < (1 / 2 : ℝ) ∧ 0 ≤ Real.sqrt 2 * Real.pi ∧ 0 ≤ (1 : ℝ)) ∧
    ((∀ t, ∫ ω, semiContDistProcessNoise t ω ∂semiContDistNoiseMeasure = 0) ∧
      (∀ t, ∫ ω, semiContDistExplorationNoise t ω ∂semiContDistNoiseMeasure = 0)) ∧
    (∀ t, ((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      TauCeti.covMatrix (semiContDistNoiseMeasure.map (semiContDistProcessNoise t))) ∧
    (∀ t, ((1 / 2 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤
      TauCeti.covMatrix (semiContDistNoiseMeasure.map (semiContDistExplorationNoise t))) ∧
    (∀ t (u : EuclideanSpace ℝ (Fin 2)), ‖u‖ = 1 →
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪u, semiContDistProcessNoise t ω⟫_ℝ)
        ⟨(Real.sqrt 2 * Real.pi) ^ 2, sq_nonneg _⟩ semiContDistNoiseMeasure) ∧
    (∀ t (v : EuclideanSpace ℝ (Fin 1)), ‖v‖ = 1 →
      ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪v, semiContDistExplorationNoise t ω⟫_ℝ)
        ⟨(1 : ℝ) ^ 2, sq_nonneg _⟩ semiContDistNoiseMeasure) ∧
    (0 ≤ Real.pi ∧ 0 ≤ (1 : ℝ) ∧
      (∀ t, ∀ᵐ ω ∂semiContDistNoiseMeasure, ‖(semiContDistProcessNoise t ω).ofLp‖ ≤ Real.pi) ∧
      (∀ t, ∀ᵐ ω ∂semiContDistNoiseMeasure, ‖(semiContDistExplorationNoise t ω).ofLp‖ ≤ 1)) ∧
    (∀ t, (semiContDistNoiseMeasure.map (semiContDistExplorationNoise t)).IsSemiContinuous
      volume) := by
  have hmp_fst : MeasurePreserving Prod.fst semiContDistNoiseMeasure
      (Measure.infinitePi fun _ : ℕ ↦ semiContDistStepMeasure) := by
    rw [semiContDistNoiseMeasure_def]; exact measurePreserving_fst
  have hmp_snd : MeasurePreserving Prod.snd semiContDistNoiseMeasure
      (Measure.infinitePi fun _ : ℕ ↦ uniformBoxMeasure 1) := by
    rw [semiContDistNoiseMeasure_def]; exact measurePreserving_snd
  obtain ⟨hw_meas, _, hw_iid, hw_mean, hw_cov, hw_subg, hw_bnd⟩ :=
    infinitePi_coord_properties measurable_fst hmp_fst (by positivity)
      integral_id_semiContDistStepMeasure covMatrix_semiContDistStepMeasure
      (ae_norm_ofLp_le_pi_semiContDistStepMeasure.mono fun _ hz ↦
        norm_le_sqrt_two_mul_of_norm_ofLp_le Real.pi_pos.le hz)
      ae_norm_ofLp_le_pi_semiContDistStepMeasure
  obtain ⟨hbox_mean, hbox_cov, hbox_l2, hbox_linf, hbox_sc⟩ := uniformBoxMeasure_one_props
  obtain ⟨hη_meas, hη_map, hη_iid, hη_mean, hη_cov, hη_subg, hη_bnd⟩ :=
    infinitePi_coord_properties measurable_snd hmp_snd zero_le_one
      hbox_mean hbox_cov hbox_l2 hbox_linf
  refine ⟨⟨hw_meas, hη_meas⟩, hw_iid, hη_iid, indepFun_fst_snd_prod _ _,
    ⟨by norm_num, by norm_num, by positivity, zero_le_one⟩,
    ⟨hw_mean, hη_mean⟩, hw_cov, hη_cov, hw_subg, hη_subg,
    ⟨Real.pi_pos.le, zero_le_one, hw_bnd, hη_bnd⟩, fun t ↦ ?_⟩
  change (semiContDistNoiseMeasure.map (fun ω : SemiContDistSampleSpace ↦ ω.2 t)).IsSemiContinuous
    volume
  rw [hη_map t]
  exact hbox_sc

/-- The law of `semiContDistProcessNoise t` is NOT semi-continuous with respect to Lebesgue
measure on $\mathbb{R}^2$ for any $t \ge 0$, because it concentrates full probability $1$ on the
Lebesgue-null union of two lines $\{-\pi, \pi\} \times \mathbb{R}$. -/
theorem not_isSemiContinuous_semiContDistProcessNoise (t : ℕ) :
    ¬ (semiContDistNoiseMeasure.map (semiContDistProcessNoise t)).IsSemiContinuous
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hmp_fst : MeasurePreserving Prod.fst semiContDistNoiseMeasure
      (Measure.infinitePi fun _ : ℕ ↦ semiContDistStepMeasure) := by
    rw [semiContDistNoiseMeasure_def]; exact measurePreserving_fst
  have hmap_w : semiContDistNoiseMeasure.map (semiContDistProcessNoise t) =
      semiContDistStepMeasure := by
    have hcomp : semiContDistProcessNoise t =
        (fun f : ℕ → EuclideanSpace ℝ (Fin 2) ↦ f t) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply t) measurable_fst, hmp_fst.map_eq,
      Measure.infinitePi_map_eval]
  rw [hmap_w]
  intro hsc
  let E0 : Set ℝ := {y : ℝ | y = -Real.pi ∨ y = Real.pi}
  let E_pi : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 ↦ if i = 0 then E0 else Set.univ
  let E : Set (EuclideanSpace ℝ (Fin 2)) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) '' E_pi
  have hE0_meas : MeasurableSet E0 :=
    (measurableSet_singleton (-Real.pi)).union (measurableSet_singleton Real.pi)
  have hE_pi_meas : MeasurableSet E_pi :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> simp [hE0_meas]
  have hE_meas : MeasurableSet E :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding.measurableSet_image.mpr hE_pi_meas
  have hE0_vol : (volume : Measure ℝ) E0 = 0 := by
    have hfin : E0.Finite := (Set.finite_singleton (-Real.pi)).union (Set.finite_singleton Real.pi)
    exact hfin.measure_zero volume
  have hE_pi_vol : (volume : Measure (Fin 2 → ℝ)) E_pi = 0 := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    simp [hE0_vol]
  have hE_vol : (volume : Measure (EuclideanSpace ℝ (Fin 2))) E = 0 := by
    have hvol_eq : (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
        (volume : Measure (Fin 2 → ℝ)).map (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) :=
      (PiLp.volume_preserving_toLp (Fin 2)).map_eq.symm
    rw [hvol_eq, Measure.map_apply (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable hE_meas,
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).injective.preimage_image E_pi, hE_pi_vol]
  have hlt := hsc.lt_univ hE_meas hE_vol
  have huniv : semiContDistStepMeasure Set.univ = 1 := measure_univ
  have hE_eq_one : semiContDistStepMeasure E = 1 := by
    have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ⁻¹' E = E_pi :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).injective.preimage_image E_pi
    rw [semiContDistStepMeasure_def,
      Measure.map_apply (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable hE_meas, hpre]
    dsimp only [E_pi]
    rw [Measure.pi_pi]
    have h0_prob : rademacherPiMeasure E0 = 1 := by
      have hcompl : rademacherPiMeasure E0ᶜ = 0 :=
        ae_iff.mp ae_mem_neg_pi_or_pi_rademacherPiMeasure
      have hsum := measure_add_measure_compl (μ := rademacherPiMeasure) hE0_meas
      rwa [hcompl, add_zero, measure_univ] at hsum
    have h1_prob : uniformIntervalMeasure Set.univ = 1 := measure_univ
    simp [Fin.prod_univ_two, h0_prob, h1_prob]
  rw [hE_eq_one, huniv] at hlt
  exact lt_irrefl (1 : ℝ≥0∞) hlt

/-- Along any open-loop trajectory of `semiContCounterexampleSys` where $w_{t,0} \in \{-\pi, \pi\}$
for all $t \ge 0$, the first state coordinate satisfies $\alpha_t \in \{-\pi, \pi\}$ for every
$t \ge 1$. -/
theorem semiContDist_alpha_mem_neg_pi_or_pi
    {w : ℕ → EuclideanSpace ℝ (Fin 2)} {η : ℕ → EuclideanSpace ℝ (Fin 1)}
    (hw : ∀ t, (w t).ofLp 0 = -Real.pi ∨ (w t).ofLp 0 = Real.pi)
    {t : ℕ} (ht : 1 ≤ t) :
    (semiContCounterexampleSys.openLoopTrajectory w η t).ofLp 0 = -Real.pi ∨
      (semiContCounterexampleSys.openLoopTrajectory w η t).ofLp 0 = Real.pi := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction k with
  | zero =>
    simp only [LPNSystem.openLoopTrajectory_succ, LPNSystem.openLoopTrajectory_zero,
      semiContCounterexampleSys_step_ofLp_zero, WithLp.ofLp_zero, Pi.zero_apply, Real.sin_zero,
      mul_zero, zero_add]
    exact hw 0
  | succ k ih =>
    have hk : 1 ≤ k + 1 := by omega
    have hsin : Real.sin ((semiContCounterexampleSys.openLoopTrajectory w η (k + 1)).ofLp 0) =
      0 := by
      rcases ih hk with h | h
      · rw [h]; simp
      · rw [h]; simp
    rw [LPNSystem.openLoopTrajectory_succ, semiContCounterexampleSys_step_ofLp_zero, hsin,
      mul_zero, zero_add]
    exact hw (k + 1)

/-- Along any open-loop trajectory of `semiContCounterexampleSys` with $w_{t,0} \in \{-\pi, \pi\}$,
the first feature $\sin(\alpha_t)$ vanishes for all $t \ge 0$. -/
theorem semiContDist_sin_alpha_eq_zero
    {w : ℕ → EuclideanSpace ℝ (Fin 2)} {η : ℕ → EuclideanSpace ℝ (Fin 1)}
    (hw : ∀ t, (w t).ofLp 0 = -Real.pi ∨ (w t).ofLp 0 = Real.pi) (t : ℕ) :
    Real.sin ((semiContCounterexampleSys.openLoopTrajectory w η t).ofLp 0) = 0 := by
  cases t with
  | zero => simp
  | succ t =>
    rcases semiContDist_alpha_mem_neg_pi_or_pi hw (by omega : 1 ≤ t + 1) with h | h
    · rw [h]; simp
    · rw [h]; simp

/-- Almost surely under `semiContDistNoiseMeasure`, $\sin(\alpha_t) = 0$ for all $t \ge 0$. -/
theorem ae_semiContDist_sin_alpha_eq_zero :
    ∀ᵐ ω ∂semiContDistNoiseMeasure, ∀ t : ℕ,
      Real.sin ((semiContCounterexampleSys.openLoopTrajectory
        (fun s ↦ semiContDistProcessNoise s ω)
        (fun s ↦ semiContDistExplorationNoise s ω) t).ofLp 0) = 0 := by
  have hmp_fst : MeasurePreserving Prod.fst semiContDistNoiseMeasure
      (Measure.infinitePi fun _ : ℕ ↦ semiContDistStepMeasure) := by
    rw [semiContDistNoiseMeasure_def]; exact measurePreserving_fst
  have hw_meas : ∀ t, Measurable (semiContDistProcessNoise t) :=
    fun t ↦ (measurable_pi_apply t).comp measurable_fst
  have hmap_w : ∀ t, semiContDistNoiseMeasure.map (semiContDistProcessNoise t) =
      semiContDistStepMeasure := fun t ↦ by
    have hcomp : semiContDistProcessNoise t =
        (fun f : ℕ → EuclideanSpace ℝ (Fin 2) ↦ f t) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply t) measurable_fst, hmp_fst.map_eq,
      Measure.infinitePi_map_eval]
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z : EuclideanSpace ℝ (Fin 2) | z.ofLp 0 = -Real.pi ∨ z.ofLp 0 = Real.pi}
  have hS : MeasurableSet S :=
    ((measurableSet_singleton (-Real.pi)).union (measurableSet_singleton Real.pi)).preimage
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable
  have hae_step : ∀ t, ∀ᵐ ω ∂semiContDistNoiseMeasure,
      (semiContDistProcessNoise t ω).ofLp 0 = -Real.pi ∨
        (semiContDistProcessNoise t ω).ofLp 0 = Real.pi := fun t ↦
    ae_of_map_mem (hw_meas t) (hmap_w t) hS (ae_semiContDistStepMeasure.mono fun _ hz ↦ hz.1)
  filter_upwards [ae_all_iff.mpr hae_step] with ω hω t
  exact semiContDist_sin_alpha_eq_zero hω t

/-- **LSE unidentifiability in Section 6.2 (non-semi-continuous disturbance)**: whenever
$w_{t,0} \in \{-\pi, \pi\}$ for all $t \ge 0$, the minimum-norm LSE assigns $0$ to both $a_*$ and
$b_*$ (column $0$ of $\hat{\Theta}$) for every horizon $T$, and replacing column $0$ of any
least-squares estimator $\hat{\Theta}$ by $(a, b)^\intercal$ for arbitrary $a, b \in \mathbb{R}$
preserves `IsLPNLeastSquaresEstimator`. -/
theorem semiContDist_lse_unidentifiable
    {w : ℕ → EuclideanSpace ℝ (Fin 2)} {η : ℕ → EuclideanSpace ℝ (Fin 1)}
    (hw : ∀ t, (w t).ofLp 0 = -Real.pi ∨ (w t).ofLp 0 = Real.pi) (T : ℕ) :
    let x := semiContCounterexampleSys.openLoopTrajectory w η
    let z := semiContCounterexampleSys.openLoopStateAction w η
    (lpnMinNormLSE semiContCounterexampleFeatures z x T 0 0 = 0 ∧
      lpnMinNormLSE semiContCounterexampleFeatures z x T 1 0 = 0) ∧
      (∀ (Θ_hat : Matrix (Fin 2) (Fin 3) ℝ) (a b : ℝ),
        IsLPNLeastSquaresEstimator semiContCounterexampleFeatures z x T
          (Matrix.of ![![a, Θ_hat 0 1, Θ_hat 0 2], ![b, Θ_hat 1 1, Θ_hat 1 2]]) ↔
          IsLPNLeastSquaresEstimator semiContCounterexampleFeatures z x T Θ_hat) ∧
      (∀ a b : ℝ, IsLPNLeastSquaresEstimator semiContCounterexampleFeatures z x T
        (Matrix.of
          ![![a, lpnMinNormLSE semiContCounterexampleFeatures z x T 0 1,
                lpnMinNormLSE semiContCounterexampleFeatures z x T 0 2],
            ![b, lpnMinNormLSE semiContCounterexampleFeatures z x T 1 1,
                lpnMinNormLSE semiContCounterexampleFeatures z x T 1 2]])) := by
  intro x z
  have hzero : ∀ t < T, (semiContCounterexampleFeatures (z t)).ofLp 0 = 0 := fun t _ ↦ by
    simp only [z, LPNSystem.openLoopStateAction_apply, semiContCounterexampleFeatures_ofLp_zero]
    exact semiContDist_sin_alpha_eq_zero hw t
  have hiff : ∀ (Θ_hat : Matrix (Fin 2) (Fin 3) ℝ) (a b : ℝ),
      IsLPNLeastSquaresEstimator semiContCounterexampleFeatures z x T
        (Matrix.of ![![a, Θ_hat 0 1, Θ_hat 0 2], ![b, Θ_hat 1 1, Θ_hat 1 2]]) ↔
        IsLPNLeastSquaresEstimator semiContCounterexampleFeatures z x T Θ_hat :=
    fun Θ_hat a b ↦ isLPNLeastSquaresEstimator_update_col_of_feature_eq_zero hzero fun i j hj ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | rfl
  refine ⟨⟨lpnMinNormLSE_col_eq_zero_of_feature_eq_zero _ _ _ T hzero 0,
      lpnMinNormLSE_col_eq_zero_of_feature_eq_zero _ _ _ T hzero 1⟩, hiff, fun a b ↦ ?_⟩
  exact (hiff _ a b).mpr (isLPNLeastSquaresEstimator_lpnMinNormLSE _ _ _ T)

/-- **SME unidentifiability in Section 6.2 (non-semi-continuous disturbance)**: whenever
$w_{t,0} \in \{-\pi, \pi\}$ and $\|w_t\|_\infty \le \pi$ for all $t \ge 0$, the SME uncertainty
set contains `semiContCounterexampleTheta a b (1 / 2) 1` for every $a, b \in \mathbb{R}$ and has
infinite Frobenius diameter (`⊤`) for every horizon $T$. -/
theorem semiContDist_sme_unidentifiable
    {w : ℕ → EuclideanSpace ℝ (Fin 2)} {η : ℕ → EuclideanSpace ℝ (Fin 1)}
    (hw_pi : ∀ t, (w t).ofLp 0 = -Real.pi ∨ (w t).ofLp 0 = Real.pi)
    (hw_bnd : ∀ t, ‖(w t).ofLp‖ ≤ Real.pi) (T : ℕ) :
    let x := semiContCounterexampleSys.openLoopTrajectory w η
    let z := semiContCounterexampleSys.openLoopStateAction w η
    let U := ProbabilityTheory.smeUncertaintySet
      (fun t ↦ semiContCounterexampleFeatures (z t)) (fun t ↦ x (t + 1)) Real.pi T
    (∀ a b : ℝ, semiContCounterexampleTheta a b (1 / 2) 1 ∈ U) ∧
      ProbabilityTheory.smeDiameter U = ⊤ := by
  intro x z U
  have hzero : ∀ t < T, (semiContCounterexampleFeatures (z t)).ofLp 0 = 0 := fun t _ ↦ by
    simp only [z, LPNSystem.openLoopStateAction_apply, semiContCounterexampleFeatures_ofLp_zero]
    exact semiContDist_sin_alpha_eq_zero hw_pi t
  have hstar_mem : semiContCounterexampleSys.Θ_star ∈ U := by
    refine ProbabilityTheory.mem_smeUncertaintySet_of_noise_le (fun t _ ↦ ?_) (fun t _ ↦ hw_bnd t)
    simp [x, z, LPNSystem.openLoopTrajectory_succ, LPNSystem.step_apply]
  have hmem : ∀ a b : ℝ, semiContCounterexampleTheta a b (1 / 2) 1 ∈ U := fun a b ↦ by
    have hcol : ∀ (i : Fin 2) (j : Fin 3), j ≠ 0 →
        semiContCounterexampleTheta a b (1 / 2) 1 i j = semiContCounterexampleSys.Θ_star i j := by
      intro i j hj
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | rfl
    exact (mem_smeUncertaintySet_update_col_of_feature_eq_zero hzero hcol).mpr hstar_mem
  refine ⟨hmem, smeDiameter_eq_top_of_update_col_mem (Θ := semiContCounterexampleSys.Θ_star)
    0 0 fun a ↦ ?_⟩
  have heq : (Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
      if j = 0 then (if i = 0 then a else semiContCounterexampleSys.Θ_star i 0)
      else semiContCounterexampleSys.Θ_star i j) =
      semiContCounterexampleTheta a (1 / 2) (1 / 2) 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [heq]
  exact hmem a (1 / 2)

end NonSemiContinuousDisturbance

end Papers.arxiv_2608_29908
