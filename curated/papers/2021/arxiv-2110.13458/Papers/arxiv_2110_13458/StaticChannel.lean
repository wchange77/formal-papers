module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Krikidis, Constantinos Psomas,
   "Estimation-Energy Tradeoff for Scalar Gauss-Markov Signals with Kalman Filtering",
   arXiv:2110.13458 (v1), https://arxiv.org/abs/2110.13458. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Scalar Gauss-Markov Signals over a Static Channel with Power Splitting

This module formalizes the static-channel signal and observation model, sequential scalar complex
Kalman filter equations, measure-theoretic MSE tracking, asymptotic MMSE convergence, and
monotonicity properties from Ioannis Krikidis and Constantinos Psomas,
*"Estimation-Energy Tradeoff for Scalar Gauss-Markov Signals with Kalman Filtering"*
(`arXiv:2110.13458v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_13458.stateSeq`, `Papers.arxiv_2110_13458.stateSeq_eq_add_sum`,
  `Papers.arxiv_2110_13458.obsSeq`, `Papers.arxiv_2110_13458.harvestBranchObs`,
  `Papers.arxiv_2110_13458.harvestSignalComponent`, `Papers.arxiv_2110_13458.effObsNoise`,
  `Papers.arxiv_2110_13458.basebandObs`, `Papers.arxiv_2110_13458.basebandObs_eq`,
  `Papers.arxiv_2110_13458.effNoiseVar`,
  `Papers.arxiv_2110_13458.integral_normSq_effObsNoise`:
  Gauss-Markov state recursion, power-splitting observation model, and effective noise variance.
* `Papers.arxiv_2110_13458.predMmseStep`, `Papers.arxiv_2110_13458.kalmanGainFromPred`,
  `Papers.arxiv_2110_13458.updMmseFromPred`, `Papers.arxiv_2110_13458.updMmseStep`,
  `Papers.arxiv_2110_13458.one_sub_kalmanGainFromPred_mul_predMmseStep`,
  `Papers.arxiv_2110_13458.kalmanGainFromPred_isMin_posteriorMse`,
  `Papers.arxiv_2110_13458.staticMmse`, `Papers.arxiv_2110_13458.staticPredMmse`,
  `Papers.arxiv_2110_13458.staticKalmanGain`, `Papers.arxiv_2110_13458.staticPredEst`,
  `Papers.arxiv_2110_13458.staticUpdEst`,
  `Papers.arxiv_2110_13458.integral_normSq_sub_staticPredEst_and_staticUpdEst`:
  Sequential scalar complex Kalman filter equations, linear MMSE optimality, and measure-theoretic
  prediction/update MSE identities.
* `Papers.arxiv_2110_13458.quadQ1`, `Papers.arxiv_2110_13458.quadQ2`,
  `Papers.arxiv_2110_13458.quadQ3`, `Papers.arxiv_2110_13458.printedAsympMmse`,
  `Papers.arxiv_2110_13458.printedAsympMmse_lt_zero`,
  `Papers.arxiv_2110_13458.printedAsympMmse_fig2_counterexample`,
  `Papers.arxiv_2110_13458.asympMmse`,
  `Papers.arxiv_2110_13458.asympMmse_eq_div_two_mul_quadQ1`,
  `Papers.arxiv_2110_13458.updMmseStep_asympMmse`,
  `Papers.arxiv_2110_13458.updMmseStep_fixed_iff_eq_asympMmse`,
  `Papers.arxiv_2110_13458.asympMmse_zero_rho`,
  `Papers.arxiv_2110_13458.tendsto_staticMmse_atTop`,
  `Papers.arxiv_2110_13458.staticMmse_antitone_of_ge`,
  `Papers.arxiv_2110_13458.staticMmse_monotone_of_le`,
  `Papers.arxiv_2110_13458.staticMmse_le_of_le_sigmaUSq`,
  `Papers.arxiv_2110_13458.asympMmse_le_of_le_sigmaUSq`,
  `Papers.arxiv_2110_13458.asympMmse_effNoiseVar_le_of_le_rho`:
  Steady-state quadratic equation, printed-denominator counterexample, repaired asymptotic MMSE,
  convergence $M(n|n) \to M(\infty)$, and monotonicity in $n$, $\rho$, and $\sigma_u^2$.

## Source correspondence

* Section II-A, lines 60–97 (``–``, ``): `stateSeq`, `obsSeq`,
  `harvestBranchObs`, `harvestSignalComponent`, `effObsNoise`, `basebandObs`, `effNoiseVar`,
  `predMmseStep`, `kalmanGainFromPred`, `updMmseFromPred`, `updMmseStep`, `staticMmse`,
  `staticPredMmse`, `staticKalmanGain`, `staticPredEst`, `staticUpdEst`,
  `integral_normSq_sub_staticPredEst_and_staticUpdEst`, `quadQ1`, `quadQ2`, `quadQ3`,
  `printedAsympMmse`, `asympMmse`, `tendsto_staticMmse_atTop`.
* Section III, lines 224–228: `staticMmse_antitone_of_ge`, `staticMmse_monotone_of_le`,
  `staticMmse_le_of_le_rho`, `staticMmse_effNoiseVar_le_of_le_rho`,
  `staticMmse_le_of_le_sigmaUSq`, `asympMmse_le_of_le_sigmaUSq`,
  `asympMmse_effNoiseVar_le_of_le_rho`.

## Formalization notes

* In Section II-A, Equation (10) (``, line 91 of `krikidis_WCL2021-1706.tex`,
  `arXiv:2110.13458v1`), the quadratic root of $Q_1 M(\infty)^2 + Q_2 M(\infty) + Q_3 = 0$ is
  printed with denominator $2 Q_3$, which is strictly negative for $\rho > 0, |h|^2 > 0, a \ne 0,
  |a| < 1, \sigma_u^2 > 0, \sigma_e^2 > 0$ (`printedAsympMmse_lt_zero`,
  `printedAsympMmse_fig2_counterexample`). The unique nonnegative root has denominator $2 Q_1$
  (rationalized as `asympMmse` and proved equal to $(-Q_2 + \sqrt{Q_2^2 - 4 Q_1 Q_3}) / (2 Q_1)$
  in `asympMmse_eq_div_two_mul_quadQ1`).
-/

public section

namespace Papers.arxiv_2110_13458

open scoped BigOperators
open MeasureTheory Filter

/-! ### Section 1: Signal and Power-Splitting Observation Model -/

/-- First-order scalar complex Gauss-Markov state sequence $x(n) = a x(n-1) + u(n)$ for $n \ge 0$
with initial state $x(-1) = x_{\mathrm{init}}$. -/
def stateSeq (a : ℝ) (xInit : ℂ) (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => (a : ℂ) * xInit + u 0
  | n + 1 => (a : ℂ) * stateSeq a xInit u n + u (n + 1)
@[simp, grind =] theorem stateSeq_zero (a : ℝ) (xInit : ℂ) (u : ℕ → ℂ) :
    stateSeq a xInit u 0 = (a : ℂ) * xInit + u 0 := by rfl
@[simp, grind =] theorem stateSeq_succ (a : ℝ) (xInit : ℂ) (u : ℕ → ℂ) (n : ℕ) :
    stateSeq a xInit u (n + 1) = (a : ℂ) * stateSeq a xInit u n + u (n + 1) := by rfl
theorem stateSeq_def (a : ℝ) (xInit : ℂ) (u : ℕ → ℂ) (n : ℕ) :
    stateSeq a xInit u n = Nat.casesOn n ((a : ℂ) * xInit + u 0)
      (fun m => (a : ℂ) * stateSeq a xInit u m + u (m + 1)) := by cases n <;> rfl

/-- Closed-form unrolling $x(n) = a^{n+1} x(-1) + \sum_{k=0}^{n} a^{n-k} u(k)$. -/
theorem stateSeq_eq_add_sum (a : ℝ) (xInit : ℂ) (u : ℕ → ℂ) (n : ℕ) :
    stateSeq a xInit u n =
      (a : ℂ) ^ (n + 1) * xInit + ∑ k ∈ Finset.range (n + 1), (a : ℂ) ^ (n - k) * u k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stateSeq_succ, ih]
    have hsum : (a : ℂ) * ∑ k ∈ Finset.range (n + 1), (a : ℂ) ^ (n - k) * u k =
        ∑ k ∈ Finset.range (n + 1), (a : ℂ) ^ (n + 1 - k) * u k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), pow_succ']; ring
    rw [Finset.sum_range_succ (fun k => (a : ℂ) ^ (n + 1 - k) * u k),
      Nat.sub_self, pow_zero, one_mul, ← hsum, pow_succ']; ring

/-- Received signal sequence $y(n) = h x(n) + v(n)$ over a static complex channel
$h \in \mathbb{C}$. -/
def obsSeq (h : ℂ) (x v : ℕ → ℂ) (n : ℕ) : ℂ := h * x n + v n
theorem obsSeq_def (h : ℂ) (x v : ℕ → ℂ) (n : ℕ) : obsSeq h x v n = h * x n + v n := by rfl
@[simp, grind =] theorem obsSeq_apply (h : ℂ) (x v : ℕ → ℂ) (n : ℕ) :
    obsSeq h x v n = h * x n + v n := by rfl

/-- Energy-harvesting branch signal $\sqrt{1 - \rho}\,y(n)$ produced by the power splitter. -/
noncomputable def harvestBranchObs (ρ : ℝ) (y : ℕ → ℂ) (n : ℕ) : ℂ := (Real.sqrt (1 - ρ) : ℂ) * y n
theorem harvestBranchObs_def (ρ : ℝ) (y : ℕ → ℂ) (n : ℕ) :
    harvestBranchObs ρ y n = (Real.sqrt (1 - ρ) : ℂ) * y n := by rfl
@[simp, grind =] theorem harvestBranchObs_apply (ρ : ℝ) (y : ℕ → ℂ) (n : ℕ) :
    harvestBranchObs ρ y n = (Real.sqrt (1 - ρ) : ℂ) * y n := by rfl

/-- Signal component $\sqrt{1 - \rho}\,h x(n)$ entering the energy-harvesting branch. -/
noncomputable def harvestSignalComponent (ρ : ℝ) (h : ℂ) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  (Real.sqrt (1 - ρ) : ℂ) * h * x n
theorem harvestSignalComponent_def (ρ : ℝ) (h : ℂ) (x : ℕ → ℂ) (n : ℕ) :
    harvestSignalComponent ρ h x n = (Real.sqrt (1 - ρ) : ℂ) * h * x n := by rfl
@[simp, grind =] theorem harvestSignalComponent_apply (ρ : ℝ) (h : ℂ) (x : ℕ → ℂ) (n : ℕ) :
    harvestSignalComponent ρ h x n = (Real.sqrt (1 - ρ) : ℂ) * h * x n := by rfl

/-- Equivalent baseband observation noise $e(n) = \sqrt{\rho}\,v(n) + q(n)$. -/
noncomputable def effObsNoise (ρ : ℝ) (v q : ℕ → ℂ) (n : ℕ) : ℂ := (Real.sqrt ρ : ℂ) * v n + q n
theorem effObsNoise_def (ρ : ℝ) (v q : ℕ → ℂ) (n : ℕ) :
    effObsNoise ρ v q n = (Real.sqrt ρ : ℂ) * v n + q n := by rfl
@[simp, grind =] theorem effObsNoise_apply (ρ : ℝ) (v q : ℕ → ℂ) (n : ℕ) :
    effObsNoise ρ v q n = (Real.sqrt ρ : ℂ) * v n + q n := by rfl

/-- Baseband observation $y'(n) = \sqrt{\rho}\,y(n) + q(n)$ at the estimation branch. -/
noncomputable def basebandObs (ρ : ℝ) (h : ℂ) (x v q : ℕ → ℂ) (n : ℕ) : ℂ :=
  (Real.sqrt ρ : ℂ) * obsSeq h x v n + q n
theorem basebandObs_def (ρ : ℝ) (h : ℂ) (x v q : ℕ → ℂ) (n : ℕ) :
    basebandObs ρ h x v q n = (Real.sqrt ρ : ℂ) * obsSeq h x v n + q n := by rfl

/-- Baseband observation decomposition $y'(n) = \sqrt{\rho}\,h x(n) + e(n)$. -/
theorem basebandObs_eq (ρ : ℝ) (h : ℂ) (x v q : ℕ → ℂ) (n : ℕ) :
    basebandObs ρ h x v q n = (Real.sqrt ρ : ℂ) * h * x n + effObsNoise ρ v q n := by
  simp only [basebandObs, obsSeq, effObsNoise]; ring

/-- Effective observation noise variance $\sigma_e^2 = \rho \sigma_v^2 + \sigma_q^2$. -/
def effNoiseVar (ρ σvSq σqSq : ℝ) : ℝ := ρ * σvSq + σqSq
theorem effNoiseVar_def (ρ σvSq σqSq : ℝ) : effNoiseVar ρ σvSq σqSq = ρ * σvSq + σqSq := by rfl
@[simp, grind =] theorem effNoiseVar_apply (ρ σvSq σqSq : ℝ) :
    effNoiseVar ρ σvSq σqSq = ρ * σvSq + σqSq := by rfl
theorem effNoiseVar_pos {ρ σvSq σqSq : ℝ} (hρ : 0 ≤ ρ) (hσv : 0 ≤ σvSq) (hσq : 0 < σqSq) :
    0 < effNoiseVar ρ σvSq σqSq := by unfold effNoiseVar; linarith [mul_nonneg hρ hσv]

private theorem normSq_real_mul_add (c : ℝ) (z w : ℂ) :
    Complex.normSq ((c : ℂ) * z + w) =
      c ^ 2 * Complex.normSq z + Complex.normSq w + 2 * c * (z * star w).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private theorem normSq_sqrt_mul_add {ρ : ℝ} (hρ : 0 ≤ ρ) (z w : ℂ) :
    Complex.normSq ((Real.sqrt ρ : ℂ) * z + w) =
      ρ * Complex.normSq z + Complex.normSq w + 2 * Real.sqrt ρ * (z * star w).re := by
  rw [normSq_real_mul_add, Real.sq_sqrt hρ]

/-- Measure-theoretic second-moment identity $\int \|\sqrt{\rho}\,V + Q\|^2\,d\mu =
\rho \sigma_v^2 + \sigma_q^2$ for orthogonal noise variables $V, Q : \Omega \to \mathbb{C}$. -/
theorem integral_normSq_effObsNoise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {V Q : Ω → ℂ} {ρ σvSq σqSq : ℝ} (hρ : 0 ≤ ρ)
    (hV_int : Integrable (fun ω => Complex.normSq (V ω)) μ)
    (hQ_int : Integrable (fun ω => Complex.normSq (Q ω)) μ)
    (hVQ_int : Integrable (fun ω => (V ω * star (Q ω)).re) μ)
    (hV : ∫ ω, Complex.normSq (V ω) ∂μ = σvSq) (hQ : ∫ ω, Complex.normSq (Q ω) ∂μ = σqSq)
    (hVQ : ∫ ω, (V ω * star (Q ω)).re ∂μ = 0) :
    ∫ ω, Complex.normSq ((Real.sqrt ρ : ℂ) * V ω + Q ω) ∂μ = effNoiseVar ρ σvSq σqSq := by
  have h1 : Integrable (fun ω => ρ * Complex.normSq (V ω) + Complex.normSq (Q ω)) μ :=
    (hV_int.const_mul ρ).add hQ_int
  have h2 : Integrable (fun ω => 2 * Real.sqrt ρ * (V ω * star (Q ω)).re) μ :=
    hVQ_int.const_mul (2 * Real.sqrt ρ)
  calc
    ∫ ω, Complex.normSq ((Real.sqrt ρ : ℂ) * V ω + Q ω) ∂μ
      = ∫ ω, ((ρ * Complex.normSq (V ω) + Complex.normSq (Q ω)) +
          2 * Real.sqrt ρ * (V ω * star (Q ω)).re) ∂μ :=
        integral_congr_ae (ae_of_all μ fun ω => normSq_sqrt_mul_add hρ (V ω) (Q ω))
    _ = (∫ ω, (ρ * Complex.normSq (V ω) + Complex.normSq (Q ω)) ∂μ) +
          ∫ ω, (2 * Real.sqrt ρ * (V ω * star (Q ω)).re) ∂μ := integral_add h1 h2
    _ = effNoiseVar ρ σvSq σqSq := by
        rw [integral_add (hV_int.const_mul ρ) hQ_int, integral_const_mul, integral_const_mul,
          hV, hQ, hVQ]; unfold effNoiseVar; ring

/-! ### Section 2: Sequential Scalar Complex Kalman Filter Equations -/

/-- One-step Kalman prediction MMSE map $M(n|n-1) = a^2 M(n-1|n-1) + \sigma_u^2$. -/
def predMmseStep (a σuSq mPrev : ℝ) : ℝ := a ^ 2 * mPrev + σuSq
theorem predMmseStep_def (a σuSq mPrev : ℝ) :
    predMmseStep a σuSq mPrev = a ^ 2 * mPrev + σuSq := by rfl
@[simp, grind =] theorem predMmseStep_apply (a σuSq mPrev : ℝ) :
    predMmseStep a σuSq mPrev = a ^ 2 * mPrev + σuSq := by rfl

/-- Scalar complex Kalman gain
$K(n) = \frac{M(n|n-1)\sqrt{\rho}\,h^*}{\sigma_e^2 + \rho |h|^2 M(n|n-1)}$. -/
noncomputable def kalmanGainFromPred (ρ σeSq : ℝ) (h : ℂ) (mPred : ℝ) : ℂ :=
  ((mPred * Real.sqrt ρ : ℝ) : ℂ) * star h / ((σeSq + ρ * Complex.normSq h * mPred : ℝ) : ℂ)
theorem kalmanGainFromPred_def (ρ σeSq : ℝ) (h : ℂ) (mPred : ℝ) :
    kalmanGainFromPred ρ σeSq h mPred = ((mPred * Real.sqrt ρ : ℝ) : ℂ) * star h /
      ((σeSq + ρ * Complex.normSq h * mPred : ℝ) : ℂ) := by rfl

/-- Updated MMSE $M(n|n) = \frac{\sigma_e^2 M(n|n-1)}{\sigma_e^2 + \rho |h|^2 M(n|n-1)}$ from
prediction MMSE $M(n|n-1)$. -/
noncomputable def updMmseFromPred (ρ σeSq : ℝ) (h : ℂ) (mPred : ℝ) : ℝ :=
  (σeSq * mPred) / (σeSq + ρ * Complex.normSq h * mPred)
theorem updMmseFromPred_def (ρ σeSq : ℝ) (h : ℂ) (mPred : ℝ) :
    updMmseFromPred ρ σeSq h mPred = (σeSq * mPred) / (σeSq + ρ * Complex.normSq h * mPred) := by
  rfl

/-- Composite one-step updated MMSE map
$M(n|n) = \frac{a^2 \sigma_e^2 M(n-1|n-1) + \sigma_e^2 \sigma_u^2}
{\sigma_e^2 + \rho |h|^2 (a^2 M(n-1|n-1) + \sigma_u^2)}$. -/
noncomputable def updMmseStep (a σuSq σeSq ρ hNormSq mPrev : ℝ) : ℝ :=
  (a ^ 2 * σeSq * mPrev + σeSq * σuSq) / (σeSq + ρ * hNormSq * (a ^ 2 * mPrev + σuSq))
theorem updMmseStep_def (a σuSq σeSq ρ hNormSq mPrev : ℝ) :
    updMmseStep a σuSq σeSq ρ hNormSq mPrev =
      (a ^ 2 * σeSq * mPrev + σeSq * σuSq) / (σeSq + ρ * hNormSq * (a ^ 2 * mPrev + σuSq)) := by
  rfl

theorem updMmseFromPred_predMmseStep (a σuSq σeSq ρ mPrev : ℝ) (h : ℂ) :
    updMmseFromPred ρ σeSq h (predMmseStep a σuSq mPrev) =
      updMmseStep a σuSq σeSq ρ (Complex.normSq h) mPrev := by
  unfold updMmseFromPred predMmseStep updMmseStep; congr 1; ring

/-- Complex algebraic identity relating $(1 - K(n)\sqrt{\rho}\,h) M(n|n-1)$ to `updMmseStep`. -/
theorem one_sub_kalmanGainFromPred_mul_predMmseStep
    (a σuSq σeSq ρ mPrev : ℝ) (h : ℂ) (hρ : 0 ≤ ρ)
    (hden : σeSq + ρ * Complex.normSq h * (a ^ 2 * mPrev + σuSq) ≠ 0) :
    ((1 : ℂ) - kalmanGainFromPred ρ σeSq h (predMmseStep a σuSq mPrev) *
      (Real.sqrt ρ : ℂ) * h) * (predMmseStep a σuSq mPrev : ℂ) =
    (updMmseStep a σuSq σeSq ρ (Complex.normSq h) mPrev : ℂ) := by
  unfold kalmanGainFromPred predMmseStep updMmseStep
  set mPred : ℝ := a ^ 2 * mPrev + σuSq; set D : ℝ := σeSq + ρ * Complex.normSq h * mPred
  have hstar : star h * h = (Complex.normSq h : ℂ) := by
    rw [Complex.star_def, _root_.mul_comm, Complex.mul_conj]
  have hsqrt : (Real.sqrt ρ : ℂ) * (Real.sqrt ρ : ℂ) = (ρ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hρ]
  have hnum : ((mPred * Real.sqrt ρ : ℝ) : ℂ) * star h / (D : ℂ) * (Real.sqrt ρ : ℂ) * h =
      ((ρ * Complex.normSq h * mPred : ℝ) : ℂ) / (D : ℂ) := by
    calc
      ((mPred * Real.sqrt ρ : ℝ) : ℂ) * star h / (D : ℂ) * (Real.sqrt ρ : ℂ) * h
        = ((mPred : ℂ) * ((Real.sqrt ρ : ℂ) * (Real.sqrt ρ : ℂ)) * (star h * h)) / (D : ℂ) := by
          push_cast; ring
      _ = ((ρ * Complex.normSq h * mPred : ℝ) : ℂ) / (D : ℂ) := by
          rw [hsqrt, hstar]; push_cast; ring
  have hcast : ((1 : ℂ) - ((ρ * Complex.normSq h * mPred : ℝ) : ℂ) / (D : ℂ)) * (mPred : ℂ) =
      (((1 - (ρ * Complex.normSq h * mPred) / D) * mPred : ℝ) : ℂ) := by push_cast; ring
  rw [hnum, hcast]; congr 1
  rw [sub_div' hden, div_mul_eq_mul_div, div_eq_div_iff hden hden]; dsimp [D, mPred]; ring

/-- Completing-the-square decomposition of the posterior linear estimation MSE around the Kalman
gain. -/
theorem posteriorLinearMse_eq_updMmseFromPred_add
    (ρ σeSq : ℝ) (h : ℂ) (mPred : ℝ) (K : ℂ) (hρ : 0 ≤ ρ)
    (hden : σeSq + ρ * Complex.normSq h * mPred ≠ 0) :
    Complex.normSq (1 - K * (Real.sqrt ρ : ℂ) * h) * mPred + Complex.normSq K * σeSq =
      updMmseFromPred ρ σeSq h mPred +
        (σeSq + ρ * Complex.normSq h * mPred) *
          Complex.normSq (K - kalmanGainFromPred ρ σeSq h mPred) := by
  unfold updMmseFromPred kalmanGainFromPred
  set D : ℝ := σeSq + ρ * Complex.normSq h * mPred
  have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ
  have hnorm_h : h.re ^ 2 + h.im ^ 2 = Complex.normSq h := by simp [Complex.normSq_apply, sq]
  have hre : (K - ((mPred * Real.sqrt ρ : ℝ) : ℂ) * star h / (D : ℂ)).re =
      (K.re * D - mPred * Real.sqrt ρ * h.re) / D := by
    simp only [Complex.sub_re, Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re]; rw [sub_div' hden]; ring
  have him : (K - ((mPred * Real.sqrt ρ : ℝ) : ℂ) * star h / (D : ℂ)).im =
      (K.im * D + mPred * Real.sqrt ρ * h.im) / D := by
    simp only [Complex.sub_im, Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_im]; rw [sub_div' hden]; ring
  have hK : D * Complex.normSq (K - ((mPred * Real.sqrt ρ : ℝ) : ℂ) * star h / (D : ℂ)) =
      ((K.re * D - mPred * Real.sqrt ρ * h.re) ^ 2 +
        (K.im * D + mPred * Real.sqrt ρ * h.im) ^ 2) / D := by
    rw [Complex.normSq_apply, hre, him, div_mul_div_comm, div_mul_div_comm, ← add_div,
      ← sq, ← sq, ← div_div, mul_div_cancel₀ _ hden]
  have h1 : Complex.normSq (1 - K * (Real.sqrt ρ : ℂ) * h) =
      (1 - Real.sqrt ρ * (K.re * h.re - K.im * h.im)) ^ 2 +
        (Real.sqrt ρ * (K.re * h.im + K.im * h.re)) ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hKnorm : Complex.normSq K = K.re ^ 2 + K.im ^ 2 := by simp [Complex.normSq_apply, sq]
  rw [hK, h1, hKnorm, ← add_div, eq_div_iff hden]
  have hpoly :
      (((1 - Real.sqrt ρ * (K.re * h.re - K.im * h.im)) ^ 2 +
          (Real.sqrt ρ * (K.re * h.im + K.im * h.re)) ^ 2) * mPred +
        (K.re ^ 2 + K.im ^ 2) * σeSq) * D =
      σeSq * mPred + ((K.re * D - mPred * Real.sqrt ρ * h.re) ^ 2 +
        (K.im * D + mPred * Real.sqrt ρ * h.im) ^ 2) +
        mPred * (Real.sqrt ρ ^ 2 - ρ) * (h.re ^ 2 + h.im ^ 2) *
          ((K.re ^ 2 + K.im ^ 2) * D - mPred) := by dsimp [D]; rw [← hnorm_h]; ring
  rw [hpoly, hsq, sub_self]; ring

/-- Linear MMSE optimality of the Kalman gain `kalmanGainFromPred`. -/
theorem kalmanGainFromPred_isMin_posteriorMse
    (ρ σeSq : ℝ) (h : ℂ) (mPred : ℝ) (K : ℂ)
    (hρ : 0 ≤ ρ) (hσe : 0 < σeSq) (hm : 0 ≤ mPred) :
    updMmseFromPred ρ σeSq h mPred ≤
        Complex.normSq (1 - K * (Real.sqrt ρ : ℂ) * h) * mPred + Complex.normSq K * σeSq ∧
      (Complex.normSq (1 - K * (Real.sqrt ρ : ℂ) * h) * mPred + Complex.normSq K * σeSq =
        updMmseFromPred ρ σeSq h mPred ↔ K = kalmanGainFromPred ρ σeSq h mPred) := by
  have hD_pos : 0 < σeSq + ρ * Complex.normSq h * mPred := by
    linarith [mul_nonneg (mul_nonneg hρ (Complex.normSq_nonneg h)) hm]
  rw [posteriorLinearMse_eq_updMmseFromPred_add ρ σeSq h mPred K hρ (ne_of_gt hD_pos)]
  refine ⟨?_, ?_⟩
  · linarith [mul_nonneg (le_of_lt hD_pos)
      (Complex.normSq_nonneg (K - kalmanGainFromPred ρ σeSq h mPred))]
  · refine ⟨fun heq => ?_, fun hK => by rw [hK]; simp⟩
    have hmul_zero : (σeSq + ρ * Complex.normSq h * mPred) *
        Complex.normSq (K - kalmanGainFromPred ρ σeSq h mPred) = 0 := by linarith
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp
      ((mul_eq_zero.mp hmul_zero).resolve_left (ne_of_gt hD_pos)))

/-- Sequential updated MMSE trajectory $M(n|n)$ for $n \ge 0$ with $M(-1|-1) = \sigma_0^2$. -/
noncomputable def staticMmse (a σ0Sq σuSq σeSq ρ hNormSq : ℝ) : ℕ → ℝ
  | 0 => updMmseStep a σuSq σeSq ρ hNormSq σ0Sq
  | n + 1 => updMmseStep a σuSq σeSq ρ hNormSq (staticMmse a σ0Sq σuSq σeSq ρ hNormSq n)
@[simp, grind =] theorem staticMmse_zero (a σ0Sq σuSq σeSq ρ hNormSq : ℝ) :
    staticMmse a σ0Sq σuSq σeSq ρ hNormSq 0 = updMmseStep a σuSq σeSq ρ hNormSq σ0Sq := by rfl
@[simp, grind =] theorem staticMmse_succ (a σ0Sq σuSq σeSq ρ hNormSq : ℝ) (n : ℕ) :
    staticMmse a σ0Sq σuSq σeSq ρ hNormSq (n + 1) =
      updMmseStep a σuSq σeSq ρ hNormSq (staticMmse a σ0Sq σuSq σeSq ρ hNormSq n) := by rfl
theorem staticMmse_def (a σ0Sq σuSq σeSq ρ hNormSq : ℝ) (n : ℕ) :
    staticMmse a σ0Sq σuSq σeSq ρ hNormSq n = Nat.casesOn n (updMmseStep a σuSq σeSq ρ hNormSq σ0Sq)
      (fun m => updMmseStep a σuSq σeSq ρ hNormSq (staticMmse a σ0Sq σuSq σeSq ρ hNormSq m)) := by
  cases n <;> rfl

/-- Sequential prediction MMSE trajectory $M(n|n-1)$ for $n \ge 0$ with $M(-1|-1) = \sigma_0^2$. -/
noncomputable def staticPredMmse (a σ0Sq σuSq σeSq ρ hNormSq : ℝ) : ℕ → ℝ
  | 0 => predMmseStep a σuSq σ0Sq
  | n + 1 => predMmseStep a σuSq (staticMmse a σ0Sq σuSq σeSq ρ hNormSq n)
@[simp, grind =] theorem staticPredMmse_zero (a σ0Sq σuSq σeSq ρ hNormSq : ℝ) :
    staticPredMmse a σ0Sq σuSq σeSq ρ hNormSq 0 = predMmseStep a σuSq σ0Sq := by rfl
@[simp, grind =] theorem staticPredMmse_succ (a σ0Sq σuSq σeSq ρ hNormSq : ℝ) (n : ℕ) :
    staticPredMmse a σ0Sq σuSq σeSq ρ hNormSq (n + 1) =
      predMmseStep a σuSq (staticMmse a σ0Sq σuSq σeSq ρ hNormSq n) := by rfl
theorem staticPredMmse_def (a σ0Sq σuSq σeSq ρ hNormSq : ℝ) (n : ℕ) :
    staticPredMmse a σ0Sq σuSq σeSq ρ hNormSq n = Nat.casesOn n (predMmseStep a σuSq σ0Sq)
      (fun m => predMmseStep a σuSq (staticMmse a σ0Sq σuSq σeSq ρ hNormSq m)) := by
  cases n <;> rfl
theorem staticMmse_eq_updMmseFromPred (a σ0Sq σuSq σeSq ρ : ℝ) (h : ℂ) (n : ℕ) :
    staticMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) n =
      updMmseFromPred ρ σeSq h (staticPredMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) n) := by
  cases n <;> exact (updMmseFromPred_predMmseStep a σuSq σeSq ρ _ h).symm

/-- Sequential Kalman gain trajectory $K(n)$ at time index $n \ge 0$. -/
noncomputable def staticKalmanGain (a σ0Sq σuSq σeSq ρ : ℝ) (h : ℂ) (n : ℕ) : ℂ :=
  kalmanGainFromPred ρ σeSq h (staticPredMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) n)
theorem staticKalmanGain_def (a σ0Sq σuSq σeSq ρ : ℝ) (h : ℂ) (n : ℕ) :
    staticKalmanGain a σ0Sq σuSq σeSq ρ h n =
      kalmanGainFromPred ρ σeSq h (staticPredMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) n) := by
  rfl
@[simp, grind =] theorem staticKalmanGain_apply (a σ0Sq σuSq σeSq ρ : ℝ) (h : ℂ) (n : ℕ) :
    staticKalmanGain a σ0Sq σuSq σeSq ρ h n =
      kalmanGainFromPred ρ σeSq h (staticPredMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) n) := by
  rfl

/-- Sequential updated state estimate $\hat{x}(n|n)$ for $n \ge 0$ with $\hat{x}(-1|-1) = \mu_0$. -/
noncomputable def staticUpdEst (a σ0Sq σuSq σeSq ρ : ℝ) (h μ0 : ℂ) (y' : ℕ → ℂ) : ℕ → ℂ
  | 0 =>
    let xPred := (a : ℂ) * μ0
    xPred + staticKalmanGain a σ0Sq σuSq σeSq ρ h 0 * (y' 0 - (Real.sqrt ρ : ℂ) * h * xPred)
  | n + 1 =>
    let xPred := (a : ℂ) * staticUpdEst a σ0Sq σuSq σeSq ρ h μ0 y' n
    xPred + staticKalmanGain a σ0Sq σuSq σeSq ρ h (n + 1) *
      (y' (n + 1) - (Real.sqrt ρ : ℂ) * h * xPred)

/-- Sequential predicted state estimate $\hat{x}(n|n-1) = a \hat{x}(n-1|n-1)$ for $n \ge 0$. -/
noncomputable def staticPredEst (a σ0Sq σuSq σeSq ρ : ℝ) (h μ0 : ℂ) (y' : ℕ → ℂ) : ℕ → ℂ
  | 0 => (a : ℂ) * μ0
  | n + 1 => (a : ℂ) * staticUpdEst a σ0Sq σuSq σeSq ρ h μ0 y' n
@[simp, grind =] theorem staticPredEst_zero (a σ0Sq σuSq σeSq ρ : ℝ) (h μ0 : ℂ) (y' : ℕ → ℂ) :
    staticPredEst a σ0Sq σuSq σeSq ρ h μ0 y' 0 = (a : ℂ) * μ0 := by rfl
@[simp, grind =] theorem staticPredEst_succ (a σ0Sq σuSq σeSq ρ : ℝ) (h μ0 : ℂ) (y' : ℕ → ℂ)
    (n : ℕ) : staticPredEst a σ0Sq σuSq σeSq ρ h μ0 y' (n + 1) =
      (a : ℂ) * staticUpdEst a σ0Sq σuSq σeSq ρ h μ0 y' n := by rfl

/-- Kalman measurement correction equation
$\hat{x}(n|n) = \hat{x}(n|n-1) + K(n)[y'(n) - \sqrt{\rho}\,h \hat{x}(n|n-1)]$. -/
theorem staticUpdEst_eq (a σ0Sq σuSq σeSq ρ : ℝ) (h μ0 : ℂ) (y' : ℕ → ℂ) (n : ℕ) :
    staticUpdEst a σ0Sq σuSq σeSq ρ h μ0 y' n =
      staticPredEst a σ0Sq σuSq σeSq ρ h μ0 y' n +
        staticKalmanGain a σ0Sq σuSq σeSq ρ h n *
          (y' n - (Real.sqrt ρ : ℂ) * h * staticPredEst a σ0Sq σuSq σeSq ρ h μ0 y' n) := by
  cases n <;> rfl

theorem predMmseStep_nonneg {a σuSq mPrev : ℝ} (hσu : 0 ≤ σuSq) (hm : 0 ≤ mPrev) :
    0 ≤ predMmseStep a σuSq mPrev := by unfold predMmseStep; positivity
theorem predMmseStep_pos {a σuSq mPrev : ℝ} (hσu : 0 < σuSq) (hm : 0 ≤ mPrev) :
    0 < predMmseStep a σuSq mPrev := by unfold predMmseStep; linarith [mul_nonneg (sq_nonneg a) hm]
private theorem updMmseStep_den_pos {a σuSq σeSq ρ hNormSq mPrev : ℝ}
    (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (hm : 0 ≤ mPrev) :
    0 < σeSq + ρ * hNormSq * (a ^ 2 * mPrev + σuSq) := by
  linarith [mul_nonneg (mul_nonneg hρ hh) (add_nonneg (mul_nonneg (sq_nonneg a) hm) hσu)]
theorem updMmseStep_nonneg {a σuSq σeSq ρ hNormSq mPrev : ℝ}
    (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (hm : 0 ≤ mPrev) :
    0 ≤ updMmseStep a σuSq σeSq ρ hNormSq mPrev := by
  unfold updMmseStep
  exact div_nonneg (by positivity) (le_of_lt (updMmseStep_den_pos hσu hσe hρ hh hm))
theorem updMmseStep_pos {a σuSq σeSq ρ hNormSq mPrev : ℝ}
    (hσu : 0 < σuSq) (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (hm : 0 ≤ mPrev) :
    0 < updMmseStep a σuSq σeSq ρ hNormSq mPrev := by
  unfold updMmseStep; have h1 : 0 ≤ a ^ 2 * σeSq * mPrev := by positivity
  exact div_pos (by linarith [mul_pos hσe hσu]) (updMmseStep_den_pos (le_of_lt hσu) hσe hρ hh hm)
theorem staticMmse_nonneg {a σ0Sq σuSq σeSq ρ hNormSq : ℝ}
    (hσ0 : 0 ≤ σ0Sq) (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (n : ℕ) :
    0 ≤ staticMmse a σ0Sq σuSq σeSq ρ hNormSq n := by
  induction n with
  | zero => exact updMmseStep_nonneg hσu hσe hρ hh hσ0
  | succ n ih => exact updMmseStep_nonneg hσu hσe hρ hh ih
theorem staticMmse_pos {a σ0Sq σuSq σeSq ρ hNormSq : ℝ}
    (hσ0 : 0 ≤ σ0Sq) (hσu : 0 < σuSq) (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (n : ℕ) :
    0 < staticMmse a σ0Sq σuSq σeSq ρ hNormSq n := by
  cases n with
  | zero => exact updMmseStep_pos hσu hσe hρ hh hσ0
  | succ n =>
    exact updMmseStep_pos hσu hσe hρ hh (staticMmse_nonneg hσ0 (le_of_lt hσu) hσe hρ hh n)
theorem staticPredMmse_nonneg {a σ0Sq σuSq σeSq ρ hNormSq : ℝ}
    (hσ0 : 0 ≤ σ0Sq) (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (n : ℕ) :
    0 ≤ staticPredMmse a σ0Sq σuSq σeSq ρ hNormSq n := by
  cases n with
  | zero => exact predMmseStep_nonneg hσu hσ0
  | succ n => exact predMmseStep_nonneg hσu (staticMmse_nonneg hσ0 hσu hσe hρ hh n)
theorem staticPredMmse_pos {a σ0Sq σuSq σeSq ρ hNormSq : ℝ}
    (hσ0 : 0 ≤ σ0Sq) (hσu : 0 < σuSq) (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (n : ℕ) :
    0 < staticPredMmse a σ0Sq σuSq σeSq ρ hNormSq n := by
  cases n with
  | zero => exact predMmseStep_pos hσu hσ0
  | succ n => exact predMmseStep_pos hσu (staticMmse_nonneg hσ0 (le_of_lt hσu) hσe hρ hh n)

private theorem normSq_mul_add_mul (c1 c2 z w : ℂ) :
    Complex.normSq (c1 * z + c2 * w) =
      Complex.normSq c1 * Complex.normSq z + Complex.normSq c2 * Complex.normSq w +
        2 * ((c1 * star c2) * (z * star w)).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private theorem integrable_and_integral_normSq_linear_comb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {Z W : Ω → ℂ} (c1 c2 : ℂ)
    (hZ : Integrable (fun ω => Complex.normSq (Z ω)) μ)
    (hW : Integrable (fun ω => Complex.normSq (W ω)) μ)
    (hZW_int : Integrable (fun ω => Z ω * star (W ω)) μ)
    (hZW0 : ∫ ω, Z ω * star (W ω) ∂μ = 0) :
    Integrable (fun ω => Complex.normSq (c1 * Z ω + c2 * W ω)) μ ∧
      ∫ ω, Complex.normSq (c1 * Z ω + c2 * W ω) ∂μ =
        Complex.normSq c1 * (∫ ω, Complex.normSq (Z ω) ∂μ) +
          Complex.normSq c2 * (∫ ω, Complex.normSq (W ω) ∂μ) := by
  have hcongr : (fun ω => Complex.normSq (c1 * Z ω + c2 * W ω)) =
      fun ω => (Complex.normSq c1 * Complex.normSq (Z ω) +
          Complex.normSq c2 * Complex.normSq (W ω)) +
        2 * ((c1 * star c2) * (Z ω * star (W ω))).re := by
    ext ω; exact normSq_mul_add_mul c1 c2 (Z ω) (W ω)
  have hcross_c : Integrable (fun ω => (c1 * star c2) * (Z ω * star (W ω))) μ :=
    hZW_int.const_mul (c1 * star c2)
  have hcross_re : Integrable (fun ω => ((c1 * star c2) * (Z ω * star (W ω))).re) μ :=
    Complex.reCLM.integrable_comp hcross_c
  have hcross_int0 : ∫ ω, ((c1 * star c2) * (Z ω * star (W ω))).re ∂μ = 0 := by
    have hcomm := Complex.reCLM.integral_comp_comm hcross_c
    change (∫ ω, ((c1 * star c2) * (Z ω * star (W ω))).re ∂μ) =
      (∫ ω, (c1 * star c2) * (Z ω * star (W ω)) ∂μ).re at hcomm
    rw [hcomm, integral_const_mul, hZW0, mul_zero, Complex.zero_re]
  have h1 : Integrable (fun ω => Complex.normSq c1 * Complex.normSq (Z ω) +
      Complex.normSq c2 * Complex.normSq (W ω)) μ :=
    (hZ.const_mul (Complex.normSq c1)).add (hW.const_mul (Complex.normSq c2))
  have h2 : Integrable (fun ω => 2 * ((c1 * star c2) * (Z ω * star (W ω))).re) μ :=
    hcross_re.const_mul 2
  rw [hcongr]; refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_add (hZ.const_mul _) (hW.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hcross_int0]; ring

private theorem integrable_and_integral_mul_star_linear_comb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {Z W V : Ω → ℂ} (c1 c2 : ℂ)
    (hZV_int : Integrable (fun ω => Z ω * star (V ω)) μ)
    (hWV_int : Integrable (fun ω => W ω * star (V ω)) μ)
    (hZV0 : ∫ ω, Z ω * star (V ω) ∂μ = 0)
    (hWV0 : ∫ ω, W ω * star (V ω) ∂μ = 0) :
    Integrable (fun ω => (c1 * Z ω + c2 * W ω) * star (V ω)) μ ∧
      ∫ ω, (c1 * Z ω + c2 * W ω) * star (V ω) ∂μ = 0 := by
  have hcongr : (fun ω => (c1 * Z ω + c2 * W ω) * star (V ω)) =
      fun ω => c1 * (Z ω * star (V ω)) + c2 * (W ω * star (V ω)) := by
    ext ω; ring
  rw [hcongr]; refine ⟨(hZV_int.const_mul c1).add (hWV_int.const_mul c2), ?_⟩
  rw [integral_add (hZV_int.const_mul c1) (hWV_int.const_mul c2),
    integral_const_mul, integral_const_mul, hZV0, hWV0]; ring

private theorem integrable_and_integral_mul_star_symm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {Z W : Ω → ℂ}
    (hZW_int : Integrable (fun ω => Z ω * star (W ω)) μ)
    (hZW0 : ∫ ω, Z ω * star (W ω) ∂μ = 0) :
    Integrable (fun ω => W ω * star (Z ω)) μ ∧
      ∫ ω, W ω * star (Z ω) ∂μ = 0 := by
  have hcongr : (fun ω => W ω * star (Z ω)) =
      fun ω => Complex.conjCLE.toContinuousLinearMap (Z ω * star (W ω)) := by
    ext ω; simp [mul_comm]
  rw [hcongr]; refine ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hZW_int, ?_⟩
  rw [Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hZW_int, hZW0, map_zero]

/-- Measure-theoretic sequential Kalman MSE identity: under pairwise complex $L^2$-orthogonality
among the initial error $x(-1) - \mu_0$, process noise $\{u(k)\}$, and effective observation noise
$\{e(k)\}$, the prediction and updated estimation errors of `staticPredEst` and `staticUpdEst`
have exact mean-square errors `staticPredMmse` and `staticMmse` at every time step $n$. -/
theorem integral_normSq_sub_staticPredEst_and_staticUpdEst
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {XInit : Ω → ℂ} {U E : ℕ → Ω → ℂ} {a σ0Sq σuSq σeSq ρ : ℝ} {h μ0 : ℂ}
    (hρ : 0 ≤ ρ) (hσe : 0 < σeSq) (hσ0 : 0 ≤ σ0Sq) (hσu : 0 ≤ σuSq)
    (hX_int : Integrable (fun ω => Complex.normSq (XInit ω - μ0)) μ)
    (hU_int : ∀ k, Integrable (fun ω => Complex.normSq (U k ω)) μ)
    (hE_int : ∀ k, Integrable (fun ω => Complex.normSq (E k ω)) μ)
    (hXU_int : ∀ k, Integrable (fun ω => (XInit ω - μ0) * star (U k ω)) μ)
    (hXE_int : ∀ k, Integrable (fun ω => (XInit ω - μ0) * star (E k ω)) μ)
    (hUU_int : ∀ j k, j ≠ k → Integrable (fun ω => U j ω * star (U k ω)) μ)
    (hEE_int : ∀ j k, j ≠ k → Integrable (fun ω => E j ω * star (E k ω)) μ)
    (hUE_int : ∀ j k, Integrable (fun ω => U j ω * star (E k ω)) μ)
    (hX : ∫ ω, Complex.normSq (XInit ω - μ0) ∂μ = σ0Sq)
    (hU : ∀ k, ∫ ω, Complex.normSq (U k ω) ∂μ = σuSq)
    (hE : ∀ k, ∫ ω, Complex.normSq (E k ω) ∂μ = σeSq)
    (hXU_orth : ∀ k, ∫ ω, (XInit ω - μ0) * star (U k ω) ∂μ = 0)
    (hXE_orth : ∀ k, ∫ ω, (XInit ω - μ0) * star (E k ω) ∂μ = 0)
    (hUU_orth : ∀ j k, j ≠ k → ∫ ω, U j ω * star (U k ω) ∂μ = 0)
    (hEE_orth : ∀ j k, j ≠ k → ∫ ω, E j ω * star (E k ω) ∂μ = 0)
    (hUE_orth : ∀ j k, ∫ ω, U j ω * star (E k ω) ∂μ = 0) (n : ℕ) :
    (∫ ω, Complex.normSq (stateSeq a (XInit ω) (fun j => U j ω) n -
        staticPredEst a σ0Sq σuSq σeSq ρ h μ0
          (fun k => (Real.sqrt ρ : ℂ) * h * stateSeq a (XInit ω) (fun j => U j ω) k + E k ω)
          n) ∂μ =
      staticPredMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) n) ∧
    (∫ ω, Complex.normSq (stateSeq a (XInit ω) (fun j => U j ω) n -
        staticUpdEst a σ0Sq σuSq σeSq ρ h μ0
          (fun k => (Real.sqrt ρ : ℂ) * h * stateSeq a (XInit ω) (fun j => U j ω) k + E k ω)
          n) ∂μ =
      staticMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) n) := by
  let y' : Ω → ℕ → ℂ := fun ω k =>
    (Real.sqrt ρ : ℂ) * h * stateSeq a (XInit ω) (fun j => U j ω) k + E k ω
  let ePred : ℕ → Ω → ℂ := fun m ω =>
    stateSeq a (XInit ω) (fun j => U j ω) m - staticPredEst a σ0Sq σuSq σeSq ρ h μ0 (y' ω) m
  let eUpd : ℕ → Ω → ℂ := fun m ω =>
    stateSeq a (XInit ω) (fun j => U j ω) m - staticUpdEst a σ0Sq σuSq σeSq ρ h μ0 (y' ω) m
  have hupd_step : ∀ m,
      (Integrable (fun ω => Complex.normSq (ePred m ω)) μ ∧
        ∫ ω, Complex.normSq (ePred m ω) ∂μ =
          staticPredMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) m) →
      (∀ k, m < k → Integrable (fun ω => ePred m ω * star (U k ω)) μ ∧
        ∫ ω, ePred m ω * star (U k ω) ∂μ = 0) →
      (∀ k, m ≤ k → Integrable (fun ω => ePred m ω * star (E k ω)) μ ∧
        ∫ ω, ePred m ω * star (E k ω) ∂μ = 0) →
      (Integrable (fun ω => Complex.normSq (eUpd m ω)) μ ∧
        ∫ ω, Complex.normSq (eUpd m ω) ∂μ =
          staticMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) m) ∧
      (∀ k, m < k → Integrable (fun ω => eUpd m ω * star (U k ω)) μ ∧
        ∫ ω, eUpd m ω * star (U k ω) ∂μ = 0) ∧
      (∀ k, m < k → Integrable (fun ω => eUpd m ω * star (E k ω)) μ ∧
        ∫ ω, eUpd m ω * star (E k ω) ∂μ = 0) := by
    intro m ⟨hP_int, hP_val⟩ hPU hPE
    let K := staticKalmanGain a σ0Sq σuSq σeSq ρ h m
    have heUpd_eq : ∀ ω, eUpd m ω =
        (1 - K * (Real.sqrt ρ : ℂ) * h) * ePred m ω + (-K) * E m ω := by
      intro ω; dsimp only [eUpd, ePred, K]; rw [staticUpdEst_eq]; dsimp only [y']; ring
    have hfun : eUpd m = fun ω => (1 - K * (Real.sqrt ρ : ℂ) * h) * ePred m ω + (-K) * E m ω :=
      funext heUpd_eq
    obtain ⟨hPE_int, hPE_zero⟩ := hPE m (le_refl m)
    obtain ⟨hU_int', hU_val'⟩ := integrable_and_integral_normSq_linear_comb μ
      (1 - K * (Real.sqrt ρ : ℂ) * h) (-K) hP_int (hE_int m) hPE_int hPE_zero
    have hmPred_nn : 0 ≤ staticPredMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) m :=
      staticPredMmse_nonneg hσ0 hσu hσe hρ (Complex.normSq_nonneg h) m
    have hden_pos : 0 < σeSq + ρ * Complex.normSq h *
        staticPredMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) m := by
      linarith [mul_nonneg (mul_nonneg hρ (Complex.normSq_nonneg h)) hmPred_nn]
    have hpost := posteriorLinearMse_eq_updMmseFromPred_add ρ σeSq h
      (staticPredMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) m) K hρ (ne_of_gt hden_pos)
    have hK_eq : K - kalmanGainFromPred ρ σeSq h
        (staticPredMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) m) = 0 := by
      dsimp only [K]; rw [staticKalmanGain_apply, sub_self]
    rw [hK_eq, map_zero, mul_zero, add_zero] at hpost
    refine ⟨⟨?_, ?_⟩, fun k hk => ?_, fun k hk => ?_⟩
    · simpa [hfun] using hU_int'
    · rw [hfun, hU_val', hP_val, hE m, Complex.normSq_neg, hpost, staticMmse_eq_updMmseFromPred]
    · obtain ⟨hPU_int, hPU_zero⟩ := hPU k hk
      obtain ⟨hEU_int, hEU_zero⟩ :=
        integrable_and_integral_mul_star_symm μ (hUE_int k m) (hUE_orth k m)
      simpa [hfun] using integrable_and_integral_mul_star_linear_comb μ
        (1 - K * (Real.sqrt ρ : ℂ) * h) (-K) hPU_int hEU_int hPU_zero hEU_zero
    · obtain ⟨hPEk_int, hPEk_zero⟩ := hPE k (le_of_lt hk)
      simpa [hfun] using integrable_and_integral_mul_star_linear_comb μ
        (1 - K * (Real.sqrt ρ : ℂ) * h) (-K) hPEk_int (hEE_int m k (ne_of_lt hk))
        hPEk_zero (hEE_orth m k (ne_of_lt hk))
  have hmain : ∀ m,
      (Integrable (fun ω => Complex.normSq (ePred m ω)) μ ∧
        ∫ ω, Complex.normSq (ePred m ω) ∂μ =
          staticPredMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) m) ∧
      (Integrable (fun ω => Complex.normSq (eUpd m ω)) μ ∧
        ∫ ω, Complex.normSq (eUpd m ω) ∂μ =
          staticMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) m) ∧
      (∀ k, m < k → Integrable (fun ω => eUpd m ω * star (U k ω)) μ ∧
        ∫ ω, eUpd m ω * star (U k ω) ∂μ = 0) ∧
      (∀ k, m < k → Integrable (fun ω => eUpd m ω * star (E k ω)) μ ∧
        ∫ ω, eUpd m ω * star (E k ω) ∂μ = 0) := by
    intro m; induction m with
    | zero =>
      have hePred0 : ePred 0 = fun ω => (a : ℂ) * (XInit ω - μ0) + (1 : ℂ) * U 0 ω := by
        ext ω; dsimp only [ePred]; rw [stateSeq_zero, staticPredEst_zero]; ring
      obtain ⟨hP0_int, hP0_val⟩ := integrable_and_integral_normSq_linear_comb μ (a : ℂ) 1
        hX_int (hU_int 0) (hXU_int 0) (hXU_orth 0)
      have hP0 : Integrable (fun ω => Complex.normSq (ePred 0 ω)) μ ∧
          ∫ ω, Complex.normSq (ePred 0 ω) ∂μ =
            staticPredMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) 0 := by
        refine ⟨by simpa [hePred0] using hP0_int, ?_⟩
        rw [hePred0, hP0_val, hX, hU 0, Complex.normSq_ofReal, map_one, one_mul,
          staticPredMmse_zero, predMmseStep_apply]; ring
      have hPU0 : ∀ k, 0 < k → Integrable (fun ω => ePred 0 ω * star (U k ω)) μ ∧
          ∫ ω, ePred 0 ω * star (U k ω) ∂μ = 0 := by
        intro k hk; rw [hePred0]
        exact integrable_and_integral_mul_star_linear_comb μ (a : ℂ) 1
          (hXU_int k) (hUU_int 0 k (ne_of_lt hk)) (hXU_orth k) (hUU_orth 0 k (ne_of_lt hk))
      have hPE0 : ∀ k, 0 ≤ k → Integrable (fun ω => ePred 0 ω * star (E k ω)) μ ∧
          ∫ ω, ePred 0 ω * star (E k ω) ∂μ = 0 := by
        intro k _; rw [hePred0]
        exact integrable_and_integral_mul_star_linear_comb μ (a : ℂ) 1
          (hXE_int k) (hUE_int 0 k) (hXE_orth k) (hUE_orth 0 k)
      obtain ⟨hU0, hUU0, hUE0⟩ := hupd_step 0 hP0 hPU0 hPE0
      exact ⟨hP0, hU0, hUU0, hUE0⟩
    | succ m ih =>
      obtain ⟨_, ⟨hUm_int, hUm_val⟩, hUU_m, hUE_m⟩ := ih
      have hePredS : ePred (m + 1) = fun ω => (a : ℂ) * eUpd m ω + (1 : ℂ) * U (m + 1) ω := by
        ext ω; dsimp only [ePred, eUpd]; rw [stateSeq_succ, staticPredEst_succ]; ring
      obtain ⟨hUmU_int, hUmU_zero⟩ := hUU_m (m + 1) (Nat.lt_succ_self m)
      obtain ⟨hPS_int, hPS_val⟩ := integrable_and_integral_normSq_linear_comb μ (a : ℂ) 1
        hUm_int (hU_int (m + 1)) hUmU_int hUmU_zero
      have hPS : Integrable (fun ω => Complex.normSq (ePred (m + 1) ω)) μ ∧
          ∫ ω, Complex.normSq (ePred (m + 1) ω) ∂μ =
            staticPredMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) (m + 1) := by
        refine ⟨by simpa [hePredS] using hPS_int, ?_⟩
        rw [hePredS, hPS_val, hUm_val, hU (m + 1), Complex.normSq_ofReal, map_one, one_mul,
          staticPredMmse_succ, predMmseStep_apply]; ring
      have hPUS : ∀ k, m + 1 < k → Integrable (fun ω => ePred (m + 1) ω * star (U k ω)) μ ∧
          ∫ ω, ePred (m + 1) ω * star (U k ω) ∂μ = 0 := by
        intro k hk; obtain ⟨h1, h2⟩ := hUU_m k (Nat.lt_of_succ_lt hk)
        rw [hePredS]
        exact integrable_and_integral_mul_star_linear_comb μ (a : ℂ) 1
          h1 (hUU_int (m + 1) k (ne_of_lt hk)) h2 (hUU_orth (m + 1) k (ne_of_lt hk))
      have hPES : ∀ k, m + 1 ≤ k → Integrable (fun ω => ePred (m + 1) ω * star (E k ω)) μ ∧
          ∫ ω, ePred (m + 1) ω * star (E k ω) ∂μ = 0 := by
        intro k hk; obtain ⟨h1, h2⟩ := hUE_m k (Nat.lt_of_succ_le hk)
        rw [hePredS]
        exact integrable_and_integral_mul_star_linear_comb μ (a : ℂ) 1
          h1 (hUE_int (m + 1) k) h2 (hUE_orth (m + 1) k)
      obtain ⟨hUS, hUUS, hUES⟩ := hupd_step (m + 1) hPS hPUS hPES
      exact ⟨hPS, hUS, hUUS, hUES⟩
  exact ⟨(hmain n).1.2, (hmain n).2.1.2⟩

/-- Prediction MSE identity: the Bochner integral of $\|x(n) - \hat{x}(n|n-1)\|^2$ equals
`staticPredMmse`. -/
theorem integral_normSq_sub_staticPredEst
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {XInit : Ω → ℂ} {U E : ℕ → Ω → ℂ} {a σ0Sq σuSq σeSq ρ : ℝ} {h μ0 : ℂ}
    (hρ : 0 ≤ ρ) (hσe : 0 < σeSq) (hσ0 : 0 ≤ σ0Sq) (hσu : 0 ≤ σuSq)
    (hX_int : Integrable (fun ω => Complex.normSq (XInit ω - μ0)) μ)
    (hU_int : ∀ k, Integrable (fun ω => Complex.normSq (U k ω)) μ)
    (hE_int : ∀ k, Integrable (fun ω => Complex.normSq (E k ω)) μ)
    (hXU_int : ∀ k, Integrable (fun ω => (XInit ω - μ0) * star (U k ω)) μ)
    (hXE_int : ∀ k, Integrable (fun ω => (XInit ω - μ0) * star (E k ω)) μ)
    (hUU_int : ∀ j k, j ≠ k → Integrable (fun ω => U j ω * star (U k ω)) μ)
    (hEE_int : ∀ j k, j ≠ k → Integrable (fun ω => E j ω * star (E k ω)) μ)
    (hUE_int : ∀ j k, Integrable (fun ω => U j ω * star (E k ω)) μ)
    (hX : ∫ ω, Complex.normSq (XInit ω - μ0) ∂μ = σ0Sq)
    (hU : ∀ k, ∫ ω, Complex.normSq (U k ω) ∂μ = σuSq)
    (hE : ∀ k, ∫ ω, Complex.normSq (E k ω) ∂μ = σeSq)
    (hXU_orth : ∀ k, ∫ ω, (XInit ω - μ0) * star (U k ω) ∂μ = 0)
    (hXE_orth : ∀ k, ∫ ω, (XInit ω - μ0) * star (E k ω) ∂μ = 0)
    (hUU_orth : ∀ j k, j ≠ k → ∫ ω, U j ω * star (U k ω) ∂μ = 0)
    (hEE_orth : ∀ j k, j ≠ k → ∫ ω, E j ω * star (E k ω) ∂μ = 0)
    (hUE_orth : ∀ j k, ∫ ω, U j ω * star (E k ω) ∂μ = 0) (n : ℕ) :
    ∫ ω, Complex.normSq (stateSeq a (XInit ω) (fun j => U j ω) n -
        staticPredEst a σ0Sq σuSq σeSq ρ h μ0
          (fun k => (Real.sqrt ρ : ℂ) * h * stateSeq a (XInit ω) (fun j => U j ω) k + E k ω)
          n) ∂μ =
      staticPredMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) n :=
  (integral_normSq_sub_staticPredEst_and_staticUpdEst μ hρ hσe hσ0 hσu hX_int hU_int hE_int
    hXU_int hXE_int hUU_int hEE_int hUE_int hX hU hE hXU_orth hXE_orth hUU_orth hEE_orth
    hUE_orth n).1

/-- Updated MSE identity: the Bochner integral of $\|x(n) - \hat{x}(n|n)\|^2$ equals
`staticMmse`. -/
theorem integral_normSq_sub_staticUpdEst
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {XInit : Ω → ℂ} {U E : ℕ → Ω → ℂ} {a σ0Sq σuSq σeSq ρ : ℝ} {h μ0 : ℂ}
    (hρ : 0 ≤ ρ) (hσe : 0 < σeSq) (hσ0 : 0 ≤ σ0Sq) (hσu : 0 ≤ σuSq)
    (hX_int : Integrable (fun ω => Complex.normSq (XInit ω - μ0)) μ)
    (hU_int : ∀ k, Integrable (fun ω => Complex.normSq (U k ω)) μ)
    (hE_int : ∀ k, Integrable (fun ω => Complex.normSq (E k ω)) μ)
    (hXU_int : ∀ k, Integrable (fun ω => (XInit ω - μ0) * star (U k ω)) μ)
    (hXE_int : ∀ k, Integrable (fun ω => (XInit ω - μ0) * star (E k ω)) μ)
    (hUU_int : ∀ j k, j ≠ k → Integrable (fun ω => U j ω * star (U k ω)) μ)
    (hEE_int : ∀ j k, j ≠ k → Integrable (fun ω => E j ω * star (E k ω)) μ)
    (hUE_int : ∀ j k, Integrable (fun ω => U j ω * star (E k ω)) μ)
    (hX : ∫ ω, Complex.normSq (XInit ω - μ0) ∂μ = σ0Sq)
    (hU : ∀ k, ∫ ω, Complex.normSq (U k ω) ∂μ = σuSq)
    (hE : ∀ k, ∫ ω, Complex.normSq (E k ω) ∂μ = σeSq)
    (hXU_orth : ∀ k, ∫ ω, (XInit ω - μ0) * star (U k ω) ∂μ = 0)
    (hXE_orth : ∀ k, ∫ ω, (XInit ω - μ0) * star (E k ω) ∂μ = 0)
    (hUU_orth : ∀ j k, j ≠ k → ∫ ω, U j ω * star (U k ω) ∂μ = 0)
    (hEE_orth : ∀ j k, j ≠ k → ∫ ω, E j ω * star (E k ω) ∂μ = 0)
    (hUE_orth : ∀ j k, ∫ ω, U j ω * star (E k ω) ∂μ = 0) (n : ℕ) :
    ∫ ω, Complex.normSq (stateSeq a (XInit ω) (fun j => U j ω) n -
        staticUpdEst a σ0Sq σuSq σeSq ρ h μ0
          (fun k => (Real.sqrt ρ : ℂ) * h * stateSeq a (XInit ω) (fun j => U j ω) k + E k ω)
          n) ∂μ =
      staticMmse a σ0Sq σuSq σeSq ρ (Complex.normSq h) n :=
  (integral_normSq_sub_staticPredEst_and_staticUpdEst μ hρ hσe hσ0 hσu hX_int hU_int hE_int
    hXU_int hXE_int hUU_int hEE_int hUE_int hX hU hE hXU_orth hXE_orth hUU_orth hEE_orth
    hUE_orth n).2

/-! ### Section 3: Asymptotic MMSE, Discrepancy Counterexample, Convergence, and Monotonicity -/

/-- Leading quadratic coefficient $Q_1 = \rho |h|^2 a^2$ of the steady-state MMSE equation. -/
def quadQ1 (ρ hNormSq a : ℝ) : ℝ := ρ * hNormSq * a ^ 2
theorem quadQ1_def (ρ hNormSq a : ℝ) : quadQ1 ρ hNormSq a = ρ * hNormSq * a ^ 2 := by rfl
/-- Linear quadratic coefficient $Q_2 = \rho |h|^2 \sigma_u^2 + \sigma_e^2 (1 - a^2)$. -/
def quadQ2 (ρ hNormSq a σuSq σeSq : ℝ) : ℝ := ρ * hNormSq * σuSq + σeSq * (1 - a ^ 2)
theorem quadQ2_def (ρ hNormSq a σuSq σeSq : ℝ) :
    quadQ2 ρ hNormSq a σuSq σeSq = ρ * hNormSq * σuSq + σeSq * (1 - a ^ 2) := by rfl
/-- Constant quadratic coefficient $Q_3 = -\sigma_u^2 \sigma_e^2$. -/
def quadQ3 (σuSq σeSq : ℝ) : ℝ := -σuSq * σeSq
theorem quadQ3_def (σuSq σeSq : ℝ) : quadQ3 σuSq σeSq = -σuSq * σeSq := by rfl

/-- The asymptotic MMSE formula as printed in the paper with denominator $2 Q_3$. -/
noncomputable def printedAsympMmse (ρ hNormSq a σuSq σeSq : ℝ) : ℝ :=
  (-quadQ2 ρ hNormSq a σuSq σeSq + Real.sqrt (quadQ2 ρ hNormSq a σuSq σeSq ^ 2 -
    4 * quadQ1 ρ hNormSq a * quadQ3 σuSq σeSq)) / (2 * quadQ3 σuSq σeSq)
theorem printedAsympMmse_def (ρ hNormSq a σuSq σeSq : ℝ) :
    printedAsympMmse ρ hNormSq a σuSq σeSq = (-quadQ2 ρ hNormSq a σuSq σeSq +
      Real.sqrt (quadQ2 ρ hNormSq a σuSq σeSq ^ 2 -
        4 * quadQ1 ρ hNormSq a * quadQ3 σuSq σeSq)) / (2 * quadQ3 σuSq σeSq) := by rfl

theorem quadQ1_nonneg {ρ hNormSq : ℝ} (a : ℝ) (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) :
    0 ≤ quadQ1 ρ hNormSq a := by unfold quadQ1; positivity
theorem quadQ1_pos {ρ hNormSq a : ℝ} (hρ : 0 < ρ) (hh : 0 < hNormSq) (ha : a ≠ 0) :
    0 < quadQ1 ρ hNormSq a := by unfold quadQ1; positivity
theorem quadQ2_pos {ρ hNormSq a σuSq σeSq : ℝ}
    (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (ha : |a| < 1) (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq) :
    0 < quadQ2 ρ hNormSq a σuSq σeSq := by
  unfold quadQ2
  have ha2 : a ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  linarith [show 0 ≤ ρ * hNormSq * σuSq by positivity, mul_pos hσe (sub_pos.mpr ha2)]
theorem quadQ3_neg {σuSq σeSq : ℝ} (hσu : 0 < σuSq) (hσe : 0 < σeSq) :
    quadQ3 σuSq σeSq < 0 := by unfold quadQ3; nlinarith

/-- Any fixed point $m$ of `updMmseStep` with nonzero denominator satisfies
$Q_1 m^2 + Q_2 m + Q_3 = 0$. -/
theorem quad_eq_zero_of_updMmseStep_fixed {a σuSq σeSq ρ hNormSq m : ℝ}
    (hden : σeSq + ρ * hNormSq * (a ^ 2 * m + σuSq) ≠ 0)
    (hfix : updMmseStep a σuSq σeSq ρ hNormSq m = m) :
    quadQ1 ρ hNormSq a * m ^ 2 + quadQ2 ρ hNormSq a σuSq σeSq * m + quadQ3 σuSq σeSq = 0 := by
  unfold updMmseStep at hfix; have := (div_eq_iff hden).mp hfix
  unfold quadQ1 quadQ2 quadQ3; linarith

/-- For $\rho > 0, |h|^2 > 0, a \ne 0, |a| < 1, \sigma_u^2 > 0, \sigma_e^2 > 0$, the printed
formula `printedAsympMmse` with denominator $2 Q_3$ is strictly negative. -/
theorem printedAsympMmse_lt_zero {ρ hNormSq a σuSq σeSq : ℝ}
    (hρ : 0 < ρ) (hh : 0 < hNormSq) (ha_ne : a ≠ 0) (ha : |a| < 1)
    (hσu : 0 < σuSq) (hσe : 0 < σeSq) :
    printedAsympMmse ρ hNormSq a σuSq σeSq < 0 := by
  unfold printedAsympMmse
  have hQ1 := quadQ1_pos hρ hh ha_ne
  have hQ2 := quadQ2_pos (le_of_lt hρ) (le_of_lt hh) ha (le_of_lt hσu) hσe
  have hQ3 := quadQ3_neg hσu hσe
  have h1 := Real.sqrt_lt_sqrt (sq_nonneg _)
    (show quadQ2 ρ hNormSq a σuSq σeSq ^ 2 <
      quadQ2 ρ hNormSq a σuSq σeSq ^ 2 - 4 * quadQ1 ρ hNormSq a * quadQ3 σuSq σeSq by nlinarith)
  rw [Real.sqrt_sq (le_of_lt hQ2)] at h1
  exact div_neg_of_pos_of_neg (by linarith) (by linarith)

private theorem printedAsympMmse_reciprocal_quad {ρ hNormSq a σuSq σeSq : ℝ}
    (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (hσu : 0 < σuSq) (hσe : 0 < σeSq) :
    quadQ3 σuSq σeSq * printedAsympMmse ρ hNormSq a σuSq σeSq ^ 2 +
      quadQ2 ρ hNormSq a σuSq σeSq * printedAsympMmse ρ hNormSq a σuSq σeSq +
      quadQ1 ρ hNormSq a = 0 := by
  set Q1 := quadQ1 ρ hNormSq a; set Q2 := quadQ2 ρ hNormSq a σuSq σeSq
  set Q3 := quadQ3 σuSq σeSq; set m := printedAsympMmse ρ hNormSq a σuSq σeSq
  have hQ1 := quadQ1_nonneg a hρ hh; have hQ3 := quadQ3_neg hσu hσe
  have hm_eq : 2 * Q3 * m + Q2 = Real.sqrt (Q2 ^ 2 - 4 * Q1 * Q3) := by
    dsimp [m, printedAsympMmse, Q1, Q2, Q3]; rw [mul_div_cancel₀ _ (by linarith)]; ring
  have hsq : (2 * Q3 * m + Q2) ^ 2 = Q2 ^ 2 - 4 * Q1 * Q3 := by
    rw [hm_eq, Real.sq_sqrt (by nlinarith [sq_nonneg Q2])]
  have h4Q3 : 4 * Q3 * (Q3 * m ^ 2 + Q2 * m + Q1) = 0 := by linarith [hsq]
  exact (mul_eq_zero.mp h4Q3).resolve_left (by linarith)

/-- Concrete counterexample on representative static-channel parameters: `printedAsympMmse` is
strictly negative and is not a fixed point of `updMmseStep`. -/
theorem printedAsympMmse_fig2_counterexample :
    printedAsympMmse (1 / 10) 1 (4 / 5) (2 / 100) (3 / 5) < 0 ∧
      updMmseStep (4 / 5) (2 / 100) (3 / 5) (1 / 10) 1
        (printedAsympMmse (1 / 10) 1 (4 / 5) (2 / 100) (3 / 5)) ≠
      printedAsympMmse (1 / 10) 1 (4 / 5) (2 / 100) (3 / 5) := by
  have hlt : printedAsympMmse (1 / 10) 1 (4 / 5) (2 / 100) (3 / 5) < 0 := by
    apply printedAsympMmse_lt_zero <;> norm_num
  refine ⟨hlt, fun hfix => ?_⟩
  set m := printedAsympMmse (1 / 10) 1 (4 / 5) (2 / 100) (3 / 5)
  have hden : (3 / 5 : ℝ) + (1 / 10) * 1 * ((4 / 5) ^ 2 * m + (2 / 100)) ≠ 0 := by
    intro hzero; unfold updMmseStep at hfix; rw [hzero, div_zero] at hfix; linarith
  have hquad1 := quad_eq_zero_of_updMmseStep_fixed hden hfix
  have hquad2 : quadQ3 (2 / 100) (3 / 5) * m ^ 2 +
      quadQ2 (1 / 10) 1 (4 / 5) (2 / 100) (3 / 5) * m + quadQ1 (1 / 10) 1 (4 / 5) = 0 := by
    apply printedAsympMmse_reciprocal_quad <;> norm_num
  unfold quadQ1 quadQ2 quadQ3 at hquad1 hquad2; nlinarith

/-- Repaired asymptotic MMSE $M(\infty) = \frac{-2 Q_3}{Q_2 + \sqrt{Q_2^2 - 4 Q_1 Q_3}}$, valid
for all $\rho \ge 0$. -/
noncomputable def asympMmse (ρ hNormSq a σuSq σeSq : ℝ) : ℝ :=
  (-2 * quadQ3 σuSq σeSq) / (quadQ2 ρ hNormSq a σuSq σeSq +
    Real.sqrt (quadQ2 ρ hNormSq a σuSq σeSq ^ 2 - 4 * quadQ1 ρ hNormSq a * quadQ3 σuSq σeSq))
theorem asympMmse_def (ρ hNormSq a σuSq σeSq : ℝ) :
    asympMmse ρ hNormSq a σuSq σeSq = (-2 * quadQ3 σuSq σeSq) / (quadQ2 ρ hNormSq a σuSq σeSq +
      Real.sqrt (quadQ2 ρ hNormSq a σuSq σeSq ^ 2 -
        4 * quadQ1 ρ hNormSq a * quadQ3 σuSq σeSq)) := by rfl
private theorem asympMmse_disc_nonneg {ρ hNormSq a σuSq σeSq : ℝ}
    (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (hσu : 0 ≤ σuSq) (hσe : 0 ≤ σeSq) :
    0 ≤ quadQ2 ρ hNormSq a σuSq σeSq ^ 2 - 4 * quadQ1 ρ hNormSq a * quadQ3 σuSq σeSq := by
  have hQ1 := quadQ1_nonneg a hρ hh
  have hQ3 : quadQ3 σuSq σeSq ≤ 0 := by unfold quadQ3; nlinarith
  nlinarith [sq_nonneg (quadQ2 ρ hNormSq a σuSq σeSq)]
private theorem asympMmse_den_pos {ρ hNormSq a σuSq σeSq : ℝ}
    (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (ha : |a| < 1) (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq) :
    0 < quadQ2 ρ hNormSq a σuSq σeSq + Real.sqrt (quadQ2 ρ hNormSq a σuSq σeSq ^ 2 -
      4 * quadQ1 ρ hNormSq a * quadQ3 σuSq σeSq) := by
  linarith [quadQ2_pos hρ hh ha hσu hσe, Real.sqrt_nonneg (quadQ2 ρ hNormSq a σuSq σeSq ^ 2 -
    4 * quadQ1 ρ hNormSq a * quadQ3 σuSq σeSq)]

/-- Whenever $Q_1 \ne 0$, `asympMmse` equals $(-Q_2 + \sqrt{Q_2^2 - 4 Q_1 Q_3}) / (2 Q_1)$. -/
theorem asympMmse_eq_div_two_mul_quadQ1 {ρ hNormSq a σuSq σeSq : ℝ}
    (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (ha : |a| < 1) (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq)
    (hQ1_ne : quadQ1 ρ hNormSq a ≠ 0) :
    asympMmse ρ hNormSq a σuSq σeSq = (-quadQ2 ρ hNormSq a σuSq σeSq +
      Real.sqrt (quadQ2 ρ hNormSq a σuSq σeSq ^ 2 -
        4 * quadQ1 ρ hNormSq a * quadQ3 σuSq σeSq)) / (2 * quadQ1 ρ hNormSq a) := by
  unfold asympMmse
  set Q1 := quadQ1 ρ hNormSq a; set Q2 := quadQ2 ρ hNormSq a σuSq σeSq
  set Q3 := quadQ3 σuSq σeSq; set S := Real.sqrt (Q2 ^ 2 - 4 * Q1 * Q3)
  have hS2 : S ^ 2 = Q2 ^ 2 - 4 * Q1 * Q3 :=
    Real.sq_sqrt (asympMmse_disc_nonneg hρ hh hσu (le_of_lt hσe))
  rw [div_eq_div_iff (ne_of_gt (asympMmse_den_pos hρ hh ha hσu hσe))
    (mul_ne_zero two_ne_zero hQ1_ne)]
  linarith [show (-Q2 + S) * (Q2 + S) = S ^ 2 - Q2 ^ 2 by ring, hS2]

theorem asympMmse_nonneg {ρ hNormSq a σuSq σeSq : ℝ}
    (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (ha : |a| < 1) (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq) :
    0 ≤ asympMmse ρ hNormSq a σuSq σeSq := by
  unfold asympMmse
  exact div_nonneg (by unfold quadQ3; nlinarith) (le_of_lt (asympMmse_den_pos hρ hh ha hσu hσe))
theorem asympMmse_pos {ρ hNormSq a σuSq σeSq : ℝ}
    (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (ha : |a| < 1) (hσu : 0 < σuSq) (hσe : 0 < σeSq) :
    0 < asympMmse ρ hNormSq a σuSq σeSq := by
  unfold asympMmse
  exact div_pos (by unfold quadQ3; nlinarith) (asympMmse_den_pos hρ hh ha (le_of_lt hσu) hσe)

/-- `asympMmse` satisfies $Q_1 M(\infty)^2 + Q_2 M(\infty) + Q_3 = 0$. -/
theorem quad_asympMmse_eq_zero {ρ hNormSq a σuSq σeSq : ℝ}
    (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (ha : |a| < 1) (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq) :
    quadQ1 ρ hNormSq a * asympMmse ρ hNormSq a σuSq σeSq ^ 2 +
      quadQ2 ρ hNormSq a σuSq σeSq * asympMmse ρ hNormSq a σuSq σeSq +
      quadQ3 σuSq σeSq = 0 := by
  unfold asympMmse
  set Q1 := quadQ1 ρ hNormSq a; set Q2 := quadQ2 ρ hNormSq a σuSq σeSq
  set Q3 := quadQ3 σuSq σeSq; set S := Real.sqrt (Q2 ^ 2 - 4 * Q1 * Q3); set D := Q2 + S
  have hD : D ≠ 0 := ne_of_gt (asympMmse_den_pos hρ hh ha hσu hσe)
  have hS2 : S ^ 2 = Q2 ^ 2 - 4 * Q1 * Q3 :=
    Real.sq_sqrt (asympMmse_disc_nonneg hρ hh hσu (le_of_lt hσe))
  have hD_rel : 4 * Q1 * Q3 - 2 * Q2 * D + D ^ 2 = 0 := by
    dsimp [D]; linarith [show (Q2 + S) ^ 2 - 2 * Q2 * (Q2 + S) = S ^ 2 - Q2 ^ 2 by ring, hS2]
  apply mul_right_cancel₀ (pow_ne_zero 2 hD)
  have h1 : (-2 * Q3 / D) * D = -2 * Q3 := div_mul_cancel₀ _ hD
  calc
    (Q1 * (-2 * Q3 / D) ^ 2 + Q2 * (-2 * Q3 / D) + Q3) * D ^ 2
      = Q1 * ((-2 * Q3 / D) * D) ^ 2 + Q2 * ((-2 * Q3 / D) * D) * D + Q3 * D ^ 2 := by ring
    _ = Q3 * (4 * Q1 * Q3 - 2 * Q2 * D + D ^ 2) := by rw [h1]; ring
    _ = 0 * D ^ 2 := by rw [hD_rel, mul_zero, zero_mul]

/-- `asympMmse` is a fixed point of `updMmseStep`. -/
theorem updMmseStep_asympMmse {ρ hNormSq a σuSq σeSq : ℝ}
    (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (ha : |a| < 1) (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq) :
    updMmseStep a σuSq σeSq ρ hNormSq (asympMmse ρ hNormSq a σuSq σeSq) =
      asympMmse ρ hNormSq a σuSq σeSq := by
  have hden := updMmseStep_den_pos hσu hσe hρ hh (asympMmse_nonneg hρ hh ha hσu hσe) (a := a)
  have hquad := quad_asympMmse_eq_zero hρ hh ha hσu hσe
  unfold updMmseStep; rw [div_eq_iff (ne_of_gt hden)]
  unfold quadQ1 quadQ2 quadQ3 at hquad; linarith

/-- `asympMmse` is the unique nonnegative fixed point of `updMmseStep`. -/
theorem updMmseStep_fixed_iff_eq_asympMmse {ρ hNormSq a σuSq σeSq m : ℝ}
    (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (ha : |a| < 1) (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq)
    (hm : 0 ≤ m) :
    updMmseStep a σuSq σeSq ρ hNormSq m = m ↔ m = asympMmse ρ hNormSq a σuSq σeSq := by
  refine ⟨fun hfix => ?_, fun h => h ▸ updMmseStep_asympMmse hρ hh ha hσu hσe⟩
  set M := asympMmse ρ hNormSq a σuSq σeSq
  have hqm := quad_eq_zero_of_updMmseStep_fixed
    (ne_of_gt (updMmseStep_den_pos hσu hσe hρ hh hm)) hfix
  have hqM := quad_asympMmse_eq_zero hρ hh ha hσu hσe
  have hdiff : (m - M) * (quadQ1 ρ hNormSq a * (m + M) + quadQ2 ρ hNormSq a σuSq σeSq) = 0 := by
    linarith [show (m - M) * (quadQ1 ρ hNormSq a * (m + M) + quadQ2 ρ hNormSq a σuSq σeSq) =
      (quadQ1 ρ hNormSq a * m ^ 2 + quadQ2 ρ hNormSq a σuSq σeSq * m + quadQ3 σuSq σeSq) -
      (quadQ1 ρ hNormSq a * M ^ 2 + quadQ2 ρ hNormSq a σuSq σeSq * M + quadQ3 σuSq σeSq)
      by ring, hqm, hqM]
  have hpos : 0 < quadQ1 ρ hNormSq a * (m + M) + quadQ2 ρ hNormSq a σuSq σeSq := by
    linarith [mul_nonneg (quadQ1_nonneg a hρ hh)
      (add_nonneg hm (asympMmse_nonneg hρ hh ha hσu hσe)), quadQ2_pos hρ hh ha hσu hσe]
  linarith [(mul_eq_zero.mp hdiff).resolve_right (ne_of_gt hpos)]

/-- Special case $\rho = 0$: $M(\infty) = \sigma_u^2 / (1 - a^2)$. -/
theorem asympMmse_zero_rho {hNormSq a σuSq σeSq : ℝ} (ha : |a| < 1) (hσe : 0 < σeSq) :
    asympMmse 0 hNormSq a σuSq σeSq = σuSq / (1 - a ^ 2) := by
  unfold asympMmse quadQ1 quadQ2 quadQ3
  have ha2 : a ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have hQ2_pos : 0 < σeSq * (1 - a ^ 2) := mul_pos hσe (sub_pos.mpr ha2)
  have hsimp : (0 * hNormSq * σuSq + σeSq * (1 - a ^ 2)) ^ 2 -
      4 * (0 * hNormSq * a ^ 2) * (-σuSq * σeSq) = (σeSq * (1 - a ^ 2)) ^ 2 := by ring
  rw [hsimp, Real.sqrt_sq (le_of_lt hQ2_pos),
    show 0 * hNormSq * σuSq + σeSq * (1 - a ^ 2) + σeSq * (1 - a ^ 2) =
      (2 * σeSq) * (1 - a ^ 2) by ring,
    show -2 * (-σuSq * σeSq) = (2 * σeSq) * σuSq by ring, mul_div_mul_left _ _ (by linarith)]

/-- Rational difference identity for `updMmseStep`. -/
theorem updMmseStep_sub_updMmseStep {a σuSq σeSq ρ hNormSq m1 m2 : ℝ}
    (hd1 : σeSq + ρ * hNormSq * (a ^ 2 * m1 + σuSq) ≠ 0)
    (hd2 : σeSq + ρ * hNormSq * (a ^ 2 * m2 + σuSq) ≠ 0) :
    updMmseStep a σuSq σeSq ρ hNormSq m1 - updMmseStep a σuSq σeSq ρ hNormSq m2 =
      (a ^ 2 * σeSq ^ 2 * (m1 - m2)) / ((σeSq + ρ * hNormSq * (a ^ 2 * m1 + σuSq)) *
        (σeSq + ρ * hNormSq * (a ^ 2 * m2 + σuSq))) := by
  unfold updMmseStep; rw [div_sub_div _ _ hd1 hd2]; congr 1; ring

/-- `updMmseStep` is monotone on $[0, \infty)$. -/
theorem updMmseStep_le_updMmseStep {a σuSq σeSq ρ hNormSq m1 m2 : ℝ}
    (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq)
    (hm1 : 0 ≤ m1) (hm12 : m1 ≤ m2) :
    updMmseStep a σuSq σeSq ρ hNormSq m1 ≤ updMmseStep a σuSq σeSq ρ hNormSq m2 := by
  have hd1 := updMmseStep_den_pos hσu hσe hρ hh hm1 (a := a)
  have hd2 := updMmseStep_den_pos hσu hσe hρ hh (le_trans hm1 hm12) (a := a)
  have hnonneg : 0 ≤ (a ^ 2 * σeSq ^ 2 * (m2 - m1)) /
      ((σeSq + ρ * hNormSq * (a ^ 2 * m2 + σuSq)) * (σeSq + ρ * hNormSq * (a ^ 2 * m1 + σuSq))) :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg σeSq)) (sub_nonneg.mpr hm12))
      (le_of_lt (mul_pos hd2 hd1))
  have hdiff := updMmseStep_sub_updMmseStep (ne_of_gt hd2) (ne_of_gt hd1)
    (a := a) (σuSq := σuSq) (σeSq := σeSq) (ρ := ρ) (hNormSq := hNormSq)
  linarith

/-- One-step contraction inequality $|\mathrm{updMmseStep}(m_1) - \mathrm{updMmseStep}(m_2)| \le
a^2 |m_1 - m_2|$. -/
theorem abs_updMmseStep_sub_le {a σuSq σeSq ρ hNormSq m1 m2 : ℝ}
    (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) :
    |updMmseStep a σuSq σeSq ρ hNormSq m1 - updMmseStep a σuSq σeSq ρ hNormSq m2| ≤
      a ^ 2 * |m1 - m2| := by
  set D1 := σeSq + ρ * hNormSq * (a ^ 2 * m1 + σuSq)
  set D2 := σeSq + ρ * hNormSq * (a ^ 2 * m2 + σuSq)
  have hd1_ge : σeSq ≤ D1 := by
    dsimp [D1]; linarith [show 0 ≤ ρ * hNormSq * (a ^ 2 * m1 + σuSq) by positivity]
  have hd2_ge : σeSq ≤ D2 := by
    dsimp [D2]; linarith [show 0 ≤ ρ * hNormSq * (a ^ 2 * m2 + σuSq) by positivity]
  have hd1 : 0 < D1 := lt_of_lt_of_le hσe hd1_ge; have hd2 : 0 < D2 := lt_of_lt_of_le hσe hd2_ge
  rw [updMmseStep_sub_updMmseStep (ne_of_gt hd1) (ne_of_gt hd2), abs_div, abs_mul,
    abs_of_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg σeSq)),
    abs_of_pos (mul_pos hd1 hd2), div_le_iff₀ (mul_pos hd1 hd2)]
  have hσe2 : σeSq ^ 2 ≤ D1 * D2 := by
    rw [sq]; exact mul_le_mul hd1_ge hd2_ge (le_of_lt hσe) (le_of_lt hd1)
  linarith [mul_le_mul_of_nonneg_left hσe2 (mul_nonneg (sq_nonneg a) (abs_nonneg (m1 - m2)))]

/-- Geometric error bound $|M(n|n) - M(\infty)| \le (a^2)^{n+1} |\sigma_0^2 - M(\infty)|$. -/
theorem abs_staticMmse_sub_asympMmse_le {a σ0Sq σuSq σeSq ρ hNormSq : ℝ}
    (hσ0 : 0 ≤ σ0Sq) (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq)
    (ha : |a| < 1) (n : ℕ) :
    |staticMmse a σ0Sq σuSq σeSq ρ hNormSq n - asympMmse ρ hNormSq a σuSq σeSq| ≤
      (a ^ 2) ^ (n + 1) * |σ0Sq - asympMmse ρ hNormSq a σuSq σeSq| := by
  set M := asympMmse ρ hNormSq a σuSq σeSq
  have hM : 0 ≤ M := asympMmse_nonneg hρ hh ha hσu hσe
  have hfix : updMmseStep a σuSq σeSq ρ hNormSq M = M := updMmseStep_asympMmse hρ hh ha hσu hσe
  induction n with
  | zero =>
    rw [staticMmse_zero, pow_one]; nth_rw 1 [← hfix]
    exact abs_updMmseStep_sub_le hσu hσe hρ hh hσ0 hM
  | succ n ih =>
    rw [staticMmse_succ, pow_succ', mul_assoc]
    have hstep : |updMmseStep a σuSq σeSq ρ hNormSq (staticMmse a σ0Sq σuSq σeSq ρ hNormSq n) - M| ≤
        a ^ 2 * |staticMmse a σ0Sq σuSq σeSq ρ hNormSq n - M| := by
      nth_rw 1 [← hfix]
      exact abs_updMmseStep_sub_le hσu hσe hρ hh (staticMmse_nonneg hσ0 hσu hσe hρ hh n) hM
    exact le_trans hstep (mul_le_mul_of_nonneg_left ih (sq_nonneg a))

/-- Convergence $M(n|n) \to M(\infty)$ as $n \to \infty$. -/
theorem tendsto_staticMmse_atTop {a σ0Sq σuSq σeSq ρ hNormSq : ℝ}
    (ha : |a| < 1) (hσ0 : 0 ≤ σ0Sq) (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq)
    (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) :
    Tendsto (staticMmse a σ0Sq σuSq σeSq ρ hNormSq) atTop
      (nhds (asympMmse ρ hNormSq a σuSq σeSq)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ha2 : a ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have hpow : Tendsto (fun n : ℕ => (a ^ 2) ^ (n + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg a) ha2).comp (tendsto_add_atTop_nat 1)
  have hbound : Tendsto (fun n : ℕ =>
      (a ^ 2) ^ (n + 1) * |σ0Sq - asympMmse ρ hNormSq a σuSq σeSq|) atTop (nhds 0) := by
    simpa using hpow.mul_const |σ0Sq - asympMmse ρ hNormSq a σuSq σeSq|
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hbound
  rw [Real.norm_eq_abs]; exact abs_staticMmse_sub_asympMmse_le hσ0 hσu hσe hρ hh ha n

/-- When $\sigma_0^2 \ge M(\infty)$, $M(n|n)$ is antitone in $n$. -/
theorem staticMmse_antitone_of_ge {a σ0Sq σuSq σeSq ρ hNormSq : ℝ}
    (ha : |a| < 1) (hσ0 : 0 ≤ σ0Sq) (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq)
    (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (hge : asympMmse ρ hNormSq a σuSq σeSq ≤ σ0Sq) :
    Antitone (staticMmse a σ0Sq σuSq σeSq ρ hNormSq) := by
  set M := asympMmse ρ hNormSq a σuSq σeSq
  have hM : 0 ≤ M := asympMmse_nonneg hρ hh ha hσu hσe
  have hfix : updMmseStep a σuSq σeSq ρ hNormSq M = M := updMmseStep_asympMmse hρ hh ha hσu hσe
  have hge0 : M ≤ staticMmse a σ0Sq σuSq σeSq ρ hNormSq 0 := by
    rw [staticMmse_zero, ← hfix]; exact updMmseStep_le_updMmseStep hσu hσe hρ hh hM hge
  refine antitone_nat_of_succ_le fun n => ?_
  induction n with
  | zero =>
    have habs := abs_staticMmse_sub_asympMmse_le hσ0 hσu hσe hρ hh ha 0
    rw [pow_one, abs_of_nonneg (sub_nonneg.mpr hge0), abs_of_nonneg (sub_nonneg.mpr hge)] at habs
    have ha2 : a ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
    have h0 : staticMmse a σ0Sq σuSq σeSq ρ hNormSq 0 ≤ σ0Sq := by
      linarith [mul_le_mul_of_nonneg_right ha2 (sub_nonneg.mpr hge)]
    rw [staticMmse_succ, staticMmse_zero]
    exact updMmseStep_le_updMmseStep hσu hσe hρ hh (staticMmse_nonneg hσ0 hσu hσe hρ hh 0) h0
  | succ n ih =>
    rw [staticMmse_succ, staticMmse_succ]
    exact updMmseStep_le_updMmseStep hσu hσe hρ hh (staticMmse_nonneg hσ0 hσu hσe hρ hh (n + 1)) ih

/-- When $\sigma_0^2 \le M(\infty)$, $M(n|n)$ is monotone in $n$. -/
theorem staticMmse_monotone_of_le {a σ0Sq σuSq σeSq ρ hNormSq : ℝ}
    (ha : |a| < 1) (hσ0 : 0 ≤ σ0Sq) (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq)
    (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (hle : σ0Sq ≤ asympMmse ρ hNormSq a σuSq σeSq) :
    Monotone (staticMmse a σ0Sq σuSq σeSq ρ hNormSq) := by
  set M := asympMmse ρ hNormSq a σuSq σeSq
  have hfix : updMmseStep a σuSq σeSq ρ hNormSq M = M := updMmseStep_asympMmse hρ hh ha hσu hσe
  have hle0 : staticMmse a σ0Sq σuSq σeSq ρ hNormSq 0 ≤ M := by
    rw [staticMmse_zero, ← hfix]; exact updMmseStep_le_updMmseStep hσu hσe hρ hh hσ0 hle
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero =>
    have habs := abs_staticMmse_sub_asympMmse_le hσ0 hσu hσe hρ hh ha 0
    rw [pow_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle0),
      abs_sub_comm σ0Sq M, abs_of_nonneg (sub_nonneg.mpr hle)] at habs
    have ha2 : a ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
    have h0 : σ0Sq ≤ staticMmse a σ0Sq σuSq σeSq ρ hNormSq 0 := by
      linarith [mul_le_mul_of_nonneg_right ha2 (sub_nonneg.mpr hle)]
    rw [staticMmse_succ, staticMmse_zero]
    exact updMmseStep_le_updMmseStep hσu hσe hρ hh hσ0 h0
  | succ n ih =>
    rw [staticMmse_succ, staticMmse_succ]
    exact updMmseStep_le_updMmseStep hσu hσe hρ hh (staticMmse_nonneg hσ0 hσu hσe hρ hh n) ih

/-- Increasing the effective observation SNR ratio $\rho / \sigma_e^2$ decreases `updMmseStep`. -/
theorem updMmseStep_le_of_snr_le
    {a σuSq σeSq1 σeSq2 ρ1 ρ2 hNormSq m1 m2 : ℝ}
    (hσu : 0 ≤ σuSq) (hσe1 : 0 < σeSq1) (hσe2 : 0 < σeSq2)
    (hρ1 : 0 ≤ ρ1) (hρ2 : 0 ≤ ρ2) (hh : 0 ≤ hNormSq)
    (hm2 : 0 ≤ m2) (hm : m2 ≤ m1) (hsnr : ρ1 * σeSq2 ≤ ρ2 * σeSq1) :
    updMmseStep a σuSq σeSq2 ρ2 hNormSq m2 ≤ updMmseStep a σuSq σeSq1 ρ1 hNormSq m1 := by
  have hm1 : 0 ≤ m1 := le_trans hm2 hm
  refine le_trans (updMmseStep_le_updMmseStep hσu hσe2 hρ2 hh hm2 hm) ?_
  unfold updMmseStep; set P := a ^ 2 * m1 + σuSq
  rw [div_le_div_iff₀ (updMmseStep_den_pos hσu hσe2 hρ2 hh hm1)
    (updMmseStep_den_pos hσu hσe1 hρ1 hh hm1)]
  have hdiff : (a ^ 2 * σeSq1 * m1 + σeSq1 * σuSq) * (σeSq2 + ρ2 * hNormSq * P) -
      (a ^ 2 * σeSq2 * m1 + σeSq2 * σuSq) * (σeSq1 + ρ1 * hNormSq * P) =
      (ρ2 * σeSq1 - ρ1 * σeSq2) * (hNormSq * P ^ 2) := by dsimp [P]; ring
  linarith [mul_nonneg (sub_nonneg.mpr hsnr) (mul_nonneg hh (sq_nonneg P))]

/-- For fixed noise variance $\sigma_e^2 > 0$, increasing $\rho$ decreases $M(n|n)$ for all $n$. -/
theorem staticMmse_le_of_le_rho
    {a σ0Sq σuSq σeSq ρ1 ρ2 hNormSq : ℝ}
    (hσ0 : 0 ≤ σ0Sq) (hσu : 0 ≤ σuSq) (hσe : 0 < σeSq)
    (hρ1 : 0 ≤ ρ1) (hρ12 : ρ1 ≤ ρ2) (hh : 0 ≤ hNormSq) (n : ℕ) :
    staticMmse a σ0Sq σuSq σeSq ρ2 hNormSq n ≤
      staticMmse a σ0Sq σuSq σeSq ρ1 hNormSq n := by
  have hρ2 : 0 ≤ ρ2 := le_trans hρ1 hρ12
  have hsnr : ρ1 * σeSq ≤ ρ2 * σeSq := mul_le_mul_of_nonneg_right hρ12 (le_of_lt hσe)
  induction n with
  | zero => exact updMmseStep_le_of_snr_le hσu hσe hσe hρ1 hρ2 hh hσ0 (le_refl σ0Sq) hsnr
  | succ n ih =>
    exact updMmseStep_le_of_snr_le hσu hσe hσe hρ1 hρ2 hh
      (staticMmse_nonneg hσ0 hσu hσe hρ2 hh n) ih hsnr

/-- Under $\sigma_e^2(\rho) = \rho \sigma_v^2 + \sigma_q^2$ with $\sigma_v^2 \ge 0, \sigma_q^2 > 0$,
increasing $\rho$ decreases $M(n|n)$ for all $n$. -/
theorem staticMmse_effNoiseVar_le_of_le_rho
    {a σ0Sq σuSq σvSq σqSq ρ1 ρ2 hNormSq : ℝ}
    (hσ0 : 0 ≤ σ0Sq) (hσu : 0 ≤ σuSq) (hσv : 0 ≤ σvSq) (hσq : 0 < σqSq)
    (hρ1 : 0 ≤ ρ1) (hρ12 : ρ1 ≤ ρ2) (hh : 0 ≤ hNormSq) (n : ℕ) :
    staticMmse a σ0Sq σuSq (effNoiseVar ρ2 σvSq σqSq) ρ2 hNormSq n ≤
      staticMmse a σ0Sq σuSq (effNoiseVar ρ1 σvSq σqSq) ρ1 hNormSq n := by
  have hρ2 : 0 ≤ ρ2 := le_trans hρ1 hρ12
  have hσe1 : 0 < effNoiseVar ρ1 σvSq σqSq := effNoiseVar_pos hρ1 hσv hσq
  have hσe2 : 0 < effNoiseVar ρ2 σvSq σqSq := effNoiseVar_pos hρ2 hσv hσq
  have hsnr : ρ1 * effNoiseVar ρ2 σvSq σqSq ≤ ρ2 * effNoiseVar ρ1 σvSq σqSq := by
    unfold effNoiseVar; nlinarith
  induction n with
  | zero => exact updMmseStep_le_of_snr_le hσu hσe1 hσe2 hρ1 hρ2 hh hσ0 (le_refl σ0Sq) hsnr
  | succ n ih =>
    exact updMmseStep_le_of_snr_le hσu hσe1 hσe2 hρ1 hρ2 hh
      (staticMmse_nonneg hσ0 hσu hσe2 hρ2 hh n) ih hsnr

/-- Increasing the excitation noise variance $\sigma_u^2$ (and prior MSE) increases
`updMmseStep`. -/
theorem updMmseStep_le_of_le_sigmaUSq
    {a σuSq1 σuSq2 σeSq ρ hNormSq m1 m2 : ℝ}
    (hσu1 : 0 ≤ σuSq1) (hσu12 : σuSq1 ≤ σuSq2) (hσe : 0 < σeSq)
    (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (hm1 : 0 ≤ m1) (hm12 : m1 ≤ m2) :
    updMmseStep a σuSq1 σeSq ρ hNormSq m1 ≤ updMmseStep a σuSq2 σeSq ρ hNormSq m2 := by
  have hσu2 : 0 ≤ σuSq2 := le_trans hσu1 hσu12
  have hm2 : 0 ≤ m2 := le_trans hm1 hm12
  unfold updMmseStep
  rw [div_le_div_iff₀ (updMmseStep_den_pos hσu1 hσe hρ hh hm1)
    (updMmseStep_den_pos hσu2 hσe hρ hh hm2)]
  have hP : a ^ 2 * m1 + σuSq1 ≤ a ^ 2 * m2 + σuSq2 :=
    add_le_add (mul_le_mul_of_nonneg_left hm12 (sq_nonneg a)) hσu12
  have hdiff : (a ^ 2 * σeSq * m2 + σeSq * σuSq2) * (σeSq + ρ * hNormSq * (a ^ 2 * m1 + σuSq1)) -
      (a ^ 2 * σeSq * m1 + σeSq * σuSq1) * (σeSq + ρ * hNormSq * (a ^ 2 * m2 + σuSq2)) =
      σeSq ^ 2 * ((a ^ 2 * m2 + σuSq2) - (a ^ 2 * m1 + σuSq1)) := by ring
  linarith [mul_nonneg (sq_nonneg σeSq) (sub_nonneg.mpr hP)]

/-- Increasing the excitation noise variance $\sigma_u^2$ increases $M(n|n)$ at every step $n$. -/
theorem staticMmse_le_of_le_sigmaUSq
    {a σ0Sq σuSq1 σuSq2 σeSq ρ hNormSq : ℝ}
    (hσ0 : 0 ≤ σ0Sq) (hσu1 : 0 ≤ σuSq1) (hσu12 : σuSq1 ≤ σuSq2)
    (hσe : 0 < σeSq) (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (n : ℕ) :
    staticMmse a σ0Sq σuSq1 σeSq ρ hNormSq n ≤
      staticMmse a σ0Sq σuSq2 σeSq ρ hNormSq n := by
  induction n with
  | zero => exact updMmseStep_le_of_le_sigmaUSq hσu1 hσu12 hσe hρ hh hσ0 (le_refl σ0Sq)
  | succ n ih =>
    exact updMmseStep_le_of_le_sigmaUSq hσu1 hσu12 hσe hρ hh
      (staticMmse_nonneg hσ0 hσu1 hσe hρ hh n) ih

/-- Increasing the excitation noise variance $\sigma_u^2$ increases the asymptotic MMSE
$M(\infty)$. -/
theorem asympMmse_le_of_le_sigmaUSq
    {ρ hNormSq a σuSq1 σuSq2 σeSq : ℝ}
    (hρ : 0 ≤ ρ) (hh : 0 ≤ hNormSq) (ha : |a| < 1)
    (hσu1 : 0 ≤ σuSq1) (hσu12 : σuSq1 ≤ σuSq2) (hσe : 0 < σeSq) :
    asympMmse ρ hNormSq a σuSq1 σeSq ≤ asympMmse ρ hNormSq a σuSq2 σeSq := by
  have h1 := tendsto_staticMmse_atTop (σ0Sq := 0) ha (le_refl 0) hσu1 hσe hρ hh
  have h2 := tendsto_staticMmse_atTop (σ0Sq := 0) ha (le_refl 0) (le_trans hσu1 hσu12) hσe hρ hh
  exact le_of_tendsto_of_tendsto h1 h2
    (Eventually.of_forall (staticMmse_le_of_le_sigmaUSq (le_refl 0) hσu1 hσu12 hσe hρ hh))

/-- Under $\sigma_e^2(\rho) = \rho \sigma_v^2 + \sigma_q^2$ with $\sigma_v^2 \ge 0, \sigma_q^2 > 0$,
increasing the power-splitting factor $\rho$ decreases the asymptotic MMSE $M(\infty)$. -/
theorem asympMmse_effNoiseVar_le_of_le_rho
    {ρ1 ρ2 hNormSq a σuSq σvSq σqSq : ℝ}
    (hρ1 : 0 ≤ ρ1) (hρ12 : ρ1 ≤ ρ2) (hh : 0 ≤ hNormSq) (ha : |a| < 1)
    (hσu : 0 ≤ σuSq) (hσv : 0 ≤ σvSq) (hσq : 0 < σqSq) :
    asympMmse ρ2 hNormSq a σuSq (effNoiseVar ρ2 σvSq σqSq) ≤
      asympMmse ρ1 hNormSq a σuSq (effNoiseVar ρ1 σvSq σqSq) := by
  have hρ2 : 0 ≤ ρ2 := le_trans hρ1 hρ12
  have h1 := tendsto_staticMmse_atTop (σ0Sq := 0) ha (le_refl 0) hσu
    (effNoiseVar_pos hρ1 hσv hσq) hρ1 hh
  have h2 := tendsto_staticMmse_atTop (σ0Sq := 0) ha (le_refl 0) hσu
    (effNoiseVar_pos hρ2 hσv hσq) hρ2 hh
  exact le_of_tendsto_of_tendsto h2 h1
    (Eventually.of_forall (staticMmse_effNoiseVar_le_of_le_rho (le_refl 0) hσu hσv hσq hρ1 hρ12 hh))

end Papers.arxiv_2110_13458
