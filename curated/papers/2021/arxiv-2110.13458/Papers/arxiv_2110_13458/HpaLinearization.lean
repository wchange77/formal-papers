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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2110_13458.StaticChannel

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# High Power Amplifier Nonlinearities and Extended Kalman Linearization

This module formalizes the high power amplifier (HPA) nonlinearity model, the solid-state power
amplifier (SSPA) characteristic functions, the partial derivatives of the SSPA real and imaginary
components, the non-holomorphicity of the SSPA transfer function away from the origin, and the
extended Kalman filter (EKF) linearization and recursions under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_13458.generalHpaTransfer`, `Papers.arxiv_2110_13458.sspaAmAm`,
  `Papers.arxiv_2110_13458.sspaAmPm`, `Papers.arxiv_2110_13458.sspaTransfer`,
  `Papers.arxiv_2110_13458.hpaObsSeq`, `Papers.arxiv_2110_13458.generalHpaTransfer_sspa_eq`,
  `Papers.arxiv_2110_13458.norm_sspaTransfer`, `Papers.arxiv_2110_13458.normSq_sspaTransfer`,
  `Papers.arxiv_2110_13458.sspaAmAm_sq`, `Papers.arxiv_2110_13458.sspaAmAm_zero`,
  `Papers.arxiv_2110_13458.sspaAmAm_nonneg`, `Papers.arxiv_2110_13458.sspaAmAm_pos`,
  `Papers.arxiv_2110_13458.sspaAmAm_le_self`, `Papers.arxiv_2110_13458.sspaAmAm_lt_self`,
  `Papers.arxiv_2110_13458.sspaAmAm_sq_le_sq`, `Papers.arxiv_2110_13458.sspaAmAm_sq_lt_sq`,
  `Papers.arxiv_2110_13458.sspaAmAm_lt_Asat`,
  `Papers.arxiv_2110_13458.tendsto_sspaAmAm_atTop`,
  `Papers.arxiv_2110_13458.tendsto_sspaTransfer_atTop`: HPA/SSPA transfer characteristics,
  amplitude compression bounds, and large-saturation linear recovery limits.
* `Papers.arxiv_2110_13458.sspaU`, `Papers.arxiv_2110_13458.sspaV`,
  `Papers.arxiv_2110_13458.sspaTransfer_eq_sspaU_add_I_sspaV`,
  `Papers.arxiv_2110_13458.sspaU_eq_mul_cos_arctan`,
  `Papers.arxiv_2110_13458.sspaV_eq_mul_sin_arctan`,
  `Papers.arxiv_2110_13458.ekfSlopeRe`, `Papers.arxiv_2110_13458.ekfSlopeIm`,
  `Papers.arxiv_2110_13458.ekfSlopeImExact`,
  `Papers.arxiv_2110_13458.ekfLinearizationSlope`,
  `Papers.arxiv_2110_13458.ekfLinearizationSlopeExact`,
  `Papers.arxiv_2110_13458.hasDerivAt_sspaU_eq_ekfSlopeRe`,
  `Papers.arxiv_2110_13458.hasDerivAt_sspaV_eq_ekfSlopeImExact`,
  `Papers.arxiv_2110_13458.hasDerivAt_sspaU_y`,
  `Papers.arxiv_2110_13458.hasDerivAt_sspaV_y`,
  `Papers.arxiv_2110_13458.ekfSlopeImExact_eq_ekfSlopeIm_of_pos`,
  `Papers.arxiv_2110_13458.ekfSlopeImExact_eq_neg_ekfSlopeIm_of_neg`,
  `Papers.arxiv_2110_13458.hasDerivAt_sspaV_eq_ekfSlopeIm`,
  `Papers.arxiv_2110_13458.deriv_sspa_eq_ekfLinearizationSlope`,
  `Papers.arxiv_2110_13458.deriv_sspa_eq_ekfLinearizationSlopeExact`,
  `Papers.arxiv_2110_13458.deriv_sspaV_ne_ekfSlopeIm_of_neg`,
  `Papers.arxiv_2110_13458.ekfSlopeIm_neg_x_counterexample`,
  `Papers.arxiv_2110_13458.not_differentiableAt_sspaTransfer`: Cartesian SSPA decomposition,
  global partial derivatives on $\mathbb{R}^2 \setminus \{(0, 0)\}$, half-plane sign comparison
  with the printed Appendix B formula, and failure of complex differentiability at every $z \neq 0$.
* `Papers.arxiv_2110_13458.ekfGainFromPred`, `Papers.arxiv_2110_13458.ekfUpdMmseStep`,
  `Papers.arxiv_2110_13458.ekfUpdMmseStep_complex_eq`, `Papers.arxiv_2110_13458.ekfState`,
  `Papers.arxiv_2110_13458.ekfPredEst`, `Papers.arxiv_2110_13458.ekfPredMmse`,
  `Papers.arxiv_2110_13458.ekfSlopeSeq`, `Papers.arxiv_2110_13458.ekfGain`,
  `Papers.arxiv_2110_13458.ekfUpdEst`, `Papers.arxiv_2110_13458.ekfMmse`,
  `Papers.arxiv_2110_13458.ekfStateExact`, `Papers.arxiv_2110_13458.ekfPredEstExact`,
  `Papers.arxiv_2110_13458.ekfPredMmseExact`,
  `Papers.arxiv_2110_13458.ekfSlopeSeqExact`, `Papers.arxiv_2110_13458.ekfGainExact`,
  `Papers.arxiv_2110_13458.ekfUpdEstExact`, `Papers.arxiv_2110_13458.ekfMmseExact`,
  `Papers.arxiv_2110_13458.ekfStateExact_eq_ekfState_of_re_pos`,
  `Papers.arxiv_2110_13458.normSq_ekfLinearizationSlopeExact_eq_normSq_ekfLinearizationSlope`,
  `Papers.arxiv_2110_13458.ekfUpdEstExact_ne_ekfUpdEst_of_neg_re`,
  `Papers.arxiv_2110_13458.normSq_ekfLinearizationSlopeExact_le_one`,
  `Papers.arxiv_2110_13458.updMmseStep_lt_ekfUpdMmseStep`,
  `Papers.arxiv_2110_13458.tendsto_ekfSlopeRe_atTop`,
  `Papers.arxiv_2110_13458.tendsto_ekfSlopeImExact_atTop`,
  `Papers.arxiv_2110_13458.tendsto_ekfLinearizationSlopeExact_atTop`,
  `Papers.arxiv_2110_13458.tendsto_ekfGainFromPred_atTop`,
  `Papers.arxiv_2110_13458.tendsto_ekfUpdMmseStep_atTop`: coupled EKF recursions (printed
  right-half-plane formula and exact global directional-derivative recursion), right-half-plane
  equivalence, left-half-plane divergence, slope contraction bound, HPA MMSE degradation relative
  to the linear Kalman filter, and large-saturation recovery limits.

## Source correspondence

* Section II-C (`krikidis_WCL2021-1706.tex`, lines 159–185):
  eq. (21) (line 164), `` (eq. (22), line 168), and eqs. (23)–(29) (lines
  172–184, ``, ``, ``).
* Section III (`krikidis_WCL2021-1706.tex`, line 230, Fig. 6):
  HPA nonlinear observation MMSE degradation compared to the linear Kalman filter (`updMmseStep`).
* Appendix B (`krikidis_WCL2021-1706.tex`, lines 282–299):
  eq. (36) (lines 286–289) and eq. (37) (lines 294–297).

## Formalization notes

* On $\mathbb{R}^2 \setminus \{(0, 0)\}$, the exact partial derivative $\partial V / \partial x$
  (`ekfSlopeImExact`) agrees with the printed formula (`ekfSlopeIm`) on the right half-plane
  $x_0 > 0$ (`ekfSlopeImExact_eq_ekfSlopeIm_of_pos`), whereas on the left half-plane $x_0 < 0$
  (where replacing $x_0$ with $\sqrt{x_0^2} = |x_0|$ flips the sign) it equals `-ekfSlopeIm`
  (`ekfSlopeImExact_eq_neg_ekfSlopeIm_of_neg`, `deriv_sspaV_ne_ekfSlopeIm_of_neg`). Consequently,
  when every predicted state lies in the open right half-plane $\Re(\hat{x}(k|k-1)) > 0$, the
  exact EKF recursion `ekfStateExact` coincides with `ekfState`
  (`ekfStateExact_eq_ekfState_of_re_pos`), whereas in the left half-plane with nonzero imaginary
  part and nonzero innovation, the state updates diverge (`ekfUpdEstExact_ne_ekfUpdEst_of_neg_re`),
  even though $|f(n)|^2$ matches
  (`normSq_ekfLinearizationSlopeExact_eq_normSq_ekfLinearizationSlope`).
* For $A_{\mathrm{sat}} > 0$ and $\beta > 0$, `sspaTransfer` is not complex-differentiable at any
  $z \neq 0$ (`not_differentiableAt_sspaTransfer`), so the Cauchy–Riemann identity
  $dF_{\mathrm{HPA}}/dz = \partial U/\partial x + j\,\partial V/\partial x$ invoked in Appendix B
  does not hold for $z \neq 0$; `ekfLinearizationSlopeExact` represents the real-axis directional
  derivative $\partial U/\partial x + j\,\partial V/\partial x$.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_13458

open Filter
open scoped Topology

/-! ### Part 1: HPA and SSPA Characteristic Functions and Nonlinear Observation Model -/

/-- General complex baseband HPA transfer function
$F_{\mathrm{HPA}}(z) = f_A(|z|)\exp(j(f_P(|z|) + \arg z))$. -/
def generalHpaTransfer (fA fP : ℝ → ℝ) (z : ℂ) : ℂ :=
  (fA ‖z‖ : ℂ) * Complex.exp (Complex.I * ((fP ‖z‖ : ℂ) + (Complex.arg z : ℂ)))

/-- Unfolding lemma for `generalHpaTransfer`. -/
theorem generalHpaTransfer_def (fA fP : ℝ → ℝ) (z : ℂ) :
    generalHpaTransfer fA fP z =
      (fA ‖z‖ : ℂ) * Complex.exp (Complex.I * ((fP ‖z‖ : ℂ) + (Complex.arg z : ℂ))) := by rfl

/-- Solid-state power amplifier (SSPA) AM/AM characteristic function
$f_A(r) = r / ((r / A_{\mathrm{sat}})^{2\beta} + 1)^{1 / (2\beta)}$. -/
def sspaAmAm (Asat β r : ℝ) : ℝ := r / ((r / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β))

/-- Unfolding lemma for `sspaAmAm`. -/
theorem sspaAmAm_def (Asat β r : ℝ) :
    sspaAmAm Asat β r = r / ((r / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β)) := by rfl

/-- Solid-state power amplifier (SSPA) AM/PM characteristic function $f_P(r) = 0$. -/
def sspaAmPm : ℝ → ℝ := fun _ ↦ 0

/-- Unfolding lemma for `sspaAmPm`. -/
@[simp, grind =]
theorem sspaAmPm_apply (r : ℝ) : sspaAmPm r = 0 := by rfl

/-- Complex baseband SSPA transfer function
$F_{\mathrm{HPA}}(z) = z / ((|z| / A_{\mathrm{sat}})^{2\beta} + 1)^{1 / (2\beta)}$. -/
def sspaTransfer (Asat β : ℝ) (z : ℂ) : ℂ :=
  z / (((‖z‖ / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β)) : ℝ)

/-- Unfolding lemma for `sspaTransfer`. -/
theorem sspaTransfer_def (Asat β : ℝ) (z : ℂ) :
    sspaTransfer Asat β z = z / (((‖z‖ / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β)) : ℝ) := by rfl

/-- Specialization of `generalHpaTransfer` to `sspaAmAm` and `sspaAmPm` yields `sspaTransfer`. -/
theorem generalHpaTransfer_sspa_eq (Asat β : ℝ) (z : ℂ) :
    generalHpaTransfer (sspaAmAm Asat β) sspaAmPm z = sspaTransfer Asat β z := by
  unfold generalHpaTransfer sspaAmAm sspaAmPm sspaTransfer; push_cast
  rw [zero_add, mul_comm Complex.I (Complex.arg z : ℂ), div_mul_eq_mul_div,
    Complex.norm_mul_exp_arg_mul_I]

private lemma sspaDenom_pos {Asat r : ℝ} (hAsat : 0 < Asat) (hr : 0 ≤ r) (β : ℝ) :
    0 < ((r / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β)) := by
  have h1 : 0 ≤ (r / Asat) ^ (2 * β) := Real.rpow_nonneg (div_nonneg hr hAsat.le) (2 * β)
  exact Real.rpow_pos_of_pos (by linarith) _

private lemma one_le_sspaDenom {Asat β r : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β) (hr : 0 ≤ r) :
    1 ≤ ((r / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β)) := by
  have h1 : 0 ≤ (r / Asat) ^ (2 * β) := Real.rpow_nonneg (div_nonneg hr hAsat.le) (2 * β)
  exact Real.one_le_rpow (by linarith) (by positivity)

private lemma one_lt_sspaDenom {Asat β r : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β) (hr : 0 < r) :
    1 < ((r / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β)) := by
  have h1 : 0 < (r / Asat) ^ (2 * β) := Real.rpow_pos_of_pos (div_pos hr hAsat) (2 * β)
  exact Real.one_lt_rpow (by linarith) (by positivity)

/-- For $A_{\mathrm{sat}} > 0$, `‖sspaTransfer Asat β z‖ = sspaAmAm Asat β ‖z‖`. -/
@[simp, grind =]
theorem norm_sspaTransfer {Asat : ℝ} (hAsat : 0 < Asat) (β : ℝ) (z : ℂ) :
    ‖sspaTransfer Asat β z‖ = sspaAmAm Asat β ‖z‖ := by
  unfold sspaTransfer sspaAmAm
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sspaDenom_pos hAsat (norm_nonneg z) β).le]

/-- For $A_{\mathrm{sat}} > 0$, `Complex.normSq (sspaTransfer Asat β z) =
(sspaAmAm Asat β ‖z‖) ^ 2`. -/
theorem normSq_sspaTransfer {Asat : ℝ} (hAsat : 0 < Asat) (β : ℝ) (z : ℂ) :
    Complex.normSq (sspaTransfer Asat β z) = (sspaAmAm Asat β ‖z‖) ^ 2 := by
  rw [Complex.normSq_eq_norm_sq, norm_sspaTransfer hAsat]

/-- Squared SSPA AM/AM power transfer identity:
$f_A(r)^2 = r^2 / ((r / A_{\mathrm{sat}})^{2\beta} + 1)^{1 / \beta}$. -/
theorem sspaAmAm_sq {Asat β r : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β) (hr : 0 ≤ r) :
    (sspaAmAm Asat β r) ^ 2 = r ^ 2 / ((r / Asat) ^ (2 * β) + 1) ^ (1 / β) := by
  unfold sspaAmAm
  have hbase : 0 ≤ (r / Asat) ^ (2 * β) + 1 := by
    have : 0 ≤ (r / Asat) ^ (2 * β) := Real.rpow_nonneg (div_nonneg hr hAsat.le) _; linarith
  rw [div_pow, ← Real.rpow_natCast (((r / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β))) 2,
    ← Real.rpow_mul hbase]
  congr 2; push_cast; field_simp [hβ.ne']

/-- At zero input amplitude, `sspaAmAm Asat β 0 = 0`. -/
@[simp, grind =]
theorem sspaAmAm_zero (Asat β : ℝ) : sspaAmAm Asat β 0 = 0 := by simp [sspaAmAm]

/-- Nonnegativity of `sspaAmAm` for $r \ge 0$ and $A_{\mathrm{sat}} > 0$. -/
theorem sspaAmAm_nonneg {Asat β r : ℝ} (hAsat : 0 < Asat) (hr : 0 ≤ r) :
    0 ≤ sspaAmAm Asat β r := div_nonneg hr (sspaDenom_pos hAsat hr β).le

/-- Strict positivity of `sspaAmAm` for $r > 0$ and $A_{\mathrm{sat}} > 0$. -/
theorem sspaAmAm_pos {Asat β r : ℝ} (hAsat : 0 < Asat) (hr : 0 < r) :
    0 < sspaAmAm Asat β r := div_pos hr (sspaDenom_pos hAsat hr.le β)

/-- Amplitude compression inequality $f_A(r) \le r$ for $r \ge 0$, $A_{\mathrm{sat}} > 0$,
$\beta > 0$. -/
theorem sspaAmAm_le_self {Asat β r : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β) (hr : 0 ≤ r) :
    sspaAmAm Asat β r ≤ r := div_le_self hr (one_le_sspaDenom hAsat hβ hr)

/-- Strict amplitude compression $f_A(r) < r$ for $r > 0$, $A_{\mathrm{sat}} > 0$, $\beta > 0$. -/
theorem sspaAmAm_lt_self {Asat β r : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β) (hr : 0 < r) :
    sspaAmAm Asat β r < r := div_lt_self hr (one_lt_sspaDenom hAsat hβ hr)

/-- Squared amplitude compression $f_A(r)^2 \le r^2$ for $r \ge 0$, $A_{\mathrm{sat}} > 0$,
$\beta > 0$. -/
theorem sspaAmAm_sq_le_sq {Asat β r : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β) (hr : 0 ≤ r) :
    (sspaAmAm Asat β r) ^ 2 ≤ r ^ 2 :=
  pow_le_pow_left₀ (sspaAmAm_nonneg hAsat hr) (sspaAmAm_le_self hAsat hβ hr) 2

/-- Strict squared amplitude compression $f_A(r)^2 < r^2$ for $r > 0$, $A_{\mathrm{sat}} > 0$,
$\beta > 0$. -/
theorem sspaAmAm_sq_lt_sq {Asat β r : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β) (hr : 0 < r) :
    (sspaAmAm Asat β r) ^ 2 < r ^ 2 :=
  pow_lt_pow_left₀ (sspaAmAm_lt_self hAsat hβ hr) (sspaAmAm_nonneg hAsat hr.le) two_ne_zero

/-- Strict saturation ceiling $f_A(r) < A_{\mathrm{sat}}$ for $r \ge 0$, $A_{\mathrm{sat}} > 0$,
$\beta > 0$. -/
theorem sspaAmAm_lt_Asat {Asat β r : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β) (hr : 0 ≤ r) :
    sspaAmAm Asat β r < Asat := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simpa using hAsat
  · unfold sspaAmAm; rw [div_lt_iff₀ (sspaDenom_pos hAsat hr β)]
    have hq : 0 < r / Asat := div_pos hr_pos hAsat
    have hlt : ((r / Asat) ^ (2 * β)) ^ (1 / (2 * β)) <
        ((r / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β)) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg hq.le _) (by linarith) (by positivity)
    have hcancel : ((r / Asat) ^ (2 * β)) ^ (1 / (2 * β)) = r / Asat := by
      rw [← Real.rpow_mul hq.le, mul_one_div_cancel (by positivity : (2 * β) ≠ 0), Real.rpow_one]
    rwa [hcancel, div_lt_iff₀' hAsat] at hlt

private lemma tendsto_sspaDenom_atTop {β : ℝ} (hβ : 0 < β) (r : ℝ) :
    Tendsto (fun Asat : ℝ ↦ ((r / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β))) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun Asat : ℝ ↦ r / Asat) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hrpow1 : Tendsto (fun Asat : ℝ ↦ (r / Asat) ^ (2 * β)) atTop (𝓝 0) := by
    have h := hdiv.rpow_const (p := 2 * β) (Or.inr (by positivity))
    rwa [Real.zero_rpow (by positivity : (2 * β) ≠ 0)] at h
  have hadd : Tendsto (fun Asat : ℝ ↦ (r / Asat) ^ (2 * β) + 1) atTop (𝓝 1) := by
    have h := hrpow1.add (tendsto_const_nhds (x := (1 : ℝ))); rwa [zero_add] at h
  have h := hadd.rpow_const (p := 1 / (2 * β)) (Or.inl one_ne_zero); rwa [Real.one_rpow] at h

/-- Large-saturation linear recovery `sspaAmAm Asat β r → r` as $A_{\mathrm{sat}} \to \infty$. -/
theorem tendsto_sspaAmAm_atTop {β r : ℝ} (hβ : 0 < β) :
    Tendsto (fun Asat ↦ sspaAmAm Asat β r) atTop (𝓝 r) := by
  have hq := (tendsto_const_nhds (x := r)).div (tendsto_sspaDenom_atTop hβ r) one_ne_zero
  rwa [div_one] at hq

/-- Large-saturation linear recovery `sspaTransfer Asat β z → z` as
$A_{\mathrm{sat}} \to \infty$. -/
theorem tendsto_sspaTransfer_atTop {β : ℝ} (hβ : 0 < β) (z : ℂ) :
    Tendsto (fun Asat ↦ sspaTransfer Asat β z) atTop (𝓝 z) := by
  have hcast :
      Tendsto (fun Asat : ℝ ↦ ((((‖z‖ / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β)) : ℝ) : ℂ))
        atTop (𝓝 (1 : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto 1).comp (tendsto_sspaDenom_atTop hβ ‖z‖)
    rwa [Complex.ofReal_one] at h
  have hq := (tendsto_const_nhds (x := z)).div hcast one_ne_zero; rwa [div_one] at hq

/-- Nonlinear Gauss-Markov observation sequence $y(n) = h F_{\mathrm{HPA}}(x(n)) + v(n)$. -/
def hpaObsSeq (Asat β : ℝ) (h : ℂ) (x v : ℕ → ℂ) (n : ℕ) : ℂ :=
  h * sspaTransfer Asat β (x n) + v n

/-- Unfolding lemma for `hpaObsSeq`. -/
theorem hpaObsSeq_def (Asat β : ℝ) (h : ℂ) (x v : ℕ → ℂ) (n : ℕ) :
    hpaObsSeq Asat β h x v n = h * sspaTransfer Asat β (x n) + v n := by rfl

/-! ### Part 2: Extended Kalman Linearization Slope, Partial Derivatives, and EKF Recursion -/

/-- Real part $U(x, y)$ of the SSPA output $F_{\mathrm{HPA}}(x + j y)$. -/
def sspaU (Asat β x y : ℝ) : ℝ :=
  x / ((Real.sqrt (x ^ 2 + y ^ 2) / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β))

/-- Unfolding lemma for `sspaU`. -/
theorem sspaU_def (Asat β x y : ℝ) :
    sspaU Asat β x y =
      x / ((Real.sqrt (x ^ 2 + y ^ 2) / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β)) := by rfl

/-- Imaginary part $V(x, y)$ of the SSPA output $F_{\mathrm{HPA}}(x + j y)$. -/
def sspaV (Asat β x y : ℝ) : ℝ :=
  y / ((Real.sqrt (x ^ 2 + y ^ 2) / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β))

/-- Unfolding lemma for `sspaV`. -/
theorem sspaV_def (Asat β x y : ℝ) :
    sspaV Asat β x y =
      y / ((Real.sqrt (x ^ 2 + y ^ 2) / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β)) := by rfl

private lemma norm_ofReal_add_I_mul_ofReal (x y : ℝ) :
    ‖(x : ℂ) + Complex.I * (y : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]

/-- Decomposition of $F_{\mathrm{HPA}}(x + j y)$ into $U(x, y) + j V(x, y)$. -/
theorem sspaTransfer_eq_sspaU_add_I_sspaV (Asat β x y : ℝ) :
    sspaTransfer Asat β ((x : ℂ) + Complex.I * (y : ℂ)) =
      (sspaU Asat β x y : ℂ) + Complex.I * (sspaV Asat β x y : ℂ) := by
  unfold sspaTransfer sspaU sspaV; rw [norm_ofReal_add_I_mul_ofReal]; push_cast; ring

/-- Polar-arctan representation of $U(x, y)$ for $x > 0$. -/
theorem sspaU_eq_mul_cos_arctan (Asat β : ℝ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    sspaU Asat β x y =
      (Real.sqrt (x ^ 2 + y ^ 2) /
        ((Real.sqrt (x ^ 2 + y ^ 2) / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β))) *
        Real.cos (Real.arctan (y / x)) := by
  unfold sspaU; rw [Real.cos_arctan]
  have hsq : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by field_simp [hx.ne']
  have hsqrt : Real.sqrt (1 + (y / x) ^ 2) = Real.sqrt (x ^ 2 + y ^ 2) / x := by
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
  have hrpos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [hsqrt]; field_simp [hx.ne', hrpos.ne']

/-- Polar-arctan representation of $V(x, y)$ for $x > 0$. -/
theorem sspaV_eq_mul_sin_arctan (Asat β : ℝ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    sspaV Asat β x y =
      (Real.sqrt (x ^ 2 + y ^ 2) /
        ((Real.sqrt (x ^ 2 + y ^ 2) / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β))) *
        Real.sin (Real.arctan (y / x)) := by
  unfold sspaV; rw [Real.sin_arctan]
  have hsq : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by field_simp [hx.ne']
  have hsqrt : Real.sqrt (1 + (y / x) ^ 2) = Real.sqrt (x ^ 2 + y ^ 2) / x := by
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
  have hrpos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [hsqrt]; field_simp [hx.ne', hrpos.ne']

/-- Real part $\frac{\partial U}{\partial x}(x_0, y_0)$ of the EKF linearization slope $f(n)$. -/
def ekfSlopeRe (Asat β x0 y0 : ℝ) : ℝ :=
  (Real.sqrt (x0 ^ 2 + y0 ^ 2) *
    (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / (2 * β)) *
    (x0 ^ 2 + y0 ^ 2 * (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β))) /
    (x0 ^ 2 + y0 ^ 2) ^ ((3 : ℝ) / 2)

/-- Unfolding lemma for `ekfSlopeRe`. -/
theorem ekfSlopeRe_def (Asat β x0 y0 : ℝ) :
    ekfSlopeRe Asat β x0 y0 =
      (Real.sqrt (x0 ^ 2 + y0 ^ 2) *
        (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / (2 * β)) *
        (x0 ^ 2 + y0 ^ 2 * (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β))) /
        (x0 ^ 2 + y0 ^ 2) ^ ((3 : ℝ) / 2) := by rfl

/-- Printed imaginary part of the EKF linearization slope $f(n)$, which matches
$\frac{\partial V}{\partial x}(x_0, y_0)$ for $x_0 > 0$. -/
def ekfSlopeIm (Asat β x0 y0 : ℝ) : ℝ :=
  -(y0 * (Real.sqrt (x0 ^ 2 + y0 ^ 2) / Asat) ^ (2 * β - 1) *
    (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / (2 * β))) /
    (Asat * Real.sqrt (1 + y0 ^ 2 / x0 ^ 2))

/-- Unfolding lemma for `ekfSlopeIm`. -/
theorem ekfSlopeIm_def (Asat β x0 y0 : ℝ) :
    ekfSlopeIm Asat β x0 y0 =
      -(y0 * (Real.sqrt (x0 ^ 2 + y0 ^ 2) / Asat) ^ (2 * β - 1) *
        (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / (2 * β))) /
        (Asat * Real.sqrt (1 + y0 ^ 2 / x0 ^ 2)) := by rfl

/-- Exact global partial derivative $\frac{\partial V}{\partial x}(x_0, y_0)$ on
$\mathbb{R}^2 \setminus \{(0, 0)\}$, preserving the signed factor $x_0$. -/
def ekfSlopeImExact (Asat β x0 y0 : ℝ) : ℝ :=
  -(x0 * y0 * ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β *
    (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / (2 * β))) /
    (x0 ^ 2 + y0 ^ 2)

/-- Unfolding lemma for `ekfSlopeImExact`. -/
theorem ekfSlopeImExact_def (Asat β x0 y0 : ℝ) :
    ekfSlopeImExact Asat β x0 y0 =
      -(x0 * y0 * ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β *
        (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / (2 * β))) /
        (x0 ^ 2 + y0 ^ 2) := by rfl

/-- Complex EKF linearization slope built from `ekfSlopeRe` and `ekfSlopeIm`. -/
def ekfLinearizationSlope (Asat β x0 y0 : ℝ) : ℂ :=
  (ekfSlopeRe Asat β x0 y0 : ℂ) + Complex.I * (ekfSlopeIm Asat β x0 y0 : ℂ)

/-- Unfolding lemma for `ekfLinearizationSlope`. -/
theorem ekfLinearizationSlope_def (Asat β x0 y0 : ℝ) :
    ekfLinearizationSlope Asat β x0 y0 =
      (ekfSlopeRe Asat β x0 y0 : ℂ) + Complex.I * (ekfSlopeIm Asat β x0 y0 : ℂ) := by rfl

/-- Exact global real-axis directional derivative
$\frac{\partial U}{\partial x}(x_0, y_0) + j \frac{\partial V}{\partial x}(x_0, y_0)$ on
$\mathbb{R}^2 \setminus \{(0, 0)\}$. -/
def ekfLinearizationSlopeExact (Asat β x0 y0 : ℝ) : ℂ :=
  (ekfSlopeRe Asat β x0 y0 : ℂ) + Complex.I * (ekfSlopeImExact Asat β x0 y0 : ℂ)

/-- Unfolding lemma for `ekfLinearizationSlopeExact`. -/
theorem ekfLinearizationSlopeExact_def (Asat β x0 y0 : ℝ) :
    ekfLinearizationSlopeExact Asat β x0 y0 =
      (ekfSlopeRe Asat β x0 y0 : ℂ) + Complex.I * (ekfSlopeImExact Asat β x0 y0 : ℂ) := by rfl

private lemma sspaDenom_eq_rpow_neg {Asat : ℝ} (hAsat : 0 < Asat) (β x y : ℝ) :
    (((Real.sqrt (x ^ 2 + y ^ 2) / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β)))⁻¹ =
      (1 + ((x ^ 2 + y ^ 2) / Asat ^ 2) ^ β) ^ (-(1 / (2 * β))) := by
  have hr : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hsq : (Real.sqrt (x ^ 2 + y ^ 2) / Asat) ^ (2 : ℝ) = (x ^ 2 + y ^ 2) / Asat ^ 2 := by
    rw [Real.rpow_two, div_pow, Real.sq_sqrt hr]
  have hpow : (Real.sqrt (x ^ 2 + y ^ 2) / Asat) ^ (2 * β) = ((x ^ 2 + y ^ 2) / Asat ^ 2) ^ β := by
    rw [← hsq, ← Real.rpow_mul (div_nonneg (Real.sqrt_nonneg _) hAsat.le)]
  have hbase : 0 ≤ 1 + ((x ^ 2 + y ^ 2) / Asat ^ 2) ^ β := by
    have : 0 ≤ ((x ^ 2 + y ^ 2) / Asat ^ 2) ^ β := Real.rpow_nonneg (by positivity) β; linarith
  rw [hpow, add_comm, ← Real.rpow_neg hbase]

private lemma hasDerivAt_sspaWeight {Asat β x0 y0 : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β)
    (hr0 : x0 ^ 2 + y0 ^ 2 ≠ 0) :
    HasDerivAt
      (fun x : ℝ ↦ (1 + ((x ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 / (2 * β))))
      (-(x0 * ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β *
        (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / (2 * β))) /
        (x0 ^ 2 + y0 ^ 2)) x0 := by
  have hr0_pos : 0 < x0 ^ 2 + y0 ^ 2 := lt_of_le_of_ne (by positivity) hr0.symm
  have hq0 : 0 < (x0 ^ 2 + y0 ^ 2) / Asat ^ 2 := div_pos hr0_pos (sq_pos_of_pos hAsat)
  have hW0 : 0 < 1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β := by
    have : 0 < ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β := Real.rpow_pos_of_pos hq0 β; linarith
  have hd_quad : HasDerivAt (fun x : ℝ ↦ (x ^ 2 + y0 ^ 2) / Asat ^ 2) (2 * x0 / Asat ^ 2) x0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + y0 ^ 2) (2 * x0) x0 := by
      simpa using (hasDerivAt_pow 2 x0).add_const (y0 ^ 2)
    simpa [div_eq_mul_inv] using h1.div_const (Asat ^ 2)
  have hd_W : HasDerivAt (fun x : ℝ ↦ 1 + ((x ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β)
      (2 * x0 / Asat ^ 2 * β * ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ (β - 1)) x0 := by
    simpa using (hd_quad.rpow_const (Or.inl hq0.ne')).const_add 1
  refine (hd_W.rpow_const (p := -(1 / (2 * β))) (Or.inl hW0.ne')).congr_deriv ?_
  have hexp1 : -(1 / (2 * β)) - 1 = -(1 + 2 * β) / (2 * β) := by field_simp [hβ.ne']; ring
  have hq_split :
      2 * x0 / Asat ^ 2 * β * ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ (β - 1) =
        β * (2 * x0 * ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β / (x0 ^ 2 + y0 ^ 2)) := by
    have hq_pow : ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β =
        ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ (β - 1) * ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) := by
      rw [← Real.rpow_add_one hq0.ne', sub_add_cancel]
    rw [hq_pow]; field_simp [hAsat.ne', hr0_pos.ne']
  rw [hexp1, hq_split]; field_simp [hβ.ne', hr0_pos.ne']

/-- Exact partial derivative $\frac{\partial U}{\partial x}(x_0, y_0) = \mathrm{ekfSlopeRe}$ for
$A_{\mathrm{sat}} > 0$, $\beta > 0$, and $(x_0, y_0) \neq (0, 0)$. -/
theorem hasDerivAt_sspaU_eq_ekfSlopeRe {Asat β x0 y0 : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β)
    (hr0 : x0 ^ 2 + y0 ^ 2 ≠ 0) :
    HasDerivAt (fun x ↦ sspaU Asat β x y0) (ekfSlopeRe Asat β x0 y0) x0 := by
  have hfun : (fun x ↦ sspaU Asat β x y0) =
      fun x ↦ x * (1 + ((x ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 / (2 * β))) := by
    ext x; unfold sspaU; rw [div_eq_mul_inv, sspaDenom_eq_rpow_neg hAsat]
  rw [hfun]
  refine ((hasDerivAt_id' x0).mul (hasDerivAt_sspaWeight hAsat hβ hr0)).congr_deriv ?_
  unfold ekfSlopeRe
  have hr0_pos : 0 < x0 ^ 2 + y0 ^ 2 := lt_of_le_of_ne (by positivity) hr0.symm
  have hq0 : 0 < (x0 ^ 2 + y0 ^ 2) / Asat ^ 2 := div_pos hr0_pos (sq_pos_of_pos hAsat)
  have hW0 : 0 < 1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β := by
    have : 0 < ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β := Real.rpow_pos_of_pos hq0 β; linarith
  have hW_split :
      (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 / (2 * β))) =
        (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / (2 * β)) *
          (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) := by
    rw [← Real.rpow_add_one hW0.ne']; congr 1; field_simp [hβ.ne']; ring
  have hr_32 : (x0 ^ 2 + y0 ^ 2) ^ ((3 : ℝ) / 2) =
      Real.sqrt (x0 ^ 2 + y0 ^ 2) * (x0 ^ 2 + y0 ^ 2) := by
    have h12 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
    rw [h12, Real.rpow_add_one hr0_pos.ne', Real.sqrt_eq_rpow]
  have hsqrt_ne : Real.sqrt (x0 ^ 2 + y0 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hr0_pos).ne'
  rw [hW_split, hr_32]; field_simp [hr0_pos.ne', hsqrt_ne]; ring

/-- Exact partial derivative $\frac{\partial V}{\partial x}(x_0, y_0) = \mathrm{ekfSlopeImExact}$
for $A_{\mathrm{sat}} > 0$, $\beta > 0$, and $(x_0, y_0) \neq (0, 0)$. -/
theorem hasDerivAt_sspaV_eq_ekfSlopeImExact {Asat β x0 y0 : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β)
    (hr0 : x0 ^ 2 + y0 ^ 2 ≠ 0) :
    HasDerivAt (fun x ↦ sspaV Asat β x y0) (ekfSlopeImExact Asat β x0 y0) x0 := by
  have hfun : (fun x ↦ sspaV Asat β x y0) =
      fun x ↦ y0 * (1 + ((x ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 / (2 * β))) := by
    ext x; unfold sspaV; rw [div_eq_mul_inv, sspaDenom_eq_rpow_neg hAsat]
  rw [hfun]
  refine ((hasDerivAt_sspaWeight hAsat hβ hr0).const_mul y0).congr_deriv ?_
  unfold ekfSlopeImExact; ring

private lemma ekfSlopeIm_eq_abs_factor {Asat β x0 : ℝ} (hAsat : 0 < Asat) (hx0 : x0 ≠ 0) (y0 : ℝ) :
    ekfSlopeIm Asat β x0 y0 =
      -(|x0| * y0 * ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β *
        (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / (2 * β))) /
        (x0 ^ 2 + y0 ^ 2) := by
  unfold ekfSlopeIm
  have hr0 : 0 < x0 ^ 2 + y0 ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (x0 ^ 2 + y0 ^ 2) := Real.sqrt_pos.2 hr0
  have hratio_pos : 0 < Real.sqrt (x0 ^ 2 + y0 ^ 2) / Asat := div_pos hsqrt_pos hAsat
  have h1 : 1 + y0 ^ 2 / x0 ^ 2 = (x0 ^ 2 + y0 ^ 2) / x0 ^ 2 := by field_simp [hx0]
  have hsqrt_ratio : Real.sqrt (1 + y0 ^ 2 / x0 ^ 2) = Real.sqrt (x0 ^ 2 + y0 ^ 2) / |x0| := by
    rw [h1, Real.sqrt_div hr0.le, Real.sqrt_sq_eq_abs]
  have hrpow_split :
      ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β =
        (Real.sqrt (x0 ^ 2 + y0 ^ 2) / Asat) ^ (2 * β - 1) *
          (Real.sqrt (x0 ^ 2 + y0 ^ 2) / Asat) := by
    have hsq : (x0 ^ 2 + y0 ^ 2) / Asat ^ 2 = (Real.sqrt (x0 ^ 2 + y0 ^ 2) / Asat) ^ (2 : ℝ) := by
      rw [Real.rpow_two, div_pow, Real.sq_sqrt hr0.le]
    rw [hsq, ← Real.rpow_mul hratio_pos.le, ← Real.rpow_add_one hratio_pos.ne', sub_add_cancel]
  rw [hsqrt_ratio]; nth_rw 2 [hrpow_split]
  have habs_ne : |x0| ≠ 0 := abs_ne_zero.2 hx0
  field_simp [hAsat.ne', hr0.ne', habs_ne, hsqrt_pos.ne']; rw [Real.sq_sqrt hr0.le]

/-- On the right half-plane $x_0 > 0$, `ekfSlopeImExact` agrees with `ekfSlopeIm`. -/
theorem ekfSlopeImExact_eq_ekfSlopeIm_of_pos {Asat β x0 : ℝ} (hAsat : 0 < Asat) (hx0 : 0 < x0)
    (y0 : ℝ) : ekfSlopeImExact Asat β x0 y0 = ekfSlopeIm Asat β x0 y0 := by
  rw [ekfSlopeIm_eq_abs_factor hAsat hx0.ne' y0, abs_of_pos hx0]; rfl

/-- On the left half-plane $x_0 < 0$, `ekfSlopeImExact` equals `-ekfSlopeIm`. -/
theorem ekfSlopeImExact_eq_neg_ekfSlopeIm_of_neg {Asat β x0 : ℝ} (hAsat : 0 < Asat)
    (hx0 : x0 < 0) (y0 : ℝ) : ekfSlopeImExact Asat β x0 y0 = -ekfSlopeIm Asat β x0 y0 := by
  rw [ekfSlopeIm_eq_abs_factor hAsat hx0.ne y0, abs_of_neg hx0]; unfold ekfSlopeImExact; ring

/-- Exact partial derivative $\frac{\partial V}{\partial x}(x_0, y_0) = \mathrm{ekfSlopeIm}$ for
$A_{\mathrm{sat}} > 0$, $\beta > 0$, and $x_0 > 0$. -/
theorem hasDerivAt_sspaV_eq_ekfSlopeIm {Asat β x0 : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β)
    (hx0 : 0 < x0) (y0 : ℝ) :
    HasDerivAt (fun x ↦ sspaV Asat β x y0) (ekfSlopeIm Asat β x0 y0) x0 := by
  rw [← ekfSlopeImExact_eq_ekfSlopeIm_of_pos hAsat hx0 y0]
  exact hasDerivAt_sspaV_eq_ekfSlopeImExact hAsat hβ (by positivity)

/-- Combined real-axis partial derivative identity for `ekfLinearizationSlope` on $x_0 > 0$. -/
theorem deriv_sspa_eq_ekfLinearizationSlope {Asat β x0 : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β)
    (hx0 : 0 < x0) (y0 : ℝ) :
    Complex.ofReal (deriv (fun x ↦ sspaU Asat β x y0) x0) +
      Complex.I * Complex.ofReal (deriv (fun x ↦ sspaV Asat β x y0) x0) =
      ekfLinearizationSlope Asat β x0 y0 := by
  rw [(hasDerivAt_sspaU_eq_ekfSlopeRe hAsat hβ (by positivity)).deriv,
    (hasDerivAt_sspaV_eq_ekfSlopeIm hAsat hβ hx0 y0).deriv, ekfLinearizationSlope_def]

/-- Combined global real-axis partial derivative identity for `ekfLinearizationSlopeExact` on
$\mathbb{R}^2 \setminus \{(0, 0)\}$. -/
theorem deriv_sspa_eq_ekfLinearizationSlopeExact {Asat β x0 y0 : ℝ} (hAsat : 0 < Asat)
    (hβ : 0 < β) (hr0 : x0 ^ 2 + y0 ^ 2 ≠ 0) :
    Complex.ofReal (deriv (fun x ↦ sspaU Asat β x y0) x0) +
      Complex.I * Complex.ofReal (deriv (fun x ↦ sspaV Asat β x y0) x0) =
      ekfLinearizationSlopeExact Asat β x0 y0 := by
  rw [(hasDerivAt_sspaU_eq_ekfSlopeRe hAsat hβ hr0).deriv,
    (hasDerivAt_sspaV_eq_ekfSlopeImExact hAsat hβ hr0).deriv, ekfLinearizationSlopeExact_def]

/-- On the left half-plane $x_0 < 0$ with $y_0 \neq 0$, the exact derivative
$\frac{\partial V}{\partial x}(x_0, y_0)$ equals `-ekfSlopeIm` and differs from `ekfSlopeIm`. -/
theorem deriv_sspaV_ne_ekfSlopeIm_of_neg {Asat β x0 y0 : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β)
    (hx0 : x0 < 0) (hy0 : y0 ≠ 0) :
    deriv (fun x ↦ sspaV Asat β x y0) x0 = -ekfSlopeIm Asat β x0 y0 ∧
      deriv (fun x ↦ sspaV Asat β x y0) x0 ≠ ekfSlopeIm Asat β x0 y0 := by
  have hr0 : 0 < x0 ^ 2 + y0 ^ 2 := by positivity
  have hderiv : deriv (fun x ↦ sspaV Asat β x y0) x0 = ekfSlopeImExact Asat β x0 y0 :=
    (hasDerivAt_sspaV_eq_ekfSlopeImExact hAsat hβ hr0.ne').deriv
  have hneg : deriv (fun x ↦ sspaV Asat β x y0) x0 = -ekfSlopeIm Asat β x0 y0 := by
    rw [hderiv, ekfSlopeImExact_eq_neg_ekfSlopeIm_of_neg hAsat hx0 y0]
  refine ⟨hneg, ?_⟩
  intro heq
  have hzero : ekfSlopeImExact Asat β x0 y0 = 0 := by linarith
  have hq : 0 < ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β :=
    Real.rpow_pos_of_pos (div_pos hr0 (sq_pos_of_pos hAsat)) β
  have hW : 0 < (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / (2 * β)) :=
    Real.rpow_pos_of_pos (by linarith) _
  unfold ekfSlopeImExact at hzero
  have hnum : x0 * y0 * ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β *
      (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / (2 * β)) = 0 := by
    have := div_eq_zero_iff.mp hzero
    rcases this with h1 | h2
    · exact neg_eq_zero.mp h1
    · exact absurd h2 hr0.ne'
  have hprod_ne : x0 * y0 * ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β *
      (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / (2 * β)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hx0.ne hy0) hq.ne') hW.ne'
  exact hprod_ne hnum

/-- Concrete witness at $A_{\mathrm{sat}} = 1$, $\beta = 1$, $x_0 = -1$, $y_0 = 1$ showing that
$\frac{\partial V}{\partial x}(-1, 1) = 3^{-3/2} = -\mathrm{ekfSlopeIm}(1, 1, -1, 1) \neq
\mathrm{ekfSlopeIm}(1, 1, -1, 1)$. -/
theorem ekfSlopeIm_neg_x_counterexample :
    deriv (fun x ↦ sspaV 1 1 x 1) (-1) = (3 : ℝ) ^ (-(3 : ℝ) / 2) ∧
      ekfSlopeIm 1 1 (-1) 1 = -((3 : ℝ) ^ (-(3 : ℝ) / 2)) ∧
      deriv (fun x ↦ sspaV 1 1 x 1) (-1) ≠ ekfSlopeIm 1 1 (-1) 1 := by
  have hne := deriv_sspaV_ne_ekfSlopeIm_of_neg (Asat := 1) (β := 1) (x0 := -1) (y0 := 1)
    one_pos one_pos (by norm_num) one_ne_zero
  have hexact : ekfSlopeImExact 1 1 (-1) 1 = (3 : ℝ) ^ (-(3 : ℝ) / 2) := by
    unfold ekfSlopeImExact; norm_num
  have hval : deriv (fun x ↦ sspaV 1 1 x 1) (-1) = (3 : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [(hasDerivAt_sspaV_eq_ekfSlopeImExact (Asat := 1) (β := 1) (x0 := -1) (y0 := 1)
      one_pos one_pos (by norm_num)).deriv, hexact]
  exact ⟨hval, by linarith [hne.1, hval], hne.2⟩

/-- Exact partial derivative $\frac{\partial U}{\partial y}(x_0, y_0) = \mathrm{ekfSlopeImExact}$
for $A_{\mathrm{sat}} > 0$, $\beta > 0$, and $(x_0, y_0) \neq (0, 0)$. -/
theorem hasDerivAt_sspaU_y {Asat β x0 y0 : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β)
    (hr0 : x0 ^ 2 + y0 ^ 2 ≠ 0) :
    HasDerivAt (fun y ↦ sspaU Asat β x0 y) (ekfSlopeImExact Asat β x0 y0) y0 := by
  have hfun : (fun y ↦ sspaU Asat β x0 y) = fun y ↦ sspaV Asat β y x0 := by
    ext y; unfold sspaU sspaV; rw [add_comm (x0 ^ 2)]
  have hsymm : ekfSlopeImExact Asat β y0 x0 = ekfSlopeImExact Asat β x0 y0 := by
    unfold ekfSlopeImExact; rw [add_comm (y0 ^ 2), mul_comm y0 x0]
  rw [hfun, ← hsymm]
  exact hasDerivAt_sspaV_eq_ekfSlopeImExact hAsat hβ (by rwa [add_comm])

/-- Exact partial derivative $\frac{\partial V}{\partial y}(x_0, y_0) =
\mathrm{ekfSlopeRe}(A_{\mathrm{sat}}, \beta, y_0, x_0)$ for $A_{\mathrm{sat}} > 0$, $\beta > 0$,
and $(x_0, y_0) \neq (0, 0)$. -/
theorem hasDerivAt_sspaV_y {Asat β x0 y0 : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β)
    (hr0 : x0 ^ 2 + y0 ^ 2 ≠ 0) :
    HasDerivAt (fun y ↦ sspaV Asat β x0 y) (ekfSlopeRe Asat β y0 x0) y0 := by
  have hfun : (fun y ↦ sspaV Asat β x0 y) = fun y ↦ sspaU Asat β y x0 := by
    ext y; unfold sspaV sspaU; rw [add_comm (x0 ^ 2)]
  rw [hfun]
  exact hasDerivAt_sspaU_eq_ekfSlopeRe hAsat hβ (by rwa [add_comm])

/-- The SSPA transfer function $F_{\mathrm{HPA}}$ fails the Cauchy–Riemann equations and is not
complex-differentiable at any $z \neq 0$ when $A_{\mathrm{sat}} > 0$ and $\beta > 0$. -/
theorem not_differentiableAt_sspaTransfer {Asat β : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β)
    {z : ℂ} (hz : z ≠ 0) : ¬ DifferentiableAt ℂ (sspaTransfer Asat β) z := by
  intro hdiff
  set x0 : ℝ := z.re
  set y0 : ℝ := z.im
  set f' : ℂ := deriv (sspaTransfer Asat β) z
  have hz_eq : (x0 : ℂ) + Complex.I * (y0 : ℂ) = z := by
    rw [mul_comm]; exact Complex.re_add_im z
  have hr0_pos : 0 < x0 ^ 2 + y0 ^ 2 := by
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
    simpa [Complex.normSq_apply, sq, x0, y0] using hns
  have hr0 : x0 ^ 2 + y0 ^ 2 ≠ 0 := hr0_pos.ne'
  have hfR := (hz_eq.symm ▸ hdiff.hasDerivAt).hasFDerivAt.restrictScalars ℝ
  have hγ1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + Complex.I * (y0 : ℂ)) (1 : ℂ) x0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x0)).add_const
      (Complex.I * (y0 : ℂ))
  have hγ2 : HasDerivAt (fun y : ℝ ↦ (x0 : ℂ) + Complex.I * (y : ℂ)) Complex.I y0 := by
    simpa using
      ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := y0)).const_mul Complex.I).const_add
        (x0 : ℂ)
  have hcomp1 : HasDerivAt
      (fun x : ℝ ↦ sspaTransfer Asat β ((x : ℂ) + Complex.I * (y0 : ℂ))) f' x0 := by
    simpa [Function.comp_def, hz_eq, f'] using hfR.comp_hasDerivAt x0 hγ1
  have hcomp2 : HasDerivAt
      (fun y : ℝ ↦ sspaTransfer Asat β ((x0 : ℂ) + Complex.I * (y : ℂ)))
      (Complex.I * f') y0 := by
    simpa [Function.comp_def, smul_eq_mul, hz_eq, f'] using hfR.comp_hasDerivAt y0 hγ2
  have hU_re : (fun x : ℝ ↦ (sspaTransfer Asat β ((x : ℂ) + Complex.I * (y0 : ℂ))).re) =
      fun x ↦ sspaU Asat β x y0 := by
    ext x; rw [sspaTransfer_eq_sspaU_add_I_sspaV]; simp
  have hV_im : (fun x : ℝ ↦ (sspaTransfer Asat β ((x : ℂ) + Complex.I * (y0 : ℂ))).im) =
      fun x ↦ sspaV Asat β x y0 := by
    ext x; rw [sspaTransfer_eq_sspaU_add_I_sspaV]; simp
  have hUy_re : (fun y : ℝ ↦ (sspaTransfer Asat β ((x0 : ℂ) + Complex.I * (y : ℂ))).re) =
      fun y ↦ sspaU Asat β x0 y := by
    ext y; rw [sspaTransfer_eq_sspaU_add_I_sspaV]; simp
  have hVy_im : (fun y : ℝ ↦ (sspaTransfer Asat β ((x0 : ℂ) + Complex.I * (y : ℂ))).im) =
      fun y ↦ sspaV Asat β x0 y := by
    ext y; rw [sspaTransfer_eq_sspaU_add_I_sspaV]; simp
  have hUx : f'.re = ekfSlopeRe Asat β x0 y0 := by
    have h1 : HasDerivAt (fun x ↦ sspaU Asat β x y0) f'.re x0 := by
      rw [← hU_re]; exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x0 hcomp1
    exact h1.unique (hasDerivAt_sspaU_eq_ekfSlopeRe hAsat hβ hr0)
  have hVx : f'.im = ekfSlopeImExact Asat β x0 y0 := by
    have h1 : HasDerivAt (fun x ↦ sspaV Asat β x y0) f'.im x0 := by
      rw [← hV_im]; exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x0 hcomp1
    exact h1.unique (hasDerivAt_sspaV_eq_ekfSlopeImExact hAsat hβ hr0)
  have hUy : -f'.im = ekfSlopeImExact Asat β x0 y0 := by
    have h1 : HasDerivAt (fun y ↦ sspaU Asat β x0 y) (Complex.I * f').re y0 := by
      rw [← hUy_re]; exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt y0 hcomp2
    simpa using h1.unique (hasDerivAt_sspaU_y hAsat hβ hr0)
  have hVy : f'.re = ekfSlopeRe Asat β y0 x0 := by
    have h1 : HasDerivAt (fun y ↦ sspaV Asat β x0 y) (Complex.I * f').im y0 := by
      rw [← hVy_im]; exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt y0 hcomp2
    simpa using h1.unique (hasDerivAt_sspaV_y hAsat hβ hr0)
  have hq : 0 < ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β :=
    Real.rpow_pos_of_pos (div_pos hr0_pos (sq_pos_of_pos hAsat)) β
  have hW : 0 < (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / (2 * β)) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hxy : x0 * y0 = 0 := by
    have hIm0 : ekfSlopeImExact Asat β x0 y0 = 0 := by linarith
    unfold ekfSlopeImExact at hIm0
    rcases div_eq_zero_iff.mp hIm0 with hnum | hden
    · have h0 : x0 * y0 * ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β *
          (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / (2 * β)) = 0 :=
        neg_eq_zero.mp hnum
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hW.ne')).resolve_right hq.ne'
    · exact absurd hden hr0
  have hsq_eq : x0 ^ 2 = y0 ^ 2 := by
    have hRe_eq : ekfSlopeRe Asat β x0 y0 = ekfSlopeRe Asat β y0 x0 := hUx.symm.trans hVy
    unfold ekfSlopeRe at hRe_eq
    rw [add_comm (y0 ^ 2) (x0 ^ 2)] at hRe_eq
    have hden_ne : (x0 ^ 2 + y0 ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hr0_pos _).ne'
    have hfac_ne : Real.sqrt (x0 ^ 2 + y0 ^ 2) *
        (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / (2 * β)) ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.2 hr0_pos).ne' hW.ne'
    have hlin : x0 ^ 2 + y0 ^ 2 * (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) =
        y0 ^ 2 + x0 ^ 2 * (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) :=
      mul_left_cancel₀ hfac_ne ((div_left_inj₀ hden_ne).mp hRe_eq)
    have hdiff_q : (y0 ^ 2 - x0 ^ 2) * ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β = 0 := by linarith
    have hsub0 : y0 ^ 2 - x0 ^ 2 = 0 := (mul_eq_zero.mp hdiff_q).resolve_right hq.ne'
    linarith
  rcases mul_eq_zero.mp hxy with hx0 | hy0
  · apply hr0; rw [hx0] at hsq_eq ⊢; linarith
  · apply hr0; rw [hy0] at hsq_eq ⊢; linarith

/-- Extended Kalman filter gain $K(n) = \frac{M(n|n-1)\sqrt{\rho} h^* f(n)^*}
{\sigma_e^2 + \rho |h|^2 |f(n)|^2 M(n|n-1)}$. -/
def ekfGainFromPred (ρ σeSq : ℝ) (h fSlope : ℂ) (mPred : ℝ) : ℂ :=
  ((mPred * Real.sqrt ρ : ℝ) : ℂ) * star h * star fSlope /
    ((σeSq + ρ * Complex.normSq h * Complex.normSq fSlope * mPred : ℝ) : ℂ)

/-- Unfolding lemma for `ekfGainFromPred`. -/
theorem ekfGainFromPred_def (ρ σeSq : ℝ) (h fSlope : ℂ) (mPred : ℝ) :
    ekfGainFromPred ρ σeSq h fSlope mPred =
      ((mPred * Real.sqrt ρ : ℝ) : ℂ) * star h * star fSlope /
        ((σeSq + ρ * Complex.normSq h * Complex.normSq fSlope * mPred : ℝ) : ℂ) := by rfl

/-- Single-step EKF updated MMSE rational expression. -/
def ekfUpdMmseStep (a σuSq σeSq ρ hNormSq fNormSq mPrev : ℝ) : ℝ :=
  (a ^ 2 * σeSq * mPrev + σeSq * σuSq) /
    (σeSq + ρ * hNormSq * fNormSq * (a ^ 2 * mPrev + σuSq))

/-- Unfolding lemma for `ekfUpdMmseStep`. -/
theorem ekfUpdMmseStep_def (a σuSq σeSq ρ hNormSq fNormSq mPrev : ℝ) :
    ekfUpdMmseStep a σuSq σeSq ρ hNormSq fNormSq mPrev =
      (a ^ 2 * σeSq * mPrev + σeSq * σuSq) /
        (σeSq + ρ * hNormSq * fNormSq * (a ^ 2 * mPrev + σuSq)) := by rfl

/-- Complex algebraic reduction of the EKF posterior error covariance update. -/
theorem ekfUpdMmseStep_complex_eq (a σuSq σeSq : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (h fSlope : ℂ)
    (mPrev : ℝ)
    (hden : σeSq + ρ * Complex.normSq h * Complex.normSq fSlope * (a ^ 2 * mPrev + σuSq) ≠ 0) :
    ((1 : ℂ) -
      ekfGainFromPred ρ σeSq h fSlope (a ^ 2 * mPrev + σuSq) *
        (Real.sqrt ρ : ℂ) * h * fSlope) *
      ((a ^ 2 * mPrev + σuSq : ℝ) : ℂ) =
      (ekfUpdMmseStep a σuSq σeSq ρ (Complex.normSq h) (Complex.normSq fSlope) mPrev : ℂ) := by
  unfold ekfGainFromPred ekfUpdMmseStep
  have hconj_h : star h * h = (Complex.normSq h : ℂ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  have hconj_f : star fSlope * fSlope = (Complex.normSq fSlope : ℂ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  have hsqrt_ρ : (Real.sqrt ρ : ℂ) * (Real.sqrt ρ : ℂ) = (ρ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hρ
  have hprod :
      (((a ^ 2 * mPrev + σuSq) * Real.sqrt ρ : ℝ) : ℂ) * star h * star fSlope *
          (Real.sqrt ρ : ℂ) * h * fSlope =
        ((ρ * Complex.normSq h * Complex.normSq fSlope * (a ^ 2 * mPrev + σuSq) : ℝ) : ℂ) := by
    calc
      (((a ^ 2 * mPrev + σuSq) * Real.sqrt ρ : ℝ) : ℂ) * star h * star fSlope *
          (Real.sqrt ρ : ℂ) * h * fSlope
        = ((a ^ 2 * mPrev + σuSq : ℝ) : ℂ) * ((Real.sqrt ρ : ℂ) * (Real.sqrt ρ : ℂ)) *
            (star h * h) * (star fSlope * fSlope) := by push_cast; ring
      _ = ((ρ * Complex.normSq h * Complex.normSq fSlope * (a ^ 2 * mPrev + σuSq) : ℝ) : ℂ) := by
        rw [hsqrt_ρ, hconj_h, hconj_f]; push_cast; ring
  have hdenC :
      ((σeSq + ρ * Complex.normSq h * Complex.normSq fSlope *
        (a ^ 2 * mPrev + σuSq) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, hprod, one_sub_div hdenC,
    div_mul_eq_mul_div, Complex.ofReal_div]
  congr 1; push_cast; ring

/-- Coupled EKF state pair $(\hat{x}(n-1|n-1), M(n-1|n-1))$ propagated sequentially across symbol
times $n \in \mathbb{N}$ from initial state `(xInit, mInit)` using the printed slope
`ekfLinearizationSlope`. -/
def ekfState (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ) :
    ℕ → ℂ × ℝ
  | 0 => (xInit, mInit)
  | n + 1 =>
    let prev := ekfState Asat β a σuSq σeSq ρ h xInit mInit yObs n
    let xPred : ℂ := (a : ℂ) * prev.1
    let mPred : ℝ := a ^ 2 * prev.2 + σuSq
    let fSlope : ℂ := ekfLinearizationSlope Asat β xPred.re xPred.im
    let gain : ℂ := ekfGainFromPred ρ σeSq h fSlope mPred
    let xUpd : ℂ := xPred + gain * (yObs n - (Real.sqrt ρ : ℂ) * h * sspaTransfer Asat β xPred)
    let mUpd : ℝ :=
      ekfUpdMmseStep a σuSq σeSq ρ (Complex.normSq h) (Complex.normSq fSlope) prev.2
    (xUpd, mUpd)

/-- EKF one-step state prediction $\hat{x}(n|n-1) = a \hat{x}(n-1|n-1)$. -/
def ekfPredEst (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ)
    (n : ℕ) : ℂ := (a : ℂ) * (ekfState Asat β a σuSq σeSq ρ h xInit mInit yObs n).1

/-- EKF one-step predicted MMSE $M(n|n-1) = a^2 M(n-1|n-1) + \sigma_u^2$. -/
def ekfPredMmse (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ)
    (n : ℕ) : ℝ := a ^ 2 * (ekfState Asat β a σuSq σeSq ρ h xInit mInit yObs n).2 + σuSq

/-- EKF linearization slope sequence $f(n)$ evaluated at the predicted state $\hat{x}(n|n-1)$. -/
def ekfSlopeSeq (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ)
    (n : ℕ) : ℂ :=
  let xPred := ekfPredEst Asat β a σuSq σeSq ρ h xInit mInit yObs n
  ekfLinearizationSlope Asat β xPred.re xPred.im

/-- EKF Kalman gain sequence $K(n)$. -/
def ekfGain (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ)
    (n : ℕ) : ℂ :=
  ekfGainFromPred ρ σeSq h (ekfSlopeSeq Asat β a σuSq σeSq ρ h xInit mInit yObs n)
    (ekfPredMmse Asat β a σuSq σeSq ρ h xInit mInit yObs n)

/-- EKF updated state estimate $\hat{x}(n|n)$. -/
def ekfUpdEst (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ)
    (n : ℕ) : ℂ := (ekfState Asat β a σuSq σeSq ρ h xInit mInit yObs (n + 1)).1

/-- EKF updated posterior MMSE sequence $M(n|n)$. -/
def ekfMmse (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ)
    (n : ℕ) : ℝ := (ekfState Asat β a σuSq σeSq ρ h xInit mInit yObs (n + 1)).2

/-- EKF state prediction recursion $\hat{x}(n+1|n) = a \hat{x}(n|n)$. -/
theorem ekfPredEst_succ (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ)
    (yObs : ℕ → ℂ) (n : ℕ) :
    ekfPredEst Asat β a σuSq σeSq ρ h xInit mInit yObs (n + 1) =
      (a : ℂ) * ekfUpdEst Asat β a σuSq σeSq ρ h xInit mInit yObs n := by rfl

/-- EKF predicted MMSE recursion $M(n+1|n) = a^2 M(n|n) + \sigma_u^2$. -/
theorem ekfPredMmse_succ (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ)
    (yObs : ℕ → ℂ) (n : ℕ) :
    ekfPredMmse Asat β a σuSq σeSq ρ h xInit mInit yObs (n + 1) =
      a ^ 2 * ekfMmse Asat β a σuSq σeSq ρ h xInit mInit yObs n + σuSq := by rfl

/-- EKF gain equation for $K(n)$ in terms of $M(n|n-1)$ and $f(n)$. -/
theorem ekfGain_eq (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ)
    (n : ℕ) :
    ekfGain Asat β a σuSq σeSq ρ h xInit mInit yObs n =
      ekfGainFromPred ρ σeSq h (ekfSlopeSeq Asat β a σuSq σeSq ρ h xInit mInit yObs n)
        (ekfPredMmse Asat β a σuSq σeSq ρ h xInit mInit yObs n) := by rfl

/-- EKF measurement update equation for $\hat{x}(n|n)$. -/
theorem ekfUpdEst_eq (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ)
    (n : ℕ) :
    ekfUpdEst Asat β a σuSq σeSq ρ h xInit mInit yObs n =
      ekfPredEst Asat β a σuSq σeSq ρ h xInit mInit yObs n +
        ekfGain Asat β a σuSq σeSq ρ h xInit mInit yObs n *
          (yObs n - (Real.sqrt ρ : ℂ) * h *
            sspaTransfer Asat β (ekfPredEst Asat β a σuSq σeSq ρ h xInit mInit yObs n)) := by rfl

/-- EKF MMSE recursion $M(n+1|n+1)$ in terms of $M(n|n)$ and $f(n+1)$. -/
theorem ekfMmse_succ (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ)
    (n : ℕ) :
    ekfMmse Asat β a σuSq σeSq ρ h xInit mInit yObs (n + 1) =
      ekfUpdMmseStep a σuSq σeSq ρ (Complex.normSq h)
        (Complex.normSq (ekfSlopeSeq Asat β a σuSq σeSq ρ h xInit mInit yObs (n + 1)))
        (ekfMmse Asat β a σuSq σeSq ρ h xInit mInit yObs n) := by rfl

/-- Coupled global EKF state pair $(\hat{x}(n-1|n-1), M(n-1|n-1))$ propagated sequentially across
symbol times $n \in \mathbb{N}$ using the exact directional derivative
`ekfLinearizationSlopeExact`. -/
def ekfStateExact (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ) :
    ℕ → ℂ × ℝ
  | 0 => (xInit, mInit)
  | n + 1 =>
    let prev := ekfStateExact Asat β a σuSq σeSq ρ h xInit mInit yObs n
    let xPred : ℂ := (a : ℂ) * prev.1
    let mPred : ℝ := a ^ 2 * prev.2 + σuSq
    let fSlope : ℂ := ekfLinearizationSlopeExact Asat β xPred.re xPred.im
    let gain : ℂ := ekfGainFromPred ρ σeSq h fSlope mPred
    let xUpd : ℂ := xPred + gain * (yObs n - (Real.sqrt ρ : ℂ) * h * sspaTransfer Asat β xPred)
    let mUpd : ℝ :=
      ekfUpdMmseStep a σuSq σeSq ρ (Complex.normSq h) (Complex.normSq fSlope) prev.2
    (xUpd, mUpd)

/-- Global EKF one-step state prediction $\hat{x}(n|n-1) = a \hat{x}(n-1|n-1)$. -/
def ekfPredEstExact (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ)
    (n : ℕ) : ℂ := (a : ℂ) * (ekfStateExact Asat β a σuSq σeSq ρ h xInit mInit yObs n).1

/-- Global EKF one-step predicted MMSE $M(n|n-1) = a^2 M(n-1|n-1) + \sigma_u^2$. -/
def ekfPredMmseExact (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ)
    (n : ℕ) : ℝ := a ^ 2 * (ekfStateExact Asat β a σuSq σeSq ρ h xInit mInit yObs n).2 + σuSq

/-- Global EKF linearization slope sequence $f(n)$ evaluated at $\hat{x}(n|n-1)$. -/
def ekfSlopeSeqExact (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ)
    (n : ℕ) : ℂ :=
  let xPred := ekfPredEstExact Asat β a σuSq σeSq ρ h xInit mInit yObs n
  ekfLinearizationSlopeExact Asat β xPred.re xPred.im

/-- Global EKF Kalman gain sequence $K(n)$. -/
def ekfGainExact (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ)
    (n : ℕ) : ℂ :=
  ekfGainFromPred ρ σeSq h (ekfSlopeSeqExact Asat β a σuSq σeSq ρ h xInit mInit yObs n)
    (ekfPredMmseExact Asat β a σuSq σeSq ρ h xInit mInit yObs n)

/-- Global EKF updated state estimate $\hat{x}(n|n)$. -/
def ekfUpdEstExact (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ)
    (n : ℕ) : ℂ := (ekfStateExact Asat β a σuSq σeSq ρ h xInit mInit yObs (n + 1)).1

/-- Global EKF updated posterior MMSE sequence $M(n|n)$. -/
def ekfMmseExact (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ)
    (n : ℕ) : ℝ := (ekfStateExact Asat β a σuSq σeSq ρ h xInit mInit yObs (n + 1)).2

/-- Global EKF state prediction recursion $\hat{x}(n+1|n) = a \hat{x}(n|n)$. -/
theorem ekfPredEstExact_succ (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ)
    (yObs : ℕ → ℂ) (n : ℕ) :
    ekfPredEstExact Asat β a σuSq σeSq ρ h xInit mInit yObs (n + 1) =
      (a : ℂ) * ekfUpdEstExact Asat β a σuSq σeSq ρ h xInit mInit yObs n := by rfl

/-- Global EKF predicted MMSE recursion $M(n+1|n) = a^2 M(n|n) + \sigma_u^2$. -/
theorem ekfPredMmseExact_succ (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ)
    (yObs : ℕ → ℂ) (n : ℕ) :
    ekfPredMmseExact Asat β a σuSq σeSq ρ h xInit mInit yObs (n + 1) =
      a ^ 2 * ekfMmseExact Asat β a σuSq σeSq ρ h xInit mInit yObs n + σuSq := by rfl

/-- Global EKF gain equation for $K(n)$ in terms of $M(n|n-1)$ and $f(n)$. -/
theorem ekfGainExact_eq (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ)
    (yObs : ℕ → ℂ) (n : ℕ) :
    ekfGainExact Asat β a σuSq σeSq ρ h xInit mInit yObs n =
      ekfGainFromPred ρ σeSq h (ekfSlopeSeqExact Asat β a σuSq σeSq ρ h xInit mInit yObs n)
        (ekfPredMmseExact Asat β a σuSq σeSq ρ h xInit mInit yObs n) := by rfl

/-- Global EKF measurement update equation for $\hat{x}(n|n)$. -/
theorem ekfUpdEstExact_eq (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ)
    (yObs : ℕ → ℂ) (n : ℕ) :
    ekfUpdEstExact Asat β a σuSq σeSq ρ h xInit mInit yObs n =
      ekfPredEstExact Asat β a σuSq σeSq ρ h xInit mInit yObs n +
        ekfGainExact Asat β a σuSq σeSq ρ h xInit mInit yObs n *
          (yObs n - (Real.sqrt ρ : ℂ) * h *
            sspaTransfer Asat β (ekfPredEstExact Asat β a σuSq σeSq ρ h xInit mInit yObs n)) := by
  rfl

/-- Global EKF MMSE recursion $M(n+1|n+1)$ in terms of $M(n|n)$ and $f(n+1)$. -/
theorem ekfMmseExact_succ (Asat β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ)
    (yObs : ℕ → ℂ) (n : ℕ) :
    ekfMmseExact Asat β a σuSq σeSq ρ h xInit mInit yObs (n + 1) =
      ekfUpdMmseStep a σuSq σeSq ρ (Complex.normSq h)
        (Complex.normSq (ekfSlopeSeqExact Asat β a σuSq σeSq ρ h xInit mInit yObs (n + 1)))
        (ekfMmseExact Asat β a σuSq σeSq ρ h xInit mInit yObs n) := by rfl

/-- Whenever all predicted states `ekfPredEstExact ... k` ($k < n$) lie in the open right
half-plane $\Re(\hat{x}(k|k-1)) > 0$, the exact EKF recursion `ekfStateExact` agrees with
`ekfState` (together with `ekfMmseExact`, `ekfUpdEstExact`, and `ekfGainExact`). -/
theorem ekfStateExact_eq_ekfState_of_re_pos {Asat : ℝ} (hAsat : 0 < Asat)
    (β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ) (n : ℕ)
    (hre : ∀ k < n, 0 < (ekfPredEstExact Asat β a σuSq σeSq ρ h xInit mInit yObs k).re) :
    ekfStateExact Asat β a σuSq σeSq ρ h xInit mInit yObs n =
      ekfState Asat β a σuSq σeSq ρ h xInit mInit yObs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev :
        ekfStateExact Asat β a σuSq σeSq ρ h xInit mInit yObs n =
          ekfState Asat β a σuSq σeSq ρ h xInit mInit yObs n :=
      ih fun k hk => hre k (Nat.lt_succ_of_lt hk)
    have hre_n : 0 < ((a : ℂ) *
        (ekfStateExact Asat β a σuSq σeSq ρ h xInit mInit yObs n).1).re :=
      hre n (Nat.lt_succ_self n)
    have hslope :
        ekfLinearizationSlopeExact Asat β
            ((a : ℂ) * (ekfStateExact Asat β a σuSq σeSq ρ h xInit mInit yObs n).1).re
            ((a : ℂ) * (ekfStateExact Asat β a σuSq σeSq ρ h xInit mInit yObs n).1).im =
          ekfLinearizationSlope Asat β
            ((a : ℂ) * (ekfState Asat β a σuSq σeSq ρ h xInit mInit yObs n).1).re
            ((a : ℂ) * (ekfState Asat β a σuSq σeSq ρ h xInit mInit yObs n).1).im := by
      rw [hprev]
      rw [hprev] at hre_n
      unfold ekfLinearizationSlopeExact ekfLinearizationSlope
      rw [ekfSlopeImExact_eq_ekfSlopeIm_of_pos hAsat hre_n]
    dsimp only [ekfStateExact, ekfState]
    rw [hslope, hprev]

/-- Matching MMSE sequence `ekfMmseExact = ekfMmse` when predicted states up to step $n$ lie in the
open right half-plane. -/
theorem ekfMmseExact_eq_ekfMmse_of_re_pos {Asat : ℝ} (hAsat : 0 < Asat)
    (β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ) (n : ℕ)
    (hre : ∀ k ≤ n, 0 < (ekfPredEstExact Asat β a σuSq σeSq ρ h xInit mInit yObs k).re) :
    ekfMmseExact Asat β a σuSq σeSq ρ h xInit mInit yObs n =
      ekfMmse Asat β a σuSq σeSq ρ h xInit mInit yObs n := by
  unfold ekfMmseExact ekfMmse
  rw [ekfStateExact_eq_ekfState_of_re_pos hAsat β a σuSq σeSq ρ h xInit mInit yObs (n + 1)
    fun k hk => hre k (Nat.lt_succ_iff.mp hk)]

/-- Matching updated state estimate `ekfUpdEstExact = ekfUpdEst` when predicted states up to step
$n$ lie in the open right half-plane. -/
theorem ekfUpdEstExact_eq_ekfUpdEst_of_re_pos {Asat : ℝ} (hAsat : 0 < Asat)
    (β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ) (n : ℕ)
    (hre : ∀ k ≤ n, 0 < (ekfPredEstExact Asat β a σuSq σeSq ρ h xInit mInit yObs k).re) :
    ekfUpdEstExact Asat β a σuSq σeSq ρ h xInit mInit yObs n =
      ekfUpdEst Asat β a σuSq σeSq ρ h xInit mInit yObs n := by
  unfold ekfUpdEstExact ekfUpdEst
  rw [ekfStateExact_eq_ekfState_of_re_pos hAsat β a σuSq σeSq ρ h xInit mInit yObs (n + 1)
    fun k hk => hre k (Nat.lt_succ_iff.mp hk)]

/-- Matching EKF gain `ekfGainExact = ekfGain` when predicted states up to step $n$ lie in the open
right half-plane. -/
theorem ekfGainExact_eq_ekfGain_of_re_pos {Asat : ℝ} (hAsat : 0 < Asat)
    (β a σuSq σeSq ρ : ℝ) (h : ℂ) (xInit : ℂ) (mInit : ℝ) (yObs : ℕ → ℂ) (n : ℕ)
    (hre : ∀ k ≤ n, 0 < (ekfPredEstExact Asat β a σuSq σeSq ρ h xInit mInit yObs k).re) :
    ekfGainExact Asat β a σuSq σeSq ρ h xInit mInit yObs n =
      ekfGain Asat β a σuSq σeSq ρ h xInit mInit yObs n := by
  have hst :
      ekfStateExact Asat β a σuSq σeSq ρ h xInit mInit yObs n =
        ekfState Asat β a σuSq σeSq ρ h xInit mInit yObs n :=
    ekfStateExact_eq_ekfState_of_re_pos hAsat β a σuSq σeSq ρ h xInit mInit yObs n
      fun k hk => hre k (le_of_lt hk)
  have hpred :
      ekfPredEstExact Asat β a σuSq σeSq ρ h xInit mInit yObs n =
        ekfPredEst Asat β a σuSq σeSq ρ h xInit mInit yObs n := by
    unfold ekfPredEstExact ekfPredEst; rw [hst]
  have hpredM :
      ekfPredMmseExact Asat β a σuSq σeSq ρ h xInit mInit yObs n =
        ekfPredMmse Asat β a σuSq σeSq ρ h xInit mInit yObs n := by
    unfold ekfPredMmseExact ekfPredMmse; rw [hst]
  have hslope :
      ekfSlopeSeqExact Asat β a σuSq σeSq ρ h xInit mInit yObs n =
        ekfSlopeSeq Asat β a σuSq σeSq ρ h xInit mInit yObs n := by
    unfold ekfSlopeSeqExact ekfSlopeSeq
    rw [hpred]
    unfold ekfLinearizationSlopeExact ekfLinearizationSlope
    dsimp only
    rw [ekfSlopeImExact_eq_ekfSlopeIm_of_pos hAsat (hpred ▸ hre n (le_refl n))]
  unfold ekfGainExact ekfGain
  rw [hslope, hpredM]

/-- Because `ekfSlopeImExact` and `ekfSlopeIm` differ at most by a sign for $x_0 \neq 0$, the
squared modulus $|f(n)|^2$ agrees globally on $x_0 \neq 0$. -/
theorem normSq_ekfLinearizationSlopeExact_eq_normSq_ekfLinearizationSlope
    {Asat : ℝ} (hAsat : 0 < Asat) (β : ℝ) {x0 : ℝ} (hx0 : x0 ≠ 0) (y0 : ℝ) :
    Complex.normSq (ekfLinearizationSlopeExact Asat β x0 y0) =
      Complex.normSq (ekfLinearizationSlope Asat β x0 y0) := by
  unfold ekfLinearizationSlopeExact ekfLinearizationSlope
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, sub_zero, one_mul, add_zero]
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · rw [ekfSlopeImExact_eq_neg_ekfSlopeIm_of_neg hAsat hx_neg y0]; ring
  · rw [ekfSlopeImExact_eq_ekfSlopeIm_of_pos hAsat hx_pos y0]

/-- In the open left half-plane $\Re(\hat{x}) < 0$ with $\Im(\hat{x}) \neq 0$, `ekfSlopeImExact`
and `ekfSlopeIm` have opposite signs, so both the single-step EKF gain `ekfGainFromPred` and the
state innovation update differ between `ekfLinearizationSlopeExact` and `ekfLinearizationSlope`
whenever $m_{\mathrm{pred}} \neq 0$, $\rho > 0$, $h \neq 0$, and the innovation is nonzero. -/
theorem ekfUpdEstExact_ne_ekfUpdEst_of_neg_re
    {Asat : ℝ} (hAsat : 0 < Asat) (β : ℝ) {xPred h innov : ℂ}
    (hx_re : xPred.re < 0) (hx_im : xPred.im ≠ 0)
    {ρ σeSq mPred : ℝ} (hρ : 0 < ρ) (hσe : 0 < σeSq) (hm : 0 < mPred)
    (hh : h ≠ 0) (hinnov : innov ≠ 0) :
    let fExact := ekfLinearizationSlopeExact Asat β xPred.re xPred.im
    let fPrinted := ekfLinearizationSlope Asat β xPred.re xPred.im
    let gExact := ekfGainFromPred ρ σeSq h fExact mPred
    let gPrinted := ekfGainFromPred ρ σeSq h fPrinted mPred
    gExact ≠ gPrinted ∧ xPred + gExact * innov ≠ xPred + gPrinted * innov := by
  intro fExact fPrinted gExact gPrinted
  have hr0 : 0 < xPred.re ^ 2 + xPred.im ^ 2 := by positivity
  have hq : 0 < ((xPred.re ^ 2 + xPred.im ^ 2) / Asat ^ 2) ^ β :=
    Real.rpow_pos_of_pos (div_pos hr0 (sq_pos_of_pos hAsat)) β
  have hW : 0 < (1 + ((xPred.re ^ 2 + xPred.im ^ 2) / Asat ^ 2) ^ β) ^
      (-(1 + 2 * β) / (2 * β)) :=
    Real.rpow_pos_of_pos (by linarith) _
  have him_ne0 : ekfSlopeImExact Asat β xPred.re xPred.im ≠ 0 := by
    unfold ekfSlopeImExact
    rw [div_ne_zero_iff, neg_ne_zero]
    exact ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero hx_re.ne hx_im) hq.ne') hW.ne', hr0.ne'⟩
  have him_neg : ekfSlopeImExact Asat β xPred.re xPred.im =
      -ekfSlopeIm Asat β xPred.re xPred.im :=
    ekfSlopeImExact_eq_neg_ekfSlopeIm_of_neg hAsat hx_re xPred.im
  have hf_ne : fExact ≠ fPrinted := by
    intro heq
    have him_eq : fExact.im = fPrinted.im := congrArg Complex.im heq
    dsimp [fExact, fPrinted, ekfLinearizationSlopeExact, ekfLinearizationSlope] at him_eq
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at him_eq
    exact him_ne0 (by linarith)
  have hnormSq_eq : Complex.normSq fExact = Complex.normSq fPrinted :=
    normSq_ekfLinearizationSlopeExact_eq_normSq_ekfLinearizationSlope hAsat β hx_re.ne xPred.im
  have hden_pos : 0 < σeSq + ρ * Complex.normSq h * Complex.normSq fExact * mPred := by
    have : 0 ≤ ρ * Complex.normSq h * Complex.normSq fExact * mPred :=
      mul_nonneg (mul_nonneg (mul_nonneg hρ.le (Complex.normSq_nonneg h))
        (Complex.normSq_nonneg fExact)) hm.le
    linarith
  have hg_ne : gExact ≠ gPrinted := by
    intro heq
    dsimp [gExact, gPrinted, ekfGainFromPred] at heq
    rw [← hnormSq_eq] at heq
    have hdenC :
        ((σeSq + ρ * Complex.normSq h * Complex.normSq fExact * mPred : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hden_pos.ne'
    have hnum_eq := div_left_inj₀ hdenC |>.mp heq
    have hcoeff_ne : (((mPred * Real.sqrt ρ : ℝ) : ℂ) * star h) ≠ 0 := by
      refine mul_ne_zero ?_ (star_ne_zero.mpr hh)
      exact_mod_cast mul_ne_zero hm.ne' (Real.sqrt_pos.mpr hρ).ne'
    have hstar_eq : star fExact = star fPrinted :=
      mul_left_cancel₀ hcoeff_ne (by simpa [mul_assoc] using hnum_eq)
    exact hf_ne (star_injective hstar_eq)
  refine ⟨hg_ne, ?_⟩
  intro heq
  have hmul : gExact * innov = gPrinted * innov := add_left_cancel heq
  exact hg_ne (mul_right_cancel₀ hinnov hmul)

/-! ### Part 3: Slope Contraction, HPA MMSE Degradation, and Large-$A_{\mathrm{sat}}$ Recovery -/

private lemma normSq_ekfLinearizationSlopeExact_eq {Asat : ℝ} (hAsat : 0 < Asat) (β x0 y0 : ℝ)
    (hr0 : x0 ^ 2 + y0 ^ 2 ≠ 0) :
    Complex.normSq (ekfLinearizationSlopeExact Asat β x0 y0) =
      (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / β) *
        ((x0 ^ 2 + y0 ^ 2) ^ 2 +
          2 * ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β * (x0 ^ 2 + y0 ^ 2) * y0 ^ 2 +
          (((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ 2 * (x0 ^ 2 + y0 ^ 2) * y0 ^ 2) /
        (x0 ^ 2 + y0 ^ 2) ^ 2 := by
  set rSq : ℝ := x0 ^ 2 + y0 ^ 2
  set q : ℝ := (rSq / Asat ^ 2) ^ β
  have hr0_pos : 0 < rSq := lt_of_le_of_ne (by positivity) hr0.symm
  have hW_nonneg : 0 ≤ 1 + q := by
    have : 0 ≤ q := Real.rpow_nonneg (by positivity) β; linarith
  have hre : ekfSlopeRe Asat β x0 y0 =
      (1 + q) ^ (-(1 + 2 * β) / (2 * β)) * (rSq + q * y0 ^ 2) / rSq := by
    unfold ekfSlopeRe
    change (Real.sqrt rSq * (1 + q) ^ (-(1 + 2 * β) / (2 * β)) *
        (x0 ^ 2 + y0 ^ 2 * (1 + q))) / rSq ^ ((3 : ℝ) / 2) =
      (1 + q) ^ (-(1 + 2 * β) / (2 * β)) * (rSq + q * y0 ^ 2) / rSq
    have hr_32 : rSq ^ ((3 : ℝ) / 2) = Real.sqrt rSq * rSq := by
      have h12 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
      rw [h12, Real.rpow_add_one hr0_pos.ne', Real.sqrt_eq_rpow]
    have hsqrt_ne : Real.sqrt rSq ≠ 0 := (Real.sqrt_pos.2 hr0_pos).ne'
    have hlin : x0 ^ 2 + y0 ^ 2 * (1 + q) = rSq + q * y0 ^ 2 := by dsimp [rSq]; ring
    rw [hr_32, hlin]
    field_simp [hr0_pos.ne', hsqrt_ne]
  have him : ekfSlopeImExact Asat β x0 y0 =
      -(1 + q) ^ (-(1 + 2 * β) / (2 * β)) * (q * x0 * y0) / rSq := by
    unfold ekfSlopeImExact
    change -(x0 * y0 * q * (1 + q) ^ (-(1 + 2 * β) / (2 * β))) / rSq =
      -(1 + q) ^ (-(1 + 2 * β) / (2 * β)) * (q * x0 * y0) / rSq
    ring
  have hW_sq : ((1 + q) ^ (-(1 + 2 * β) / (2 * β))) ^ 2 = (1 + q) ^ (-(1 + 2 * β) / β) := by
    rw [← Real.rpow_natCast ((1 + q) ^ (-(1 + 2 * β) / (2 * β))) 2, ← Real.rpow_mul hW_nonneg]
    congr 1; push_cast; ring
  have hnorm : Complex.normSq (ekfLinearizationSlopeExact Asat β x0 y0) =
      (ekfSlopeRe Asat β x0 y0) ^ 2 + (ekfSlopeImExact Asat β x0 y0) ^ 2 := by
    unfold ekfLinearizationSlopeExact
    simp [Complex.normSq_apply, sq]
  rw [hnorm, hre, him]
  calc
    ((1 + q) ^ (-(1 + 2 * β) / (2 * β)) * (rSq + q * y0 ^ 2) / rSq) ^ 2 +
        (-(1 + q) ^ (-(1 + 2 * β) / (2 * β)) * (q * x0 * y0) / rSq) ^ 2
      = ((1 + q) ^ (-(1 + 2 * β) / (2 * β))) ^ 2 *
          (rSq ^ 2 + 2 * q * rSq * y0 ^ 2 + q ^ 2 * y0 ^ 2 * (x0 ^ 2 + y0 ^ 2)) / rSq ^ 2 := by ring
    _ = (1 + q) ^ (-(1 + 2 * β) / β) *
          (rSq ^ 2 + 2 * q * rSq * y0 ^ 2 + q ^ 2 * rSq * y0 ^ 2) / rSq ^ 2 := by
        rw [hW_sq]; change (1 + q) ^ (-(1 + 2 * β) / β) *
          (rSq ^ 2 + 2 * q * rSq * y0 ^ 2 + q ^ 2 * y0 ^ 2 * rSq) / rSq ^ 2 = _; ring

/-- Contraction bound on the EKF linearization slope squared modulus: for $A_{\mathrm{sat}} > 0$,
$\beta > 0$, and $(x_0, y_0) \neq (0, 0)$,
$|f(n)|^2 \le (1 + ((x_0^2 + y_0^2)/A_{\mathrm{sat}}^2)^\beta)^{-1/\beta} < 1$. -/
theorem normSq_ekfLinearizationSlopeExact_le_one {Asat β x0 y0 : ℝ}
    (hAsat : 0 < Asat) (hβ : 0 < β) (hr0 : x0 ^ 2 + y0 ^ 2 ≠ 0) :
    Complex.normSq (ekfLinearizationSlopeExact Asat β x0 y0) ≤
        (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 / β)) ∧
      (1 + ((x0 ^ 2 + y0 ^ 2) / Asat ^ 2) ^ β) ^ (-(1 / β)) < 1 := by
  set rSq : ℝ := x0 ^ 2 + y0 ^ 2
  set q : ℝ := (rSq / Asat ^ 2) ^ β
  have hr0_pos : 0 < rSq := lt_of_le_of_ne (by positivity) hr0.symm
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (div_pos hr0_pos (sq_pos_of_pos hAsat)) β
  have hW_gt : 1 < 1 + q := by linarith
  have hW_pos : 0 < 1 + q := by linarith
  have hy_le : y0 ^ 2 ≤ rSq := by dsimp [rSq]; linarith [sq_nonneg x0]
  have hW_pow_pos : 0 < (1 + q) ^ (-(1 + 2 * β) / β) := Real.rpow_pos_of_pos hW_pos _
  have hnum_le :
      rSq ^ 2 + 2 * q * rSq * y0 ^ 2 + q ^ 2 * rSq * y0 ^ 2 ≤ rSq ^ 2 * (1 + q) ^ 2 := by
    have h1 : 2 * q * rSq * y0 ^ 2 ≤ 2 * q * rSq * rSq :=
      mul_le_mul_of_nonneg_left hy_le (by positivity)
    have h2 : q ^ 2 * rSq * y0 ^ 2 ≤ q ^ 2 * rSq * rSq :=
      mul_le_mul_of_nonneg_left hy_le (by positivity)
    linarith [show rSq ^ 2 + 2 * q * rSq * rSq + q ^ 2 * rSq * rSq = rSq ^ 2 * (1 + q) ^ 2 by ring]
  have hdiv_le :
      (1 + q) ^ (-(1 + 2 * β) / β) *
          (rSq ^ 2 + 2 * q * rSq * y0 ^ 2 + q ^ 2 * rSq * y0 ^ 2) / rSq ^ 2 ≤
        (1 + q) ^ (-(1 + 2 * β) / β) * (1 + q) ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hr0_pos)]
    calc
      (1 + q) ^ (-(1 + 2 * β) / β) *
          (rSq ^ 2 + 2 * q * rSq * y0 ^ 2 + q ^ 2 * rSq * y0 ^ 2)
        ≤ (1 + q) ^ (-(1 + 2 * β) / β) * (rSq ^ 2 * (1 + q) ^ 2) :=
          mul_le_mul_of_nonneg_left hnum_le hW_pow_pos.le
      _ = (1 + q) ^ (-(1 + 2 * β) / β) * (1 + q) ^ 2 * rSq ^ 2 := by ring
  have hexp_eq :
      (1 + q) ^ (-(1 + 2 * β) / β) * (1 + q) ^ 2 = (1 + q) ^ (-(1 / β)) := by
    rw [← Real.rpow_natCast (1 + q) 2, ← Real.rpow_add hW_pos]
    congr 1; push_cast; field_simp [hβ.ne']; ring
  refine ⟨?_, ?_⟩
  · rw [normSq_ekfLinearizationSlopeExact_eq hAsat β x0 y0 hr0]
    exact hdiv_le.trans_eq hexp_eq
  · exact Real.rpow_lt_one_of_one_lt_of_neg hW_gt (neg_lt_zero.mpr (one_div_pos.mpr hβ))

/-- HPA nonlinearity strictly degrades single-step MMSE compared to the linear Kalman filter: for
$A_{\mathrm{sat}} > 0$, $\beta > 0$, $(x_0, y_0) \neq (0, 0)$, $\sigma_e^2 > 0$, $\rho > 0$,
$|h|^2 > 0$, $M_{\mathrm{prev}} \ge 0$, and $\sigma_u^2 > 0$,
`updMmseStep < ekfUpdMmseStep`. -/
theorem updMmseStep_lt_ekfUpdMmseStep {Asat β x0 y0 a σuSq σeSq ρ mPrev : ℝ} {h : ℂ}
    (hAsat : 0 < Asat) (hβ : 0 < β) (hr0 : x0 ^ 2 + y0 ^ 2 ≠ 0)
    (hσu : 0 < σuSq) (hσe : 0 < σeSq) (hρ : 0 < ρ) (hh : h ≠ 0) (hm : 0 ≤ mPrev) :
    updMmseStep a σuSq σeSq ρ (Complex.normSq h) mPrev <
      ekfUpdMmseStep a σuSq σeSq ρ (Complex.normSq h)
        (Complex.normSq (ekfLinearizationSlopeExact Asat β x0 y0)) mPrev := by
  set fNormSq : ℝ := Complex.normSq (ekfLinearizationSlopeExact Asat β x0 y0)
  have hf_bound := normSq_ekfLinearizationSlopeExact_le_one hAsat hβ hr0
  have hf_lt : fNormSq < 1 := lt_of_le_of_lt hf_bound.1 hf_bound.2
  have hf_nonneg : 0 ≤ fNormSq := Complex.normSq_nonneg _
  set P : ℝ := a ^ 2 * mPrev + σuSq
  have hP_pos : 0 < P := by dsimp [P]; linarith [mul_nonneg (sq_nonneg a) hm]
  have hnum_pos : 0 < a ^ 2 * σeSq * mPrev + σeSq * σuSq := by
    linarith [mul_nonneg (mul_nonneg (sq_nonneg a) hσe.le) hm, mul_pos hσe hσu]
  have hh_pos : 0 < Complex.normSq h := Complex.normSq_pos.2 hh
  have hden_ekf_pos : 0 < σeSq + ρ * Complex.normSq h * fNormSq * P := by
    have : 0 ≤ ρ * Complex.normSq h * fNormSq * P :=
      mul_nonneg (mul_nonneg (mul_nonneg hρ.le hh_pos.le) hf_nonneg) hP_pos.le
    linarith
  have hden_lt :
      σeSq + ρ * Complex.normSq h * fNormSq * P < σeSq + ρ * Complex.normSq h * 1 * P := by
    have hcoeff : 0 < ρ * Complex.normSq h * P := mul_pos (mul_pos hρ hh_pos) hP_pos
    nlinarith
  rw [updMmseStep_def]
  unfold ekfUpdMmseStep
  change (a ^ 2 * σeSq * mPrev + σeSq * σuSq) / (σeSq + ρ * Complex.normSq h * P) <
    (a ^ 2 * σeSq * mPrev + σeSq * σuSq) / (σeSq + ρ * Complex.normSq h * fNormSq * P)
  have hden_eq : σeSq + ρ * Complex.normSq h * P = σeSq + ρ * Complex.normSq h * 1 * P := by ring
  rw [hden_eq]
  exact div_lt_div_of_pos_left hnum_pos hden_ekf_pos hden_lt

private lemma tendsto_div_sq_rpow_atTop {β : ℝ} (hβ : 0 < β) (rSq : ℝ) :
    Tendsto (fun Asat : ℝ ↦ (rSq / Asat ^ 2) ^ β) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun Asat : ℝ ↦ rSq / Asat ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h := hdiv.rpow_const (p := β) (Or.inr hβ.le)
  rwa [Real.zero_rpow hβ.ne'] at h

private lemma tendsto_ekfRpowWeight_atTop {β : ℝ} (hβ : 0 < β) (rSq : ℝ) :
    Tendsto
      (fun Asat : ℝ ↦ (1 + (rSq / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / (2 * β)))
      atTop (𝓝 1) := by
  have hadd : Tendsto (fun Asat : ℝ ↦ 1 + (rSq / Asat ^ 2) ^ β) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_div_sq_rpow_atTop hβ rSq)
    rwa [add_zero] at h
  have h := hadd.rpow_const (p := -(1 + 2 * β) / (2 * β)) (Or.inl one_ne_zero)
  rwa [Real.one_rpow] at h

/-- Large-saturation linear recovery `ekfSlopeRe Asat β x0 y0 → 1` as
$A_{\mathrm{sat}} \to \infty$ for $\beta > 0$ and $(x_0, y_0) \neq (0, 0)$. -/
theorem tendsto_ekfSlopeRe_atTop {β x0 y0 : ℝ} (hβ : 0 < β) (hr0 : x0 ^ 2 + y0 ^ 2 ≠ 0) :
    Tendsto (fun Asat ↦ ekfSlopeRe Asat β x0 y0) atTop (𝓝 1) := by
  set rSq : ℝ := x0 ^ 2 + y0 ^ 2
  have hr0_pos : 0 < rSq := lt_of_le_of_ne (by positivity) hr0.symm
  have hW : Tendsto (fun Asat : ℝ ↦ 1 + (rSq / Asat ^ 2) ^ β) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_div_sq_rpow_atTop hβ rSq)
    rwa [add_zero] at h
  have hpoly : Tendsto (fun Asat : ℝ ↦ x0 ^ 2 + y0 ^ 2 * (1 + (rSq / Asat ^ 2) ^ β))
      atTop (𝓝 rSq) := by
    have h := (tendsto_const_nhds (x := x0 ^ 2)).add (hW.const_mul (y0 ^ 2))
    simpa [rSq] using h
  have hnum :
      Tendsto (fun Asat : ℝ ↦ Real.sqrt rSq *
          (1 + (rSq / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / (2 * β)) *
          (x0 ^ 2 + y0 ^ 2 * (1 + (rSq / Asat ^ 2) ^ β)))
        atTop (𝓝 (Real.sqrt rSq * 1 * rSq)) :=
    ((tendsto_ekfRpowWeight_atTop hβ rSq).const_mul (Real.sqrt rSq)).mul hpoly
  have hden_ne : rSq ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hr0_pos _).ne'
  have hquot := hnum.div_const (rSq ^ ((3 : ℝ) / 2))
  have hlim : Real.sqrt rSq * 1 * rSq / rSq ^ ((3 : ℝ) / 2) = 1 := by
    have hr_32 : rSq ^ ((3 : ℝ) / 2) = Real.sqrt rSq * rSq := by
      have h12 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
      rw [h12, Real.rpow_add_one hr0_pos.ne', Real.sqrt_eq_rpow]
    have hsqrt_ne : Real.sqrt rSq ≠ 0 := (Real.sqrt_pos.2 hr0_pos).ne'
    rw [hr_32]; field_simp [hr0_pos.ne', hsqrt_ne]
  rw [hlim] at hquot
  simpa [ekfSlopeRe, rSq] using hquot

/-- Large-saturation linear recovery `ekfSlopeImExact Asat β x0 y0 → 0` as
$A_{\mathrm{sat}} \to \infty$ for $\beta > 0$. -/
theorem tendsto_ekfSlopeImExact_atTop {β x0 y0 : ℝ} (hβ : 0 < β) :
    Tendsto (fun Asat ↦ ekfSlopeImExact Asat β x0 y0) atTop (𝓝 0) := by
  set rSq : ℝ := x0 ^ 2 + y0 ^ 2
  have hprod :
      Tendsto (fun Asat : ℝ ↦ x0 * y0 * (rSq / Asat ^ 2) ^ β *
          (1 + (rSq / Asat ^ 2) ^ β) ^ (-(1 + 2 * β) / (2 * β)))
        atTop (𝓝 (x0 * y0 * 0 * 1)) :=
    ((tendsto_div_sq_rpow_atTop hβ rSq).const_mul (x0 * y0)).mul
      (tendsto_ekfRpowWeight_atTop hβ rSq)
  have hquot := (hprod.neg).div_const rSq
  have hlim : -(x0 * y0 * 0 * 1) / rSq = 0 := by ring
  rw [hlim] at hquot
  simpa [ekfSlopeImExact, rSq] using hquot

/-- Large-saturation linear recovery `ekfLinearizationSlopeExact Asat β x0 y0 → 1` as
$A_{\mathrm{sat}} \to \infty$ for $\beta > 0$ and $(x_0, y_0) \neq (0, 0)$. -/
theorem tendsto_ekfLinearizationSlopeExact_atTop {β x0 y0 : ℝ} (hβ : 0 < β)
    (hr0 : x0 ^ 2 + y0 ^ 2 ≠ 0) :
    Tendsto (fun Asat ↦ ekfLinearizationSlopeExact Asat β x0 y0) atTop (𝓝 1) := by
  have hre : Tendsto (fun Asat ↦ (ekfSlopeRe Asat β x0 y0 : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto 1).comp (tendsto_ekfSlopeRe_atTop hβ hr0)
    rwa [Complex.ofReal_one] at h
  have him : Tendsto (fun Asat ↦ (ekfSlopeImExact Asat β x0 y0 : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_ekfSlopeImExact_atTop (x0 := x0) (y0 := y0) hβ)
    rwa [Complex.ofReal_zero] at h
  have hcomb := hre.add ((tendsto_const_nhds (x := Complex.I)).mul him)
  have hlim : (1 : ℂ) + Complex.I * 0 = 1 := by ring
  rw [hlim] at hcomb
  simpa [ekfLinearizationSlopeExact] using hcomb

/-- Large-saturation linear recovery of the EKF Kalman gain `ekfGainFromPred` to
`kalmanGainFromPred` as $A_{\mathrm{sat}} \to \infty$. -/
theorem tendsto_ekfGainFromPred_atTop {β x0 y0 ρ σeSq mPred : ℝ} {h : ℂ}
    (hβ : 0 < β) (hr0 : x0 ^ 2 + y0 ^ 2 ≠ 0)
    (hden : σeSq + ρ * Complex.normSq h * mPred ≠ 0) :
    Tendsto
      (fun Asat ↦ ekfGainFromPred ρ σeSq h (ekfLinearizationSlopeExact Asat β x0 y0) mPred)
      atTop (𝓝 (kalmanGainFromPred ρ σeSq h mPred)) := by
  have hf := tendsto_ekfLinearizationSlopeExact_atTop (x0 := x0) (y0 := y0) hβ hr0
  have hstar :
      Tendsto (fun Asat ↦ star (ekfLinearizationSlopeExact Asat β x0 y0)) atTop (𝓝 (1 : ℂ)) := by
    have h := (Complex.conjCLE.continuous.tendsto 1).comp hf
    simpa [Function.comp_def] using h
  have hnum :
      Tendsto (fun Asat ↦ ((mPred * Real.sqrt ρ : ℝ) : ℂ) * star h *
          star (ekfLinearizationSlopeExact Asat β x0 y0))
        atTop (𝓝 (((mPred * Real.sqrt ρ : ℝ) : ℂ) * star h)) := by
    have h := ((tendsto_const_nhds (x := ((mPred * Real.sqrt ρ : ℝ) : ℂ) * star h)).mul hstar)
    rwa [mul_one] at h
  have hnorm :
      Tendsto (fun Asat ↦ Complex.normSq (ekfLinearizationSlopeExact Asat β x0 y0))
        atTop (𝓝 (1 : ℝ)) := by
    have h := (Complex.continuous_normSq.tendsto 1).comp hf
    rwa [Complex.normSq_one] at h
  have hdenR :
      Tendsto (fun Asat ↦ σeSq + ρ * Complex.normSq h *
          Complex.normSq (ekfLinearizationSlopeExact Asat β x0 y0) * mPred)
        atTop (𝓝 (σeSq + ρ * Complex.normSq h * mPred)) := by
    have h1 := ((tendsto_const_nhds (x := ρ * Complex.normSq h)).mul hnorm).mul_const mPred
    have h2 := (tendsto_const_nhds (x := σeSq)).add h1
    have hlim : σeSq + ρ * Complex.normSq h * 1 * mPred = σeSq + ρ * Complex.normSq h * mPred := by
      ring
    rwa [hlim] at h2
  have hdenC :
      Tendsto (fun Asat ↦ ((σeSq + ρ * Complex.normSq h *
          Complex.normSq (ekfLinearizationSlopeExact Asat β x0 y0) * mPred : ℝ) : ℂ))
        atTop (𝓝 ((σeSq + ρ * Complex.normSq h * mPred : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hdenR
  have hdenC_ne : ((σeSq + ρ * Complex.normSq h * mPred : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden
  rw [kalmanGainFromPred_def]
  have hquot := hnum.div hdenC hdenC_ne
  change Tendsto (fun Asat ↦
    (((mPred * Real.sqrt ρ : ℝ) : ℂ) * star h *
      star (ekfLinearizationSlopeExact Asat β x0 y0)) /
      ((σeSq + ρ * Complex.normSq h *
        Complex.normSq (ekfLinearizationSlopeExact Asat β x0 y0) * mPred : ℝ) : ℂ))
    atTop (𝓝 ((((mPred * Real.sqrt ρ : ℝ) : ℂ) * star h) /
      ((σeSq + ρ * Complex.normSq h * mPred : ℝ) : ℂ))) at hquot
  simpa [ekfGainFromPred] using hquot

/-- Large-saturation linear recovery of the single-step EKF updated MMSE `ekfUpdMmseStep` to
`updMmseStep` as $A_{\mathrm{sat}} \to \infty$. -/
theorem tendsto_ekfUpdMmseStep_atTop {β x0 y0 a σuSq σeSq ρ hNormSq mPrev : ℝ}
    (hβ : 0 < β) (hr0 : x0 ^ 2 + y0 ^ 2 ≠ 0)
    (hden : σeSq + ρ * hNormSq * (a ^ 2 * mPrev + σuSq) ≠ 0) :
    Tendsto
      (fun Asat ↦ ekfUpdMmseStep a σuSq σeSq ρ hNormSq
        (Complex.normSq (ekfLinearizationSlopeExact Asat β x0 y0)) mPrev)
      atTop (𝓝 (updMmseStep a σuSq σeSq ρ hNormSq mPrev)) := by
  have hf := tendsto_ekfLinearizationSlopeExact_atTop (x0 := x0) (y0 := y0) hβ hr0
  have hnorm :
      Tendsto (fun Asat ↦ Complex.normSq (ekfLinearizationSlopeExact Asat β x0 y0))
        atTop (𝓝 (1 : ℝ)) := by
    have h := (Complex.continuous_normSq.tendsto 1).comp hf
    rwa [Complex.normSq_one] at h
  have hdenR :
      Tendsto (fun Asat ↦ σeSq + ρ * hNormSq *
          Complex.normSq (ekfLinearizationSlopeExact Asat β x0 y0) * (a ^ 2 * mPrev + σuSq))
        atTop (𝓝 (σeSq + ρ * hNormSq * (a ^ 2 * mPrev + σuSq))) := by
    have h1 := ((tendsto_const_nhds (x := ρ * hNormSq)).mul hnorm).mul_const
      (a ^ 2 * mPrev + σuSq)
    have h2 := (tendsto_const_nhds (x := σeSq)).add h1
    have hlim :
        σeSq + ρ * hNormSq * 1 * (a ^ 2 * mPrev + σuSq) =
          σeSq + ρ * hNormSq * (a ^ 2 * mPrev + σuSq) := by ring
    rwa [hlim] at h2
  have hquot := (tendsto_const_nhds (x := a ^ 2 * σeSq * mPrev + σeSq * σuSq)).div hdenR hden
  rw [updMmseStep_def]
  change Tendsto (fun Asat ↦
    (a ^ 2 * σeSq * mPrev + σeSq * σuSq) /
      (σeSq + ρ * hNormSq *
        Complex.normSq (ekfLinearizationSlopeExact Asat β x0 y0) * (a ^ 2 * mPrev + σuSq)))
    atTop (𝓝 ((a ^ 2 * σeSq * mPrev + σeSq * σuSq) /
      (σeSq + ρ * hNormSq * (a ^ 2 * mPrev + σuSq)))) at hquot
  simpa [ekfUpdMmseStep] using hquot

end Papers.arxiv_2110_13458

end
