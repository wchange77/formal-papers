module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ngo Hoang Tu, Kyungchun Lee,
   "Ultra-Reliable and Low-Latency Short-Packet Communications for Multihop MIMO Relaying",
   arXiv:2112.10529 (v1), https://arxiv.org/abs/2112.10529. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import Papers.arxiv_2112_10529.ChannelCDF

/-!
# Per-Hop Short-Packet Block Error Rate Analysis (Section III, Part 1)

This module formalizes the finite-blocklength per-hop BLER analysis in Section III
(`\label{Sect:PerfAnalysis}`, `\eqref{Eq:MaxCodingRate}`–`\eqref{Eq:BLER_TAS/SC1}`) of
Tu and Lee, *Ultra-Reliable and Low-Latency Short-Packet Communications for Multihop MIMO
Relaying* (`arXiv:2112.10529v1`):

1. **Finite-blocklength capacity, dispersion, and Q-function (`\eqref{Eq:MaxCodingRate}`,
   `\eqref{Eq:AverageBLER}`)**: coding rate `R = T / β`, AWGN capacity `C(γ) = log₂(1 + γ)`,
   channel dispersion `V(γ) = (1 - (1 + γ)⁻²)(log₂ e)²`, Gaussian Q-function
   `Q(z) = (1 / √(2π)) ∫_z^∞ exp(-u² / 2) du = (1/2) erfc(z / √2)`, its inverse `Q⁻¹`, and the
   exact inversion between maximum coding rate and instantaneous BLER.
2. **Linearized Q-function approximation and integration by parts (`\eqref{Eq:AverageBLER_CDF}`)**:
   piecewise-linear approximation `Ψ(γ)` around `τ = 2^R - 1` with slope
   `ξ = [2π(2^(2R) - 1)]^(-1/2)` and thresholds `φ_L = τ - 1 / (2 ξ √β)` and
   `φ_H = τ + 1 / (2 ξ √β)`, proving via integration by parts that
   `∫_0^∞ Ψ(γ) f_γ(γ) dγ = ξ √β ∫_{φ_L}^{φ_H} F_γ(γ) dγ`.
3. **Closed-form per-hop average BLERs (`\eqref{eq:BLER_k_TAS/MRC_Final}`,
   `\eqref{Eq:BLER_TAS/SC1}`)**: exact closed-form expressions for `TAS/MRC` (in terms of the
   lower incomplete gamma function `TauCeti.lowerIncompleteGamma`) and `TAS/SC` (in terms of
   exponentials), together with their derivations from `\eqref{Eq:AverageBLER_CDF}` and the
   per-hop stochastic dominance `hopBlerTasMRC ≤ hopBlerTasSC`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped BigOperators Interval Topology

namespace Papers.arxiv_2112_10529

/-! ### Finite-Blocklength Coding Rate, Capacity, Dispersion, and Q-Function -/

/-- Coding rate `R = T / β` (in bits per channel use) when encoding `T` information bits into
a blocklength of `β` channel uses (Section III, line 197). -/
def codingRate (infoBits blocklength : ℝ) : ℝ :=
  infoBits / blocklength

/-- AWGN channel capacity `C(γ) = log₂(1 + γ)` (Section III, line 209). -/
def awgnCapacity (γ : ℝ) : ℝ :=
  Real.logb 2 (1 + γ)

/-- AWGN channel dispersion `V(γ) = (1 - (1 + γ)⁻²)(log₂ e)²` (Section III, line 210). -/
def awgnDispersion (γ : ℝ) : ℝ :=
  (1 - 1 / (1 + γ) ^ 2) * (Real.logb 2 (Real.exp 1)) ^ 2

/-- For `0 < γ`, the AWGN channel dispersion `V(γ)` is strictly positive. -/
theorem awgnDispersion_pos {γ : ℝ} (hγ : 0 < γ) : 0 < awgnDispersion γ := by
  unfold awgnDispersion
  have h1 : 1 < 1 + γ := by linarith
  have hsq : 1 < (1 + γ) ^ 2 := by nlinarith
  have hdiv : 1 / (1 + γ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hsq
  have hlog : 0 < Real.logb 2 (Real.exp 1) :=
    Real.logb_pos (by norm_num) (Real.one_lt_exp_iff.mpr zero_lt_one)
  exact mul_pos (by linarith) (sq_pos_of_pos hlog)

/-- Gaussian Q-function `Q(z) = (1/2) erfc(z / √2)` (Section III, line 211). -/
def gaussianQ (z : ℝ) : ℝ :=
  (1 / 2) * TauCeti.Real.erfc (z / Real.sqrt 2)

/-- Integral representation `Q(z) = (1 / √(2π)) ∫_z^∞ exp(-u² / 2) du` matching Section III,
line 211 verbatim. -/
theorem gaussianQ_eq_integral (z : ℝ) :
    gaussianQ z = (1 / Real.sqrt (2 * Real.pi)) * ∫ u in Ioi z, Real.exp (-u ^ 2 / 2) := by
  have hsub :
      ∫ u in Ioi z, Real.exp (-u ^ 2 / 2) =
        Real.sqrt 2 * ∫ t in Ioi (z / Real.sqrt 2), Real.exp (-t ^ 2) := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ => Real.exp (-u ^ 2 / 2)) (z / Real.sqrt 2) (Real.sqrt_pos.mpr two_pos)
    have hmul : Real.sqrt 2 * (z / Real.sqrt 2) = z :=
      mul_div_cancel₀ z (Real.sqrt_ne_zero'.mpr two_pos)
    rw [hmul, smul_eq_mul] at hcomp
    have hcongr :
        (∫ t in Ioi (z / Real.sqrt 2), Real.exp (-(Real.sqrt 2 * t) ^ 2 / 2)) =
          ∫ t in Ioi (z / Real.sqrt 2), Real.exp (-t ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      congr 1
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt two_pos.le
      calc
        -(Real.sqrt 2 * t) ^ 2 / 2 = -((Real.sqrt 2) ^ 2 * t ^ 2) / 2 := by ring
        _ = -(2 * t ^ 2) / 2 := by rw [hsq]
        _ = -t ^ 2 := by ring
    rw [hcongr] at hcomp
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    calc
      ∫ u in Ioi z, Real.exp (-u ^ 2 / 2) =
          Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * ∫ u in Ioi z, Real.exp (-u ^ 2 / 2)) := by
        field_simp [hne]
      _ = Real.sqrt 2 * ∫ t in Ioi (z / Real.sqrt 2), Real.exp (-t ^ 2) := by
        rw [hcomp]
  have hgauss : ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  have split_Ioi (x : ℝ) :
      ∫ t in Ioi x, Real.exp (-t ^ 2) =
        Real.sqrt Real.pi / 2 - ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) := by
    have hint_all : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
    rcases le_or_gt 0 x with hx | hx
    · have h1 :
          (∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)) + ∫ t in Ioi x, Real.exp (-t ^ 2) =
            ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) := by
        rw [intervalIntegral.integral_of_le hx, ← setIntegral_union
          (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint_all.integrableOn hint_all.integrableOn,
          Ioc_union_Ioi_eq_Ioi hx]
      linarith [hgauss]
    · have h1 :
          (∫ t in Ioc x 0, Real.exp (-t ^ 2)) + ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) =
            ∫ t in Ioi x, Real.exp (-t ^ 2) := by
        rw [← setIntegral_union
          (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint_all.integrableOn hint_all.integrableOn,
          Ioc_union_Ioi_eq_Ioi hx.le]
      rw [intervalIntegral.integral_of_ge hx.le]
      linarith [hgauss]
  rw [gaussianQ, TauCeti.Real.erfc_def, TauCeti.Real.erf_def, hsub, split_Ioi (z / Real.sqrt 2)]
  have hsq : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul two_pos.le Real.pi
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [hsq]
  field_simp [h2, hpi]

/-- Inverse Gaussian Q-function `Q⁻¹(ε) = √2 · erfInv(1 - 2ε)` (Section III, line 211). -/
def gaussianQInv (ε : ℝ) : ℝ :=
  Real.sqrt 2 * Real.erfInv (1 - 2 * ε)

/-- Right inverse property `Q(Q⁻¹(ε)) = ε` for `0 < ε < 1`. -/
theorem gaussianQ_gaussianQInv {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    gaussianQ (gaussianQInv ε) = ε := by
  unfold gaussianQ gaussianQInv
  rw [TauCeti.Real.erfc_def]
  have hdiv : Real.sqrt 2 * Real.erfInv (1 - 2 * ε) / Real.sqrt 2 = Real.erfInv (1 - 2 * ε) :=
    mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos)
  rw [hdiv, Real.erf_erfInv (by constructor <;> linarith)]
  ring

/-- Left inverse property `Q⁻¹(Q(z)) = z` for all `z : ℝ`. -/
theorem gaussianQInv_gaussianQ (z : ℝ) :
    gaussianQInv (gaussianQ z) = z := by
  unfold gaussianQ gaussianQInv
  rw [TauCeti.Real.erfc_def]
  have h1 : 1 - 2 * ((1 / 2) * (1 - TauCeti.Real.erf (z / Real.sqrt 2))) =
      TauCeti.Real.erf (z / Real.sqrt 2) := by ring
  rw [h1, Real.erfInv_erf]
  exact mul_div_cancel₀ z (Real.sqrt_ne_zero'.mpr two_pos)

/-- Normal-approximation maximum coding rate `\eqref{Eq:MaxCodingRate}`:
`R(γ, ε) = C(γ) - √(V(γ) / β) Q⁻¹(ε)`. -/
def maxCodingRate (β γ ε : ℝ) : ℝ :=
  awgnCapacity γ - Real.sqrt (awgnDispersion γ / β) * gaussianQInv ε

/-- Instantaneous BLER `\varepsilon_k^{\mathcal{X}}` at SNR `γ` and coding rate `R`
obtained by inverting `\eqref{Eq:MaxCodingRate}`:
`Q((C(γ) - R) / √(V(γ) / β))`. -/
def instBler (β rate γ : ℝ) : ℝ :=
  gaussianQ ((awgnCapacity γ - rate) / Real.sqrt (awgnDispersion γ / β))

/-- Exact inversion of `\eqref{Eq:MaxCodingRate}`: evaluating `maxCodingRate` at `instBler`
recovers `rate`. -/
theorem maxCodingRate_instBler_eq_self {β γ rate : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    maxCodingRate β γ (instBler β rate γ) = rate := by
  unfold maxCodingRate instBler
  rw [gaussianQInv_gaussianQ]
  have hsd : Real.sqrt (awgnDispersion γ / β) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (awgnDispersion_pos hγ) hβ)).ne'
  rw [mul_div_cancel₀ _ hsd]
  ring

/-- Exact converse inversion of `\eqref{Eq:MaxCodingRate}`: evaluating `instBler` at
`maxCodingRate β γ ε` recovers `ε` for `0 < ε < 1`. -/
theorem instBler_maxCodingRate_eq_self {β γ ε : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    instBler β (maxCodingRate β γ ε) γ = ε := by
  unfold instBler maxCodingRate
  have hnum :
      awgnCapacity γ -
        (awgnCapacity γ - Real.sqrt (awgnDispersion γ / β) * gaussianQInv ε) =
        Real.sqrt (awgnDispersion γ / β) * gaussianQInv ε := by ring
  rw [hnum]
  have hsd : Real.sqrt (awgnDispersion γ / β) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (awgnDispersion_pos hγ) hβ)).ne'
  rw [mul_div_cancel_left₀ _ hsd]
  exact gaussianQ_gaussianQInv hε0 hε1

/-! ### Piecewise-Linear Q-Function Approximation & Integration by Parts -/

/-- Waterfall SNR threshold `τ = 2^R - 1` (Section III, line 231). -/
def snrThreshold (rate : ℝ) : ℝ :=
  (2 : ℝ) ^ rate - 1

/-- Linearization slope parameter `ξ = [2π(2^(2R) - 1)]^(-1/2)` (Section III, line 230). -/
def linearApproxSlope (rate : ℝ) : ℝ :=
  (2 * Real.pi * ((2 : ℝ) ^ (2 * rate) - 1)) ^ (-(1 / 2 : ℝ))

/-- Lower knee `φ_L = τ - 1 / (2 ξ √β)` of the piecewise-linear Q-function approximation
(Section III, line 235). -/
def linearApproxLow (β rate : ℝ) : ℝ :=
  snrThreshold rate - 1 / (2 * linearApproxSlope rate * Real.sqrt β)

/-- Upper knee `φ_H = τ + 1 / (2 ξ √β)` of the piecewise-linear Q-function approximation
(Section III, line 232). -/
def linearApproxHigh (β rate : ℝ) : ℝ :=
  snrThreshold rate + 1 / (2 * linearApproxSlope rate * Real.sqrt β)

/-- Piecewise-linear approximation `Ψ(γ)` to the instantaneous BLER
`Q((C(γ) - R) / √(V(γ) / β))` (Section III, lines 224–228). -/
def linearApproxQ (β rate γ : ℝ) : ℝ :=
  if γ ≤ linearApproxLow β rate then 1
  else if γ < linearApproxHigh β rate then
    1 / 2 - linearApproxSlope rate * Real.sqrt β * (γ - snrThreshold rate)
  else 0

/-- For `0 < rate`, `linearApproxSlope rate` is strictly positive. -/
theorem linearApproxSlope_pos {rate : ℝ} (hrate : 0 < rate) :
    0 < linearApproxSlope rate := by
  unfold linearApproxSlope
  have hpow : (1 : ℝ) < (2 : ℝ) ^ (2 * rate) :=
    Real.one_lt_rpow (by norm_num) (by linarith)
  exact Real.rpow_pos_of_pos (mul_pos (by positivity) (by linarith)) _

/-- Ordering `φ_L < φ_H` and exact width `φ_H - φ_L = 1 / (ξ √β)` for `0 < β` and `0 < rate`. -/
theorem linearApproxHigh_sub_linearApproxLow {β rate : ℝ} (hβ : 0 < β) (hrate : 0 < rate) :
    linearApproxHigh β rate - linearApproxLow β rate =
      1 / (linearApproxSlope rate * Real.sqrt β) := by
  unfold linearApproxHigh linearApproxLow
  have hξ : linearApproxSlope rate ≠ 0 := (linearApproxSlope_pos hrate).ne'
  have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  field_simp [hξ, hsβ]
  ring

/-- Strict ordering `φ_L < φ_H` for `0 < β` and `0 < rate`. -/
theorem linearApproxLow_lt_linearApproxHigh {β rate : ℝ} (hβ : 0 < β) (hrate : 0 < rate) :
    linearApproxLow β rate < linearApproxHigh β rate := by
  have hdiff := linearApproxHigh_sub_linearApproxLow hβ hrate
  have hpos : 0 < 1 / (linearApproxSlope rate * Real.sqrt β) :=
    div_pos one_pos (mul_pos (linearApproxSlope_pos hrate) (Real.sqrt_pos.mpr hβ))
  linarith

/-- At `γ = τ = 2^R - 1`, `Ψ(τ) = 1/2 = Q(0)`. -/
theorem linearApproxQ_at_snrThreshold {β rate : ℝ} (hβ : 0 < β) (hrate : 0 < rate) :
    linearApproxQ β rate (snrThreshold rate) = 1 / 2 := by
  unfold linearApproxQ linearApproxLow linearApproxHigh
  have hpos : 0 < 1 / (2 * linearApproxSlope rate * Real.sqrt β) :=
    div_pos one_pos
      (mul_pos (mul_pos two_pos (linearApproxSlope_pos hrate)) (Real.sqrt_pos.mpr hβ))
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
  ring

/-- On the entire closed transition interval `[φ_L, φ_H]`, `Ψ(γ)` coincides with the affine
segment `1/2 - ξ √β (γ - τ)` (by continuity at both endpoints). -/
theorem linearApproxQ_eq_of_mem_Icc {β rate γ : ℝ} (hβ : 0 < β) (hrate : 0 < rate)
    (hγ : γ ∈ Icc (linearApproxLow β rate) (linearApproxHigh β rate)) :
    linearApproxQ β rate γ =
      1 / 2 - linearApproxSlope rate * Real.sqrt β * (γ - snrThreshold rate) := by
  have hξ : linearApproxSlope rate ≠ 0 := (linearApproxSlope_pos hrate).ne'
  have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hφLH : linearApproxLow β rate < linearApproxHigh β rate :=
    linearApproxLow_lt_linearApproxHigh hβ hrate
  unfold linearApproxQ
  by_cases hle : γ ≤ linearApproxLow β rate
  · have heq : γ = linearApproxLow β rate := le_antisymm hle hγ.1
    rw [ite_eq_left hle, heq]
    unfold linearApproxLow
    field_simp [hξ, hsβ]
    ring
  · rw [ite_eq_right hle]
    by_cases hlt : γ < linearApproxHigh β rate
    · rw [ite_eq_left hlt]
    · have heq : γ = linearApproxHigh β rate := le_antisymm hγ.2 (not_lt.mp hlt)
      rw [ite_eq_right hlt, heq]
      unfold linearApproxHigh
      field_simp [hξ, hsβ]
      ring

/-- Integration-by-parts identity `\eqref{Eq:AverageBLER_CDF}` (step `(a)`):
for any continuously differentiable CDF `F` on `[0, ∞)` with derivative `f` and `F 0 = 0`,
`∫_0^∞ Ψ(γ) f(γ) dγ = ξ √β ∫_{φ_L}^{φ_H} F(γ) dγ` whenever `0 ≤ φ_L`. -/
theorem integral_linearApproxQ_mul_pdf_eq {β rate : ℝ} (hβ : 0 < β) (hrate : 0 < rate)
    (hφL : 0 ≤ linearApproxLow β rate)
    {F f : ℝ → ℝ} (hF0 : F 0 = 0)
    (hFderiv : ∀ γ ∈ Icc (0 : ℝ) (linearApproxHigh β rate), HasDerivAt F (f γ) γ)
    (hfcont : ContinuousOn f (Icc (0 : ℝ) (linearApproxHigh β rate))) :
    (∫ γ in Ioi (0 : ℝ), linearApproxQ β rate γ * f γ) =
      linearApproxSlope rate * Real.sqrt β *
        ∫ γ in (linearApproxLow β rate)..(linearApproxHigh β rate), F γ := by
  set φL := linearApproxLow β rate
  set φH := linearApproxHigh β rate
  set ξ := linearApproxSlope rate
  have hφLH : φL < φH := linearApproxLow_lt_linearApproxHigh hβ hrate
  have hξ : ξ ≠ 0 := (linearApproxSlope_pos hrate).ne'
  have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hf_int_0_φH : IntervalIntegrable f volume 0 φH :=
    hfcont.intervalIntegrable_of_Icc (hφL.trans hφLH.le)
  have hf_int_0_φL : IntervalIntegrable f volume 0 φL :=
    hf_int_0_φH.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hφL hφLH.le))
  have hf_int_φL_φH : IntervalIntegrable f volume φL φH :=
    hf_int_0_φH.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hφL hφLH.le))
  have hΨ_int_0_φH : IntervalIntegrable (fun γ => linearApproxQ β rate γ * f γ) volume 0 φH := by
    have h1 : IntervalIntegrable (fun γ => linearApproxQ β rate γ * f γ) volume 0 φL := by
      refine hf_int_0_φL.congr fun γ hγ => ?_
      have hγ' : γ ∈ Ioc 0 φL := Set.uIoc_of_le hφL ▸ hγ
      simp [linearApproxQ, φL, hγ'.2]
    have h2 : IntervalIntegrable (fun γ => linearApproxQ β rate γ * f γ) volume φL φH := by
      have hcont : ContinuousOn
          (fun γ => 1 / 2 - ξ * Real.sqrt β * (γ - snrThreshold rate)) (Set.uIcc φL φH) :=
        (by fun_prop : Continuous fun γ : ℝ =>
          1 / 2 - ξ * Real.sqrt β * (γ - snrThreshold rate)).continuousOn
      have hlin : IntervalIntegrable
          (fun γ => (1 / 2 - ξ * Real.sqrt β * (γ - snrThreshold rate)) * f γ) volume φL φH :=
        hf_int_φL_φH.continuousOn_mul hcont
      refine hlin.congr fun γ hγ => ?_
      have hγ' : γ ∈ Icc φL φH := Ioc_subset_Icc_self (Set.uIoc_of_le hφLH.le ▸ hγ)
      rw [linearApproxQ_eq_of_mem_Icc hβ hrate hγ']
    exact h1.trans h2
  have hsplit_Ioi :
      (∫ γ in Ioi (0 : ℝ), linearApproxQ β rate γ * f γ) =
        (∫ γ in (0 : ℝ)..φH, linearApproxQ β rate γ * f γ) +
          ∫ γ in Ioi φH, linearApproxQ β rate γ * f γ := by
    have hzero_tail : IntegrableOn (fun γ => linearApproxQ β rate γ * f γ) (Ioi φH) := by
      refine integrableOn_zero.congr_fun ?_ measurableSet_Ioi
      intro γ hγ
      have hnotL : ¬ γ ≤ φL := not_le.mpr (hφLH.trans hγ)
      have hnotH : ¬ γ < φH := not_lt.mpr hγ.le
      simp [linearApproxQ, φL, φH, hnotL, hnotH]
    rw [intervalIntegral.integral_of_le (hφL.trans hφLH.le),
      ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hφL.trans hφLH.le)).mp hΨ_int_0_φH)
        hzero_tail,
      Ioc_union_Ioi_eq_Ioi (hφL.trans hφLH.le)]
  have htail_zero : (∫ γ in Ioi φH, linearApproxQ β rate γ * f γ) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun γ hγ => ?_
    have hnotL : ¬ γ ≤ φL := not_le.mpr (hφLH.trans hγ)
    have hnotH : ¬ γ < φH := not_lt.mpr hγ.le
    simp [linearApproxQ, φL, φH, hnotL, hnotH]
  have hsplit_0_φH :
      (∫ γ in (0 : ℝ)..φH, linearApproxQ β rate γ * f γ) =
        (∫ γ in (0 : ℝ)..φL, linearApproxQ β rate γ * f γ) +
          ∫ γ in φL..φH, linearApproxQ β rate γ * f γ := by
    have h1 : IntervalIntegrable (fun γ => linearApproxQ β rate γ * f γ) volume 0 φL :=
      hΨ_int_0_φH.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hφL hφLH.le))
    have h2 : IntervalIntegrable (fun γ => linearApproxQ β rate γ * f γ) volume φL φH :=
      hΨ_int_0_φH.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hφL hφLH.le))
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hpart1 : (∫ γ in (0 : ℝ)..φL, linearApproxQ β rate γ * f γ) = F φL := by
    have hcongr :
        (∫ γ in (0 : ℝ)..φL, linearApproxQ β rate γ * f γ) = ∫ γ in (0 : ℝ)..φL, f γ := by
      refine intervalIntegral.integral_congr fun γ hγ => ?_
      have hγ' : γ ∈ Icc 0 φL := Set.uIcc_of_le hφL ▸ hγ
      simp [linearApproxQ, φL, hγ'.2]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun γ hγ => hFderiv γ (Set.Icc_subset_Icc_right hφLH.le (Set.uIcc_of_le hφL ▸ hγ)))
      hf_int_0_φL, hF0, sub_zero]
  have hpart2 :
      (∫ γ in φL..φH, linearApproxQ β rate γ * f γ) =
        -F φL + ξ * Real.sqrt β * ∫ γ in φL..φH, F γ := by
    let u : ℝ → ℝ := fun γ => 1 / 2 - ξ * Real.sqrt β * (γ - snrThreshold rate)
    have huφH : u φH = 0 := by
      have hφH_def : φH = snrThreshold rate + 1 / (2 * ξ * Real.sqrt β) := rfl
      simp only [u, hφH_def]
      field_simp [hξ, hsβ]
      ring
    have huφL : u φL = 1 := by
      have hφL_def : φL = snrThreshold rate - 1 / (2 * ξ * Real.sqrt β) := rfl
      simp only [u, hφL_def]
      field_simp [hξ, hsβ]
      ring
    have hcongr :
        (∫ γ in φL..φH, linearApproxQ β rate γ * f γ) = ∫ γ in φL..φH, u γ * f γ := by
      refine intervalIntegral.integral_congr fun γ hγ => ?_
      have hγ' : γ ∈ Icc φL φH := Set.uIcc_of_le hφLH.le ▸ hγ
      rw [linearApproxQ_eq_of_mem_Icc hβ hrate hγ']
    have hud : ∀ γ ∈ Set.uIcc φL φH, HasDerivAt u (-(ξ * Real.sqrt β)) γ := by
      intro γ _
      have h1 : HasDerivAt (fun x : ℝ => x - snrThreshold rate) 1 γ :=
        (hasDerivAt_id γ).sub_const _
      have h2 := h1.const_mul (ξ * Real.sqrt β)
      simpa [u] using h2.const_sub (1 / 2 : ℝ)
    have hvd : ∀ γ ∈ Set.uIcc φL φH, HasDerivAt F (f γ) γ := by
      intro γ hγ
      exact hFderiv γ (Set.Icc_subset_Icc_left hφL (Set.uIcc_of_le hφLH.le ▸ hγ))
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      hud hvd intervalIntegrable_const hf_int_φL_φH
    rw [hcongr, hibp, huφH, huφL, zero_mul, one_mul, zero_sub]
    simp only [neg_mul, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    ring
  rw [hsplit_Ioi, htail_zero, add_zero, hsplit_0_φH, hpart1, hpart2]
  ring

/-! ### Closed-Form Per-Hop Average BLERs (`TAS/MRC` and `TAS/SC`) -/

/-- Closed-form average BLER `\bar{\varepsilon}_k^{\text{TAS/MRC}}` at hop `k` for `TAS/MRC`
(`\eqref{eq:BLER_k_TAS/MRC_Final}`), expressed in terms of `TauCeti.lowerIncompleteGamma`. -/
def hopBlerTasMRC (NT NR : ℕ) (β rate γBar : ℝ) : ℝ :=
  let ξ := linearApproxSlope rate
  let φL := linearApproxLow β rate
  let φH := linearApproxHigh β rate
  1 + ξ * Real.sqrt β *
    ∑ m ∈ Finset.Icc 1 NT,
      ((NT.choose m : ℝ) * (-1 : ℝ) ^ m) *
        ∑ j : Fin m → Fin NR,
          (∏ t : Fin m, (1 / ((j t).val.factorial : ℝ))) *
            ((m : ℝ) ^ (-((∑ t : Fin m, (j t).val : ℕ) : ℝ) - 1)) * γBar *
            (TauCeti.lowerIncompleteGamma (((∑ t : Fin m, (j t).val : ℕ) : ℝ) + 1)
              ((m : ℝ) * φH / γBar) -
             TauCeti.lowerIncompleteGamma (((∑ t : Fin m, (j t).val : ℕ) : ℝ) + 1)
              ((m : ℝ) * φL / γBar))

/-- Closed-form average BLER `\bar{\varepsilon}_k^{\text{TAS/SC}}` at hop `k` for `TAS/SC`
(`\eqref{Eq:BLER_TAS/SC1}`). -/
def hopBlerTasSC (NT NR : ℕ) (β rate γBar : ℝ) : ℝ :=
  let ξ := linearApproxSlope rate
  let φL := linearApproxLow β rate
  let φH := linearApproxHigh β rate
  1 + ξ * Real.sqrt β *
    ∑ m ∈ Finset.Icc 1 (NT * NR),
      (((NT * NR).choose m : ℝ) * (-1 : ℝ) ^ (m + 1)) *
        (γBar / (m : ℝ)) *
          (Real.exp (-(m : ℝ) / γBar * φH) - Real.exp (-(m : ℝ) / γBar * φL))

/-- Definitional unfolding lemma for `hopBlerTasSC`. -/
theorem hopBlerTasSC_def (NT NR : ℕ) (β rate γBar : ℝ) :
    hopBlerTasSC NT NR β rate γBar =
      let ξ := linearApproxSlope rate
      let φL := linearApproxLow β rate
      let φH := linearApproxHigh β rate
      1 + ξ * Real.sqrt β *
        ∑ m ∈ Finset.Icc 1 (NT * NR),
          (((NT * NR).choose m : ℝ) * (-1 : ℝ) ^ (m + 1)) *
            (γBar / (m : ℝ)) *
              (Real.exp (-(m : ℝ) / γBar * φH) - Real.exp (-(m : ℝ) / γBar * φL)) := rfl

/-- Closed-form per-hop average BLER `\bar{\varepsilon}_k^{\mathcal{X}}` indexed by
`scheme : DiversityScheme`. -/
def hopBler (scheme : DiversityScheme) (NT NR : ℕ) (β rate γBar : ℝ) : ℝ :=
  match scheme with
  | .tasMRC => hopBlerTasMRC NT NR β rate γBar
  | .tasSC => hopBlerTasSC NT NR β rate γBar

/-- Multinomial expansion `(∑_{n : Fin NR} a n)^m = ∑_{j : Fin m → Fin NR} ∏_{t : Fin m} a (j t)`
used in step `(b)` → `\eqref{eq:BLER_TAS/MRC2}` (`\cite[eq.~(16)]{yeoh2011exact}`). -/
theorem sum_pow_eq_sum_pi (NR m : ℕ) (a : Fin NR → ℝ) :
    (∑ n : Fin NR, a n) ^ m = ∑ j : Fin m → Fin NR, ∏ t : Fin m, a (j t) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ', ih]
    have hcomp := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => Fin NR))
      (fun j : Fin (m + 1) → Fin NR => ∏ t : Fin (m + 1), a (j t))
    rw [← hcomp, Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Finset.mul_sum]

/-- Lower incomplete gamma evaluation of `\mathcal{J}_2 = ∫_{φ_L}^{φ_H} exp(-m γ / γ̄) γ^S dγ`
(`\eqref{Eq:J2}`, `\cite[eq.~(3.351.1)]{gradshteyn2014table}`). -/
theorem integral_exp_neg_mul_pow_eq_lowerIncompleteGamma
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c) (S : ℕ) :
    (∫ γ in a..b, Real.exp (-c * γ) * γ ^ S) =
      c ^ (-(S : ℝ) - 1) *
        (TauCeti.lowerIncompleteGamma ((S : ℝ) + 1) (c * b) -
         TauCeti.lowerIncompleteGamma ((S : ℝ) + 1) (c * a)) := by
  have hb : 0 ≤ b := ha.trans hab
  have hcb : 0 ≤ c * b := mul_nonneg hc.le hb
  have hca : 0 ≤ c * a := mul_nonneg hc.le ha
  have hsub := intervalIntegral.integral_comp_mul_left
    (a := a) (b := b) (fun t : ℝ => t ^ S * Real.exp (-t)) hc.ne'
  have hcongr :
      (∫ γ in a..b, (c * γ) ^ S * Real.exp (-(c * γ))) =
        c ^ S * ∫ γ in a..b, Real.exp (-c * γ) * γ ^ S := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun γ _ => ?_
    rw [mul_pow]
    ring
  rw [hcongr, smul_eq_mul] at hsub
  have hgamma_diff :
      (∫ t in (c * a)..(c * b), t ^ S * Real.exp (-t)) =
        TauCeti.lowerIncompleteGamma ((S : ℝ) + 1) (c * b) -
          TauCeti.lowerIncompleteGamma ((S : ℝ) + 1) (c * a) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hcb,
      TauCeti.lowerIncompleteGamma_eq_integral hca]
    have hpow_congr (u : ℝ) :
        (∫ t in (0 : ℝ)..u, t ^ (((S : ℝ) + 1) - 1) * Real.exp (-t)) =
          ∫ t in (0 : ℝ)..u, t ^ S * Real.exp (-t) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hsub1 : ((S : ℝ) + 1) - 1 = (S : ℝ) := by ring
      rw [hsub1, Real.rpow_natCast]
    rw [hpow_congr (c * b), hpow_congr (c * a)]
    have hint : IntervalIntegrable (fun t : ℝ => t ^ S * Real.exp (-t)) volume 0 (c * b) :=
      (by fun_prop : Continuous fun t : ℝ => t ^ S * Real.exp (-t)).intervalIntegrable 0 (c * b)
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ S * Real.exp (-t)) volume 0 (c * a) :=
      hint.mono_set (Set.uIcc_subset_uIcc_left
        (Set.mem_uIcc_of_le hca (mul_le_mul_of_nonneg_left hab hc.le)))
    have h2 : IntervalIntegrable (fun t : ℝ => t ^ S * Real.exp (-t)) volume (c * a) (c * b) :=
      hint.mono_set (Set.uIcc_subset_uIcc_right
        (Set.mem_uIcc_of_le hca (mul_le_mul_of_nonneg_left hab hc.le)))
    have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  rw [hgamma_diff] at hsub
  have hcS : c ^ S ≠ 0 := pow_ne_zero S hc.ne'
  have hpow_eq : c ^ (-(S : ℝ) - 1) = (c ^ S)⁻¹ * c⁻¹ := by
    have h1 : (-(S : ℝ) - 1) = -((S : ℝ) + 1) := by ring
    rw [h1, Real.rpow_neg hc.le, Real.rpow_add hc, Real.rpow_natCast, Real.rpow_one, mul_inv]
  rw [hpow_eq, mul_assoc, ← hsub]
  field_simp [hcS]

/-- Helper: a finite sum of continuous functions `ℝ → ℝ` is continuous. -/
private theorem continuous_finset_sum_real {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper for interchanging an interval integral and a finite sum of continuous functions. -/
private theorem intervalIntegral_finset_sum_continuous {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) (a b : ℝ) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have h1 : IntervalIntegrable (f k) volume a b :=
      (hf k (Finset.mem_insert_self k s)).intervalIntegrable a b
    have h2 : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b :=
      (continuous_finset_sum_real s f fun i hi =>
        hf i (Finset.mem_insert_of_mem hi)).intervalIntegrable a b
    rw [intervalIntegral.integral_add h1 h2, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Exact derivation of `\eqref{eq:BLER_k_TAS/MRC_Final}` from `\eqref{Eq:AverageBLER_CDF}`
via Newton's binomial expansion, the multinomial expansion `sum_pow_eq_sum_pi`, and the
incomplete-gamma integral `integral_exp_neg_mul_pow_eq_lowerIncompleteGamma`. -/
theorem hopBlerTasMRC_eq_integral {NT NR : ℕ} {β rate γBar : ℝ}
    (hβ : 0 < β) (hrate : 0 < rate) (hγBar : 0 < γBar)
    (hφL : 0 ≤ linearApproxLow β rate) :
    linearApproxSlope rate * Real.sqrt β *
      ∫ γ in (linearApproxLow β rate)..(linearApproxHigh β rate), cdfTasMRC NT NR γBar γ =
        hopBlerTasMRC NT NR β rate γBar := by
  set ξ := linearApproxSlope rate
  set φL := linearApproxLow β rate
  set φH := linearApproxHigh β rate
  have hφLH : φL < φH := linearApproxLow_lt_linearApproxHigh hβ hrate
  have hξ : ξ ≠ 0 := (linearApproxSlope_pos hrate).ne'
  have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  let term : ℕ → ℝ → ℝ := fun m γ =>
    ((NT.choose m : ℝ) * (-1 : ℝ) ^ m) *
      Real.exp (-(m : ℝ) * γ / γBar) *
        (∑ n ∈ Finset.range NR, (γ / γBar) ^ n / (n.factorial : ℝ)) ^ m
  have hbinom : ∀ γ : ℝ, cdfTasMRC NT NR γBar γ = 1 + ∑ m ∈ Finset.Icc 1 NT, term m γ := by
    intro γ
    rw [cdfTasMRC_def]
    simp only [term]
    rw [sub_eq_add_neg, add_comm 1, add_pow, Finset.sum_range_succ', add_comm]
    simp only [pow_zero, one_pow, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    congr 1
    have hIcc : (Finset.Icc 1 NT : Finset ℕ) = (Finset.range NT).image (· + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, hN⟩
        exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨y, hy, rfl⟩
        omega
    rw [hIcc]
    have hsum := Finset.sum_image (f := fun m => term m γ) (s := Finset.range NT) (g := (· + 1))
      (fun a _ b _ h => Nat.add_right_cancel h)
    rw [hsum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [term]
    rw [neg_pow, mul_pow, ← Real.exp_nat_mul]
    have hexp :
        Real.exp ((↑(m + 1) : ℝ) * (-γ / γBar)) = Real.exp (-(↑(m + 1) : ℝ) * γ / γBar) := by
      congr 1
      ring
    rw [hexp]
    ring
  have hcongr :
      (∫ γ in φL..φH, cdfTasMRC NT NR γBar γ) =
        (∫ _ in φL..φH, (1 : ℝ)) + ∑ m ∈ Finset.Icc 1 NT, ∫ γ in φL..φH, term m γ := by
    have h1 :
        (∫ γ in φL..φH, cdfTasMRC NT NR γBar γ) =
          ∫ γ in φL..φH, (1 + ∑ m ∈ Finset.Icc 1 NT, term m γ) :=
      intervalIntegral.integral_congr fun γ _ => hbinom γ
    have hsum_cont : Continuous fun γ : ℝ => ∑ m ∈ Finset.Icc 1 NT, term m γ :=
      continuous_finset_sum_real _ _ fun m _ => by unfold term; fun_prop
    rw [h1,
      intervalIntegral.integral_add intervalIntegrable_const (hsum_cont.intervalIntegrable φL φH),
      intervalIntegral_finset_sum_continuous _ _ (fun m _ => by unfold term; fun_prop) φL φH]
  have hξ_def : ξ = linearApproxSlope rate := rfl
  have hφL_def : φL = linearApproxLow β rate := rfl
  have hφH_def : φH = linearApproxHigh β rate := rfl
  have hone : ξ * Real.sqrt β * (∫ _ in φL..φH, (1 : ℝ)) = 1 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
      linearApproxHigh_sub_linearApproxLow hβ hrate, hξ_def]
    field_simp [hξ, hsβ]
    exact div_self hξ
  rw [hcongr, mul_add, hone, hopBlerTasMRC, ← hξ_def, ← hφL_def, ← hφH_def]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm_eq :
      (∫ γ in φL..φH, term m γ) =
        ((NT.choose m : ℝ) * (-1 : ℝ) ^ m) *
          ∑ j : Fin m → Fin NR,
            (∏ t : Fin m, (1 / ((j t).val.factorial : ℝ))) *
              ((m : ℝ) ^ (-((∑ t : Fin m, (j t).val : ℕ) : ℝ) - 1)) * γBar *
              (TauCeti.lowerIncompleteGamma (((∑ t : Fin m, (j t).val : ℕ) : ℝ) + 1)
                ((m : ℝ) * φH / γBar) -
               TauCeti.lowerIncompleteGamma (((∑ t : Fin m, (j t).val : ℕ) : ℝ) + 1)
                ((m : ℝ) * φL / γBar)) := by
    have hinner (γ : ℝ) :
        term m γ =
          ((NT.choose m : ℝ) * (-1 : ℝ) ^ m) *
            ∑ j : Fin m → Fin NR,
              (∏ t : Fin m, (1 / ((j t).val.factorial : ℝ))) *
                (1 / γBar) ^ (∑ t : Fin m, (j t).val) *
                (Real.exp (-((m : ℝ) / γBar) * γ) * γ ^ (∑ t : Fin m, (j t).val)) := by
      simp only [term]
      have hfin :
          (∑ n ∈ Finset.range NR, (γ / γBar) ^ n / (n.factorial : ℝ)) =
            ∑ n : Fin NR, (γ / γBar) ^ n.val / (n.val.factorial : ℝ) :=
        (Fin.sum_univ_eq_sum_range (fun n => (γ / γBar) ^ n / (n.factorial : ℝ)) NR).symm
      rw [hfin, sum_pow_eq_sum_pi NR m, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hprod :
          (∏ t : Fin m, (γ / γBar) ^ (j t).val / ((j t).val.factorial : ℝ)) =
            (∏ t : Fin m, (1 / ((j t).val.factorial : ℝ))) *
              (1 / γBar) ^ (∑ t : Fin m, (j t).val) * γ ^ (∑ t : Fin m, (j t).val) := by
        simp only [div_eq_mul_inv, Finset.prod_mul_distrib, mul_pow, ← Finset.prod_pow_eq_pow_sum,
          Finset.prod_const, one_pow]
        ring
      rw [hprod]
      have hexp : -(m : ℝ) * γ / γBar = -((m : ℝ) / γBar) * γ := by ring
      rw [hexp]
      ring
    rw [intervalIntegral.integral_congr fun γ _ => hinner γ,
      intervalIntegral.integral_const_mul,
      intervalIntegral_finset_sum_continuous _ _ (fun j _ => by fun_prop) φL φH]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul,
      integral_exp_neg_mul_pow_eq_lowerIncompleteGamma hφL hφLH.le
        (div_pos hm_pos hγBar) (∑ t : Fin m, (j t).val)]
    set S : ℕ := ∑ t : Fin m, (j t).val
    have hdivH : (m : ℝ) / γBar * φH = (m : ℝ) * φH / γBar := by ring
    have hdivL : (m : ℝ) / γBar * φL = (m : ℝ) * φL / γBar := by ring
    rw [hdivH, hdivL]
    have hcoeff :
        (1 / γBar) ^ S * ((m : ℝ) / γBar) ^ (-(S : ℝ) - 1) =
          (m : ℝ) ^ (-(S : ℝ) - 1) * γBar := by
      have h1 : (-(S : ℝ) - 1) = -((S : ℝ) + 1) := by ring
      rw [h1, Real.rpow_neg (div_nonneg hm_pos.le hγBar.le),
        Real.rpow_neg hm_pos.le, Real.rpow_add (div_pos hm_pos hγBar),
        Real.rpow_add hm_pos, Real.rpow_natCast, Real.rpow_natCast,
        Real.rpow_one, Real.rpow_one]
      have hmS : (m : ℝ) ^ S ≠ 0 := pow_ne_zero S hm_pos.ne'
      have hgS : γBar ^ S ≠ 0 := pow_ne_zero S hγBar.ne'
      field_simp [hm_pos.ne', hγBar.ne', hmS, hgS]
      rw [div_pow]
      ring
    have hassoc : ∀ a b c d : ℝ, a * b * (c * d) = a * (b * c) * d := fun a b c d => by ring
    rw [hassoc, hcoeff]
    ring
  rw [hterm_eq]

/-- Exact derivation of `\eqref{Eq:BLER_TAS/SC1}` from `\eqref{Eq:AverageBLER_CDF}`
via Newton's binomial expansion and elementary exponential integration. -/
theorem hopBlerTasSC_eq_integral {NT NR : ℕ} {β rate γBar : ℝ}
    (hβ : 0 < β) (hrate : 0 < rate) (hγBar : 0 < γBar) :
    linearApproxSlope rate * Real.sqrt β *
      ∫ γ in (linearApproxLow β rate)..(linearApproxHigh β rate), cdfTasSC NT NR γBar γ =
        hopBlerTasSC NT NR β rate γBar := by
  set ξ := linearApproxSlope rate
  set φL := linearApproxLow β rate
  set φH := linearApproxHigh β rate
  have hξ : ξ ≠ 0 := (linearApproxSlope_pos hrate).ne'
  have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  let N := NT * NR
  let term : ℕ → ℝ → ℝ := fun m γ =>
    ((N.choose m : ℝ) * (-1 : ℝ) ^ m) * Real.exp (-(m : ℝ) / γBar * γ)
  have hbinom : ∀ γ : ℝ, cdfTasSC NT NR γBar γ = 1 + ∑ m ∈ Finset.Icc 1 N, term m γ := by
    intro γ
    rw [cdfTasSC_def]
    simp only [term, N]
    rw [sub_eq_add_neg, add_comm 1, add_pow, Finset.sum_range_succ', add_comm]
    simp only [pow_zero, one_pow, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    congr 1
    have hIcc : (Finset.Icc 1 (NT * NR) : Finset ℕ) = (Finset.range (NT * NR)).image (· + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, hN⟩
        exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨y, hy, rfl⟩
        omega
    rw [hIcc]
    have hsum := Finset.sum_image (f := fun m => term m γ)
      (s := Finset.range (NT * NR)) (g := (· + 1))
      (fun a _ b _ h => Nat.add_right_cancel h)
    rw [hsum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [term, N]
    rw [neg_pow, ← Real.exp_nat_mul]
    have hexp :
        Real.exp ((↑(m + 1) : ℝ) * (-γ / γBar)) =
          Real.exp (-(↑(m + 1) : ℝ) / γBar * γ) := by
      congr 1
      ring
    rw [hexp]
    ring
  have hcongr :
      (∫ γ in φL..φH, cdfTasSC NT NR γBar γ) =
        (∫ _ in φL..φH, (1 : ℝ)) + ∑ m ∈ Finset.Icc 1 N, ∫ γ in φL..φH, term m γ := by
    have h1 :
        (∫ γ in φL..φH, cdfTasSC NT NR γBar γ) =
          ∫ γ in φL..φH, (1 + ∑ m ∈ Finset.Icc 1 N, term m γ) :=
      intervalIntegral.integral_congr fun γ _ => hbinom γ
    have hsum_cont : Continuous fun γ : ℝ => ∑ m ∈ Finset.Icc 1 N, term m γ :=
      continuous_finset_sum_real _ _ fun m _ => by unfold term; fun_prop
    rw [h1,
      intervalIntegral.integral_add intervalIntegrable_const (hsum_cont.intervalIntegrable φL φH),
      intervalIntegral_finset_sum_continuous _ _ (fun m _ => by unfold term; fun_prop) φL φH]
  have hξ_def : ξ = linearApproxSlope rate := rfl
  have hφL_def : φL = linearApproxLow β rate := rfl
  have hφH_def : φH = linearApproxHigh β rate := rfl
  have hone : ξ * Real.sqrt β * (∫ _ in φL..φH, (1 : ℝ)) = 1 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
      linearApproxHigh_sub_linearApproxLow hβ hrate, hξ_def]
    field_simp [hξ, hsβ]
    exact div_self hξ
  rw [hcongr, mul_add, hone, hopBlerTasSC, ← hξ_def, ← hφL_def, ← hφH_def]
  congr 1
  congr 1
  change (∑ m ∈ Finset.Icc 1 (NT * NR), ∫ γ in φL..φH, term m γ) = _
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint_exp :
      (∫ γ in φL..φH, Real.exp (-(m : ℝ) / γBar * γ)) =
        -(γBar / (m : ℝ)) *
          (Real.exp (-(m : ℝ) / γBar * φH) - Real.exp (-(m : ℝ) / γBar * φL)) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun γ : ℝ => (-(γBar / (m : ℝ))) * Real.exp (-(m : ℝ) / γBar * γ))
      (f' := fun γ : ℝ => Real.exp (-(m : ℝ) / γBar * γ))
      (a := φL) (b := φH)
      (fun γ _ => by
        have hlin : HasDerivAt (fun x : ℝ => -(m : ℝ) / γBar * x) (-(m : ℝ) / γBar) γ := by
          simpa using (hasDerivAt_id γ).const_mul (-(m : ℝ) / γBar)
        have hexp := (Real.hasDerivAt_exp (-(m : ℝ) / γBar * γ)).comp γ hlin
        have hmul := hexp.const_mul (-(γBar / (m : ℝ)))
        dsimp only [Function.comp] at hmul
        convert hmul using 1
        field_simp [hm_pos.ne', hγBar.ne'])
      ((by fun_prop : Continuous fun γ : ℝ => Real.exp (-(m : ℝ) / γBar * γ)).intervalIntegrable
        φL φH)
    rw [hftc]
    ring
  simp only [term, N]
  rw [intervalIntegral.integral_const_mul, hint_exp]
  rw [pow_succ']
  ring

/-- Per-hop BLER dominance: for `1 ≤ NT`, `1 ≤ NR`, `0 < β`, `0 < rate`, `0 < γBar`, and
`0 ≤ φ_L`, the `TAS/MRC` per-hop BLER is bounded below by `0` and bounded above by the
`TAS/SC` per-hop BLER (which itself is at most `1`). -/
theorem hopBlerTasMRC_le_hopBlerTasSC {NT NR : ℕ} {β rate γBar : ℝ}
    (hNT : 1 ≤ NT) (hNR : 1 ≤ NR) (hβ : 0 < β) (hrate : 0 < rate) (hγBar : 0 < γBar)
    (hφL : 0 ≤ linearApproxLow β rate) :
    0 ≤ hopBlerTasMRC NT NR β rate γBar ∧
      hopBlerTasMRC NT NR β rate γBar ≤ hopBlerTasSC NT NR β rate γBar ∧
      hopBlerTasSC NT NR β rate γBar ≤ 1 := by
  set ξ := linearApproxSlope rate
  set φL := linearApproxLow β rate
  set φH := linearApproxHigh β rate
  have hφLH : φL < φH := linearApproxLow_lt_linearApproxHigh hβ hrate
  have hξ_pos : 0 < ξ := linearApproxSlope_pos hrate
  have hsβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hscale_pos : 0 < ξ * Real.sqrt β := mul_pos hξ_pos hsβ_pos
  rw [← hopBlerTasMRC_eq_integral hβ hrate hγBar hφL,
    ← hopBlerTasSC_eq_integral hβ hrate hγBar]
  have hdom :
      (∫ γ in φL..φH, cdfTasMRC NT NR γBar γ) ≤ ∫ γ in φL..φH, cdfTasSC NT NR γBar γ := by
    refine intervalIntegral.integral_mono_on hφLH.le
      ((continuous_cdfTasMRC NT NR γBar).intervalIntegrable φL φH)
      ((continuous_cdfTasSC NT NR γBar).intervalIntegrable φL φH)
      fun γ hγ => cdfTasMRC_le_cdfTasSC hNT hNR hγBar (hφL.trans hγ.1)
  have hnonneg : 0 ≤ ∫ γ in φL..φH, cdfTasMRC NT NR γBar γ := by
    refine intervalIntegral.integral_nonneg hφLH.le fun γ hγ => ?_
    exact (cdfTasMRC_mem_Icc hNT hNR hγBar (hφL.trans hγ.1)).1
  have hle1 : ξ * Real.sqrt β * (∫ γ in φL..φH, cdfTasSC NT NR γBar γ) ≤ 1 := by
    have hint_le : (∫ γ in φL..φH, cdfTasSC NT NR γBar γ) ≤ ∫ _ in φL..φH, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hφLH.le
        ((continuous_cdfTasSC NT NR γBar).intervalIntegrable φL φH)
        intervalIntegrable_const
        fun γ hγ => (cdfTasSC_mem_Icc NT NR hγBar (hφL.trans hγ.1)).2
    have hone : ξ * Real.sqrt β * (∫ _ in φL..φH, (1 : ℝ)) = 1 := by
      have hξ_def : ξ = linearApproxSlope rate := rfl
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
        linearApproxHigh_sub_linearApproxLow hβ hrate, hξ_def]
      have hξ : ξ ≠ 0 := hξ_pos.ne'
      have hsβ : Real.sqrt β ≠ 0 := hsβ_pos.ne'
      field_simp [hξ, hsβ]
      exact div_self hξ
    nlinarith
  exact ⟨mul_nonneg hscale_pos.le hnonneg,
    mul_le_mul_of_nonneg_left hdom hscale_pos.le,
    hle1⟩

end Papers.arxiv_2112_10529
