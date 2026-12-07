module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederic J. N. Jorgensen, Steven G.
   Johnson, "Fundamental Bounds and Efficient Estimation for Dead-Time-Constrained Event
   Detection, with Application to Single-Photon Lidar", arXiv:2605.23210 (v1),
   https://arxiv.org/abs/2605.23210. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.DeSinc
public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2605_23210.LidarModel

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Lidar Pilot Estimators and Appendix B Derivations

Formalizes Section 5.4 and Appendix B of Jorgensen and Johnson (`arXiv:2605.23210v1`,
`main.tex` L750–842 and L1080–1203):

* Jeffreys-regularized empirical detection probability and photon arrival rate estimates
  (`jeffreysProbEst`, `jeffreysRateEst`, `jeffreysProbEst_mem_Ioo`, `jeffreysRateEst_pos`,
  `eq:pr_est`).
* Fourier inversion pilot estimator (`empFourierMode`, `pulseFourierCoeff`, `binnedFourierCoeff`,
  `posArg`, `fourierInversionAmp`, `fourierInversionDelay`, `fourierInversionBg`,
  `fourierInversionPilot`, `eq:lidar_fourier_estimator`) with nonnegativity and range bounds
  (`fourierInversionAmp_nonneg`, `fourierInversionDelay_mem_Ico`, `empFourierMode_zero_re`).
* Appendix B Fourier-series derivations (`mean_lidarRate_eq`, `pulseFourierCoeff_eq_fourierCoeffOn`,
  `integral_cexp_bin_eq`, `summable_norm_pulseFourierCoeff`, `hasSum_pulseFourierSeries`,
  `binnedPulse_eq_tsum_binnedFourierCoeff`, `discrete_fourier_mode_lidarRate_eq`,
  `eq:app:binned_fourier_coefficients`).
* Robust matched-filter pilot estimator (`robustInitBg`, `robustCenteredProfile`,
  `circularMatchedScore`, `IsRobustMatchedDelay`, `robustMatchedDelay`,
  `robustMatchedAmpFromDelay`, `robustMatchedBgFromDelay`, `robustMatchedPilot`,
  `eq:robust_range`) and its nonnegative least-squares optimality
  (`robustMatchedAmpFromDelay_minimizes_sq_error`).

All declarations reside inside `namespace Papers.«arxiv-2605.23210»` under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Real Topology

namespace Papers.arxiv_2605_23210

/-! ### 1. Jeffreys-Regularized Empirical Rate Estimates (`eq:pr_est`) -/

section JeffreysRateEstimates

/-- Jeffreys-regularized empirical detection probability
`p̂_r = (S_r(T) + 1/2) / (N_r(T) + 1)` (`eq:pr_est`). -/
def jeffreysProbEst (K T : ℕ) (x : Fin T → Bool × Bool) (r : Fin K) : ℝ :=
  (phaseDetectCount K T x r + (1 / 2 : ℝ)) / (phaseActiveCount K T x r + 1 : ℝ)

/-- Definitional equality for `jeffreysProbEst`. -/
theorem jeffreysProbEst_def (K T : ℕ) :
    jeffreysProbEst K T = fun x r ↦
      (phaseDetectCount K T x r + (1 / 2 : ℝ)) / (phaseActiveCount K T x r + 1 : ℝ) := by rfl

@[simp, grind =]
theorem jeffreysProbEst_apply (K T : ℕ) (x : Fin T → Bool × Bool) (r : Fin K) :
    jeffreysProbEst K T x r =
      (phaseDetectCount K T x r + (1 / 2 : ℝ)) / (phaseActiveCount K T x r + 1 : ℝ) := by rfl

/-- Jeffreys-regularized empirical photon arrival rate `λ̂_r = -log(1 - p̂_r)` (`eq:pr_est`). -/
def jeffreysRateEst (K T : ℕ) (x : Fin T → Bool × Bool) (r : Fin K) : ℝ :=
  -Real.log (1 - jeffreysProbEst K T x r)

/-- Definitional equality for `jeffreysRateEst`. -/
theorem jeffreysRateEst_def (K T : ℕ) :
    jeffreysRateEst K T = fun x r ↦ -Real.log (1 - jeffreysProbEst K T x r) := by rfl

@[simp, grind =]
theorem jeffreysRateEst_apply (K T : ℕ) (x : Fin T → Bool × Bool) (r : Fin K) :
    jeffreysRateEst K T x r = -Real.log (1 - jeffreysProbEst K T x r) := by rfl

/-- For any feasible path, the Jeffreys-regularized detection probability lies strictly in `(0, 1)`,
avoiding both boundary cases `S_r(T) = 0` and `S_r(T) = N_r(T)` (`main.tex` L761). -/
theorem jeffreysProbEst_mem_Ioo {K T : ℕ} {x : Fin T → Bool × Bool}
    (hx : IsFeasiblePath T x) (r : Fin K) :
    jeffreysProbEst K T x r ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [jeffreysProbEst_apply]
  have hle : (phaseDetectCount K T x r : ℝ) ≤ (phaseActiveCount K T x r : ℝ) :=
    Nat.cast_le.mpr (phaseDetectCount_le_phaseActiveCount hx r)
  have hS : (0 : ℝ) ≤ (phaseDetectCount K T x r : ℝ) := Nat.cast_nonneg _
  have hN : (0 : ℝ) ≤ (phaseActiveCount K T x r : ℝ) := Nat.cast_nonneg _
  have hnum_pos : (0 : ℝ) < (phaseDetectCount K T x r : ℝ) + 1 / 2 := by linarith
  have hden_pos : (0 : ℝ) < (phaseActiveCount K T x r : ℝ) + 1 := by linarith
  refine ⟨div_pos hnum_pos hden_pos, ?_⟩
  rw [div_lt_one hden_pos]
  linarith

/-- For any feasible path, the Jeffreys-regularized photon arrival rate is strictly positive. -/
theorem jeffreysRateEst_pos {K T : ℕ} {x : Fin T → Bool × Bool}
    (hx : IsFeasiblePath T x) (r : Fin K) :
    0 < jeffreysRateEst K T x r := by
  rw [jeffreysRateEst_apply, Left.neg_pos_iff]
  obtain ⟨hp_pos, hp_lt⟩ := jeffreysProbEst_mem_Ioo hx r
  exact Real.log_neg (by linarith) (by linarith)

end JeffreysRateEstimates

/-! ### 2. Fourier Inversion Pilot Estimator (`eq:lidar_fourier_estimator`) -/

section FourierInversionPilot

/-- Empirical `k`-th discrete Fourier mode
`M̂_k = K⁻¹ ∑_{r=0}^{K-1} λ̂_r exp(2π i k r / K)` (`main.tex` L764–770). -/
def empFourierMode (K T : ℕ) (x : Fin T → Bool × Bool) (k : ℤ) : ℂ :=
  (K : ℂ)⁻¹ * ∑ r : Fin K,
    (jeffreysRateEst K T x r : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r.1 : ℂ) / (K : ℂ))

/-- Definitional equality for `empFourierMode`. -/
theorem empFourierMode_def (K T : ℕ) :
    empFourierMode K T = fun x (k : ℤ) ↦
      (K : ℂ)⁻¹ * ∑ r : Fin K,
        (jeffreysRateEst K T x r : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r.1 : ℂ) / (K : ℂ)) := by rfl

@[simp, grind =]
theorem empFourierMode_apply (K T : ℕ) (x : Fin T → Bool × Bool) (k : ℤ) :
    empFourierMode K T x k =
      (K : ℂ)⁻¹ * ∑ r : Fin K,
        (jeffreysRateEst K T x r : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r.1 : ℂ) / (K : ℂ)) := by rfl

/-- Continuous-time `m`-th Fourier coefficient
`c_m = K⁻¹ ∫_0^K f(x) exp(-2π i m x / K) dx` (`main.tex` L1124–1128). -/
def pulseFourierCoeff (K : ℝ) (f : ℝ → ℝ) (m : ℤ) : ℂ :=
  (K : ℂ)⁻¹ * ∫ x in (0 : ℝ)..K,
    (f x : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (K : ℂ)))

/-- Definitional equality for `pulseFourierCoeff`. -/
theorem pulseFourierCoeff_def (K : ℝ) (f : ℝ → ℝ) :
    pulseFourierCoeff K f = fun (m : ℤ) ↦
      (K : ℂ)⁻¹ * ∫ x in (0 : ℝ)..K,
        (f x : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (K : ℂ))) := by
  rfl

@[simp, grind =]
theorem pulseFourierCoeff_apply (K : ℝ) (f : ℝ → ℝ) (m : ℤ) :
    pulseFourierCoeff K f m =
      (K : ℂ)⁻¹ * ∫ x in (0 : ℝ)..K,
        (f x : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (K : ℂ))) := by
  rfl

/-- Binned pulse Fourier coefficient
`d_m = c_m exp(π i m / K) sinc(m / K)` (`eq:app:binned_fourier_coefficients`, L1141–1146). -/
def binnedFourierCoeff (K : ℝ) (f : ℝ → ℝ) (m : ℤ) : ℂ :=
  pulseFourierCoeff K f m *
    Complex.exp (Real.pi * Complex.I * (m : ℂ) / (K : ℂ)) *
    (Approximation.normSinc ((m : ℝ) / K) : ℂ)

/-- Definitional equality for `binnedFourierCoeff`. -/
theorem binnedFourierCoeff_def (K : ℝ) (f : ℝ → ℝ) :
    binnedFourierCoeff K f = fun m ↦
      pulseFourierCoeff K f m *
        Complex.exp (Real.pi * Complex.I * (m : ℂ) / (K : ℂ)) *
        (Approximation.normSinc ((m : ℝ) / K) : ℂ) := by rfl

@[simp, grind =]
theorem binnedFourierCoeff_apply (K : ℝ) (f : ℝ → ℝ) (m : ℤ) :
    binnedFourierCoeff K f m =
      pulseFourierCoeff K f m *
        Complex.exp (Real.pi * Complex.I * (m : ℂ) / (K : ℂ)) *
        (Approximation.normSinc ((m : ℝ) / K) : ℂ) := by rfl

/-- Complex argument taking values in `[0, 2π)` (`main.tex` L789). -/
def posArg (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi

/-- Definitional equality for `posArg`. -/
theorem posArg_def :
    posArg = fun z ↦
      if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi := by rfl

@[simp, grind =]
theorem posArg_apply (z : ℂ) :
    posArg z = if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi := by rfl

/-- `posArg z` lies in `[0, 2π)` for every `z : ℂ`. -/
theorem posArg_mem_Ico (z : ℂ) : posArg z ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  rw [posArg_apply]
  have hlt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
  have hle : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
  have hpi : 0 < Real.pi := Real.pi_pos
  split_ifs with h
  · exact ⟨h, by linarith⟩
  · push Not at h
    exact ⟨by linarith, by linarith⟩

/-- Polar decomposition using `posArg`: `‖z‖ * exp(i * posArg z) = z`. -/
theorem norm_mul_exp_posArg_mul_I (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp ((posArg z : ℂ) * Complex.I) = z := by
  rw [posArg_apply]
  split_ifs with h
  · exact Complex.norm_mul_exp_arg_mul_I z
  · push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact Complex.norm_mul_exp_arg_mul_I z

/-- Fourier inversion amplitude pilot `â_T^{FI} = |M̂_1| / |d_1|`
(`eq:lidar_fourier_estimator`). -/
def fourierInversionAmp (K T : ℕ) (f : ℝ → ℝ) (x : Fin T → Bool × Bool) : ℝ :=
  ‖empFourierMode K T x 1‖ / ‖binnedFourierCoeff (K : ℝ) f 1‖

/-- Definitional equality for `fourierInversionAmp`. -/
theorem fourierInversionAmp_def (K T : ℕ) (f : ℝ → ℝ) :
    fourierInversionAmp K T f = fun x ↦
      ‖empFourierMode K T x 1‖ / ‖binnedFourierCoeff (K : ℝ) f 1‖ := by rfl

@[simp, grind =]
theorem fourierInversionAmp_apply (K T : ℕ) (f : ℝ → ℝ) (x : Fin T → Bool × Bool) :
    fourierInversionAmp K T f x =
      ‖empFourierMode K T x 1‖ / ‖binnedFourierCoeff (K : ℝ) f 1‖ := by rfl

/-- Fourier inversion delay pilot `τ̂_T^{FI} = (K / (2π)) arg(M̂_1 / d_1)`
(`eq:lidar_fourier_estimator`). -/
def fourierInversionDelay (K T : ℕ) (f : ℝ → ℝ) (x : Fin T → Bool × Bool) : ℝ :=
  (K : ℝ) / (2 * Real.pi) * posArg (empFourierMode K T x 1 / binnedFourierCoeff (K : ℝ) f 1)

/-- Definitional equality for `fourierInversionDelay`. -/
theorem fourierInversionDelay_def (K T : ℕ) (f : ℝ → ℝ) :
    fourierInversionDelay K T f = fun x ↦
      (K : ℝ) / (2 * Real.pi) *
        posArg (empFourierMode K T x 1 / binnedFourierCoeff (K : ℝ) f 1) := by rfl

@[simp, grind =]
theorem fourierInversionDelay_apply (K T : ℕ) (f : ℝ → ℝ) (x : Fin T → Bool × Bool) :
    fourierInversionDelay K T f x =
      (K : ℝ) / (2 * Real.pi) *
        posArg (empFourierMode K T x 1 / binnedFourierCoeff (K : ℝ) f 1) := by rfl

/-- Fourier inversion background pilot `b̂_T^{FI} = Re(M̂_0) - â_T^{FI} / K`
(`eq:lidar_fourier_estimator`). -/
def fourierInversionBg (K T : ℕ) (f : ℝ → ℝ) (x : Fin T → Bool × Bool) : ℝ :=
  (empFourierMode K T x 0).re - fourierInversionAmp K T f x / (K : ℝ)

/-- Definitional equality for `fourierInversionBg`. -/
theorem fourierInversionBg_def (K T : ℕ) (f : ℝ → ℝ) :
    fourierInversionBg K T f = fun x ↦
      (empFourierMode K T x 0).re - fourierInversionAmp K T f x / (K : ℝ) := by rfl

@[simp, grind =]
theorem fourierInversionBg_apply (K T : ℕ) (f : ℝ → ℝ) (x : Fin T → Bool × Bool) :
    fourierInversionBg K T f x =
      (empFourierMode K T x 0).re - fourierInversionAmp K T f x / (K : ℝ) := by rfl

/-- Full Fourier inversion pilot estimator `θ̂_T^{FI} = (â_T^{FI}, τ̂_T^{FI}, b̂_T^{FI})`
(`eq:lidar_fourier_estimator`). -/
def fourierInversionPilot (K T : ℕ) (f : ℝ → ℝ) (x : Fin T → Bool × Bool) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![fourierInversionAmp K T f x, fourierInversionDelay K T f x,
    fourierInversionBg K T f x]

/-- Definitional equality for `fourierInversionPilot`. -/
theorem fourierInversionPilot_def (K T : ℕ) (f : ℝ → ℝ) :
    fourierInversionPilot K T f = fun x ↦
      WithLp.toLp 2 ![fourierInversionAmp K T f x, fourierInversionDelay K T f x,
        fourierInversionBg K T f x] := by rfl

@[simp, grind =]
theorem fourierInversionPilot_apply (K T : ℕ) (f : ℝ → ℝ) (x : Fin T → Bool × Bool) :
    fourierInversionPilot K T f x =
      WithLp.toLp 2 ![fourierInversionAmp K T f x, fourierInversionDelay K T f x,
        fourierInversionBg K T f x] := by rfl

/-- The Fourier inversion amplitude estimate is nonnegative. -/
theorem fourierInversionAmp_nonneg (K T : ℕ) (f : ℝ → ℝ) (x : Fin T → Bool × Bool) :
    0 ≤ fourierInversionAmp K T f x := by
  rw [fourierInversionAmp_apply]
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For `K > 0`, the Fourier inversion delay estimate lies in `[0, K)` (`main.tex` L789). -/
theorem fourierInversionDelay_mem_Ico {K T : ℕ} (hK : 0 < K) (f : ℝ → ℝ)
    (x : Fin T → Bool × Bool) :
    fourierInversionDelay K T f x ∈ Set.Ico (0 : ℝ) (K : ℝ) := by
  rw [fourierInversionDelay_apply]
  obtain ⟨h0, hlt⟩ := posArg_mem_Ico (empFourierMode K T x 1 / binnedFourierCoeff (K : ℝ) f 1)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hscale : (0 : ℝ) < (K : ℝ) / (2 * Real.pi) := div_pos hKpos h2pi
  refine ⟨mul_nonneg hscale.le h0, ?_⟩
  calc (K : ℝ) / (2 * Real.pi) *
        posArg (empFourierMode K T x 1 / binnedFourierCoeff (K : ℝ) f 1)
      < (K : ℝ) / (2 * Real.pi) * (2 * Real.pi) := mul_lt_mul_of_pos_left hlt hscale
    _ = (K : ℝ) := div_mul_cancel₀ (K : ℝ) h2pi.ne'

/-- The real part of the zeroth empirical Fourier mode `M̂_0` is the sample mean of the Jeffreys
rate estimates. -/
theorem empFourierMode_zero_re (K T : ℕ) (x : Fin T → Bool × Bool) :
    (empFourierMode K T x 0).re = (K : ℝ)⁻¹ * ∑ r : Fin K, jeffreysRateEst K T x r := by
  rw [empFourierMode_apply]
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one,
    ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]

end FourierInversionPilot

/-! ### 3. Appendix B Fourier-Series Derivations (`eq:app:binned_fourier_coefficients`) -/

section AppendixBFourierDerivations

/-- Zeroth moment equation (`main.tex` L1106–1114): the phasewise average of the lidar rate
`λ_r(θ) = a f_τ(r) + b` equals `a / K + b`. -/
theorem mean_lidarRate_eq {f : ℝ → ℝ} {K : ℕ} (hK : 0 < K) (hcont : Continuous f)
    (hper : Function.Periodic f (K : ℝ)) (hint : ∫ x in (0 : ℝ)..(K : ℝ), f x = 1)
    (θ : EuclideanSpace ℝ (Fin 3)) :
    (K : ℝ)⁻¹ * ∑ r : Fin K, lidarRate f θ r.1 = θ 0 / (K : ℝ) + θ 2 := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp_rw [lidarRate_apply]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_binnedPulse_eq hK hcont hper (θ 1), hint,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  field_simp [hKne]

/-- Identification of `pulseFourierCoeff` with Mathlib's `fourierCoeffOn` on `[0, K]`. -/
theorem pulseFourierCoeff_eq_fourierCoeffOn {K : ℕ} (hK : 0 < K) (f : ℝ → ℝ) (m : ℤ) :
    pulseFourierCoeff (K : ℝ) f m =
      fourierCoeffOn (Nat.cast_pos.mpr hK) (fun x : ℝ ↦ (f x : ℂ)) m := by
  rw [pulseFourierCoeff_apply, fourierCoeffOn_eq_integral]
  simp only [sub_zero, one_div, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [fourier_coe_apply]
  simp only [sub_zero, Complex.ofReal_natCast]
  have hexp :
      2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / (K : ℂ) =
        -(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (K : ℂ)) := by
    push_cast; ring
  rw [hexp, mul_comm]

/-- Single-bin integral of a complex Fourier exponential (`main.tex` L1131–1146):
`∫_{τ-r}^{τ-r+1} exp(2π i m x / K) dx = exp(π i m / K) sinc(m / K) exp(2π i m (τ - r) / K)`. -/
theorem integral_cexp_bin_eq {K : ℕ} (hK : 0 < K) (m : ℤ) (τ r : ℝ) :
    ∫ x in (τ - r)..(τ - r + 1),
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (K : ℂ)) =
      Complex.exp (Real.pi * Complex.I * (m : ℂ) / (K : ℂ)) *
        (Approximation.normSinc ((m : ℝ) / (K : ℝ)) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((τ - r : ℝ) : ℂ) / (K : ℂ)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Approximation.normSinc_zero]
  · set u : ℝ := τ - r
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ) / (K : ℂ)
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hKc_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hmc_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hmc_ne) hKc_ne
    have hfun : (fun x : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (K : ℂ))) =
        fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) := by
      ext x; congr 1; dsimp only [c]; ring
    rw [hfun]
    have hderiv : ∀ x ∈ Set.uIcc u (u + 1),
        HasDerivAt (fun t : ℝ ↦ c⁻¹ * Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (x : ℂ))) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      convert (h1.cexp).const_mul c⁻¹ using 1
      field_simp [hc_ne]
    have hcont : Continuous (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    set α : ℝ := Real.pi * ((m : ℝ) / (K : ℝ))
    have hαc_ne : (α : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero (div_ne_zero hm_ne hK_ne))
    have hc_eq : c = 2 * Complex.I * (α : ℂ) := by dsimp only [c, α]; push_cast; ring
    have hpi_eq : Real.pi * Complex.I * (m : ℂ) / (K : ℂ) = (α : ℂ) * Complex.I := by
      dsimp only [α]; push_cast; ring
    have hcu_eq : 2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ) / (K : ℂ) = c * (u : ℂ) := by
      dsimp only [c]; ring
    rw [hpi_eq, hcu_eq, Approximation.normSinc_of_ne_zero (div_ne_zero hm_ne hK_ne)]
    have hexp_diff :
        Complex.exp c - 1 =
          Complex.exp ((α : ℂ) * Complex.I) * (2 * Complex.I * (Real.sin α : ℂ)) := by
      have hsub : Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-(α : ℂ) * Complex.I) =
          2 * Complex.I * (Real.sin α : ℂ) := by
        rw [show -(α : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      rw [← hsub, mul_sub, ← Complex.exp_add, ← Complex.exp_add,
        show (α : ℂ) * Complex.I + (α : ℂ) * Complex.I = c by rw [hc_eq]; ring,
        show (α : ℂ) * Complex.I + -(α : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
    have hlhs :
        c⁻¹ * Complex.exp (c * ((u + 1 : ℝ) : ℂ)) - c⁻¹ * Complex.exp (c * (u : ℂ)) =
          c⁻¹ * (Complex.exp c - 1) * Complex.exp (c * (u : ℂ)) := by
      push_cast; rw [mul_add, mul_one, Complex.exp_add]; ring
    rw [hlhs, hexp_diff, hc_eq]
    have hα_def : Real.pi * ((m : ℝ) / (K : ℝ)) = α := rfl
    rw [hα_def]
    push_cast
    field_simp [hαc_ne, Complex.I_ne_zero]

private lemma summable_inv_int_sq : Summable fun m : ℤ ↦ ((m : ℝ) ^ 2)⁻¹ := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
    Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  exact ⟨hnat, by simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat⟩

/-- Absolute summability of the pulse Fourier coefficients `(c_m)_{m ∈ ℤ}` for a `C²` periodic
pulse shape `f` (using `TauCeti.exists_abs_pow_mul_norm_fourierCoeff_le`). -/
theorem summable_norm_pulseFourierCoeff {f : ℝ → ℝ} {K : ℕ} (hK : 0 < K)
    (hper : Function.Periodic f (K : ℝ)) (hf : ContDiff ℝ 2 f) :
    Summable fun m : ℤ ↦ ‖pulseFourierCoeff (K : ℝ) f m‖ := by
  have : Fact (0 < (K : ℝ)) := ⟨Nat.cast_pos.mpr hK⟩
  let fC : ℝ → ℂ := fun x ↦ (f x : ℂ)
  have hperC : Function.Periodic fC (K : ℝ) := fun x ↦ congrArg Complex.ofReal (hper x)
  let g : AddCircle (K : ℝ) → ℂ := hperC.lift
  have hg_coe : (fun x : ℝ ↦ g x) = fC := funext fun x ↦ Function.Periodic.lift_coe hperC x
  have hg_cd : ContDiff ℝ 2 (fun x : ℝ ↦ g x) := by
    rw [hg_coe]; exact Complex.ofRealCLM.contDiff.comp hf
  obtain ⟨C, hC⟩ := TauCeti.exists_abs_pow_mul_norm_fourierCoeff_le (k := 2) hg_cd
  have hcoeff : ∀ m : ℤ, fourierCoeff g m = pulseFourierCoeff (K : ℝ) f m := fun m ↦ by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0 g m, pulseFourierCoeff_eq_fourierCoeffOn hK f m]
    simp only [zero_add, hg_coe, fC]
  let M : ℝ := max C ‖pulseFourierCoeff (K : ℝ) f 0‖
  have hdom : Summable fun m : ℤ ↦ M * ((m : ℝ) ^ 2)⁻¹ + if m = 0 then M else 0 :=
    (summable_inv_int_sq.mul_left M).add (summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      simp [Finset.mem_singleton.not.mp hm])
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inv_zero,
      mul_zero, ↓reduceIte, zero_add, M]
    exact le_max_right C _
  · simp only [hm, ↓reduceIte, add_zero]
    have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hm)
    have hbound := hC m
    rw [hcoeff m, sq_abs] at hbound
    calc ‖pulseFourierCoeff (K : ℝ) f m‖
        = ((m : ℝ) ^ 2 * ‖pulseFourierCoeff (K : ℝ) f m‖) * ((m : ℝ) ^ 2)⁻¹ := by
            field_simp [hm2_pos.ne']
      _ ≤ C * ((m : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr hm2_pos.le)
      _ ≤ M * ((m : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_left C _) (inv_nonneg.mpr hm2_pos.le)

/-- Pointwise Fourier-series expansion of a `C²` `K`-periodic pulse shape `f`
(`main.tex` L1118–1129): `f(x) = ∑_{m ∈ ℤ} c_m exp(2π i m x / K)`. -/
theorem hasSum_pulseFourierSeries {f : ℝ → ℝ} {K : ℕ} (hK : 0 < K)
    (hper : Function.Periodic f (K : ℝ)) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    HasSum (fun m : ℤ ↦ pulseFourierCoeff (K : ℝ) f m *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (K : ℂ)))
      (f x : ℂ) := by
  have : Fact (0 < (K : ℝ)) := ⟨Nat.cast_pos.mpr hK⟩
  let fC : ℝ → ℂ := fun t ↦ (f t : ℂ)
  have hperC : Function.Periodic fC (K : ℝ) := fun t ↦ congrArg Complex.ofReal (hper t)
  have hg_cont : Continuous (hperC.lift : AddCircle (K : ℝ) → ℂ) :=
    (Complex.continuous_ofReal.comp hf.continuous).quotient_liftOn' _
  let G : C(AddCircle (K : ℝ), ℂ) := ⟨hperC.lift, hg_cont⟩
  have hG_coe : ∀ t : ℝ, G (t : AddCircle (K : ℝ)) = (f t : ℂ) := fun t ↦
    Function.Periodic.lift_coe hperC t
  have hcoeff : ∀ m : ℤ, fourierCoeff G m = pulseFourierCoeff (K : ℝ) f m := fun m ↦ by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0 G m, pulseFourierCoeff_eq_fourierCoeffOn hK f m]
    simp only [zero_add, hG_coe]
  have hsum_coeff : Summable (fourierCoeff G) :=
    Summable.of_norm (by simpa only [hcoeff] using summable_norm_pulseFourierCoeff hK hper hf)
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_coeff (x : AddCircle (K : ℝ))
  rw [hG_coe x] at hpt
  refine hpt.congr_fun fun m ↦ ?_
  rw [hcoeff m, smul_eq_mul, fourier_coe_apply, Complex.ofReal_natCast]

private lemma norm_cexp_two_pi_I_div (m : ℤ) (x : ℝ) (K : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (K : ℂ))‖ = 1 := by
  have harg :
      2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (K : ℂ) =
        ((2 * Real.pi * (m : ℝ) * x / (K : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma norm_binnedFourierCoeff_le (K : ℝ) (f : ℝ → ℝ) (m : ℤ) :
    ‖binnedFourierCoeff K f m‖ ≤ ‖pulseFourierCoeff K f m‖ := by
  rw [binnedFourierCoeff_apply, norm_mul, norm_mul]
  have hexp : ‖Complex.exp (Real.pi * Complex.I * (m : ℂ) / (K : ℂ))‖ = 1 := by
    have harg :
        Real.pi * Complex.I * (m : ℂ) / (K : ℂ) =
          ((Real.pi * (m : ℝ) / K : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (Approximation.abs_normSinc_le_one _)

/-- Fourier-series representation of the binned pulse template
(`eq:app:binned_fourier_coefficients`, `main.tex` L1132–1147):
`f_τ(r) = ∑_{m ∈ ℤ} d_m exp(2π i m (τ - r) / K)`. -/
theorem binnedPulse_eq_tsum_binnedFourierCoeff {f : ℝ → ℝ} {K : ℕ} (hK : 0 < K)
    (hper : Function.Periodic f (K : ℝ)) (hf : ContDiff ℝ 2 f) (τ : ℝ) (r : ℕ) :
    (binnedPulse f τ r : ℂ) =
      ∑' m : ℤ, binnedFourierCoeff (K : ℝ) f m *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((τ - (r : ℝ) : ℝ) : ℂ) / (K : ℂ)) := by
  set u : ℝ := τ - (r : ℝ)
  set F : ℤ → ℝ → ℂ := fun m x ↦
    pulseFourierCoeff (K : ℝ) f m *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (K : ℂ))
  have hle : u ≤ u + 1 := by linarith
  have hF_int : ∀ m : ℤ, Integrable (F m) (volume.restrict (Set.Ioc u (u + 1))) := fun m ↦
    (by dsimp only [F]; fun_prop : Continuous (F m)).integrableOn_Ioc
  have hF_norm_int : ∀ m : ℤ,
      ∫ x, ‖F m x‖ ∂(volume.restrict (Set.Ioc u (u + 1))) = ‖pulseFourierCoeff (K : ℝ) f m‖ := by
    intro m
    have hnorm : ∀ x : ℝ, ‖F m x‖ = ‖pulseFourierCoeff (K : ℝ) f m‖ := fun x ↦ by
      dsimp only [F]
      rw [norm_mul, norm_cexp_two_pi_I_div, mul_one]
    simp_rw [hnorm]
    rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hF_sum : Summable fun m : ℤ ↦ ∫ x, ‖F m x‖ ∂(volume.restrict (Set.Ioc u (u + 1))) := by
    simp_rw [hF_norm_int]
    exact summable_norm_pulseFourierCoeff hK hper hf
  have htsum_eq := integral_tsum_of_summable_integral_norm hF_int hF_sum
  rw [binnedPulse_apply, ← intervalIntegral.integral_ofReal]
  have hpt : ∀ x : ℝ, (f x : ℂ) = ∑' m : ℤ, F m x := fun x ↦
    (hasSum_pulseFourierSeries hK hper hf x).tsum_eq.symm
  simp_rw [hpt]
  rw [intervalIntegral.integral_of_le hle, ← htsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [← intervalIntegral.integral_of_le hle]
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul, integral_cexp_bin_eq hK m τ (r : ℝ),
    binnedFourierCoeff_apply]
  simp only [Complex.ofReal_natCast, u]
  ring

private lemma sum_fin_cexp_eq {K : ℕ} (hK : 0 < K) (k : ℤ) :
    ∑ r : Fin K, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r.1 : ℂ) / (K : ℂ)) =
      if (K : ℤ) ∣ k then (K : ℂ) else 0 := by
  have hKc_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (K : ℂ))
  have hpow : ∀ r : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (K : ℂ)) = w ^ r := fun r ↦ by
    dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hsum_eq :
      ∑ r : Fin K, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r.1 : ℂ) / (K : ℂ)) =
        ∑ r ∈ Finset.range K, w ^ r := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (r : ℂ) / (K : ℂ)))]
    exact Finset.sum_congr rfl fun r _ ↦ hpow r
  rw [hsum_eq]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hw1 : w = 1 := by
      dsimp only [w]
      have harg :
          2 * Real.pi * Complex.I * (((K : ℤ) * q : ℤ) : ℂ) / (K : ℂ) =
            (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hKc_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hw1]
  · have hw_ne : w ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      obtain ⟨n, hn⟩ := hw1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hk_eq : (k : ℂ) = (K : ℂ) * (n : ℂ) := by
        have h1 : (2 * Real.pi * Complex.I) * ((k : ℂ) / (K : ℂ)) =
            (2 * Real.pi * Complex.I) * (n : ℂ) := by
          calc (2 * Real.pi * Complex.I) * ((k : ℂ) / (K : ℂ))
              = 2 * Real.pi * Complex.I * (k : ℂ) / (K : ℂ) := by ring
            _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
            _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
        rw [((div_eq_iff hKc_ne).mp (mul_left_cancel₀ h2piI h1)), mul_comm]
      exact hdvd ⟨n, by exact_mod_cast hk_eq⟩
    rw [geom_sum_eq hw_ne]
    have hwK : w ^ K = 1 := by
      dsimp only [w]
      rw [← Complex.exp_nat_mul,
        show (K : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (K : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hKc_ne],
        Complex.exp_int_mul_two_pi_mul_I]
    rw [hwK, sub_self, zero_div]

/-- Exact discrete first Fourier mode of the lidar arrival rate profile (`main.tex` L1149–1160):
for `K > 1` and a `C²` `K`-periodic pulse `f`,
`K⁻¹ ∑_{r=0}^{K-1} λ_r(θ) exp(2π i r / K) = a exp(2π i τ / K) ∑_{ℓ ∈ ℤ} d_{1 + ℓ K} exp(2π i ℓ τ)`.
-/
theorem discrete_fourier_mode_lidarRate_eq {f : ℝ → ℝ} {K : ℕ} (hK1 : 1 < K)
    (hper : Function.Periodic f (K : ℝ)) (hf : ContDiff ℝ 2 f)
    (θ : EuclideanSpace ℝ (Fin 3)) :
    (K : ℂ)⁻¹ * ∑ r : Fin K,
        (lidarRate f θ r.1 : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) / (K : ℂ)) =
      (θ 0 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (θ 1 : ℂ) / (K : ℂ)) *
        ∑' ℓ : ℤ, binnedFourierCoeff (K : ℝ) f (1 + ℓ * (K : ℤ)) *
          Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (θ 1 : ℂ)) := by
  have hK : 0 < K := by omega
  have hKc_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hK_not_dvd_one : ¬ ((K : ℤ) ∣ 1) := fun h ↦ by
    have hle : (K : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one h; omega
  have hbg_zero :
      ∑ r : Fin K, Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) / (K : ℂ)) = 0 := by
    have h1 := sum_fin_cexp_eq hK 1
    simpa only [Int.cast_one, mul_one, hK_not_dvd_one, ↓reduceIte] using h1
  have hsplit :
      ∑ r : Fin K,
          (lidarRate f θ r.1 : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) / (K : ℂ)) =
        (θ 0 : ℂ) * ∑ r : Fin K,
          (binnedPulse f (θ 1) r.1 : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) / (K : ℂ)) := by
    have hterm : ∀ r : Fin K,
        (lidarRate f θ r.1 : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) / (K : ℂ)) =
          (θ 0 : ℂ) * ((binnedPulse f (θ 1) r.1 : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) / (K : ℂ))) +
            (θ 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) / (K : ℂ)) := fun r ↦ by
      rw [lidarRate_apply]; push_cast; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hbg_zero, mul_zero, add_zero]
  rw [hsplit]
  set g : Fin K → ℤ → ℂ := fun r m ↦
    binnedFourierCoeff (K : ℝ) f m *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ 1 : ℂ) / (K : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((1 - m : ℤ) : ℂ) * (r.1 : ℂ) / (K : ℂ))
  have hg_sum : ∀ r : Fin K, Summable (g r) := fun r ↦ by
    refine Summable.of_norm_bounded (summable_norm_pulseFourierCoeff hK hper hf) fun m ↦ ?_
    dsimp only [g]
    have h1 := norm_cexp_two_pi_I_div m (θ 1) K
    have h2 := norm_cexp_two_pi_I_div (1 - m) (r.1 : ℝ) K
    rw [Complex.ofReal_natCast] at h2
    rw [norm_mul, norm_mul, h1, h2, mul_one, mul_one]
    exact norm_binnedFourierCoeff_le (K : ℝ) f m
  have hbp_mul : ∀ r : Fin K,
      (binnedPulse f (θ 1) r.1 : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (r.1 : ℂ) / (K : ℂ)) =
        ∑' m : ℤ, g r m := fun r ↦ by
    rw [binnedPulse_eq_tsum_binnedFourierCoeff hK hper hf (θ 1) r.1, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    dsimp only [g]
    conv_lhs => rw [mul_assoc, ← Complex.exp_add]
    conv_rhs => rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hbp_mul]
  rw [← Summable.tsum_finsetSum (fun r _ ↦ hg_sum r)]
  have hinner : ∀ m : ℤ,
      (∑ r : Fin K, g r m) =
        if (K : ℤ) ∣ (1 - m) then
          (K : ℂ) * (binnedFourierCoeff (K : ℝ) f m *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ 1 : ℂ) / (K : ℂ)))
        else 0 := fun m ↦ by
    dsimp only [g]
    rw [← Finset.mul_sum, sum_fin_cexp_eq hK (1 - m)]
    split_ifs <;> ring
  simp_rw [hinner]
  rw [mul_left_comm, ← tsum_mul_left]
  have hcancel : ∀ m : ℤ,
      (K : ℂ)⁻¹ * (if (K : ℤ) ∣ (1 - m) then
          (K : ℂ) * (binnedFourierCoeff (K : ℝ) f m *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ 1 : ℂ) / (K : ℂ)))
        else 0) =
        if (K : ℤ) ∣ (1 - m) then
          binnedFourierCoeff (K : ℝ) f m *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ 1 : ℂ) / (K : ℂ))
        else 0 := fun m ↦ by
    split_ifs
    · rw [← mul_assoc, inv_mul_cancel₀ hKc_ne, one_mul]
    · simp
  simp_rw [hcancel]
  conv_rhs => rw [mul_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_eq_tsum_of_ne_zero_bij (fun ℓ ↦ 1 + ℓ.1 * (K : ℤ)) ?_ ?_ ?_
  · intro ℓ₁ ℓ₂ h
    have hK_int_ne : (K : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hK.ne'
    ext
    exact mul_right_cancel₀ hK_int_ne (by linarith : ℓ₁.1 * (K : ℤ) = ℓ₂.1 * (K : ℤ))
  · intro m hm
    rw [Function.mem_support] at hm
    have hdvd : (K : ℤ) ∣ (1 - m) := by
      by_contra hnot; exact hm (by simp [hnot])
    have ⟨q, hq⟩ := hdvd
    have hm_eq : m = 1 + (-q) * (K : ℤ) := by linarith
    refine ⟨⟨-q, ?_⟩, hm_eq.symm⟩
    rw [Function.mem_support]
    intro hzero
    apply hm
    simp only [hdvd, ↓reduceIte]
    rw [hm_eq]
    have hfac :
        binnedFourierCoeff (K : ℝ) f (1 + -q * (K : ℤ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((1 + -q * (K : ℤ) : ℤ) : ℂ) *
              (θ 1 : ℂ) / (K : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (θ 1 : ℂ) / (K : ℂ)) *
            (binnedFourierCoeff (K : ℝ) f (1 + -q * (K : ℤ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((-q : ℤ) : ℂ) * (θ 1 : ℂ))) := by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; field_simp [hKc_ne]
    rw [hfac, hzero]
  · intro ℓ
    have hdvd : (K : ℤ) ∣ (1 - (1 + ℓ.1 * (K : ℤ))) := ⟨-ℓ.1, by ring⟩
    simp only [hdvd, ↓reduceIte]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; field_simp [hKc_ne]

end AppendixBFourierDerivations

/-! ### 4. Robust Matched-Filter Pilot Estimator (`eq:robust_range`) -/

section RobustMatchedPilot

/-- Initial median background estimate `b̂_T^{(0)} = median_r λ̂_r` (`main.tex` L795–800). -/
def robustInitBg (K T : ℕ) [NeZero K] (x : Fin T → Bool × Bool) : ℝ :=
  ProbabilityTheory.centralSampleMedian (jeffreysRateEst K T x)

/-- Definitional equality for `robustInitBg`. -/
theorem robustInitBg_def (K T : ℕ) [NeZero K] :
    robustInitBg K T = fun x ↦
      ProbabilityTheory.centralSampleMedian (jeffreysRateEst K T x) := by rfl

@[simp, grind =]
theorem robustInitBg_apply (K T : ℕ) [NeZero K] (x : Fin T → Bool × Bool) :
    robustInitBg K T x = ProbabilityTheory.centralSampleMedian (jeffreysRateEst K T x) := by rfl

/-- Median-centered rate profile `J_r = λ̂_r - b̂_T^{(0)}` (`main.tex` L800). -/
def robustCenteredProfile (K T : ℕ) [NeZero K] (x : Fin T → Bool × Bool) (r : Fin K) : ℝ :=
  jeffreysRateEst K T x r - robustInitBg K T x

/-- Definitional equality for `robustCenteredProfile`. -/
theorem robustCenteredProfile_def (K T : ℕ) [NeZero K] :
    robustCenteredProfile K T = fun x r ↦ jeffreysRateEst K T x r - robustInitBg K T x := by rfl

@[simp, grind =]
theorem robustCenteredProfile_apply (K T : ℕ) [NeZero K] (x : Fin T → Bool × Bool) (r : Fin K) :
    robustCenteredProfile K T x r = jeffreysRateEst K T x r - robustInitBg K T x := by rfl

/-- Circular matched-filter score `C_j = ∑_{r=0}^{K-1} J_r f_j(r)` (`eq:robust_range`). -/
def circularMatchedScore (f : ℝ → ℝ) (K T : ℕ) [NeZero K] (x : Fin T → Bool × Bool)
    (j : Fin K) : ℝ :=
  ∑ r : Fin K, robustCenteredProfile K T x r * binnedPulse f (j.1 : ℝ) r.1

/-- Definitional equality for `circularMatchedScore`. -/
theorem circularMatchedScore_def (f : ℝ → ℝ) (K T : ℕ) [NeZero K] :
    circularMatchedScore f K T = fun x j ↦
      ∑ r : Fin K, robustCenteredProfile K T x r * binnedPulse f (j.1 : ℝ) r.1 := by rfl

@[simp, grind =]
theorem circularMatchedScore_apply (f : ℝ → ℝ) (K T : ℕ) [NeZero K] (x : Fin T → Bool × Bool)
    (j : Fin K) :
    circularMatchedScore f K T x j =
      ∑ r : Fin K, robustCenteredProfile K T x r * binnedPulse f (j.1 : ℝ) r.1 := by rfl

/-- Maximality predicate `jStar ∈ argmax_{j=0,…,K-1} C_j` (`eq:robust_range`). -/
def IsRobustMatchedDelay (f : ℝ → ℝ) (K T : ℕ) [NeZero K] (x : Fin T → Bool × Bool)
    (jStar : Fin K) : Prop :=
  ∀ j : Fin K, circularMatchedScore f K T x j ≤ circularMatchedScore f K T x jStar

/-- Definitional equality for `IsRobustMatchedDelay`. -/
theorem isRobustMatchedDelay_def (f : ℝ → ℝ) (K T : ℕ) [NeZero K] (x : Fin T → Bool × Bool)
    (jStar : Fin K) :
    IsRobustMatchedDelay f K T x jStar =
      ∀ j : Fin K, circularMatchedScore f K T x j ≤ circularMatchedScore f K T x jStar := by rfl

/-- Characterization of `IsRobustMatchedDelay`. -/
@[simp, grind =]
theorem isRobustMatchedDelay_iff {f : ℝ → ℝ} {K T : ℕ} [NeZero K]
    {x : Fin T → Bool × Bool} {jStar : Fin K} :
    IsRobustMatchedDelay f K T x jStar ↔
      ∀ j : Fin K, circularMatchedScore f K T x j ≤ circularMatchedScore f K T x jStar := by rfl

/-- Canonical maximizer `τ̂_T^{rob} ∈ argmax_{j=0,…,K-1} C_j` (`eq:robust_range`). -/
def robustMatchedDelay (f : ℝ → ℝ) (K T : ℕ) [NeZero K] (x : Fin T → Bool × Bool) : Fin K :=
  Classical.choose
    (Finset.exists_max_image Finset.univ (circularMatchedScore f K T x) Finset.univ_nonempty)

/-- Definitional equality for `robustMatchedDelay`. -/
theorem robustMatchedDelay_def (f : ℝ → ℝ) (K T : ℕ) [NeZero K] :
    robustMatchedDelay f K T = fun x ↦
      Classical.choose
        (Finset.exists_max_image Finset.univ (circularMatchedScore f K T x)
          Finset.univ_nonempty) := by rfl

@[simp, grind =]
theorem robustMatchedDelay_apply (f : ℝ → ℝ) (K T : ℕ) [NeZero K] (x : Fin T → Bool × Bool) :
    robustMatchedDelay f K T x =
      Classical.choose
        (Finset.exists_max_image Finset.univ (circularMatchedScore f K T x)
          Finset.univ_nonempty) := by rfl

/-- `robustMatchedDelay` maximizes `circularMatchedScore` over `Fin K`. -/
theorem isRobustMatchedDelay_robustMatchedDelay (f : ℝ → ℝ) (K T : ℕ) [NeZero K]
    (x : Fin T → Bool × Bool) :
    IsRobustMatchedDelay f K T x (robustMatchedDelay f K T x) := by
  rw [isRobustMatchedDelay_iff, robustMatchedDelay_apply]
  have hspec := Classical.choose_spec
    (Finset.exists_max_image Finset.univ (circularMatchedScore f K T x) Finset.univ_nonempty)
  exact fun j ↦ hspec.2 j (Finset.mem_univ j)

/-- Nonnegative least-squares amplitude estimate given delay `jStar`:
`â_T^{rob} = (∑_r J_r f_{jStar}(r) / ∑_r f_{jStar}(r)^2)_+` (`main.tex` L811–819). -/
def robustMatchedAmpFromDelay (f : ℝ → ℝ) (K T : ℕ) [NeZero K] (x : Fin T → Bool × Bool)
    (jStar : Fin K) : ℝ :=
  max 0 ((∑ r : Fin K, robustCenteredProfile K T x r * binnedPulse f (jStar.1 : ℝ) r.1) /
    (∑ r : Fin K, (binnedPulse f (jStar.1 : ℝ) r.1) ^ 2))

/-- Definitional equality for `robustMatchedAmpFromDelay`. -/
theorem robustMatchedAmpFromDelay_def (f : ℝ → ℝ) (K T : ℕ) [NeZero K] :
    robustMatchedAmpFromDelay f K T = fun x jStar ↦
      max 0 ((∑ r : Fin K, robustCenteredProfile K T x r * binnedPulse f (jStar.1 : ℝ) r.1) /
        (∑ r : Fin K, (binnedPulse f (jStar.1 : ℝ) r.1) ^ 2)) := by rfl

@[simp, grind =]
theorem robustMatchedAmpFromDelay_apply (f : ℝ → ℝ) (K T : ℕ) [NeZero K]
    (x : Fin T → Bool × Bool) (jStar : Fin K) :
    robustMatchedAmpFromDelay f K T x jStar =
      max 0 ((∑ r : Fin K, robustCenteredProfile K T x r * binnedPulse f (jStar.1 : ℝ) r.1) /
        (∑ r : Fin K, (binnedPulse f (jStar.1 : ℝ) r.1) ^ 2)) := by rfl

/-- Median-residual background estimate given delay `jStar`:
`b̂_T^{rob} = median_r (λ̂_r - â_T^{rob} f_{jStar}(r))` (`main.tex` L821–827). -/
def robustMatchedBgFromDelay (f : ℝ → ℝ) (K T : ℕ) [NeZero K] (x : Fin T → Bool × Bool)
    (jStar : Fin K) : ℝ :=
  ProbabilityTheory.centralSampleMedian fun r : Fin K ↦
    jeffreysRateEst K T x r -
      robustMatchedAmpFromDelay f K T x jStar * binnedPulse f (jStar.1 : ℝ) r.1

/-- Definitional equality for `robustMatchedBgFromDelay`. -/
theorem robustMatchedBgFromDelay_def (f : ℝ → ℝ) (K T : ℕ) [NeZero K] :
    robustMatchedBgFromDelay f K T = fun x jStar ↦
      ProbabilityTheory.centralSampleMedian fun r : Fin K ↦
        jeffreysRateEst K T x r -
          robustMatchedAmpFromDelay f K T x jStar * binnedPulse f (jStar.1 : ℝ) r.1 := by rfl

@[simp, grind =]
theorem robustMatchedBgFromDelay_apply (f : ℝ → ℝ) (K T : ℕ) [NeZero K]
    (x : Fin T → Bool × Bool) (jStar : Fin K) :
    robustMatchedBgFromDelay f K T x jStar =
      ProbabilityTheory.centralSampleMedian fun r : Fin K ↦
        jeffreysRateEst K T x r -
          robustMatchedAmpFromDelay f K T x jStar * binnedPulse f (jStar.1 : ℝ) r.1 := by rfl

/-- Full robust matched-filter pilot estimator `θ̂_T^{rob} = (â_T^{rob}, τ̂_T^{rob}, b̂_T^{rob})`
(`main.tex` L831–838). -/
def robustMatchedPilot (f : ℝ → ℝ) (K T : ℕ) [NeZero K] (x : Fin T → Bool × Bool) :
    EuclideanSpace ℝ (Fin 3) :=
  let jStar := robustMatchedDelay f K T x
  WithLp.toLp 2 ![robustMatchedAmpFromDelay f K T x jStar, (jStar.1 : ℝ),
    robustMatchedBgFromDelay f K T x jStar]

/-- Definitional equality for `robustMatchedPilot`. -/
theorem robustMatchedPilot_def (f : ℝ → ℝ) (K T : ℕ) [NeZero K] :
    robustMatchedPilot f K T = fun x ↦
      let jStar := robustMatchedDelay f K T x
      WithLp.toLp 2 ![robustMatchedAmpFromDelay f K T x jStar, (jStar.1 : ℝ),
        robustMatchedBgFromDelay f K T x jStar] := by rfl

@[simp, grind =]
theorem robustMatchedPilot_apply (f : ℝ → ℝ) (K T : ℕ) [NeZero K] (x : Fin T → Bool × Bool) :
    robustMatchedPilot f K T x =
      let jStar := robustMatchedDelay f K T x
      WithLp.toLp 2 ![robustMatchedAmpFromDelay f K T x jStar, (jStar.1 : ℝ),
        robustMatchedBgFromDelay f K T x jStar] := by rfl

/-- The robust matched-filter amplitude estimate is nonnegative. -/
theorem robustMatchedAmpFromDelay_nonneg (f : ℝ → ℝ) (K T : ℕ) [NeZero K]
    (x : Fin T → Bool × Bool) (jStar : Fin K) :
    0 ≤ robustMatchedAmpFromDelay f K T x jStar := by
  rw [robustMatchedAmpFromDelay_apply]
  exact le_max_left 0 _

/-- The delay coordinate of the robust matched-filter pilot lies in `[0, K)`. -/
theorem robustMatchedPilot_delay_mem_Ico (f : ℝ → ℝ) (K T : ℕ) [NeZero K]
    (x : Fin T → Bool × Bool) :
    robustMatchedPilot f K T x 1 ∈ Set.Ico (0 : ℝ) (K : ℝ) := by
  rw [robustMatchedPilot_apply]
  dsimp only
  simp only [Matrix.cons_val_one]
  exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (robustMatchedDelay f K T x).isLt⟩

/-- Nonnegative least-squares optimality of `robustMatchedAmpFromDelay` (`main.tex` L1192–1201):
for a fixed delay `jStar` with nonzero template energy `∑_r f_{jStar}(r)^2 > 0`,
`a* = (∑_r J_r f_{jStar}(r) / ∑_r f_{jStar}(r)^2)_+` minimizes
`∑_r (J_r - a f_{jStar}(r))^2` over all `a ≥ 0`. -/
theorem robustMatchedAmpFromDelay_minimizes_sq_error {f : ℝ → ℝ} {K T : ℕ} [NeZero K]
    {x : Fin T → Bool × Bool} {jStar : Fin K}
    (hden : 0 < ∑ r : Fin K, (binnedPulse f (jStar.1 : ℝ) r.1) ^ 2)
    {a : ℝ} (ha : 0 ≤ a) :
    ∑ r : Fin K, (robustCenteredProfile K T x r -
        robustMatchedAmpFromDelay f K T x jStar * binnedPulse f (jStar.1 : ℝ) r.1) ^ 2 ≤
      ∑ r : Fin K, (robustCenteredProfile K T x r -
        a * binnedPulse f (jStar.1 : ℝ) r.1) ^ 2 := by
  set S : ℝ := ∑ r : Fin K, robustCenteredProfile K T x r * binnedPulse f (jStar.1 : ℝ) r.1
  set D : ℝ := ∑ r : Fin K, (binnedPulse f (jStar.1 : ℝ) r.1) ^ 2
  set aStar : ℝ := robustMatchedAmpFromDelay f K T x jStar
  have haStar_eq : aStar = max 0 (S / D) := robustMatchedAmpFromDelay_apply f K T x jStar
  have hexpand : ∀ t : ℝ,
      ∑ r : Fin K, (robustCenteredProfile K T x r - t * binnedPulse f (jStar.1 : ℝ) r.1) ^ 2 =
        (∑ r : Fin K, (robustCenteredProfile K T x r) ^ 2) - 2 * t * S + t ^ 2 * D := fun t ↦ by
    have hsq : ∀ r : Fin K,
        (robustCenteredProfile K T x r - t * binnedPulse f (jStar.1 : ℝ) r.1) ^ 2 =
          (robustCenteredProfile K T x r) ^ 2 -
            2 * t * (robustCenteredProfile K T x r * binnedPulse f (jStar.1 : ℝ) r.1) +
            t ^ 2 * (binnedPulse f (jStar.1 : ℝ) r.1) ^ 2 := fun r ↦ by ring
    simp_rw [hsq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexpand aStar, hexpand a]
  have hdiff :
      ((∑ r : Fin K, (robustCenteredProfile K T x r) ^ 2) - 2 * a * S + a ^ 2 * D) -
        ((∑ r : Fin K, (robustCenteredProfile K T x r) ^ 2) - 2 * aStar * S + aStar ^ 2 * D) =
        D * (a - aStar) ^ 2 + 2 * (a - aStar) * (D * aStar - S) := by ring
  suffices hnn : 0 ≤ D * (a - aStar) ^ 2 + 2 * (a - aStar) * (D * aStar - S) by linarith
  have h1 : 0 ≤ D * (a - aStar) ^ 2 := mul_nonneg hden.le (sq_nonneg _)
  have h2 : 0 ≤ 2 * (a - aStar) * (D * aStar - S) := by
    rw [haStar_eq]
    rcases le_or_gt 0 (S / D) with hSD | hSD
    · rw [max_eq_right hSD]
      have h0 : D * (S / D) - S = 0 := by field_simp [hden.ne']; ring
      rw [h0, mul_zero]
    · rw [max_eq_left hSD.le, sub_zero, mul_zero, zero_sub]
      have hS_neg : S < 0 := by
        have := mul_lt_mul_of_pos_left hSD hden
        rw [mul_zero, mul_div_cancel₀ _ hden.ne'] at this
        exact this
      nlinarith
  linarith

end RobustMatchedPilot

end Papers.arxiv_2605_23210

end
