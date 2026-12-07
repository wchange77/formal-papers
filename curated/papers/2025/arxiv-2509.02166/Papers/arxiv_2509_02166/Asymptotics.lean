module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enzhi Zhou, Yue Xiao, Ziyue Liu, Sotiris A.
   Tegos, Panagiotis D. Diamantoulakis, George K. Karagiannidis, "Beamforming Design for
   Pinching Antenna Systems with Multiple Receive Antennas", arXiv:2509.02166 (v1),
   https://arxiv.org/abs/2509.02166. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Basic
public import Papers.arxiv_2509_02166.SystemModel
public import Papers.arxiv_2509_02166.CentralPlacement

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Scheme, Far-Field Asymptotics, and Simulation Parameter Analysis

This module formalizes Section IV ("Numerical Results and Discussions") of
Zhou, Xiao, Liu, Tegos, Diamantoulakis, and Karagiannidis,
"Beamforming Design for Pinching Antenna Systems with Multiple Receive Antennas"
(`arXiv:2509.02166v1`), under standard Lean axioms.

## Main declarations

* `virtualUserCenter`, `virtualBenchmarkPositions`, `virtualBenchmarkPositions_center`,
  `virtualBenchmarkPositions_feasible`, `virtualBenchmarkPositions_guided_feasible`,
  `virtualBenchmarkPositions_guided_phase_diff`: the virtual-user single-antenna benchmark
  scheme placing the central pinching antenna at `x̃_c = (x̃_0 + x̃_{M-1}) / 2` and stepping
  outward with uniform spacing (in particular, the guided-wavelength `2π`-phase step `λ_g`
  when `0 < n_eff ≤ 2`), together with feasibility and adjacent phase-difference formulas.
* `tendsto_channelNormSq_atTop`, `physicalReceivedSnr_le_coherent_bound`,
  `tendsto_physicalReceivedSnr_atTop`, `tendsto_achievableRate_atTop`: uniform far-field
  `O(1 / d²)` decay of channel norm squared, physical received SNR, and achievable rate as
  user distance `d → ∞` for arbitrary pinching antenna placement families `x d`.
* `coherentAlignedGain`, `channelNormSq_le_coherentAlignedGain`,
  `channelNormSq_eq_coherentAlignedGain_iff`, `coherentAlignedGain_strictAntiOn`,
  `achievableRate_coherentAlignedGain_strictAntiOn`: coherent phase-aligned channel gain,
  achievability if and only if per-antenna channel phases coincide modulo `2π`, and strict
  monotonic decrease in user distance `d > 0`.
* `simArrayTwoWide`, `simArrayTwoNarrow`, `simArrayFour`, `simArrayTwoCaption`: concrete
  receive-antenna arrays evaluated in the numerical simulations, together with proofs of
  symmetry around `x = 10`, monotonicity, the small-span concavity condition
  `x̃_{M-1} - x̃_0 < d / √3` for `d ≥ 4` (including `d = 4` and `d ∈ [4, 10]`), and unique
  global optimality of the central pinching antenna position `x = 10`.

## Source correspondence

* Virtual-user single-antenna benchmark placement: Section IV (`virtualUserCenter`,
  `virtualBenchmarkPositions`, `virtualBenchmarkPositions_center`,
  `virtualBenchmarkPositions_feasible`, `virtualBenchmarkPositions_guided_feasible`,
  `virtualBenchmarkPositions_guided_phase_diff`).
* Far-field asymptotic decay (`d → ∞`) and distance monotonicity of phase-aligned gain:
  Section IV (`tendsto_channelNormSq_atTop`, `tendsto_physicalReceivedSnr_atTop`,
  `tendsto_achievableRate_atTop`, `coherentAlignedGain`, `channelNormSq_le_coherentAlignedGain`,
  `channelNormSq_eq_coherentAlignedGain_iff`, `coherentAlignedGain_strictAntiOn`).
* Simulation receive-antenna configurations: Section IV (`simArrayTwoWide`,
  `simArrayTwoNarrow`, `simArrayFour`, `simArrayTwoCaption` and their optimality theorems).
-/

@[expose] public section

namespace Papers.arxiv_2509_02166

open scoped BigOperators Topology

/-! ### Virtual-User Single-Antenna Benchmark Scheme -/

/-- Geometric center `x̃_c = (x̃_0 + x̃_{M-1}) / 2` of a nonempty receive-antenna array,
used as the virtual single-antenna user position in the benchmark scheme. -/
noncomputable def virtualUserCenter {M : ℕ} (hM : 0 < M) (xTilde : Fin M → ℝ) : ℝ :=
  (xTilde ⟨0, hM⟩ + xTilde ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) / 2

/-- Definitional unfolding of `virtualUserCenter`. -/
theorem virtualUserCenter_def {M : ℕ} (hM : 0 < M) (xTilde : Fin M → ℝ) :
    virtualUserCenter hM xTilde =
      (xTilde ⟨0, hM⟩ + xTilde ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) / 2 :=
  rfl

/-- For any nonempty symmetric receive-antenna array, the symmetry center coincides with
`virtualUserCenter`. -/
theorem isSymmetricArray_center_eq_virtualUserCenter {M : ℕ} (hM : 0 < M)
    {xTilde : Fin M → ℝ} {xCenter : ℝ} (hSymm : IsSymmetricArray xTilde xCenter) :
    xCenter = virtualUserCenter hM xTilde :=
  isSymmetricArray_center_eq hM hSymm

/-- Uniformly spaced virtual-user benchmark pinching antenna positions placing `centerIndex N`
at `xCenter` and stepping outward with step `step`. -/
noncomputable def virtualBenchmarkPositions (step : ℝ) (N : ℕ) (xCenter : ℝ) : Fin N → ℝ :=
  fun n ↦ xCenter + ((n.1 : ℝ) - (centerIndex N : ℝ)) * step

/-- Definitional evaluation of `virtualBenchmarkPositions` at index `n`. -/
@[simp]
theorem virtualBenchmarkPositions_apply (step : ℝ) (N : ℕ) (xCenter : ℝ) (n : Fin N) :
    virtualBenchmarkPositions step N xCenter n =
      xCenter + ((n.1 : ℝ) - (centerIndex N : ℝ)) * step :=
  rfl

/-- The central pinching antenna index `centerIndex N` is placed at `xCenter`. -/
theorem virtualBenchmarkPositions_center (step : ℝ) {N : ℕ} (hN : 0 < N) (xCenter : ℝ) :
    virtualBenchmarkPositions step N xCenter ⟨centerIndex N, centerIndex_lt hN⟩ = xCenter := by
  simp [virtualBenchmarkPositions]

/-- For an even number of pinching antennas `N = 2 * K` (`0 < K`), the central antenna at
zero-based index `K - 1` (1-based `N / 2`) is placed at `xCenter`. -/
theorem virtualBenchmarkPositions_center_even (step : ℝ) {K : ℕ} (hK : 0 < K) (xCenter : ℝ) :
    virtualBenchmarkPositions step (2 * K) xCenter ⟨K - 1, by omega⟩ = xCenter := by
  simp [virtualBenchmarkPositions, centerIndex_two_mul K hK]

/-- Adjacent pinching antennas in `virtualBenchmarkPositions` are separated by `step`. -/
theorem virtualBenchmarkPositions_step (step : ℝ) {N : ℕ} (xCenter : ℝ) (i : ℕ)
    (hi : i + 1 < N) :
    virtualBenchmarkPositions step N xCenter ⟨i + 1, hi⟩ -
      virtualBenchmarkPositions step N xCenter ⟨i, Nat.lt_of_succ_lt hi⟩ = step := by
  simp only [virtualBenchmarkPositions, Nat.cast_add, Nat.cast_one]
  ring

/-- Whenever `lam / 2 ≤ step`, `virtualBenchmarkPositions` satisfies the half-wavelength
minimum inter-antenna spacing constraint. -/
theorem virtualBenchmarkPositions_spacing {lam step : ℝ} (hstep : lam / 2 ≤ step) (N : ℕ)
    (xCenter : ℝ) (i : ℕ) (hi : i + 1 < N) :
    lam / 2 ≤ virtualBenchmarkPositions step N xCenter ⟨i + 1, hi⟩ -
      virtualBenchmarkPositions step N xCenter ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  rw [virtualBenchmarkPositions_step]
  exact hstep

/-- For `0 ≤ step`, `virtualBenchmarkPositions step N xCenter` is monotone non-decreasing. -/
theorem virtualBenchmarkPositions_monotone {step : ℝ} (hstep : 0 ≤ step) (N : ℕ) (xCenter : ℝ) :
    Monotone (virtualBenchmarkPositions step N xCenter) := by
  intro i j hij
  simp only [virtualBenchmarkPositions]
  have hij' : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr hij
  have hmul : ((i.1 : ℝ) - (centerIndex N : ℝ)) * step ≤
      ((j.1 : ℝ) - (centerIndex N : ℝ)) * step :=
    mul_le_mul_of_nonneg_right (by linarith) hstep
  linarith

/-- Feasibility of `virtualBenchmarkPositions step N xCenter` under `lam / 2 ≤ step` (with
`0 ≤ lam`) and waveguide endpoint bounds accommodating the left and right spans from
`xCenter`. -/
theorem virtualBenchmarkPositions_feasible {lam step xf xe : ℝ} (hlam : 0 ≤ lam)
    (hstep : lam / 2 ≤ step) (N : ℕ) (xCenter : ℝ)
    (hleft : xf ≤ xCenter - (centerIndex N : ℝ) * step)
    (hright : xCenter + ((N - 1 - centerIndex N : ℕ) : ℝ) * step ≤ xe) :
    IsFeasiblePlacement lam xf xe (virtualBenchmarkPositions step N xCenter) := by
  have hstep_nonneg : 0 ≤ step := by linarith
  refine ⟨fun i hi ↦ virtualBenchmarkPositions_spacing hstep N xCenter i hi, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Fin.elim0 n
  · have hc_lt : centerIndex N < N := centerIndex_lt hN
    have hsplit : (N - 1 - centerIndex N) + centerIndex N = N - 1 := by omega
    have hn_le : (n.1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_sub_one_of_lt n.2)
    have hcast : ((N - 1 - centerIndex N : ℕ) : ℝ) + (centerIndex N : ℝ) = ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast hsplit
    have hlow_mul : -(centerIndex N : ℝ) * step ≤ ((n.1 : ℝ) - (centerIndex N : ℝ)) * step :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n.1]) hstep_nonneg
    have hhigh_mul : ((n.1 : ℝ) - (centerIndex N : ℝ)) * step ≤
        ((N - 1 - centerIndex N : ℕ) : ℝ) * step :=
      mul_le_mul_of_nonneg_right (by linarith) hstep_nonneg
    simp only [virtualBenchmarkPositions]
    exact ⟨by linarith, by linarith⟩

/-- When `0 < c`, `0 < fc`, and `0 < neff ≤ 2`, the guided wavelength `λ_g = λ / n_eff` is at
least the half-wavelength spacing threshold `λ / 2`. -/
theorem half_freeSpaceWavelength_le_guidedWavelength {c fc neff : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hneff_pos : 0 < neff) (hneff_le : neff ≤ 2) :
    freeSpaceWavelength c fc / 2 ≤ guidedWavelength c fc neff := by
  change freeSpaceWavelength c fc / 2 ≤ freeSpaceWavelength c fc / neff
  exact div_le_div_of_nonneg_left (freeSpaceWavelength_pos hc hfc).le hneff_pos hneff_le

/-- Feasibility of the guided-wavelength `2π`-phase-stepped benchmark placement when
`0 < neff ≤ 2` and the waveguide interval `[xf, xe]` covers the array span. -/
theorem virtualBenchmarkPositions_guided_feasible {c fc neff xf xe : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hneff_pos : 0 < neff) (hneff_le : neff ≤ 2)
    (N : ℕ) (xCenter : ℝ)
    (hleft : xf ≤ xCenter - (centerIndex N : ℝ) * guidedWavelength c fc neff)
    (hright : xCenter + ((N - 1 - centerIndex N : ℕ) : ℝ) * guidedWavelength c fc neff ≤ xe) :
    IsFeasiblePlacement (freeSpaceWavelength c fc) xf xe
      (virtualBenchmarkPositions (guidedWavelength c fc neff) N xCenter) :=
  virtualBenchmarkPositions_feasible (freeSpaceWavelength_pos hc hfc).le
    (half_freeSpaceWavelength_le_guidedWavelength hc hfc hneff_pos hneff_le)
    N xCenter hleft hright

/-- Exact channel phase difference between adjacent pinching antennas in the guided-wavelength
benchmark placement: the waveguide propagation phase advances by `2π`, leaving only the
free-space path-length phase difference. -/
theorem virtualBenchmarkPositions_guided_phase_diff {c fc neff d xf : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hneff : 0 < neff) {N : ℕ} (xCenter xTilde : ℝ)
    (i : ℕ) (hi : i + 1 < N) :
    channelPhaseDelay c fc neff d xf
        (virtualBenchmarkPositions (guidedWavelength c fc neff) N xCenter ⟨i + 1, hi⟩) xTilde -
      channelPhaseDelay c fc neff d xf
        (virtualBenchmarkPositions (guidedWavelength c fc neff) N xCenter ⟨i, Nat.lt_of_succ_lt hi⟩)
        xTilde =
      (2 * Real.pi / freeSpaceWavelength c fc) *
        (Real.sqrt ((xTilde -
            virtualBenchmarkPositions (guidedWavelength c fc neff) N xCenter ⟨i + 1, hi⟩) ^ 2 +
            d ^ 2) -
          Real.sqrt ((xTilde -
            virtualBenchmarkPositions (guidedWavelength c fc neff) N xCenter
              ⟨i, Nat.lt_of_succ_lt hi⟩) ^ 2 + d ^ 2)) + 2 * Real.pi := by
  have hlamg : guidedWavelength c fc neff ≠ 0 := (guidedWavelength_pos hc hfc hneff).ne'
  have hstep := virtualBenchmarkPositions_step (guidedWavelength c fc neff) xCenter i hi
  rw [channelPhaseDelay_eq_sqrt, channelPhaseDelay_eq_sqrt]
  have hwg : (2 * Real.pi / guidedWavelength c fc neff) *
      (virtualBenchmarkPositions (guidedWavelength c fc neff) N xCenter ⟨i + 1, hi⟩ - xf) -
      (2 * Real.pi / guidedWavelength c fc neff) *
      (virtualBenchmarkPositions (guidedWavelength c fc neff) N xCenter
        ⟨i, Nat.lt_of_succ_lt hi⟩ - xf) = 2 * Real.pi := by
    rw [← mul_sub, sub_sub_sub_cancel_right, hstep, div_mul_cancel₀ _ hlamg]
  linarith

/-! ### Far-Field Asymptotic Decay as `d → ∞` -/

private lemma tendsto_const_div_sq_atTop (C : ℝ) :
    Filter.Tendsto (fun d : ℝ ↦ C / d ^ 2) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun d : ℝ ↦ d⁻¹ ^ 2) Filter.atTop (nhds 0) := by
    simpa only [zero_pow two_ne_zero] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2)
  have hmul : Filter.Tendsto (fun d : ℝ ↦ C * d⁻¹ ^ 2) Filter.atTop (nhds 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ C * x) 0 := (continuous_const_mul C).continuousAt
    simpa only [mul_zero, Function.comp_def] using hcont.tendsto.comp hinv
  refine hmul.congr fun d ↦ ?_
  rw [div_eq_mul_inv, inv_pow]

/-- Uniform far-field decay of `channelNormSq`: for any family of pinching antenna placements
`x d`, `‖h(d)‖² → 0` as `d → ∞`. -/
theorem tendsto_channelNormSq_atTop {N M : ℕ} {c fc : ℝ} (hc : 0 < c) (hfc : 0 < fc)
    (neff xf : ℝ) (x : ℝ → Fin N → ℝ) (xTilde : Fin M → ℝ) :
    Filter.Tendsto (fun d ↦ channelNormSq c fc neff d xf (x d) xTilde)
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_sq_atTop ((M : ℝ) * (N : ℝ) ^ 2 * pathLossConst c fc))
    (Filter.Eventually.of_forall fun d ↦ channelNormSq_nonneg c fc neff d xf (x d) xTilde)
    ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with d hd
  exact channelNormSq_le_coherent_bound hc hfc hd neff xf (x d) xTilde

/-- Linear-in-`N` coherent upper bound on `physicalReceivedSnr` for `0 < N`. -/
theorem physicalReceivedSnr_le_coherent_bound {N M : ℕ} {c fc d P σSq : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d) (hN : 0 < N) (hP : 0 ≤ P) (hσ : 0 < σSq)
    (neff xf : ℝ) (x : Fin N → ℝ) (xTilde : Fin M → ℝ) :
    physicalReceivedSnr P σSq N (channelNormSq c fc neff d xf x xTilde) ≤
      (M : ℝ) * (N : ℝ) * pathLossConst c fc * transmitSnr P σSq / d ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsnr_nonneg : 0 ≤ transmitSnr P σSq := by
    change 0 ≤ P / σSq
    exact div_nonneg hP hσ.le
  have hbound := channelNormSq_le_coherent_bound hc hfc hd neff xf x xTilde
  change (channelNormSq c fc neff d xf x xTilde / N) * transmitSnr P σSq ≤ _
  calc
    (channelNormSq c fc neff d xf x xTilde / N) * transmitSnr P σSq
      ≤ (((M : ℝ) * (N : ℝ) ^ 2 * pathLossConst c fc / d ^ 2) / N) * transmitSnr P σSq := by
          gcongr
    _ = (M : ℝ) * (N : ℝ) * pathLossConst c fc * transmitSnr P σSq / d ^ 2 := by
          field_simp [hN_pos.ne']

/-- Uniform far-field decay of `physicalReceivedSnr` as `d → ∞` for positive `N` and `σSq`, and
any placement family `x d`. -/
theorem tendsto_physicalReceivedSnr_atTop {N M : ℕ} {c fc σSq : ℝ} (hc : 0 < c) (hfc : 0 < fc)
    (hN : 0 < N) (hσ : 0 < σSq) (neff xf P : ℝ) (x : ℝ → Fin N → ℝ) (xTilde : Fin M → ℝ) :
    Filter.Tendsto
      (fun d ↦ physicalReceivedSnr P σSq N (channelNormSq c fc neff d xf (x d) xTilde))
      Filter.atTop (nhds 0) := by
  have hden_pos : 0 < (N : ℝ) * σSq := mul_pos (Nat.cast_pos.mpr hN) hσ
  have hnum : Filter.Tendsto
      (fun d ↦ channelNormSq c fc neff d xf (x d) xTilde * P) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_channelNormSq_atTop hc hfc neff xf x xTilde).mul_const P
  have hdiv : Filter.Tendsto
      (fun d ↦ (channelNormSq c fc neff d xf (x d) xTilde * P) / ((N : ℝ) * σSq))
      Filter.atTop (nhds 0) := by
    simpa only [Pi.div_def, zero_div] using hnum.div tendsto_const_nhds hden_pos.ne'
  refine hdiv.congr fun d ↦ ?_
  rw [physicalReceivedSnr_def, transmitSnr_def]
  ring

/-- Uniform far-field decay of `achievableRate` under `physicalReceivedSnr` as `d → ∞` for
positive `N` and `σSq`, and any placement family `x d`. -/
theorem tendsto_achievableRate_atTop {N M : ℕ} {c fc σSq : ℝ} (hc : 0 < c) (hfc : 0 < fc)
    (hN : 0 < N) (hσ : 0 < σSq) (neff xf P : ℝ) (x : ℝ → Fin N → ℝ) (xTilde : Fin M → ℝ) :
    Filter.Tendsto
      (fun d ↦ achievableRate
        (physicalReceivedSnr P σSq N (channelNormSq c fc neff d xf (x d) xTilde)))
      Filter.atTop (nhds 0) := by
  have h0 : achievableRate 0 = 0 := by
    change Real.logb 2 (1 + 0) = 0; simp
  have hlog : ContinuousAt Real.log (1 + 0) := Real.continuousAt_log (by norm_num)
  have hcont : ContinuousAt achievableRate 0 := by
    change ContinuousAt (fun γ : ℝ ↦ Real.log (1 + γ) / Real.log 2) 0
    exact (hlog.comp (continuous_const.add continuous_id).continuousAt).div_const (Real.log 2)
  rw [← h0]
  exact hcont.tendsto.comp (tendsto_physicalReceivedSnr_atTop hc hfc hN hσ neff xf P x xTilde)

/-! ### Coherent Channel Gain Monotonicity in Distance `d > 0` -/

/-- Coherent phase-aligned channel gain `∑_m (∑_n √η / ‖φ_n - u_m(d)‖)²` attained when all `N`
pinching-antenna signals superpose in phase at each receive antenna `m`. -/
noncomputable def coherentAlignedGain {N M : ℕ} (c fc d : ℝ) (x : Fin N → ℝ)
    (xTilde : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M,
    (∑ n : Fin N,
      Real.sqrt (pathLossConst c fc) / dist (paPoint (x n)) (uePoint (xTilde m) d)) ^ 2

/-- Definitional unfolding of `coherentAlignedGain`. -/
theorem coherentAlignedGain_def {N M : ℕ} (c fc d : ℝ) (x : Fin N → ℝ)
    (xTilde : Fin M → ℝ) :
    coherentAlignedGain c fc d x xTilde =
      ∑ m : Fin M,
        (∑ n : Fin N,
          Real.sqrt (pathLossConst c fc) / dist (paPoint (x n)) (uePoint (xTilde m) d)) ^ 2 :=
  rfl

/-- Nonnegativity of `coherentAlignedGain`. -/
theorem coherentAlignedGain_nonneg {N M : ℕ} (c fc d : ℝ) (x : Fin N → ℝ)
    (xTilde : Fin M → ℝ) :
    0 ≤ coherentAlignedGain c fc d x xTilde :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The actual channel norm squared `channelNormSq` is always bounded above by the coherent
phase-aligned gain `coherentAlignedGain`. -/
theorem channelNormSq_le_coherentAlignedGain {N M : ℕ} (c fc neff d xf : ℝ)
    (x : Fin N → ℝ) (xTilde : Fin M → ℝ) :
    channelNormSq c fc neff d xf x xTilde ≤ coherentAlignedGain c fc d x xTilde := by
  have hterm : ∀ m : Fin M, ‖aggregatedChannel c fc neff d xf x xTilde m‖ ^ 2 ≤
      (∑ n : Fin N,
        Real.sqrt (pathLossConst c fc) / dist (paPoint (x n)) (uePoint (xTilde m) d)) ^ 2 := by
    intro m
    have hnorm : ‖aggregatedChannel c fc neff d xf x xTilde m‖ ≤
        ∑ n : Fin N, ‖channelCoeff c fc neff d xf (x n) (xTilde m)‖ :=
      norm_sum_le Finset.univ (fun n ↦ channelCoeff c fc neff d xf (x n) (xTilde m))
    simp_rw [norm_channelCoeff] at hnorm
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  exact Finset.sum_le_sum fun m _ ↦ hterm m

/-- Equality `channelNormSq = coherentAlignedGain` holds whenever all channel phase delays
`channelPhaseDelay c fc neff d xf (x n) (xTilde m)` coincide modulo `2π` for each `m`. -/
theorem channelNormSq_eq_coherentAlignedGain {N M : ℕ} (c fc neff d xf : ℝ)
    (x : Fin N → ℝ) (xTilde : Fin M → ℝ)
    (hphase : ∀ m : Fin M, ∃ θ₀ : ℝ, ∀ n : Fin N, ∃ k : ℤ,
      channelPhaseDelay c fc neff d xf (x n) (xTilde m) = θ₀ + (k : ℝ) * (2 * Real.pi)) :
    channelNormSq c fc neff d xf x xTilde = coherentAlignedGain c fc d x xTilde := by
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  obtain ⟨θ₀, hm⟩ := hphase m
  let a : Fin N → ℝ := fun n ↦
    Real.sqrt (pathLossConst c fc) / dist (paPoint (x n)) (uePoint (xTilde m) d)
  have hcoeff : ∀ n : Fin N, channelCoeff c fc neff d xf (x n) (xTilde m) =
      ((a n : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ₀ : ℂ)) := by
    intro n
    obtain ⟨k, hk⟩ := hm n
    change ((a n : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (channelPhaseDelay c fc neff d xf (x n) (xTilde m) : ℂ)) =
      ((a n : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ₀ : ℂ))
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨-k, ?_⟩
    rw [hk]; push_cast; ring
  have hagg : aggregatedChannel c fc neff d xf x xTilde m =
      ((∑ n : Fin N, a n : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ₀ : ℂ)) := by
    change ∑ n : Fin N, channelCoeff c fc neff d xf (x n) (xTilde m) = _
    simp_rw [hcoeff, ← Finset.sum_mul, Complex.ofReal_sum]
  have hexp_norm : ‖Complex.exp (-Complex.I * (θ₀ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [hagg, norm_mul, hexp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ div_nonneg (Real.sqrt_nonneg _) dist_nonneg)]

private lemma exp_neg_I_mul_eq_of_norm_sum_eq {N : ℕ} (hN : 0 < N) {a θ : Fin N → ℝ}
    (ha : ∀ n : Fin N, 0 < a n)
    (heq : ‖∑ n : Fin N, ((a n : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ n : ℂ))‖ =
      ∑ n : Fin N, a n) :
    ∃ θ₀ : ℝ, ∀ n : Fin N, ∃ k : ℤ, θ n = θ₀ + (k : ℝ) * (2 * Real.pi) := by
  let u : Fin N → ℂ := fun n ↦ Complex.exp (-Complex.I * (θ n : ℂ))
  let z : ℂ := ∑ n : Fin N, ((a n : ℝ) : ℂ) * u n
  have hu_norm : ∀ n : Fin N, ‖u n‖ = 1 := fun n ↦ by simp [u, Complex.norm_exp]
  have hz_pos : 0 < ‖z‖ := by
    rw [heq]; exact Finset.sum_pos (fun n _ ↦ ha n) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let v : ℂ := z / (‖z‖ : ℂ)
  have hv_norm : ‖v‖ = 1 := by simp [v, Complex.norm_real, div_self hz_pos.ne']
  have hvz : star v * z = ((∑ n : Fin N, a n : ℝ) : ℂ) := by
    have hz_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
    have hconj : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    calc
      star v * z = (star z * z) / (‖z‖ : ℂ) := by simp [v, star_div₀]; ring
      _ = ((‖z‖ ^ 2 : ℝ) : ℂ) / (‖z‖ : ℂ) := by rw [hconj]
      _ = (‖z‖ : ℂ) := by push_cast; field_simp [hz_ne]
      _ = ((∑ n : Fin N, a n : ℝ) : ℂ) := by rw [heq]
  have hre_sum : ∑ n : Fin N, a n * (star v * u n).re = ∑ n : Fin N, a n := by
    have h1 : (star v * z).re = ∑ n : Fin N, a n := by rw [hvz]; simp
    rw [Finset.mul_sum, Complex.re_sum] at h1
    refine Eq.trans (Finset.sum_congr rfl fun n _ ↦ ?_) h1
    simp [Complex.mul_re]; ring
  have hre_le : ∀ n ∈ (Finset.univ : Finset (Fin N)), a n * (star v * u n).re ≤ a n * 1 := by
    intro n _
    have hre1 : (star v * u n).re ≤ 1 := by
      calc
        (star v * u n).re ≤ ‖star v * u n‖ := Complex.re_le_norm _
        _ = ‖star v‖ * ‖u n‖ := norm_mul _ _
        _ = 1 := by rw [norm_star, hv_norm, hu_norm, mul_one]
    exact mul_le_mul_of_nonneg_left hre1 (ha n).le
  have hre_eq : ∀ n : Fin N, (star v * u n).re = 1 := fun n ↦
    mul_left_cancel₀ (ha n).ne'
      ((Finset.sum_eq_sum_iff_of_le hre_le).mp
        (by simpa only [mul_one] using hre_sum) n (Finset.mem_univ n))
  have hu_eq_v : ∀ n : Fin N, u n = v := by
    intro n
    have hnsq : Complex.normSq (star v * u n) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, norm_star, hv_norm, hu_norm]; norm_num
    rw [Complex.normSq_apply, hre_eq n] at hnsq
    have him : (star v * u n).im = 0 := by nlinarith
    have hstar : star v * u n = 1 := Complex.ext (hre_eq n) (by simpa using him)
    have hvv : v * star v = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv_norm]; norm_num
    calc
      u n = (v * star v) * u n := by rw [hvv, one_mul]
      _ = v * (star v * u n) := by ring
      _ = v := by rw [hstar, mul_one]
  let n₀ : Fin N := ⟨0, hN⟩
  refine ⟨θ n₀, fun n ↦ ?_⟩
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp ((hu_eq_v n).trans (hu_eq_v n₀).symm)
  refine ⟨-k, ?_⟩
  have him : -(θ n) = -(θ n₀) + (k : ℝ) * (2 * Real.pi) := by simpa using congrArg Complex.im hk
  push_cast
  linarith

/-- For positive physical parameters `c, fc, d > 0`, `channelNormSq = coherentAlignedGain` holds
if and only if all channel phase delays `channelPhaseDelay c fc neff d xf (x n) (xTilde m)`
coincide modulo `2π` for each receive antenna `m`. -/
theorem channelNormSq_eq_coherentAlignedGain_iff {N M : ℕ} {c fc d : ℝ}
    (hc : 0 < c) (hfc : 0 < fc) (hd : 0 < d) (neff xf : ℝ)
    (x : Fin N → ℝ) (xTilde : Fin M → ℝ) :
    channelNormSq c fc neff d xf x xTilde = coherentAlignedGain c fc d x xTilde ↔
      ∀ m : Fin M, ∃ θ₀ : ℝ, ∀ n : Fin N, ∃ k : ℤ,
        channelPhaseDelay c fc neff d xf (x n) (xTilde m) = θ₀ + (k : ℝ) * (2 * Real.pi) := by
  refine ⟨fun heq m ↦ ?_, channelNormSq_eq_coherentAlignedGain c fc neff d xf x xTilde⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, fun n ↦ Fin.elim0 n⟩
  · have hterm_le : ∀ m' ∈ (Finset.univ : Finset (Fin M)),
        ‖aggregatedChannel c fc neff d xf x xTilde m'‖ ^ 2 ≤
          (∑ n : Fin N,
            Real.sqrt (pathLossConst c fc) / dist (paPoint (x n)) (uePoint (xTilde m') d)) ^ 2 := by
      intro m' _
      have hnorm : ‖aggregatedChannel c fc neff d xf x xTilde m'‖ ≤
          ∑ n : Fin N, ‖channelCoeff c fc neff d xf (x n) (xTilde m')‖ :=
        norm_sum_le Finset.univ (fun n ↦ channelCoeff c fc neff d xf (x n) (xTilde m'))
      simp_rw [norm_channelCoeff] at hnorm
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hterm_eq : ‖aggregatedChannel c fc neff d xf x xTilde m‖ ^ 2 =
        (∑ n : Fin N,
          Real.sqrt (pathLossConst c fc) / dist (paPoint (x n)) (uePoint (xTilde m) d)) ^ 2 :=
      (Finset.sum_eq_sum_iff_of_le hterm_le).mp heq m (Finset.mem_univ m)
    have ha_pos : ∀ n : Fin N,
        0 < Real.sqrt (pathLossConst c fc) / dist (paPoint (x n)) (uePoint (xTilde m) d) :=
      fun n ↦ div_pos (Real.sqrt_pos.mpr (pathLossConst_pos hc hfc))
        (dist_paPoint_uePoint_pos hd (x n) (xTilde m))
    have hsum_pos : 0 < ∑ n : Fin N,
        Real.sqrt (pathLossConst c fc) / dist (paPoint (x n)) (uePoint (xTilde m) d) :=
      Finset.sum_pos (fun n _ ↦ ha_pos n) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have hnorm_eq : ‖aggregatedChannel c fc neff d xf x xTilde m‖ =
        ∑ n : Fin N,
          Real.sqrt (pathLossConst c fc) / dist (paPoint (x n)) (uePoint (xTilde m) d) := by
      nlinarith [norm_nonneg (aggregatedChannel c fc neff d xf x xTilde m)]
    exact exp_neg_I_mul_eq_of_norm_sum_eq hN ha_pos hnorm_eq

/-- Strict monotonic decrease of `coherentAlignedGain` with respect to user distance `d > 0`,
reflecting free-space path-loss dominance when phases are aligned. -/
theorem coherentAlignedGain_strictAntiOn {N M : ℕ} (hM : 0 < M) (hN : 0 < N)
    {c fc : ℝ} (hc : 0 < c) (hfc : 0 < fc) (x : Fin N → ℝ) (xTilde : Fin M → ℝ) :
    StrictAntiOn (fun d ↦ coherentAlignedGain c fc d x xTilde) (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hd12
  rw [Set.mem_Ioi] at hd₁ hd₂
  have hη : 0 < Real.sqrt (pathLossConst c fc) := Real.sqrt_pos.mpr (pathLossConst_pos hc hfc)
  have hneN : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hneM : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  refine Finset.sum_lt_sum_of_nonempty hneM fun m _ ↦ ?_
  have hsum_lt :
      ∑ n : Fin N, Real.sqrt (pathLossConst c fc) / dist (paPoint (x n)) (uePoint (xTilde m) d₂) <
        ∑ n : Fin N,
          Real.sqrt (pathLossConst c fc) / dist (paPoint (x n)) (uePoint (xTilde m) d₁) := by
    refine Finset.sum_lt_sum_of_nonempty hneN fun n _ ↦ ?_
    have hdist₁ : 0 < dist (paPoint (x n)) (uePoint (xTilde m) d₁) :=
      dist_paPoint_uePoint_pos hd₁ (x n) (xTilde m)
    have hdist_lt : dist (paPoint (x n)) (uePoint (xTilde m) d₁) <
        dist (paPoint (x n)) (uePoint (xTilde m) d₂) := by
      rw [dist_paPoint_uePoint, dist_paPoint_uePoint]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      have hd_sq : d₁ ^ 2 < d₂ ^ 2 := pow_lt_pow_left₀ hd12 hd₁.le (by decide)
      linarith
    exact div_lt_div_of_pos_left hη hdist₁ hdist_lt
  have hsum₂_nonneg : 0 ≤ ∑ n : Fin N,
      Real.sqrt (pathLossConst c fc) / dist (paPoint (x n)) (uePoint (xTilde m) d₂) :=
    Finset.sum_nonneg fun n _ ↦ div_nonneg hη.le dist_nonneg
  exact pow_lt_pow_left₀ hsum_lt hsum₂_nonneg (by decide)

/-- Under positive physical parameters, the achievable rate evaluated at the phase-aligned
coherent gain `coherentAlignedGain` decreases strictly with user distance `d > 0`. -/
theorem achievableRate_coherentAlignedGain_strictAntiOn {N M : ℕ} (hM : 0 < M) (hN : 0 < N)
    {c fc P σSq : ℝ} (hc : 0 < c) (hfc : 0 < fc) (hP : 0 < P) (hσ : 0 < σSq)
    (x : Fin N → ℝ) (xTilde : Fin M → ℝ) :
    StrictAntiOn
      (fun d ↦ achievableRate (physicalReceivedSnr P σSq N (coherentAlignedGain c fc d x xTilde)))
      (Set.Ioi 0) :=
  (achievableRate_physicalReceivedSnr_strictMonoOn hP hσ hN).comp_strictAntiOn
    (coherentAlignedGain_strictAntiOn hM hN hc hfc x xTilde)
    fun d _ ↦ coherentAlignedGain_nonneg c fc d x xTilde

/-! ### Concrete Simulation Parameter Instantiations -/

/-- Wide two-antenna user array `![9.7, 10.3]` (`Δ_u = 0.6 m`). -/
noncomputable def simArrayTwoWide : Fin 2 → ℝ := ![9.7, 10.3]

/-- Narrow two-antenna user array `![9.9, 10.1]` (`Δ_u = 0.2 m`). -/
noncomputable def simArrayTwoNarrow : Fin 2 → ℝ := ![9.9, 10.1]

/-- Four-antenna user array `![9.7, 9.9, 10.1, 10.3]` (`M = 4, Δ_u = 0.6 m`). -/
noncomputable def simArrayFour : Fin 4 → ℝ := ![9.7, 9.9, 10.1, 10.3]

/-- Two-antenna user array `![9.8, 10.2]` (`Δ_u = 0.4 m`). -/
noncomputable def simArrayTwoCaption : Fin 2 → ℝ := ![9.8, 10.2]

private lemma span_lt_div_sqrt_three_of_le_of_ge {w d : ℝ} (hw : w ≤ 0.6) (hd : 4 ≤ d) :
    w < d / Real.sqrt 3 := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hd_pos : 0 < d := by linarith
  rw [lt_div_iff₀ hsqrt]
  have h1 : w * Real.sqrt 3 ≤ 0.6 * Real.sqrt 3 := mul_le_mul_of_nonneg_right hw hsqrt.le
  have h2 : (0.6 * Real.sqrt 3) ^ 2 < d ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; nlinarith
  exact h1.trans_lt (lt_of_pow_lt_pow_left₀ 2 hd_pos.le h2)

private theorem isMaxOn_pathLossObjective_of_isSymmetricArray_of_monotone {M : ℕ} (hM : 0 < M)
    {d : ℝ} (hd : 0 < d) {xTilde : Fin M → ℝ} {xCenter : ℝ}
    (hMono : Monotone xTilde)
    (hWidth : xTilde ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ - xTilde ⟨0, hM⟩ < d / Real.sqrt 3)
    (hSymm : IsSymmetricArray xTilde xCenter) :
    IsMaxOn (pathLossObjective d xTilde) Set.univ xCenter ∧
      ∀ x, IsMaxOn (pathLossObjective d xTilde) Set.univ x → x = xCenter := by
  have hc : xCenter = virtualUserCenter hM xTilde := isSymmetricArray_center_eq hM hSymm
  rw [hc] at hSymm ⊢
  exact isMaxOn_pathLossObjective_center_of_monotone hM hd hMono hWidth hSymm

/-- Symmetry of `simArrayTwoWide` around `x = 10`. -/
theorem isSymmetricArray_simArrayTwoWide : IsSymmetricArray simArrayTwoWide 10 := by
  intro m; fin_cases m <;> norm_num [simArrayTwoWide, Fin.rev]
/-- Monotonicity of `simArrayTwoWide`. -/
theorem monotone_simArrayTwoWide : Monotone simArrayTwoWide := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [simArrayTwoWide]; norm_num
/-- Small-span concavity bound for `simArrayTwoWide` when `d ≥ 4`. -/
theorem simArrayTwoWide_span_lt {d : ℝ} (hd : 4 ≤ d) :
    simArrayTwoWide ⟨1, by decide⟩ - simArrayTwoWide ⟨0, by decide⟩ < d / Real.sqrt 3 :=
  span_lt_div_sqrt_three_of_le_of_ge (by norm_num [simArrayTwoWide]) hd
/-- Unique global optimality of `x = 10` for `simArrayTwoWide` when `d ≥ 4`. -/
theorem isMaxOn_pathLossObjective_simArrayTwoWide {d : ℝ} (hd : 4 ≤ d) :
    IsMaxOn (pathLossObjective d simArrayTwoWide) Set.univ 10 ∧
      ∀ x, IsMaxOn (pathLossObjective d simArrayTwoWide) Set.univ x → x = 10 :=
  isMaxOn_pathLossObjective_of_isSymmetricArray_of_monotone (by decide : 0 < 2) (by linarith)
    monotone_simArrayTwoWide (simArrayTwoWide_span_lt hd) isSymmetricArray_simArrayTwoWide
/-- Unique global optimality of `x = 10` for `simArrayTwoWide` at `d = 4`. -/
theorem isMaxOn_pathLossObjective_simArrayTwoWide_four :
    IsMaxOn (pathLossObjective 4 simArrayTwoWide) Set.univ 10 ∧
      ∀ x, IsMaxOn (pathLossObjective 4 simArrayTwoWide) Set.univ x → x = 10 :=
  isMaxOn_pathLossObjective_simArrayTwoWide le_rfl

/-- Symmetry of `simArrayTwoNarrow` around `x = 10`. -/
theorem isSymmetricArray_simArrayTwoNarrow : IsSymmetricArray simArrayTwoNarrow 10 := by
  intro m; fin_cases m <;> norm_num [simArrayTwoNarrow, Fin.rev]
/-- Monotonicity of `simArrayTwoNarrow`. -/
theorem monotone_simArrayTwoNarrow : Monotone simArrayTwoNarrow := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [simArrayTwoNarrow]; norm_num
/-- Small-span concavity bound for `simArrayTwoNarrow` when `d ≥ 4`. -/
theorem simArrayTwoNarrow_span_lt {d : ℝ} (hd : 4 ≤ d) :
    simArrayTwoNarrow ⟨1, by decide⟩ - simArrayTwoNarrow ⟨0, by decide⟩ < d / Real.sqrt 3 :=
  span_lt_div_sqrt_three_of_le_of_ge (by norm_num [simArrayTwoNarrow]) hd
/-- Unique global optimality of `x = 10` for `simArrayTwoNarrow` when `d ≥ 4`. -/
theorem isMaxOn_pathLossObjective_simArrayTwoNarrow {d : ℝ} (hd : 4 ≤ d) :
    IsMaxOn (pathLossObjective d simArrayTwoNarrow) Set.univ 10 ∧
      ∀ x, IsMaxOn (pathLossObjective d simArrayTwoNarrow) Set.univ x → x = 10 :=
  isMaxOn_pathLossObjective_of_isSymmetricArray_of_monotone (by decide : 0 < 2) (by linarith)
    monotone_simArrayTwoNarrow (simArrayTwoNarrow_span_lt hd) isSymmetricArray_simArrayTwoNarrow
/-- Unique global optimality of `x = 10` for `simArrayTwoNarrow` at `d = 4`. -/
theorem isMaxOn_pathLossObjective_simArrayTwoNarrow_four :
    IsMaxOn (pathLossObjective 4 simArrayTwoNarrow) Set.univ 10 ∧
      ∀ x, IsMaxOn (pathLossObjective 4 simArrayTwoNarrow) Set.univ x → x = 10 :=
  isMaxOn_pathLossObjective_simArrayTwoNarrow le_rfl

/-- Symmetry of `simArrayFour` around `x = 10`. -/
theorem isSymmetricArray_simArrayFour : IsSymmetricArray simArrayFour 10 := by
  intro m; fin_cases m <;> norm_num [simArrayFour, Fin.rev]
/-- Monotonicity of `simArrayFour`. -/
theorem monotone_simArrayFour : Monotone simArrayFour := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [simArrayFour] <;> norm_num
/-- Small-span concavity bound for `simArrayFour` when `d ≥ 4`. -/
theorem simArrayFour_span_lt {d : ℝ} (hd : 4 ≤ d) :
    simArrayFour ⟨3, by decide⟩ - simArrayFour ⟨0, by decide⟩ < d / Real.sqrt 3 :=
  span_lt_div_sqrt_three_of_le_of_ge (by norm_num [simArrayFour]) hd
/-- Unique global optimality of `x = 10` for `simArrayFour` when `d ≥ 4`. -/
theorem isMaxOn_pathLossObjective_simArrayFour {d : ℝ} (hd : 4 ≤ d) :
    IsMaxOn (pathLossObjective d simArrayFour) Set.univ 10 ∧
      ∀ x, IsMaxOn (pathLossObjective d simArrayFour) Set.univ x → x = 10 :=
  isMaxOn_pathLossObjective_of_isSymmetricArray_of_monotone (by decide : 0 < 4) (by linarith)
    monotone_simArrayFour (simArrayFour_span_lt hd) isSymmetricArray_simArrayFour
/-- Unique global optimality of `x = 10` for `simArrayFour` at `d = 4`. -/
theorem isMaxOn_pathLossObjective_simArrayFour_four :
    IsMaxOn (pathLossObjective 4 simArrayFour) Set.univ 10 ∧
      ∀ x, IsMaxOn (pathLossObjective 4 simArrayFour) Set.univ x → x = 10 :=
  isMaxOn_pathLossObjective_simArrayFour le_rfl

/-- Symmetry of `simArrayTwoCaption` around `x = 10`. -/
theorem isSymmetricArray_simArrayTwoCaption : IsSymmetricArray simArrayTwoCaption 10 := by
  intro m; fin_cases m <;> norm_num [simArrayTwoCaption, Fin.rev]
/-- Monotonicity of `simArrayTwoCaption`. -/
theorem monotone_simArrayTwoCaption : Monotone simArrayTwoCaption := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [simArrayTwoCaption]; norm_num
/-- Small-span concavity bound for `simArrayTwoCaption` when `d ≥ 4`. -/
theorem simArrayTwoCaption_span_lt {d : ℝ} (hd : 4 ≤ d) :
    simArrayTwoCaption ⟨1, by decide⟩ - simArrayTwoCaption ⟨0, by decide⟩ < d / Real.sqrt 3 :=
  span_lt_div_sqrt_three_of_le_of_ge (by norm_num [simArrayTwoCaption]) hd
/-- Unique global optimality of `x = 10` for `simArrayTwoCaption` when `d ≥ 4`. -/
theorem isMaxOn_pathLossObjective_simArrayTwoCaption {d : ℝ} (hd : 4 ≤ d) :
    IsMaxOn (pathLossObjective d simArrayTwoCaption) Set.univ 10 ∧
      ∀ x, IsMaxOn (pathLossObjective d simArrayTwoCaption) Set.univ x → x = 10 :=
  isMaxOn_pathLossObjective_of_isSymmetricArray_of_monotone (by decide : 0 < 2) (by linarith)
    monotone_simArrayTwoCaption (simArrayTwoCaption_span_lt hd) isSymmetricArray_simArrayTwoCaption
/-- Unique global optimality of `x = 10` for `simArrayTwoCaption` at `d = 4`. -/
theorem isMaxOn_pathLossObjective_simArrayTwoCaption_four :
    IsMaxOn (pathLossObjective 4 simArrayTwoCaption) Set.univ 10 ∧
      ∀ x, IsMaxOn (pathLossObjective 4 simArrayTwoCaption) Set.univ x → x = 10 :=
  isMaxOn_pathLossObjective_simArrayTwoCaption le_rfl

end Papers.arxiv_2509_02166
