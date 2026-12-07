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

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import Papers.arxiv_2112_10529.HopBLER
public import Papers.arxiv_2112_10529.MultihopSDF

/-!
# High-SNR Asymptotic Analysis, Diversity Order, BLER Loss, and SNR Gap (Section IV & Section V)

This module formalizes Section IV (`\label{Sect:AsymptoticAnalysis}`, lines 349–426) and the
structural antenna/relay properties in Section V (lines 434–470) of Tu and Lee,
*Ultra-Reliable and Low-Latency Short-Packet Communications for Multihop MIMO Relaying*
(`arXiv:2112.10529v1`):

1. **Equal power allocation and path-loss channel gains (Section IV, lines 355–358 &
   Section V, lines 434–438)**: per-node power `P_{k-1} = P_S / (K + 1)`, hop gain factor
   `c_k = E{|h_k^{(i,j)}|^2} / (K + 1)`, hop average SNR `γ̄_k = c_k γ̄`, and the simplified
   path-loss specialization `c_k = (K + 1)^{η - 1}` (`η = 3`).
2. **Asymptotic per-hop and end-to-end BLERs (`\eqref{eq:26}`, `\eqref{eq:28}`)**:
   high-SNR asymptotic formulas `\tilde{\varepsilon}_k^{\infty \mathcal{X}}` and
   `\tilde{\varepsilon}_{\text{e2e}}^{\infty \mathcal{X}}`
   (summed over `k = 1, ..., K + 1`),
   together with rigorous high-SNR ratio convergence theorems as `γ̄ → ∞`.
3. **Proposition 3**:
   - Full diversity order `D_{\mathcal{X}} = N_T N_R` (`\eqref{eq:diversity_order}`),
   - Asymptotic e2e BLER loss ratio `1 / (N_R!)^{N_T}` (`\eqref{eq:BLER_loss}`),
   - Array gain factorization
     `\tilde{\varepsilon}_{\text{e2e}}^{\infty \mathcal{X}} =`
     `(\mathcal{G}_{\mathcal{X}} \bar{\gamma})^{-D_{\mathcal{X}}}`,
   - SNR gap
     `\mathcal{G}_{\text{TAS/MRC}} / \mathcal{G}_{\text{TAS/SC}} = (N_R!)^{1 / N_R}`
     (`\eqref{eq:36}`).
4. **Remark 1 & Section V MIMO configuration comparison (lines 468–469)**:
   strict array-gain advantage of `TAS/MRC` over `TAS/SC` whenever `N_R ≥ 2`, equality at
   `N_R = 1`, symmetry of `TAS/SC` between `(N_T, N_R) = (2, 4)` and `(4, 2)`, and strict
   superiority of `(2, 4)` over `(4, 2)` for `TAS/MRC`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped BigOperators Interval Topology

namespace Papers.arxiv_2112_10529

/-! ### Equal Power Allocation & Simplified Path-Loss Model (Section IV & Section V) -/

/-- Equal transmit power `P_{k-1} = P_S / (K + 1)` allocated to the source and each of the `K`
relays (Section IV, line 355). -/
def equalPowerPerNode (totalPower : ℝ) (K : ℕ) : ℝ :=
  totalPower / ((K + 1 : ℕ) : ℝ)

/-- Hop SNR scaling factor `c_k = E{|h_k^{(i,j)}|^2} / (K + 1)` under equal power allocation
(Section IV, line 357). -/
def hopGainFactor (meanSqGain : ℝ) (K : ℕ) : ℝ :=
  meanSqGain / ((K + 1 : ℕ) : ℝ)

/-- Average branch SNR `γ̄_k = c_k γ̄` at hop `k` (Section IV, line 356). -/
def hopAvgSnr (c_k snrBar : ℝ) : ℝ :=
  c_k * snrBar

/-- Simplified path-loss average channel gain `E{|h_k^{(i,j)}|^2} = d_k^{-η}`
(Section V, line 434). -/
def pathLossMeanGain (dist η : ℝ) : ℝ :=
  dist ^ (-η)

/-- Equal hop distance `d_k = D / (K + 1)` along a line of normalized total distance `D`
(Section V, line 437). -/
def equalHopDistance (totalDist : ℝ) (K : ℕ) : ℝ :=
  totalDist / ((K + 1 : ℕ) : ℝ)

/-- Hop SNR scaling factor `c_k` under equal power allocation and equal hop distances on a
normalized unit-length path (`D = 1`) with path-loss exponent `η` (Section V, lines 434–438). -/
def equalHopGainFactor (K : ℕ) (η : ℝ) : ℝ :=
  hopGainFactor (pathLossMeanGain (equalHopDistance 1 K) η) K

/-- Closed form `c_k = (K + 1)^{η - 1}` for `equalHopGainFactor K η`. -/
theorem equalHopGainFactor_eq (K : ℕ) (η : ℝ) :
    equalHopGainFactor K η = ((K + 1 : ℕ) : ℝ) ^ (η - 1) := by
  unfold equalHopGainFactor hopGainFactor pathLossMeanGain equalHopDistance
  have hK : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K)
  rw [one_div, Real.inv_rpow hK.le, ← Real.rpow_neg hK.le, neg_neg,
    div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hK, sub_eq_add_neg]

/-- For path-loss exponent `η > 1` (such as `η = 3` in Section V, line 435), increasing the
number of relays `K` strictly increases each hop's SNR scaling factor `c_k`
(explaining Section V, lines 452–454). -/
theorem equalHopGainFactor_strictMono {η : ℝ} (hη : 1 < η) :
    StrictMono (fun K : ℕ => equalHopGainFactor K η) := by
  intro K₁ K₂ hK
  dsimp only
  rw [equalHopGainFactor_eq, equalHopGainFactor_eq]
  have h1 : (0 : ℝ) ≤ ((K₁ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlt : ((K₁ + 1 : ℕ) : ℝ) < ((K₂ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_lt_add_right hK 1
  exact Real.rpow_lt_rpow h1 hlt (by linarith)

/-! ### Asymptotic Per-Hop Average BLERs (`\eqref{eq:26}`, `\eqref{eq:28}`) -/

/-- High-SNR asymptotic average BLER `\tilde{\varepsilon}_k^{\infty \text{TAS/MRC}}` at hop `k`
for `TAS/MRC` (`\eqref{eq:26}`). -/
def asympHopBlerTasMRC (NT NR : ℕ) (β rate γBar : ℝ) : ℝ :=
  let ξ := linearApproxSlope rate
  let φL := linearApproxLow β rate
  let φH := linearApproxHigh β rate
  ξ * Real.sqrt β * (φH ^ (NT * NR + 1) - φL ^ (NT * NR + 1)) /
    (((NR.factorial : ℝ) ^ NT) * γBar ^ (NT * NR) * ((NT * NR + 1 : ℕ) : ℝ))

/-- High-SNR asymptotic average BLER `\tilde{\varepsilon}_k^{\infty \text{TAS/SC}}` at hop `k`
for `TAS/SC` (`\eqref{eq:28}`). -/
def asympHopBlerTasSC (NT NR : ℕ) (β rate γBar : ℝ) : ℝ :=
  let ξ := linearApproxSlope rate
  let φL := linearApproxLow β rate
  let φH := linearApproxHigh β rate
  ξ * Real.sqrt β * (φH ^ (NT * NR + 1) - φL ^ (NT * NR + 1)) /
    (γBar ^ (NT * NR) * ((NT * NR + 1 : ℕ) : ℝ))

/-- High-SNR asymptotic per-hop BLER `\tilde{\varepsilon}_k^{\infty \mathcal{X}}` indexed by
`scheme : DiversityScheme`. -/
def asympHopBler (scheme : DiversityScheme) (NT NR : ℕ) (β rate γBar : ℝ) : ℝ :=
  match scheme with
  | .tasMRC => asympHopBlerTasMRC NT NR β rate γBar
  | .tasSC => asympHopBlerTasSC NT NR β rate γBar

/-- Exact ratio `(N_R!)^{N_T}` between the asymptotic per-hop BLERs of `TAS/SC` and `TAS/MRC`. -/
theorem asympHopBlerTasMRC_eq_div_factorial (NT NR : ℕ) (β rate γBar : ℝ) :
    asympHopBlerTasMRC NT NR β rate γBar =
      asympHopBlerTasSC NT NR β rate γBar / ((NR.factorial : ℝ) ^ NT) := by
  unfold asympHopBlerTasMRC asympHopBlerTasSC
  ring

/-- Positivity of `asympHopBlerTasSC` for `0 < β`, `0 < rate`, `0 < γBar`, and `0 ≤ φ_L`. -/
theorem asympHopBlerTasSC_pos {NT NR : ℕ} {β rate γBar : ℝ}
    (hβ : 0 < β) (hrate : 0 < rate) (hγBar : 0 < γBar)
    (hφL : 0 ≤ linearApproxLow β rate) :
    0 < asympHopBlerTasSC NT NR β rate γBar := by
  unfold asympHopBlerTasSC
  have hξ : 0 < linearApproxSlope rate := linearApproxSlope_pos hrate
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hφLH : linearApproxLow β rate < linearApproxHigh β rate :=
    linearApproxLow_lt_linearApproxHigh hβ hrate
  have hpow : linearApproxLow β rate ^ (NT * NR + 1) <
      linearApproxHigh β rate ^ (NT * NR + 1) :=
    pow_lt_pow_left₀ hφLH hφL (Nat.succ_ne_zero _)
  positivity

/-- Positivity of `asympHopBler` for both diversity schemes. -/
theorem asympHopBler_pos (scheme : DiversityScheme) {NT NR : ℕ} {β rate γBar : ℝ}
    (hβ : 0 < β) (hrate : 0 < rate) (hγBar : 0 < γBar)
    (hφL : 0 ≤ linearApproxLow β rate) :
    0 < asympHopBler scheme NT NR β rate γBar := by
  cases scheme
  · rw [asympHopBler, asympHopBlerTasMRC_eq_div_factorial]
    exact div_pos (asympHopBlerTasSC_pos hβ hrate hγBar hφL) (by positivity)
  · exact asympHopBlerTasSC_pos hβ hrate hγBar hφL

/-- Two-sided exponential sandwich for `1 - exp (-u)`:
`u * exp (-u) ≤ 1 - exp (-u) ≤ u` for all `u : ℝ`. -/
theorem mul_exp_neg_le_one_sub_exp_neg (u : ℝ) :
    u * Real.exp (-u) ≤ 1 - Real.exp (-u) ∧ 1 - Real.exp (-u) ≤ u := by
  constructor
  · have h1 := Real.add_one_le_exp u
    have hexp : 0 < Real.exp (-u) := Real.exp_pos (-u)
    have hmul : (u + 1) * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right h1 hexp.le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  · have h1 := Real.add_one_le_exp (-u)
    linarith

/-- Two-sided high-SNR bounds on `cdfTasSC NT NR γBar γ` for `0 ≤ γ` and `0 < γBar`. -/
theorem cdfTasSC_bounds (NT NR : ℕ) {γBar γ : ℝ} (hγBar : 0 < γBar) (hγ : 0 ≤ γ) :
    (γ / γBar) ^ (NT * NR) * Real.exp (-((NT * NR : ℕ) : ℝ) * γ / γBar) ≤
      cdfTasSC NT NR γBar γ ∧
    cdfTasSC NT NR γBar γ ≤ (γ / γBar) ^ (NT * NR) := by
  have hu : 0 ≤ γ / γBar := div_nonneg hγ hγBar.le
  obtain ⟨hlo, hhi⟩ := mul_exp_neg_le_one_sub_exp_neg (γ / γBar)
  have h0 : 0 ≤ γ / γBar * Real.exp (-(γ / γBar)) := mul_nonneg hu (Real.exp_pos _).le
  have hneg : -(γ / γBar) = -γ / γBar := by ring
  have h1 : 0 ≤ 1 - Real.exp (-γ / γBar) := by
    rw [← hneg]
    exact h0.trans hlo
  rw [cdfTasSC_def, ← hneg]
  constructor
  · calc
      (γ / γBar) ^ (NT * NR) * Real.exp (-((NT * NR : ℕ) : ℝ) * γ / γBar) =
          (γ / γBar * Real.exp (-(γ / γBar))) ^ (NT * NR) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring
      _ ≤ (1 - Real.exp (-(γ / γBar))) ^ (NT * NR) := pow_le_pow_left₀ h0 hlo _
  · exact pow_le_pow_left₀ (by simpa [hneg] using h1) hhi _

/-- Two-sided Erlang tail sandwich: for `1 ≤ NR` and `0 ≤ u`,
`u ^ NR / NR! * exp (-u) ≤ 1 - exp (-u) * ∑_{n < NR} u^n / n! ≤ u ^ NR / NR!`. -/
theorem erlang_cdf_bounds {NR : ℕ} (hNR : 1 ≤ NR) {u : ℝ} (hu : 0 ≤ u) :
    u ^ NR / (NR.factorial : ℝ) * Real.exp (-u) ≤
      1 - Real.exp (-u) * ∑ n ∈ Finset.range NR, u ^ n / (n.factorial : ℝ) ∧
    1 - Real.exp (-u) * ∑ n ∈ Finset.range NR, u ^ n / (n.factorial : ℝ) ≤
      u ^ NR / (NR.factorial : ℝ) := by
  have hNR0 : NR ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNR0
  rw [← TauCeti.regularizedGamma_natCast (Nat.succ_ne_zero m) hu,
    TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hu]
  have hpow_congr :
      (∫ t in (0 : ℝ)..u, t ^ (((m + 1 : ℕ) : ℝ) - 1) * Real.exp (-t)) =
        ∫ t in (0 : ℝ)..u, t ^ m * Real.exp (-t) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
    rw [hsub, Real.rpow_natCast]
  rw [hpow_congr, Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  have hint_mono :
      (∫ t in (0 : ℝ)..u, t ^ m * Real.exp (-u)) ≤
        ∫ t in (0 : ℝ)..u, t ^ m * Real.exp (-t) := by
    refine intervalIntegral.integral_mono_on hu
      ((by fun_prop : Continuous fun t : ℝ => t ^ m * Real.exp (-u)).intervalIntegrable 0 u)
      ((by fun_prop : Continuous fun t : ℝ => t ^ m * Real.exp (-t)).intervalIntegrable 0 u)
      fun t ht => ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ht.2)) (pow_nonneg ht.1 m)
  have hint_upper :
      (∫ t in (0 : ℝ)..u, t ^ m * Real.exp (-t)) ≤ ∫ t in (0 : ℝ)..u, t ^ m := by
    refine intervalIntegral.integral_mono_on hu
      ((by fun_prop : Continuous fun t : ℝ => t ^ m * Real.exp (-t)).intervalIntegrable 0 u)
      ((by fun_prop : Continuous fun t : ℝ => t ^ m).intervalIntegrable 0 u)
      fun t ht => ?_
    have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
    nlinarith [pow_nonneg ht.1 m]
  have hint_pow : (∫ t in (0 : ℝ)..u, t ^ m) = u ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
    rw [integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
    push_cast
    rfl
  have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  constructor
  · rw [intervalIntegral.integral_mul_const, hint_pow] at hint_mono
    calc
      u ^ (m + 1) / ((m + 1).factorial : ℝ) * Real.exp (-u) =
          (u ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * Real.exp (-u)) / (m.factorial : ℝ) := by
        rw [hfac]; field_simp [hfact_pos.ne']
      _ ≤ (∫ t in (0 : ℝ)..u, t ^ m * Real.exp (-t)) / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_right hint_mono hfact_pos.le
  · calc
      (∫ t in (0 : ℝ)..u, t ^ m * Real.exp (-t)) / (m.factorial : ℝ) ≤
          (∫ t in (0 : ℝ)..u, t ^ m) / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_right hint_upper hfact_pos.le
      _ = u ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        rw [hint_pow, hfac]; field_simp [hfact_pos.ne']

/-- Two-sided high-SNR bounds on `cdfTasMRC NT NR γBar γ` for `1 ≤ NR`, `0 ≤ γ`, `0 < γBar`. -/
theorem cdfTasMRC_bounds (NT : ℕ) {NR : ℕ} (hNR : 1 ≤ NR) {γBar γ : ℝ}
    (hγBar : 0 < γBar) (hγ : 0 ≤ γ) :
    ((γ / γBar) ^ (NT * NR) / ((NR.factorial : ℝ) ^ NT)) *
        Real.exp (-(NT : ℝ) * γ / γBar) ≤
      cdfTasMRC NT NR γBar γ ∧
    cdfTasMRC NT NR γBar γ ≤
      (γ / γBar) ^ (NT * NR) / ((NR.factorial : ℝ) ^ NT) := by
  have hu : 0 ≤ γ / γBar := div_nonneg hγ hγBar.le
  obtain ⟨hlo, hhi⟩ := erlang_cdf_bounds hNR hu
  have h0 : 0 ≤ (γ / γBar) ^ NR / (NR.factorial : ℝ) * Real.exp (-(γ / γBar)) := by
    positivity
  have hneg : -(γ / γBar) = -γ / γBar := by ring
  have h1 : 0 ≤ 1 - Real.exp (-γ / γBar) *
      ∑ n ∈ Finset.range NR, (γ / γBar) ^ n / (n.factorial : ℝ) := by
    rw [← hneg]
    exact h0.trans hlo
  rw [cdfTasMRC_def, ← hneg]
  have hpow1 :
      ((γ / γBar) ^ NR / (NR.factorial : ℝ)) ^ NT =
        (γ / γBar) ^ (NT * NR) / ((NR.factorial : ℝ) ^ NT) := by
    rw [div_pow, ← pow_mul, mul_comm NR NT]
  constructor
  · calc
      ((γ / γBar) ^ (NT * NR) / ((NR.factorial : ℝ) ^ NT)) *
          Real.exp (-(NT : ℝ) * γ / γBar) =
        ((γ / γBar) ^ NR / (NR.factorial : ℝ) * Real.exp (-(γ / γBar))) ^ NT := by
        rw [mul_pow, hpow1, ← Real.exp_nat_mul]
        congr 2
        ring
      _ ≤ (1 - Real.exp (-(γ / γBar)) *
          ∑ n ∈ Finset.range NR, (γ / γBar) ^ n / (n.factorial : ℝ)) ^ NT :=
        pow_le_pow_left₀ h0 hlo NT
  · calc
      (1 - Real.exp (-(γ / γBar)) *
          ∑ n ∈ Finset.range NR, (γ / γBar) ^ n / (n.factorial : ℝ)) ^ NT ≤
        ((γ / γBar) ^ NR / (NR.factorial : ℝ)) ^ NT :=
          pow_le_pow_left₀ (by simpa [hneg] using h1) hhi NT
      _ = (γ / γBar) ^ (NT * NR) / ((NR.factorial : ℝ) ^ NT) := hpow1

/-- High-SNR ratio convergence `hopBlerTasSC / asympHopBlerTasSC → 1` as `γBar → ∞`
(justifying `\eqref{eq:28}`). -/
theorem tendsto_hopBlerTasSC_div_asymp_atTop (NT NR : ℕ)
    {β rate : ℝ} (hβ : 0 < β) (hrate : 0 < rate) (hφL : 0 ≤ linearApproxLow β rate) :
    Tendsto (fun γBar => hopBlerTasSC NT NR β rate γBar / asympHopBlerTasSC NT NR β rate γBar)
      atTop (𝓝 1) := by
  set ξ := linearApproxSlope rate
  set φL := linearApproxLow β rate
  set φH := linearApproxHigh β rate
  have hφLH : φL < φH := linearApproxLow_lt_linearApproxHigh hβ hrate
  have hξ_pos : 0 < ξ := linearApproxSlope_pos hrate
  have hsβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hscale_pos : 0 < ξ * Real.sqrt β := mul_pos hξ_pos hsβ_pos
  have hint_pow :
      (∫ γ in φL..φH, γ ^ (NT * NR)) =
        (φH ^ (NT * NR + 1) - φL ^ (NT * NR + 1)) / ((NT * NR + 1 : ℕ) : ℝ) := by
    rw [integral_pow]
    push_cast
    rfl
  have hbound : ∀ᶠ γBar in atTop,
      Real.exp (-((NT * NR : ℕ) : ℝ) * φH / γBar) ≤
        hopBlerTasSC NT NR β rate γBar / asympHopBlerTasSC NT NR β rate γBar ∧
      hopBlerTasSC NT NR β rate γBar / asympHopBlerTasSC NT NR β rate γBar ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γBar hγBar
    have hasymp_pos : 0 < asympHopBlerTasSC NT NR β rate γBar :=
      asympHopBlerTasSC_pos hβ hrate hγBar hφL
    rw [← hopBlerTasSC_eq_integral hβ hrate hγBar]
    have h_upper :
        (∫ γ in φL..φH, cdfTasSC NT NR γBar γ) ≤
          (1 / γBar ^ (NT * NR)) * ∫ γ in φL..φH, γ ^ (NT * NR) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hφLH.le
        ((continuous_cdfTasSC NT NR γBar).intervalIntegrable φL φH)
        ((by fun_prop : Continuous fun γ : ℝ =>
          1 / γBar ^ (NT * NR) * γ ^ (NT * NR)).intervalIntegrable φL φH)
        fun γ hγ => ?_
      have h2 := (cdfTasSC_bounds NT NR hγBar (hφL.trans hγ.1)).2
      rw [div_pow] at h2
      convert h2 using 1
      ring
    have h_lower :
        (Real.exp (-((NT * NR : ℕ) : ℝ) * φH / γBar) / γBar ^ (NT * NR)) *
            (∫ γ in φL..φH, γ ^ (NT * NR)) ≤
          ∫ γ in φL..φH, cdfTasSC NT NR γBar γ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hφLH.le
        ((by fun_prop : Continuous fun γ : ℝ =>
          Real.exp (-((NT * NR : ℕ) : ℝ) * φH / γBar) / γBar ^ (NT * NR) *
            γ ^ (NT * NR)).intervalIntegrable φL φH)
        ((continuous_cdfTasSC NT NR γBar).intervalIntegrable φL φH)
        fun γ hγ => ?_
      have hγ_nn : 0 ≤ γ := hφL.trans hγ.1
      have h1 := (cdfTasSC_bounds NT NR hγBar hγ_nn).1
      rw [div_pow] at h1
      have hexp_le :
          Real.exp (-((NT * NR : ℕ) : ℝ) * φH / γBar) ≤
            Real.exp (-((NT * NR : ℕ) : ℝ) * γ / γBar) := by
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ hγBar.le
        nlinarith [hγ.2, (Nat.cast_nonneg (NT * NR) : (0 : ℝ) ≤ ((NT * NR : ℕ) : ℝ))]
      calc
        Real.exp (-((NT * NR : ℕ) : ℝ) * φH / γBar) / γBar ^ (NT * NR) * γ ^ (NT * NR) =
            (γ ^ (NT * NR) / γBar ^ (NT * NR)) *
              Real.exp (-((NT * NR : ℕ) : ℝ) * φH / γBar) := by ring
        _ ≤ (γ ^ (NT * NR) / γBar ^ (NT * NR)) *
              Real.exp (-((NT * NR : ℕ) : ℝ) * γ / γBar) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ ≤ cdfTasSC NT NR γBar γ := h1
    have hasymp_eq :
        asympHopBlerTasSC NT NR β rate γBar =
          ξ * Real.sqrt β * ((1 / γBar ^ (NT * NR)) * ∫ γ in φL..φH, γ ^ (NT * NR)) := by
      rw [hint_pow]
      unfold asympHopBlerTasSC
      dsimp only [ξ, φL, φH]
      ring
    constructor
    · rw [le_div_iff₀ hasymp_pos, hasymp_eq]
      have h_scale_lo := mul_le_mul_of_nonneg_left h_lower hscale_pos.le
      convert h_scale_lo using 1
      ring
    · rw [div_le_one hasymp_pos, hasymp_eq]
      exact mul_le_mul_of_nonneg_left h_upper hscale_pos.le
  have hlim_lo :
      Tendsto (fun γBar => Real.exp (-((NT * NR : ℕ) : ℝ) * φH / γBar)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun γBar => -((NT * NR : ℕ) : ℝ) * φH / γBar) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    rw [← Real.exp_zero]
    exact (Real.continuous_exp.tendsto 0).comp h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

/-- High-SNR ratio convergence `hopBlerTasMRC / asympHopBlerTasMRC → 1` as `γBar → ∞`
(justifying `\eqref{eq:26}`). -/
theorem tendsto_hopBlerTasMRC_div_asymp_atTop (NT : ℕ) {NR : ℕ} (hNR : 1 ≤ NR)
    {β rate : ℝ} (hβ : 0 < β) (hrate : 0 < rate) (hφL : 0 ≤ linearApproxLow β rate) :
    Tendsto (fun γBar => hopBlerTasMRC NT NR β rate γBar / asympHopBlerTasMRC NT NR β rate γBar)
      atTop (𝓝 1) := by
  set ξ := linearApproxSlope rate
  set φL := linearApproxLow β rate
  set φH := linearApproxHigh β rate
  have hφLH : φL < φH := linearApproxLow_lt_linearApproxHigh hβ hrate
  have hξ_pos : 0 < ξ := linearApproxSlope_pos hrate
  have hsβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hscale_pos : 0 < ξ * Real.sqrt β := mul_pos hξ_pos hsβ_pos
  have hint_pow :
      (∫ γ in φL..φH, γ ^ (NT * NR)) =
        (φH ^ (NT * NR + 1) - φL ^ (NT * NR + 1)) / ((NT * NR + 1 : ℕ) : ℝ) := by
    rw [integral_pow]
    push_cast
    rfl
  have hbound : ∀ᶠ γBar in atTop,
      Real.exp (-(NT : ℝ) * φH / γBar) ≤
        hopBlerTasMRC NT NR β rate γBar / asympHopBlerTasMRC NT NR β rate γBar ∧
      hopBlerTasMRC NT NR β rate γBar / asympHopBlerTasMRC NT NR β rate γBar ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γBar hγBar
    have hasymp_pos : 0 < asympHopBlerTasMRC NT NR β rate γBar := by
      rw [asympHopBlerTasMRC_eq_div_factorial]
      exact div_pos (asympHopBlerTasSC_pos hβ hrate hγBar hφL) (by positivity)
    rw [← hopBlerTasMRC_eq_integral hβ hrate hγBar hφL]
    have h_upper :
        (∫ γ in φL..φH, cdfTasMRC NT NR γBar γ) ≤
          (1 / (((NR.factorial : ℝ) ^ NT) * γBar ^ (NT * NR))) *
            ∫ γ in φL..φH, γ ^ (NT * NR) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hφLH.le
        ((continuous_cdfTasMRC NT NR γBar).intervalIntegrable φL φH)
        ((by fun_prop : Continuous fun γ : ℝ =>
          1 / (((NR.factorial : ℝ) ^ NT) * γBar ^ (NT * NR)) *
            γ ^ (NT * NR)).intervalIntegrable φL φH)
        fun γ hγ => ?_
      have h2 := (cdfTasMRC_bounds NT hNR hγBar (hφL.trans hγ.1)).2
      rw [div_pow] at h2
      convert h2 using 1
      ring
    have h_lower :
        (Real.exp (-(NT : ℝ) * φH / γBar) /
            (((NR.factorial : ℝ) ^ NT) * γBar ^ (NT * NR))) *
            (∫ γ in φL..φH, γ ^ (NT * NR)) ≤
          ∫ γ in φL..φH, cdfTasMRC NT NR γBar γ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hφLH.le
        ((by fun_prop : Continuous fun γ : ℝ =>
          Real.exp (-(NT : ℝ) * φH / γBar) /
            (((NR.factorial : ℝ) ^ NT) * γBar ^ (NT * NR)) *
            γ ^ (NT * NR)).intervalIntegrable φL φH)
        ((continuous_cdfTasMRC NT NR γBar).intervalIntegrable φL φH)
        fun γ hγ => ?_
      have hγ_nn : 0 ≤ γ := hφL.trans hγ.1
      have h1 := (cdfTasMRC_bounds NT hNR hγBar hγ_nn).1
      rw [div_pow] at h1
      have hexp_le :
          Real.exp (-(NT : ℝ) * φH / γBar) ≤ Real.exp (-(NT : ℝ) * γ / γBar) := by
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ hγBar.le
        nlinarith [hγ.2, (Nat.cast_nonneg NT : (0 : ℝ) ≤ (NT : ℝ))]
      calc
        Real.exp (-(NT : ℝ) * φH / γBar) /
            (((NR.factorial : ℝ) ^ NT) * γBar ^ (NT * NR)) * γ ^ (NT * NR) =
          (γ ^ (NT * NR) / γBar ^ (NT * NR) / ((NR.factorial : ℝ) ^ NT)) *
            Real.exp (-(NT : ℝ) * φH / γBar) := by ring
        _ ≤ (γ ^ (NT * NR) / γBar ^ (NT * NR) / ((NR.factorial : ℝ) ^ NT)) *
              Real.exp (-(NT : ℝ) * γ / γBar) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ ≤ cdfTasMRC NT NR γBar γ := h1
    have hasymp_eq :
        asympHopBlerTasMRC NT NR β rate γBar =
          ξ * Real.sqrt β *
            ((1 / (((NR.factorial : ℝ) ^ NT) * γBar ^ (NT * NR))) *
              ∫ γ in φL..φH, γ ^ (NT * NR)) := by
      rw [hint_pow]
      unfold asympHopBlerTasMRC
      dsimp only [ξ, φL, φH]
      ring
    constructor
    · rw [le_div_iff₀ hasymp_pos, hasymp_eq]
      have h_scale_lo := mul_le_mul_of_nonneg_left h_lower hscale_pos.le
      convert h_scale_lo using 1
      ring
    · rw [div_le_one hasymp_pos, hasymp_eq]
      exact mul_le_mul_of_nonneg_left h_upper hscale_pos.le
  have hlim_lo :
      Tendsto (fun γBar => Real.exp (-(NT : ℝ) * φH / γBar)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun γBar => -(NT : ℝ) * φH / γBar) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    rw [← Real.exp_zero]
    exact (Real.continuous_exp.tendsto 0).comp h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

/-- High-SNR ratio convergence `hopBler / asympHopBler → 1` as `γBar → ∞` for both
diversity schemes. -/
theorem tendsto_hopBler_div_asympHopBler_atTop (scheme : DiversityScheme)
    (NT : ℕ) {NR : ℕ} (hNR : 1 ≤ NR)
    {β rate : ℝ} (hβ : 0 < β) (hrate : 0 < rate) (hφL : 0 ≤ linearApproxLow β rate) :
    Tendsto (fun γBar => hopBler scheme NT NR β rate γBar / asympHopBler scheme NT NR β rate γBar)
      atTop (𝓝 1) := by
  cases scheme
  · exact tendsto_hopBlerTasMRC_div_asymp_atTop NT hNR hβ hrate hφL
  · exact tendsto_hopBlerTasSC_div_asymp_atTop NT NR hβ hrate hφL

/-! ### Asymptotic End-to-End BLER, Diversity Order, BLER Loss & SNR Gap (Proposition 3) -/

/-- Asymptotic end-to-end BLER `\tilde{\varepsilon}_{\text{e2e}}^{\infty \mathcal{X}} =
\sum_{k=1}^{K+1} \tilde{\varepsilon}_k^{\infty \mathcal{X}}` (Section IV, line 378). -/
def asympE2eBler (scheme : DiversityScheme) (NT NR : ℕ) (β rate snrBar : ℝ)
    {K : ℕ} (c : Fin (K + 1) → ℝ) : ℝ :=
  ∑ k : Fin (K + 1), asympHopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar)

/-- Array gain scaling constant `\mathcal{Y}_{\mathcal{X}}` (Section IV, lines 408–411). -/
def arrayGainFactorY (scheme : DiversityScheme) (NT NR : ℕ) (β rate : ℝ) : ℝ :=
  let ξ := linearApproxSlope rate
  let φL := linearApproxLow β rate
  let φH := linearApproxHigh β rate
  match scheme with
  | .tasMRC =>
      ξ * Real.sqrt β * (φH ^ (NT * NR + 1) - φL ^ (NT * NR + 1)) /
        (((NR.factorial : ℝ) ^ NT) * ((NT * NR + 1 : ℕ) : ℝ))
  | .tasSC =>
      ξ * Real.sqrt β * (φH ^ (NT * NR + 1) - φL ^ (NT * NR + 1)) /
        ((NT * NR + 1 : ℕ) : ℝ)

/-- Array gain
`\mathcal{G}_{\mathcal{X}} = (\mathcal{Y}_{\mathcal{X}} \sum_k c_k^{-N_T N_R})^{-1 / (N_T N_R)}`
(Section IV, line 404). -/
def arrayGain (scheme : DiversityScheme) (NT NR : ℕ) (β rate : ℝ)
    {K : ℕ} (c : Fin (K + 1) → ℝ) : ℝ :=
  (arrayGainFactorY scheme NT NR β rate *
    ∑ k : Fin (K + 1), (1 / c k ^ (NT * NR))) ^ (-(1 / ((NT * NR : ℕ) : ℝ)))

/-- Positivity of `arrayGainFactorY` for `0 < β`, `0 < rate`, `0 ≤ φ_L`. -/
theorem arrayGainFactorY_pos (scheme : DiversityScheme) (NT NR : ℕ) {β rate : ℝ}
    (hβ : 0 < β) (hrate : 0 < rate) (hφL : 0 ≤ linearApproxLow β rate) :
    0 < arrayGainFactorY scheme NT NR β rate := by
  have hasymp := asympHopBler_pos scheme (NT := NT) (NR := NR) hβ hrate zero_lt_one hφL
  cases scheme <;> unfold arrayGainFactorY at * <;>
    unfold asympHopBler asympHopBlerTasMRC asympHopBlerTasSC at hasymp <;>
    simpa using hasymp

/-- Positivity of `asympE2eBler` when every hop gain factor `c k` is positive. -/
theorem asympE2eBler_pos (scheme : DiversityScheme) {NT NR : ℕ} {β rate snrBar : ℝ}
    (hβ : 0 < β) (hrate : 0 < rate) (hsnrBar : 0 < snrBar)
    (hφL : 0 ≤ linearApproxLow β rate) {K : ℕ} {c : Fin (K + 1) → ℝ}
    (hc : ∀ k, 0 < c k) :
    0 < asympE2eBler scheme NT NR β rate snrBar c := by
  unfold asympE2eBler
  refine Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty
  exact asympHopBler_pos scheme hβ hrate (mul_pos (hc k) hsnrBar) hφL

/-- Factorization `\tilde{\varepsilon}_{\text{e2e}}^{\infty \mathcal{X}} =
(\mathcal{Y}_{\mathcal{X}} \sum_{k=1}^{K+1} c_k^{-N_T N_R}) \bar{\gamma}^{-N_T N_R}`
(Section IV, line 402). -/
theorem asympE2eBler_eq_mul_rpow (scheme : DiversityScheme) (NT NR : ℕ)
    (β rate : ℝ) {snrBar : ℝ} (hsnrBar : 0 < snrBar) {K : ℕ} (c : Fin (K + 1) → ℝ) :
    asympE2eBler scheme NT NR β rate snrBar c =
      (arrayGainFactorY scheme NT NR β rate *
        ∑ k : Fin (K + 1), (1 / c k ^ (NT * NR))) *
        snrBar ^ (-((NT * NR : ℕ) : ℝ)) := by
  unfold asympE2eBler hopAvgSnr
  have hterm (k : Fin (K + 1)) :
      asympHopBler scheme NT NR β rate (c k * snrBar) =
        arrayGainFactorY scheme NT NR β rate * (1 / c k ^ (NT * NR)) *
          snrBar ^ (-((NT * NR : ℕ) : ℝ)) := by
    rw [Real.rpow_neg hsnrBar.le, Real.rpow_natCast]
    cases scheme <;>
      unfold asympHopBler asympHopBlerTasMRC asympHopBlerTasSC arrayGainFactorY <;>
      rw [mul_pow] <;> ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Array gain representation `\tilde{\varepsilon}_{\text{e2e}}^{\infty \mathcal{X}} =
(\mathcal{G}_{\mathcal{X}} \bar{\gamma})^{-D_{\mathcal{X}}}` with `D_{\mathcal{X}} = N_T N_R`
(Section IV, line 402). -/
theorem asympE2eBler_eq_rpow_neg_diversityOrder (scheme : DiversityScheme)
    {NT NR : ℕ} (hNT : 1 ≤ NT) (hNR : 1 ≤ NR) {β rate snrBar : ℝ}
    (hβ : 0 < β) (hrate : 0 < rate) (hsnrBar : 0 < snrBar)
    (hφL : 0 ≤ linearApproxLow β rate) {K : ℕ} {c : Fin (K + 1) → ℝ}
    (hc : ∀ k, 0 < c k) :
    asympE2eBler scheme NT NR β rate snrBar c =
      (arrayGain scheme NT NR β rate c * snrBar) ^ (-((NT * NR : ℕ) : ℝ)) := by
  have hD_pos : (0 : ℝ) < ((NT * NR : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hNT hNR)
  have hD_ne : ((NT * NR : ℕ) : ℝ) ≠ 0 := hD_pos.ne'
  have hA_pos :
      0 < arrayGainFactorY scheme NT NR β rate * ∑ k : Fin (K + 1), (1 / c k ^ (NT * NR)) := by
    refine mul_pos (arrayGainFactorY_pos scheme NT NR hβ hrate hφL) ?_
    exact Finset.sum_pos (fun k _ => one_div_pos.mpr (pow_pos (hc k) _)) Finset.univ_nonempty
  rw [asympE2eBler_eq_mul_rpow scheme NT NR β rate hsnrBar c]
  unfold arrayGain
  rw [Real.mul_rpow (Real.rpow_nonneg hA_pos.le _) hsnrBar.le,
    ← Real.rpow_mul hA_pos.le]
  have hexp : -(1 / ((NT * NR : ℕ) : ℝ)) * -((NT * NR : ℕ) : ℝ) = 1 := by
    field_simp [hD_ne]
  rw [hexp, Real.rpow_one]

/-- First-order union-bound sandwich for `sdfE2eBler`:
for `0 ≤ ε k ≤ 1`,
`∑_k ε k - ∑_{j < k} ε j * ε k ≤ sdfE2eBler ε ≤ ∑_k ε k`. -/
theorem sdfE2eBler_first_order_sandwich {K : ℕ} {ε : Fin (K + 1) → ℝ}
    (hε0 : ∀ k, 0 ≤ ε k) (hε1 : ∀ k, ε k ≤ 1) :
    (∑ k : Fin (K + 1), ε k) -
        ∑ k : Fin (K + 1), ε k * ∑ j ∈ Finset.univ.filter (· < k), ε j ≤
      sdfE2eBler ε ∧
    sdfE2eBler ε ≤ ∑ k : Fin (K + 1), ε k := by
  rw [sdfE2eBler_def]
  constructor
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (N := ℝ) fun k _ => ?_
    have hprod_ge :
        1 - ∑ j ∈ Finset.univ.filter (· < k), ε j ≤
          ∏ m ∈ Finset.univ.filter (· < k), (1 - ε m) := by
      have hgen : ∀ s : Finset (Fin (K + 1)),
          1 - ∑ j ∈ s, ε j ≤ ∏ m ∈ s, (1 - ε m) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha]
          have h1 : 0 ≤ 1 - ε a := by linarith [hε1 a]
          have h2 : 0 ≤ ε a * ∑ j ∈ s, ε j :=
            mul_nonneg (hε0 a) (Finset.sum_nonneg fun j _ => hε0 j)
          nlinarith
      exact hgen _
    have := mul_le_mul_of_nonneg_left hprod_ge (hε0 k)
    linarith
  · refine Finset.sum_le_sum (N := ℝ) fun k _ => ?_
    have hprod_le1 : ∏ m ∈ Finset.univ.filter (· < k), (1 - ε m) ≤ 1 :=
      Finset.prod_le_one₀ (fun m _ => by linarith [hε1 m]) (fun m _ => by linarith [hε0 m])
    exact mul_le_of_le_one_right (hε0 k) hprod_le1

/-- Private helper: a finite sum of real functions converging to `0` converges to `0`. -/
private theorem tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun x => ∑ i ∈ s, f i x) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Private helper: `Finset.inf'` of real functions converging to `1` converges to `1`. -/
private theorem tendsto_finset_inf'_one {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 1)) :
    Tendsto (fun x => s.inf' hs (fun i => f i x)) atTop (𝓝 1) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.inf'_singleton]
    exact hf a (Finset.mem_singleton_self a)
  | @cons a s ha hs ih =>
    have hfun :
        (fun x => (Finset.cons a s ha).inf' _ (fun i => f i x)) =
          fun x => min (f a x) (s.inf' hs (fun i => f i x)) :=
      funext fun x => Finset.inf'_cons hs (fun i => f i x)
    rw [hfun, ← min_self (1 : ℝ)]
    exact (hf a (Finset.mem_cons_self a s)).min
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

/-- Private helper: `Finset.sup'` of real functions converging to `1` converges to `1`. -/
private theorem tendsto_finset_sup'_one {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 1)) :
    Tendsto (fun x => s.sup' hs (fun i => f i x)) atTop (𝓝 1) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.sup'_singleton]
    exact hf a (Finset.mem_singleton_self a)
  | @cons a s ha hs ih =>
    have hfun :
        (fun x => (Finset.cons a s ha).sup' _ (fun i => f i x)) =
          fun x => max (f a x) (s.sup' hs (fun i => f i x)) :=
      funext fun x => Finset.sup'_cons hs (fun i => f i x)
    rw [hfun, ← max_self (1 : ℝ)]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

/-- High-SNR asymptotic equivalence between the exact SDF end-to-end BLER and
`\tilde{\varepsilon}_{\text{e2e}}^{\infty \mathcal{X}}` (Section IV, line 378):
`\lim_{\bar{\gamma} \to \infty} \bar{\varepsilon}_{\text{e2e}}^{\mathcal{X}} /`
`\tilde{\varepsilon}_{\text{e2e}}^{\infty \mathcal{X}} = 1`. -/
theorem tendsto_sdfE2eBler_div_asympE2eBler_atTop (scheme : DiversityScheme)
    {NT NR : ℕ} (hNT : 1 ≤ NT) (hNR : 1 ≤ NR) {β rate : ℝ}
    (hβ : 0 < β) (hrate : 0 < rate) (hφL : 0 ≤ linearApproxLow β rate)
    {K : ℕ} {c : Fin (K + 1) → ℝ} (hc : ∀ k, 0 < c k) :
    Tendsto
      (fun snrBar =>
        sdfE2eBler (fun k => hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar)) /
          asympE2eBler scheme NT NR β rate snrBar c)
      atTop (𝓝 1) := by
  have hD_pos : 0 < NT * NR := Nat.mul_pos hNT hNR
  have hhop_ratio (k : Fin (K + 1)) :
      Tendsto
        (fun snrBar =>
          hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) /
            asympHopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar))
        atTop (𝓝 1) := by
    have hsnr_tendsto : Tendsto (fun snrBar => hopAvgSnr (c k) snrBar) atTop atTop :=
      Tendsto.const_mul_atTop (hc k) tendsto_id
    exact (tendsto_hopBler_div_asympHopBler_atTop scheme NT hNR hβ hrate hφL).comp hsnr_tendsto
  have hasymp_zero (k : Fin (K + 1)) :
      Tendsto (fun snrBar => asympHopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar))
        atTop (𝓝 0) := by
    have hpow : Tendsto (fun snrBar : ℝ => snrBar ^ (-((NT * NR : ℕ) : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (Nat.cast_pos.mpr hD_pos)
    have hmul := hpow.const_mul (arrayGainFactorY scheme NT NR β rate * (1 / c k ^ (NT * NR)))
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with snrBar hsnrBar
    unfold hopAvgSnr
    rw [Real.rpow_neg hsnrBar.le, Real.rpow_natCast]
    cases scheme <;>
      unfold asympHopBler asympHopBlerTasMRC asympHopBlerTasSC arrayGainFactorY <;>
      rw [mul_pow] <;> ring
  have hhop_zero (k : Fin (K + 1)) :
      Tendsto (fun snrBar => hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar))
        atTop (𝓝 0) := by
    have h1 := (hhop_ratio k).mul (hasymp_zero k)
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with snrBar hsnrBar
    have hpos := asympHopBler_pos scheme (NT := NT) (NR := NR) hβ hrate
      (mul_pos (hc k) hsnrBar) hφL
    exact div_mul_cancel₀ _ hpos.ne'
  have hsum_ratio :
      Tendsto
        (fun snrBar =>
          (∑ k : Fin (K + 1), hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar)) /
            asympE2eBler scheme NT NR β rate snrBar c)
        atTop (𝓝 1) := by
    have hbound : ∀ᶠ snrBar in atTop,
        Finset.univ.inf' Finset.univ_nonempty
          (fun k => hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) /
            asympHopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar)) ≤
        (∑ k : Fin (K + 1), hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar)) /
          asympE2eBler scheme NT NR β rate snrBar c ∧
        (∑ k : Fin (K + 1), hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar)) /
          asympE2eBler scheme NT NR β rate snrBar c ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun k => hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) /
            asympHopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with snrBar hsnrBar
      have htot := asympE2eBler_pos scheme (NT := NT) (NR := NR) hβ hrate hsnrBar hφL hc
      rw [le_div_iff₀ htot, div_le_iff₀ htot]
      unfold asympE2eBler
      rw [Finset.mul_sum, Finset.mul_sum]
      constructor
      · refine Finset.sum_le_sum (N := ℝ) fun k _ => ?_
        have hpos := asympHopBler_pos scheme (NT := NT) (NR := NR) hβ hrate
          (mul_pos (hc k) hsnrBar) hφL
        have hinf :
            Finset.univ.inf' Finset.univ_nonempty
              (fun j => hopBler scheme NT NR β rate (hopAvgSnr (c j) snrBar) /
                asympHopBler scheme NT NR β rate (hopAvgSnr (c j) snrBar)) ≤
              hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) /
                asympHopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) :=
          Finset.inf'_le _ (Finset.mem_univ k)
        calc
          Finset.univ.inf' Finset.univ_nonempty _ *
              asympHopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) ≤
            (hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) /
              asympHopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar)) *
              asympHopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) :=
            mul_le_mul_of_nonneg_right hinf hpos.le
          _ = hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) :=
            div_mul_cancel₀ _ hpos.ne'
      · refine Finset.sum_le_sum (N := ℝ) fun k _ => ?_
        have hpos := asympHopBler_pos scheme (NT := NT) (NR := NR) hβ hrate
          (mul_pos (hc k) hsnrBar) hφL
        have hsup :
            hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) /
              asympHopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) ≤
            Finset.univ.sup' Finset.univ_nonempty
              (fun j => hopBler scheme NT NR β rate (hopAvgSnr (c j) snrBar) /
                asympHopBler scheme NT NR β rate (hopAvgSnr (c j) snrBar)) :=
          Finset.le_sup'
            (fun j => hopBler scheme NT NR β rate (hopAvgSnr (c j) snrBar) /
              asympHopBler scheme NT NR β rate (hopAvgSnr (c j) snrBar))
            (Finset.mem_univ k)
        calc
          hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) =
            (hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) /
              asympHopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar)) *
              asympHopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) :=
            (div_mul_cancel₀ _ hpos.ne').symm
          _ ≤ Finset.univ.sup' Finset.univ_nonempty _ *
              asympHopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) :=
            mul_le_mul_of_nonneg_right hsup hpos.le
    have hinf_lim :
        Tendsto
          (fun snrBar => Finset.univ.inf' Finset.univ_nonempty
            (fun k => hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) /
              asympHopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar)))
          atTop (𝓝 1) :=
      tendsto_finset_inf'_one Finset.univ Finset.univ_nonempty _ fun k _ => hhop_ratio k
    have hsup_lim :
        Tendsto
          (fun snrBar => Finset.univ.sup' Finset.univ_nonempty
            (fun k => hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) /
              asympHopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar)))
          atTop (𝓝 1) :=
      tendsto_finset_sup'_one Finset.univ Finset.univ_nonempty _ fun k _ => hhop_ratio k
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hinf_lim hsup_lim
      (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
  have hquad_zero :
      Tendsto
        (fun snrBar =>
          (∑ k : Fin (K + 1),
            hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) *
              ∑ j ∈ Finset.univ.filter (· < k),
                hopBler scheme NT NR β rate (hopAvgSnr (c j) snrBar)) /
            asympE2eBler scheme NT NR β rate snrBar c)
        atTop (𝓝 0) := by
    have hrew :
        (fun snrBar =>
          (∑ k : Fin (K + 1),
            hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) *
              ∑ j ∈ Finset.univ.filter (· < k),
                hopBler scheme NT NR β rate (hopAvgSnr (c j) snrBar)) /
            asympE2eBler scheme NT NR β rate snrBar c) =
        fun snrBar =>
          ∑ k : Fin (K + 1),
            (hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) /
              asympE2eBler scheme NT NR β rate snrBar c) *
              ∑ j ∈ Finset.univ.filter (· < k),
                hopBler scheme NT NR β rate (hopAvgSnr (c j) snrBar) := by
      ext snrBar
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hrew]
    refine tendsto_finset_sum_zero Finset.univ _ fun k _ => ?_
    have hk_bdd : ∀ᶠ snrBar in atTop,
        0 ≤ hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) /
          asympE2eBler scheme NT NR β rate snrBar c ∧
        hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) /
          asympE2eBler scheme NT NR β rate snrBar c ≤
        hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) /
          asympHopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with snrBar hsnrBar
      have hdom := hopBlerTasMRC_le_hopBlerTasSC hNT hNR hβ hrate (mul_pos (hc k) hsnrBar) hφL
      have hhop_nn : 0 ≤ hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) := by
        cases scheme
        · exact hdom.1
        · exact hdom.1.trans hdom.2.1
      have htot := asympE2eBler_pos scheme (NT := NT) (NR := NR) hβ hrate hsnrBar hφL hc
      have hle_tot :
          asympHopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) ≤
            asympE2eBler scheme NT NR β rate snrBar c := by
        unfold asympE2eBler
        exact Finset.single_le_sum
          (fun j _ => (asympHopBler_pos scheme (NT := NT) (NR := NR) hβ hrate
            (mul_pos (hc j) hsnrBar) hφL).le)
          (Finset.mem_univ k)
      exact ⟨div_nonneg hhop_nn htot.le,
        div_le_div_of_nonneg_left hhop_nn
          (asympHopBler_pos scheme (NT := NT) (NR := NR) hβ hrate
            (mul_pos (hc k) hsnrBar) hφL)
          hle_tot⟩
    have hsumj_zero :
        Tendsto
          (fun snrBar => ∑ j ∈ Finset.univ.filter (· < k),
            hopBler scheme NT NR β rate (hopAvgSnr (c j) snrBar))
          atTop (𝓝 0) :=
      tendsto_finset_sum_zero (Finset.univ.filter (· < k)) _ fun j _ => hhop_zero j
    have hprod_lo : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have hprod_hi :
        Tendsto
          (fun snrBar =>
            (hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) /
              asympHopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar)) *
              ∑ j ∈ Finset.univ.filter (· < k),
                hopBler scheme NT NR β rate (hopAvgSnr (c j) snrBar))
          atTop (𝓝 0) := by
      simpa using (hhop_ratio k).mul hsumj_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hprod_lo hprod_hi ?_ ?_
    · filter_upwards [hk_bdd, eventually_gt_atTop (0 : ℝ)] with snrBar hk hsnrBar
      have hj_nn :
          0 ≤ ∑ j ∈ Finset.univ.filter (· < k),
            hopBler scheme NT NR β rate (hopAvgSnr (c j) snrBar) := by
        refine Finset.sum_nonneg fun j _ => ?_
        have hdom := hopBlerTasMRC_le_hopBlerTasSC hNT hNR hβ hrate
          (mul_pos (hc j) hsnrBar) hφL
        cases scheme
        · exact hdom.1
        · exact hdom.1.trans hdom.2.1
      exact mul_nonneg hk.1 hj_nn
    · filter_upwards [hk_bdd, eventually_gt_atTop (0 : ℝ)] with snrBar hk hsnrBar
      have hj_nn :
          0 ≤ ∑ j ∈ Finset.univ.filter (· < k),
            hopBler scheme NT NR β rate (hopAvgSnr (c j) snrBar) := by
        refine Finset.sum_nonneg fun j _ => ?_
        have hdom := hopBlerTasMRC_le_hopBlerTasSC hNT hNR hβ hrate
          (mul_pos (hc j) hsnrBar) hφL
        cases scheme
        · exact hdom.1
        · exact hdom.1.trans hdom.2.1
      exact mul_le_mul_of_nonneg_right hk.2 hj_nn
  have hsand : ∀ᶠ snrBar in atTop,
      ((∑ k : Fin (K + 1), hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar)) /
        asympE2eBler scheme NT NR β rate snrBar c) -
      ((∑ k : Fin (K + 1),
        hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) *
          ∑ j ∈ Finset.univ.filter (· < k),
            hopBler scheme NT NR β rate (hopAvgSnr (c j) snrBar)) /
        asympE2eBler scheme NT NR β rate snrBar c) ≤
      sdfE2eBler (fun k => hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar)) /
        asympE2eBler scheme NT NR β rate snrBar c ∧
      sdfE2eBler (fun k => hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar)) /
        asympE2eBler scheme NT NR β rate snrBar c ≤
      (∑ k : Fin (K + 1), hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar)) /
        asympE2eBler scheme NT NR β rate snrBar c := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with snrBar hsnrBar
    have htot := asympE2eBler_pos scheme (NT := NT) (NR := NR) hβ hrate hsnrBar hφL hc
    have hε0 (k : Fin (K + 1)) :
        0 ≤ hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) := by
      have hdom := hopBlerTasMRC_le_hopBlerTasSC hNT hNR hβ hrate (mul_pos (hc k) hsnrBar) hφL
      cases scheme
      · exact hdom.1
      · exact hdom.1.trans hdom.2.1
    have hε1 (k : Fin (K + 1)) :
        hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) ≤ 1 := by
      have hdom := hopBlerTasMRC_le_hopBlerTasSC hNT hNR hβ hrate (mul_pos (hc k) hsnrBar) hφL
      cases scheme
      · exact hdom.2.1.trans hdom.2.2
      · exact hdom.2.2
    obtain ⟨hlo, hhi⟩ := sdfE2eBler_first_order_sandwich hε0 hε1
    rw [← sub_div]
    exact ⟨div_le_div_of_nonneg_right hlo htot.le, div_le_div_of_nonneg_right hhi htot.le⟩
  have hlo_lim :
      Tendsto
        (fun snrBar =>
          ((∑ k : Fin (K + 1), hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar)) /
            asympE2eBler scheme NT NR β rate snrBar c) -
          ((∑ k : Fin (K + 1),
            hopBler scheme NT NR β rate (hopAvgSnr (c k) snrBar) *
              ∑ j ∈ Finset.univ.filter (· < k),
                hopBler scheme NT NR β rate (hopAvgSnr (c j) snrBar)) /
            asympE2eBler scheme NT NR β rate snrBar c))
        atTop (𝓝 1) := by
    simpa using hsum_ratio.sub hquad_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hsum_ratio
    (hsand.mono fun _ h => h.1) (hsand.mono fun _ h => h.2)

/-- Proposition 3 (Part 1, `\eqref{eq:diversity_order}`): both `TAS/MRC` and `TAS/SC` achieve
the full spatial diversity order `D_{\mathcal{X}} = N_T N_R`. -/
theorem tendsto_neg_log_asympE2eBler_div_log_atTop (scheme : DiversityScheme)
    (NT NR : ℕ) {β rate : ℝ}
    (hβ : 0 < β) (hrate : 0 < rate) (hφL : 0 ≤ linearApproxLow β rate)
    {K : ℕ} {c : Fin (K + 1) → ℝ} (hc : ∀ k, 0 < c k) :
    Tendsto
      (fun snrBar =>
        -Real.log (asympE2eBler scheme NT NR β rate snrBar c) / Real.log snrBar)
      atTop (𝓝 ((NT * NR : ℕ) : ℝ)) := by
  set A := arrayGainFactorY scheme NT NR β rate * ∑ k : Fin (K + 1), (1 / c k ^ (NT * NR))
  have hA_pos : 0 < A := by
    refine mul_pos (arrayGainFactorY_pos scheme NT NR hβ hrate hφL) ?_
    exact Finset.sum_pos (fun k _ => one_div_pos.mpr (pow_pos (hc k) _)) Finset.univ_nonempty
  have hlim :
      Tendsto (fun snrBar => ((NT * NR : ℕ) : ℝ) - Real.log A / Real.log snrBar)
        atTop (𝓝 ((NT * NR : ℕ) : ℝ)) := by
    have h0 : Tendsto (fun snrBar => Real.log A / Real.log snrBar) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa using tendsto_const_nhds.sub h0
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with snrBar hsnrBar
  have hsnr_pos : 0 < snrBar := zero_lt_one.trans hsnrBar
  have hlog_ne : Real.log snrBar ≠ 0 := (Real.log_pos hsnrBar).ne'
  rw [asympE2eBler_eq_mul_rpow scheme NT NR β rate hsnr_pos c,
    Real.log_mul hA_pos.ne' (Real.rpow_pos_of_pos hsnr_pos _).ne',
    Real.log_rpow hsnr_pos]
  field_simp [hlog_ne]
  ring

/-- Proposition 3 (Part 2, `\eqref{eq:BLER_loss}`): the ratio of the asymptotic end-to-end
BLER of `TAS/MRC` to that of `TAS/SC` equals `1 / (N_R!)^{N_T}`. -/
theorem asympE2eBler_tasMRC_div_tasSC {NT NR : ℕ} {β rate snrBar : ℝ}
    (hβ : 0 < β) (hrate : 0 < rate) (hsnrBar : 0 < snrBar)
    (hφL : 0 ≤ linearApproxLow β rate) {K : ℕ} {c : Fin (K + 1) → ℝ}
    (hc : ∀ k, 0 < c k) :
    asympE2eBler .tasMRC NT NR β rate snrBar c /
      asympE2eBler .tasSC NT NR β rate snrBar c =
        1 / ((NR.factorial : ℝ) ^ NT) := by
  have hSC_pos : 0 < asympE2eBler .tasSC NT NR β rate snrBar c :=
    asympE2eBler_pos .tasSC hβ hrate hsnrBar hφL hc
  have hMRC_eq :
      asympE2eBler .tasMRC NT NR β rate snrBar c =
        asympE2eBler .tasSC NT NR β rate snrBar c / ((NR.factorial : ℝ) ^ NT) := by
    unfold asympE2eBler asympHopBler
    simp_rw [asympHopBlerTasMRC_eq_div_factorial, ← Finset.sum_div]
  rw [hMRC_eq, div_div, mul_comm, ← div_div, div_self hSC_pos.ne']

/-- Proposition 3 (Part 3, `\eqref{eq:36}`): the SNR gap (ratio of array gains) between
`TAS/MRC` and `TAS/SC` equals `(N_R!)^{1 / N_R}`. -/
theorem arrayGain_tasMRC_div_tasSC {NT NR : ℕ} (hNT : 1 ≤ NT) (hNR : 1 ≤ NR)
    {β rate : ℝ} (hβ : 0 < β) (hrate : 0 < rate) (hφL : 0 ≤ linearApproxLow β rate)
    {K : ℕ} {c : Fin (K + 1) → ℝ} (hc : ∀ k, 0 < c k) :
    arrayGain .tasMRC NT NR β rate c / arrayGain .tasSC NT NR β rate c =
      (NR.factorial : ℝ) ^ ((1 : ℝ) / (NR : ℝ)) := by
  set S := ∑ k : Fin (K + 1), (1 / c k ^ (NT * NR))
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ => one_div_pos.mpr (pow_pos (hc k) _)) Finset.univ_nonempty
  have hYSC_pos : 0 < arrayGainFactorY .tasSC NT NR β rate :=
    arrayGainFactorY_pos .tasSC NT NR hβ hrate hφL
  have hYMRC_eq :
      arrayGainFactorY .tasMRC NT NR β rate =
        arrayGainFactorY .tasSC NT NR β rate / ((NR.factorial : ℝ) ^ NT) := by
    unfold arrayGainFactorY
    ring
  have hfac_pos : 0 < (NR.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos NR)
  have hNT_ne : (NT : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNT).ne'
  have hNR_ne : (NR : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNR).ne'
  unfold arrayGain
  rw [hYMRC_eq, div_mul_eq_mul_div,
    Real.div_rpow (mul_nonneg hYSC_pos.le hS_pos.le) (pow_nonneg hfac_pos.le NT),
    div_right_comm,
    div_self (Real.rpow_pos_of_pos (mul_pos hYSC_pos hS_pos) _).ne', one_div,
    ← Real.rpow_natCast (NR.factorial : ℝ) NT, ← Real.rpow_mul hfac_pos.le,
    ← Real.rpow_neg hfac_pos.le]
  congr 1
  push_cast
  field_simp [hNT_ne, hNR_ne]

/-! ### Remark 1 & Section V MIMO Configuration Comparison -/

/-- Remark 1: for `N_R = 1` (MISO / SISO), `TAS/MRC` and `TAS/SC` have identical BLER loss
factor `1` and SNR gap `1`, whereas for `N_R ≥ 2` and `N_T ≥ 1`, `TAS/MRC` achieves strictly
smaller asymptotic e2e BLER (`1 / (N_R!)^{N_T} < 1`) and strictly larger array gain
(`(N_R!)^{1 / N_R} > 1`). -/
theorem blerLoss_and_snrGap_comparison {NT NR : ℕ} (hNT : 1 ≤ NT) (hNR : 1 ≤ NR) :
    (NR = 1 →
      1 / ((NR.factorial : ℝ) ^ NT) = 1 ∧
        (NR.factorial : ℝ) ^ ((1 : ℝ) / (NR : ℝ)) = 1) ∧
    (2 ≤ NR →
      1 / ((NR.factorial : ℝ) ^ NT) < 1 ∧
        1 < (NR.factorial : ℝ) ^ ((1 : ℝ) / (NR : ℝ))) := by
  constructor
  · rintro rfl
    simp
  · intro hNR2
    have hfact_gt1 : (1 : ℝ) < (NR.factorial : ℝ) := by
      have : 2 ≤ NR.factorial :=
        (by decide : 2 ≤ Nat.factorial 2).trans (Nat.factorial_le hNR2)
      exact_mod_cast (by omega : 1 < NR.factorial)
    have hpow_gt1 : (1 : ℝ) < (NR.factorial : ℝ) ^ NT :=
      one_lt_pow₀ hfact_gt1 (by omega)
    have hexp_pos : (0 : ℝ) < (1 : ℝ) / (NR : ℝ) :=
      one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
    exact ⟨(div_lt_one (by positivity)).mpr hpow_gt1,
      Real.one_lt_rpow hfact_gt1 hexp_pos⟩

/-- Section V (lines 468–469): `TAS/SC` depends only on the product `N_T * N_R`, so `(2, 4)`
and `(4, 2)` yield identical per-hop and end-to-end BLERs under `TAS/SC`. -/
theorem tasSC_symmetric_2_4_vs_4_2 (β rate γBar : ℝ) :
    hopBlerTasSC 2 4 β rate γBar = hopBlerTasSC 4 2 β rate γBar ∧
      asympHopBlerTasSC 2 4 β rate γBar = asympHopBlerTasSC 4 2 β rate γBar := by
  rw [hopBlerTasSC_def, hopBlerTasSC_def]
  unfold asympHopBlerTasSC
  norm_num

/-- Section V (lines 468–469): for `TAS/MRC`, allocating more antennas to the receiver
`(N_T, N_R) = (2, 4)` yields a strictly smaller asymptotic e2e BLER (by a factor of
`16 / 576 = 1 / 36`) and strictly larger array gain (`24^(1/4) > 2^(1/2)`) than `(4, 2)`. -/
theorem tasMRC_asymmetric_2_4_vs_4_2 {β rate snrBar : ℝ}
    (hβ : 0 < β) (hrate : 0 < rate) (hsnrBar : 0 < snrBar)
    (hφL : 0 ≤ linearApproxLow β rate) {K : ℕ} {c : Fin (K + 1) → ℝ}
    (hc : ∀ k, 0 < c k) :
    asympE2eBler .tasMRC 2 4 β rate snrBar c <
      asympE2eBler .tasMRC 4 2 β rate snrBar c := by
  have h24 :
      asympE2eBler .tasMRC 2 4 β rate snrBar c =
        asympE2eBler .tasSC 2 4 β rate snrBar c / ((Nat.factorial 4 : ℝ) ^ 2) := by
    unfold asympE2eBler asympHopBler
    simp_rw [asympHopBlerTasMRC_eq_div_factorial, ← Finset.sum_div]
  have h42 :
      asympE2eBler .tasMRC 4 2 β rate snrBar c =
        asympE2eBler .tasSC 4 2 β rate snrBar c / ((Nat.factorial 2 : ℝ) ^ 4) := by
    unfold asympE2eBler asympHopBler
    simp_rw [asympHopBlerTasMRC_eq_div_factorial, ← Finset.sum_div]
  have hSC_eq :
      asympE2eBler .tasSC 2 4 β rate snrBar c =
        asympE2eBler .tasSC 4 2 β rate snrBar c := by
    unfold asympE2eBler asympHopBler
    simp_rw [(tasSC_symmetric_2_4_vs_4_2 β rate _).2]
  have hSC_pos : 0 < asympE2eBler .tasSC 4 2 β rate snrBar c :=
    asympE2eBler_pos .tasSC hβ hrate hsnrBar hφL hc
  rw [h24, h42, hSC_eq]
  apply div_lt_div_of_pos_left hSC_pos (by positivity)
  norm_num [Nat.factorial]

end Papers.arxiv_2112_10529
