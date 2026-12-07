module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Lei, Aimin Tang, Xudong Wang,
   "Achieving Scalable Capacity in Wireless Mesh Networks", arXiv:2310.20227 (v1),
   https://arxiv.org/abs/2310.20227. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20227.Defs
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Beamforming Throughput Analysis (Section IV.C.2 & Theorem 3)

This module formalizes Section IV.C.2 and Theorem 3 of Lei, Tang, and Wang,
*Achieving Scalable Capacity in Wireless Mesh Networks* (`arXiv:2310.20227v1`), under standard
Lean axioms:
1. Beamforming transmission range multiplier `beamformingRangeGain M α = M^(2 / α)` from the
   `M^2` antenna power gain, preservation of received power threshold at `M^(2 / α) * r₀`, and
   expected hop-count reduction `E[H_{j,l}^{(BF)}] = M_l^(-2 / α_l) * E[H_{j,l}^{(SM)}]`
   (Eq. (29)).
2. Beamforming relay load scaling `l^k * M_l^(-2 / α_l) = M₁^(-2 / α_l) * l^(k - 2 * υ / α_l)`,
   asymptotic upper bound `Z_l^{(U, BF)} = Θ(l^(k - 2 * υ / α_l))` (Eq. (30)), and domination
   `Z_l^{(U, BF)} ≤ Z_l^{(U, SM)}` for `M₁ ≥ 1`, `υ ≥ 0`, `α_l > 0`.
3. High-SNR beamforming SINR evaluation `C_l * M_l^2 * P_l * d_l^(-α_l) = M₁^2 * l^(2 * υ) * P_l^0`
   at the tier minimum transmit power, logarithmic link rate scaling
   `R_l^{(L, BF)} = Θ(υ * l^ψ * log l)` (Eq. (32)), and tier-`l` end-to-end rate scaling
   `R_l^{(BF)}(n) = Θ(υ * l^(ψ + 2 * υ / α_l - k) * log l)` under `O(1)` interfering cells
   (Eqs. (31), (33)).
4. Multi-tier per-node throughput under beamforming (Theorem 3, Eq. (34)):
   - `thm_multiTier_beamforming_throughput_exact` and
     `thm_multiTier_beamforming_throughput_exact_of_isTheta`: exact tier-wise throughput across
     `1 ≤ l ≤ L(n)` using the un-approximated logarithmic link rate
     `W₁ * l^ψ * log(M₁^2 * l^(2 * υ) * P_l^0)`, which remains strictly positive at `l = 1`
     whenever `M₁^2 * P_1^0 > 1` (avoiding the `log 1 = 0` vanishing of the asymptotic proxy at
     `l = 1`) and scales as `Θ(υ * l^(ψ + 2 * υ / α_l - k) * log l)` for `l ≥ 2`.
   - `thm_multiTier_beamforming_throughput_ge_two`,
     `thm_multiTier_beamforming_throughput_ge_two_tier_of_isTheta`, and
     `thm_multiTier_beamforming_throughput_ge_two_of_isTheta`: uniform two-sided bounds and
     `=Θ[atTop]` equivalences over tiers `2 ≤ l ≤ L(n)` (both for tier-dependent `α_l, P_l^0`
     and constant `α, P₀`).

## Main declarations

* `beamformingRangeGain_pos`, `beamformingRangeGain_nonneg`, `beamformingRangeGain_one`,
  `receivedPower_beamforming_range`, `maxCommDistance_beamforming`, `beamformingExpectedHops_eq`.
* `tierRelayLoadBF_scaling`, `tierRelayLoadBF_isTheta`, `tierRelayLoadBF_tier_isTheta`,
  `tierRelayLoadBF_le_SM`.
* `beamformingSINR_at_minPower`, `beamformingReceivedPower_at_minPower`,
  `beamformingLinkRate_exact_log`, `beamformingLinkRate_one`, `beamformingLinkRate_isTheta`,
  `beamformingLinkRate_tierPower_isTheta`, `tierEndToEndRate_BF_tier_isTheta`,
  `tierEndToEndRate_BF_isTheta`.
* `multiTierThroughput_eq_min_one_ge_two`, `multiTierThroughput_BF_ge_two_bounds`,
  `thm_multiTier_beamforming_throughput_ge_two`,
  `thm_multiTier_beamforming_throughput_ge_two_tier_of_isTheta`,
  `thm_multiTier_beamforming_throughput_ge_two_of_isTheta`,
  `thm_multiTier_beamforming_throughput_exact`,
  `thm_multiTier_beamforming_throughput_exact_of_isTheta`.

## Source correspondence

* `main.tex` (`arXiv:2310.20227v1`):
  * Section IV.C (`Achievable Per-Node Throughput`, Theorem 3):
    `multiTierThroughput_eq_min_one_ge_two`, `multiTierThroughput_BF_ge_two_bounds`,
    `thm_multiTier_beamforming_throughput_ge_two`,
    `thm_multiTier_beamforming_throughput_ge_two_tier_of_isTheta`,
    `thm_multiTier_beamforming_throughput_ge_two_of_isTheta`,
    `thm_multiTier_beamforming_throughput_exact`,
    `thm_multiTier_beamforming_throughput_exact_of_isTheta`.
  * Section IV.C.2 (`Beamforming`, Eqs. (29)–(34)):
    `beamformingRangeGain_pos`, `receivedPower_beamforming_range`, `maxCommDistance_beamforming`,
    `beamformingExpectedHops_eq`, `tierRelayLoadBF_scaling`, `tierRelayLoadBF_isTheta`,
    `tierRelayLoadBF_tier_isTheta`, `tierRelayLoadBF_le_SM`, `beamformingSINR_at_minPower`,
    `beamformingLinkRate_exact_log`, `beamformingLinkRate_isTheta`,
    `beamformingLinkRate_tierPower_isTheta`, `tierEndToEndRate_BF_tier_isTheta`,
    `tierEndToEndRate_BF_isTheta`.
-/

public section

namespace Papers.arxiv_2310_20227

open Filter Asymptotics

/-! ### 1. Beamforming Transmission Range Expansion & Hop Reduction -/

/-- For a positive antenna count `M > 0`, the beamforming transmission range multiplier
`beamformingRangeGain M α` is strictly positive. -/
theorem beamformingRangeGain_pos {M : ℝ} (hM : 0 < M) (α : ℝ) :
    0 < beamformingRangeGain M α := by
  rw [beamformingRangeGain_def]
  exact Real.rpow_pos_of_pos hM (2 / α)

/-- For a nonnegative antenna count `M ≥ 0`, `beamformingRangeGain M α` is nonnegative. -/
theorem beamformingRangeGain_nonneg {M : ℝ} (hM : 0 ≤ M) (α : ℝ) :
    0 ≤ beamformingRangeGain M α := by
  rw [beamformingRangeGain_def]
  exact Real.rpow_nonneg hM (2 / α)

/-- With a single antenna `M = 1`, the beamforming range multiplier equals `1`. -/
theorem beamformingRangeGain_one (α : ℝ) : beamformingRangeGain 1 α = 1 := by
  rw [beamformingRangeGain_def, Real.one_rpow]

/-- With beamforming power gain `M^2`, the received power at expanded distance
`beamformingRangeGain M α * r₀` equals the single-antenna received power `P₀` at `r₀`. -/
theorem receivedPower_beamforming_range {C P P₀ α r₀ M : ℝ}
    (_hC : 0 < C) (_hP : 0 < P) (_hP₀ : 0 < P₀) (hα : 0 < α) (hr₀ : 0 < r₀) (hM : 0 < M)
    (h_base : receivedPower C P α r₀ = P₀) :
    receivedPower C (P * M ^ 2) α (beamformingRangeGain M α * r₀) = P₀ := by
  have hgain_pos : 0 < M ^ (2 / α) := Real.rpow_pos_of_pos hM (2 / α)
  have hpow_gain : (M ^ (2 / α)) ^ (-α) = (M ^ 2)⁻¹ := by
    rw [← Real.rpow_mul hM.le]
    have hexp : (2 / α) * (-α) = -(2 : ℝ) := by
      field_simp [hα.ne']
    rw [hexp, Real.rpow_neg hM.le, Real.rpow_two]
  have hM2_ne : M ^ 2 ≠ 0 := pow_ne_zero 2 hM.ne'
  calc
    receivedPower C (P * M ^ 2) α (beamformingRangeGain M α * r₀)
        = C * (P * M ^ 2) * (M ^ (2 / α) * r₀) ^ (-α) := by
          rw [receivedPower_def, beamformingRangeGain_def]
    _ = C * (P * M ^ 2) * ((M ^ (2 / α)) ^ (-α) * r₀ ^ (-α)) := by
          rw [Real.mul_rpow hgain_pos.le hr₀.le]
    _ = C * (P * M ^ 2) * ((M ^ 2)⁻¹ * r₀ ^ (-α)) := by
          rw [hpow_gain]
    _ = (C * P * r₀ ^ (-α)) * (M ^ 2 * (M ^ 2)⁻¹) := by
          ring
    _ = receivedPower C P α r₀ * 1 := by
          rw [receivedPower_def, mul_inv_cancel₀ hM2_ne]
    _ = P₀ := by
          rw [mul_one, h_base]

/-- Maximum feasible communication distance under beamforming scales by `beamformingRangeGain M α`
relative to single-antenna transmission. -/
theorem maxCommDistance_beamforming {C P P₀ M : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P) (hP₀ : 0 ≤ P₀)
    (hM : 0 < M) (α : ℝ) :
    maxCommDistance C (P * M ^ 2) P₀ α =
      beamformingRangeGain M α * maxCommDistance C P P₀ α := by
  have hbase_nonneg : 0 ≤ C * P / P₀ := div_nonneg (mul_nonneg hC hP) hP₀
  have hM2_nonneg : 0 ≤ M ^ 2 := sq_nonneg M
  calc
    maxCommDistance C (P * M ^ 2) P₀ α
        = ((C * P / P₀) * M ^ 2) ^ (1 / α) := by
          rw [maxCommDistance_def]
          congr 1
          ring
    _ = (C * P / P₀) ^ (1 / α) * (M ^ 2) ^ (1 / α) :=
          Real.mul_rpow hbase_nonneg hM2_nonneg
    _ = maxCommDistance C P P₀ α * ((M ^ (2 : ℝ)) ^ (1 / α)) := by
          rw [maxCommDistance_def, Real.rpow_two]
    _ = maxCommDistance C P P₀ α * M ^ ((2 : ℝ) * (1 / α)) := by
          rw [← Real.rpow_mul hM.le]
    _ = beamformingRangeGain M α * maxCommDistance C P P₀ α := by
          rw [beamformingRangeGain_def, mul_comm]
          congr 2
          ring

/-- Dividing the expected spatial-multiplexing hop count `E_H_SM` by the beamforming range gain
`beamformingRangeGain M_l α_l` yields `M_l ^ (-2 / α_l) * E_H_SM`. -/
theorem beamformingExpectedHops_eq {M_l : ℝ} (hM : 0 < M_l) (α_l E_H_SM : ℝ) :
    E_H_SM / beamformingRangeGain M_l α_l = M_l ^ (-2 / α_l) * E_H_SM := by
  rw [beamformingRangeGain_def, div_eq_mul_inv, ← Real.rpow_neg hM.le, neg_div, mul_comm]

/-! ### 2. Beamforming Relay Load Scaling & Comparison with Spatial Multiplexing -/

/-- Exact power-law exponent reduction for the tier-`l` beamforming relay load:
`l^k * (tierAntennaCount M₁ υ l)^(-2 / α_l) = M₁^(-2 / α_l) * l^(k - 2 * υ / α_l)`. -/
theorem tierRelayLoadBF_scaling {M₁ υ k α_l : ℝ} {l : ℕ} (hl : 1 ≤ l) (hM : 0 < M₁)
    (_hα : α_l ≠ 0) :
    (l : ℝ) ^ k * (tierAntennaCount M₁ υ l) ^ (-2 / α_l) =
      M₁ ^ (-2 / α_l) * (l : ℝ) ^ (k - 2 * υ / α_l) := by
  have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlυ_nonneg : 0 ≤ (l : ℝ) ^ υ := Real.rpow_nonneg hl'.le υ
  calc
    (l : ℝ) ^ k * (tierAntennaCount M₁ υ l) ^ (-2 / α_l)
        = (l : ℝ) ^ k * (M₁ * (l : ℝ) ^ υ) ^ (-2 / α_l) := by
          rw [tierAntennaCount_def]
    _ = (l : ℝ) ^ k * (M₁ ^ (-2 / α_l) * ((l : ℝ) ^ υ) ^ (-2 / α_l)) := by
          rw [Real.mul_rpow hM.le hlυ_nonneg]
    _ = M₁ ^ (-2 / α_l) * ((l : ℝ) ^ k * (l : ℝ) ^ (υ * (-2 / α_l))) := by
          rw [← Real.rpow_mul hl'.le]
          ring
    _ = M₁ ^ (-2 / α_l) * (l : ℝ) ^ (k + υ * (-2 / α_l)) := by
          rw [← Real.rpow_add hl']
    _ = M₁ ^ (-2 / α_l) * (l : ℝ) ^ (k - 2 * υ / α_l) := by
          congr 2
          ring

/-- Asymptotic relay-load scaling `Z_l^{(U, BF)} = Θ(l^(k - 2 * υ / α))` under beamforming. -/
theorem tierRelayLoadBF_isTheta {M₁ υ k α : ℝ} {Z_U : ℕ → ℝ}
    (hM : 0 < M₁) (hα : 0 < α)
    (hZ : Z_U =Θ[atTop] fun l : ℕ ↦ (l : ℝ) ^ k * (tierAntennaCount M₁ υ l) ^ (-2 / α)) :
    Z_U =Θ[atTop] fun l : ℕ ↦ (l : ℝ) ^ (k - 2 * υ / α) := by
  have hc_pos : 0 < M₁ ^ (-2 / α) := Real.rpow_pos_of_pos hM (-2 / α)
  have hZ' : Z_U =Θ[atTop] fun l : ℕ ↦ M₁ ^ (-2 / α) * (l : ℝ) ^ (k - 2 * υ / α) := by
    refine hZ.trans_eventuallyEq ?_
    filter_upwards [eventually_ge_atTop 1] with l hl
    exact tierRelayLoadBF_scaling hl hM hα.ne'
  refine hZ'.trans ⟨IsBigO.of_bound (M₁ ^ (-2 / α)) ?_,
    IsBigO.of_bound (M₁ ^ (-2 / α))⁻¹ ?_⟩
  · refine Eventually.of_forall fun l ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos]
  · refine Eventually.of_forall fun l ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos,
      inv_mul_cancel_left₀ hc_pos.ne']

/-- Asymptotic relay-load scaling `Z_l^{(U, BF)} = Θ(l^(k - 2 * υ / α_l))` for tier-dependent
path-loss exponents `0 < α_min ≤ α_tier l` (Eq. (30)). -/
theorem tierRelayLoadBF_tier_isTheta {M₁ υ k α_min : ℝ} {α_tier Z_U : ℕ → ℝ}
    (hM : 0 < M₁) (hα_min : 0 < α_min) (hα : ∀ l, 1 ≤ l → α_min ≤ α_tier l)
    (hZ : Z_U =Θ[atTop] fun l : ℕ ↦ (l : ℝ) ^ k * (tierAntennaCount M₁ υ l) ^ (-2 / α_tier l)) :
    Z_U =Θ[atTop] fun l : ℕ ↦ (l : ℝ) ^ (k - 2 * υ / α_tier l) := by
  let c_lo : ℝ := min 1 (M₁ ^ (-2 / α_min))
  let c_hi : ℝ := max 1 (M₁ ^ (-2 / α_min))
  have hm_pos : 0 < M₁ ^ (-2 / α_min) := Real.rpow_pos_of_pos hM _
  have hc_lo_pos : 0 < c_lo := lt_min zero_lt_one hm_pos
  have hZ' : Z_U =Θ[atTop] fun l : ℕ ↦ M₁ ^ (-2 / α_tier l) * (l : ℝ) ^ (k - 2 * υ / α_tier l) := by
    refine hZ.trans_eventuallyEq ?_
    filter_upwards [eventually_ge_atTop 1] with l hl
    have hαl : 0 < α_tier l := lt_of_lt_of_le hα_min (hα l hl)
    exact tierRelayLoadBF_scaling hl hM hαl.ne'
  have hbounds : ∀ l, 1 ≤ l → c_lo ≤ M₁ ^ (-2 / α_tier l) ∧ M₁ ^ (-2 / α_tier l) ≤ c_hi := by
    intro l hl
    have hαl : 0 < α_tier l := lt_of_lt_of_le hα_min (hα l hl)
    have hdiv : 2 / α_tier l ≤ 2 / α_min :=
      div_le_div_of_nonneg_left (by norm_num) hα_min (hα l hl)
    have hexp_lo : -2 / α_min ≤ -2 / α_tier l := by
      simpa [neg_div] using neg_le_neg hdiv
    have hexp_hi : -2 / α_tier l ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) hαl.le
    rcases le_or_gt 1 M₁ with hM1 | hM1
    · have h1 := Real.rpow_le_rpow_of_exponent_le hM1 hexp_lo
      have h2 := Real.rpow_le_rpow_of_exponent_le hM1 hexp_hi
      rw [Real.rpow_zero] at h2
      exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩
    · have h1 := Real.rpow_le_rpow_of_exponent_ge hM hM1.le hexp_hi
      have h2 := Real.rpow_le_rpow_of_exponent_ge hM hM1.le hexp_lo
      rw [Real.rpow_zero] at h1
      exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
  refine hZ'.trans ⟨IsBigO.of_bound c_hi ?_, IsBigO.of_bound c_lo⁻¹ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with l hl
    have hcoef_pos : 0 < M₁ ^ (-2 / α_tier l) := Real.rpow_pos_of_pos hM _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hcoef_pos]
    exact mul_le_mul_of_nonneg_right (hbounds l hl).2 (abs_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with l hl
    have hcoef_pos : 0 < M₁ ^ (-2 / α_tier l) := Real.rpow_pos_of_pos hM _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hcoef_pos]
    calc
      |(l : ℝ) ^ (k - 2 * υ / α_tier l)|
          = c_lo⁻¹ * (c_lo * |(l : ℝ) ^ (k - 2 * υ / α_tier l)|) := by
            rw [inv_mul_cancel_left₀ hc_lo_pos.ne']
      _ ≤ c_lo⁻¹ * (M₁ ^ (-2 / α_tier l) * |(l : ℝ) ^ (k - 2 * υ / α_tier l)|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hbounds l hl).1 (abs_nonneg _))
              (inv_nonneg.mpr hc_lo_pos.le)

/-- For `l ≥ 1`, `M₁ ≥ 1`, `υ ≥ 0`, and `α_l > 0`, the beamforming relay-load scaling factor is
bounded above by the spatial-multiplexing scaling `l^k`. -/
theorem tierRelayLoadBF_le_SM {M₁ υ k α_l : ℝ} {l : ℕ}
    (hl : 1 ≤ l) (hM : 1 ≤ M₁) (hυ : 0 ≤ υ) (hα : 0 < α_l) :
    (l : ℝ) ^ (k - 2 * υ / α_l) ≤ (l : ℝ) ^ k ∧
      M₁ ^ (-2 / α_l) * (l : ℝ) ^ (k - 2 * υ / α_l) ≤ (l : ℝ) ^ k := by
  have hl_one : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl
  have hl' : (0 : ℝ) < (l : ℝ) := lt_of_lt_of_le zero_lt_one hl_one
  have hshift_nonneg : 0 ≤ 2 * υ / α_l := div_nonneg (mul_nonneg zero_le_two hυ) hα.le
  have hexp_le : k - 2 * υ / α_l ≤ k := sub_le_self k hshift_nonneg
  have hpow_le : (l : ℝ) ^ (k - 2 * υ / α_l) ≤ (l : ℝ) ^ k :=
    Real.rpow_le_rpow_of_exponent_le hl_one hexp_le
  have hpow_nonneg : 0 ≤ (l : ℝ) ^ (k - 2 * υ / α_l) := Real.rpow_nonneg hl'.le _
  have hM_exp_nonpos : -2 / α_l ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le
  have hM_le_one : M₁ ^ (-2 / α_l) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hM hM_exp_nonpos
  refine ⟨hpow_le, ?_⟩
  calc
    M₁ ^ (-2 / α_l) * (l : ℝ) ^ (k - 2 * υ / α_l)
        ≤ 1 * (l : ℝ) ^ (k - 2 * υ / α_l) :=
          mul_le_mul_of_nonneg_right hM_le_one hpow_nonneg
    _ = (l : ℝ) ^ (k - 2 * υ / α_l) := one_mul _
    _ ≤ (l : ℝ) ^ k := hpow_le

/-! ### 3. High-SNR Beamforming Link Rate & Tier-`l` End-to-End Rate -/

/-- Exact evaluation of the high-SNR beamforming signal strength at tier `l` when nodes transmit at
the tier minimum power `tierMinPower P₀ d₁ α_l C_l k l`:
`C_l * M_l^2 * P_l * d_l^(-α_l) = M₁^2 * l^(2 * υ) * P₀`. -/
theorem beamformingSINR_at_minPower {P₀ d₁ α_l C_l k M₁ υ : ℝ} {l : ℕ}
    (hl : 1 ≤ l) (hC : 0 < C_l) (hd₁ : 0 < d₁) (_hα : 0 < α_l) (_hM : 0 < M₁) :
    C_l * (tierAntennaCount M₁ υ l) ^ 2 * tierMinPower P₀ d₁ α_l C_l k l *
        (tierNeighborDist d₁ k l) ^ (-α_l) =
      M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀ := by
  have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdist_pos : 0 < tierNeighborDist d₁ k l := by
    rw [tierNeighborDist_def]
    exact mul_pos hd₁ (Real.rpow_pos_of_pos hl' (k / 2))
  have hant_sq : (tierAntennaCount M₁ υ l) ^ 2 = M₁ ^ 2 * (l : ℝ) ^ (2 * υ) := by
    rw [tierAntennaCount_def, mul_pow, ← Real.rpow_two ((l : ℝ) ^ υ), ← Real.rpow_mul hl'.le]
    congr 2
    ring
  have hdist_cancel :
      (tierNeighborDist d₁ k l) ^ α_l * (tierNeighborDist d₁ k l) ^ (-α_l) = 1 := by
    rw [← Real.rpow_add hdist_pos, add_neg_cancel, Real.rpow_zero]
  rw [hant_sq, tierMinPower_def]
  calc
    C_l * (M₁ ^ 2 * (l : ℝ) ^ (2 * υ)) *
        (P₀ * (tierNeighborDist d₁ k l) ^ α_l / C_l) * (tierNeighborDist d₁ k l) ^ (-α_l)
        = (C_l / C_l) * (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀) *
            ((tierNeighborDist d₁ k l) ^ α_l * (tierNeighborDist d₁ k l) ^ (-α_l)) := by
          ring
    _ = 1 * (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀) * 1 := by
          rw [div_self hC.ne', hdist_cancel]
    _ = M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀ := by
          ring

/-- Equivalent reformulation of `beamformingSINR_at_minPower` via `receivedPower`. -/
theorem beamformingReceivedPower_at_minPower {P₀ d₁ α_l C_l k M₁ υ : ℝ} {l : ℕ}
    (hl : 1 ≤ l) (hC : 0 < C_l) (hd₁ : 0 < d₁) (hα : 0 < α_l) (hM : 0 < M₁) :
    receivedPower C_l ((tierAntennaCount M₁ υ l) ^ 2 * tierMinPower P₀ d₁ α_l C_l k l) α_l
        (tierNeighborDist d₁ k l) =
      M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀ := by
  rw [receivedPower_def, ← mul_assoc]
  exact beamformingSINR_at_minPower hl hC hd₁ hα hM

/-- Exact logarithmic expansion of the tier-`l` beamforming link rate for `l ≥ 1`, `M₁ > 0`, and
`P₀ > 0`. -/
theorem beamformingLinkRate_exact_log {W₁ ψ M₁ υ P₀ : ℝ} {l : ℕ}
    (hl : 1 ≤ l) (hM : 0 < M₁) (hP₀ : 0 < P₀) :
    tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀) =
      W₁ * (l : ℝ) ^ ψ * (2 * υ * Real.log (l : ℝ) + Real.log (M₁ ^ 2 * P₀)) := by
  have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hconst_pos : 0 < M₁ ^ 2 * P₀ := mul_pos (sq_pos_of_pos hM) hP₀
  have hpow_pos : 0 < (l : ℝ) ^ (2 * υ) := Real.rpow_pos_of_pos hl' (2 * υ)
  have hprod : M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀ = (M₁ ^ 2 * P₀) * (l : ℝ) ^ (2 * υ) := by ring
  rw [tierBandwidth_def, hprod, Real.log_mul hconst_pos.ne' hpow_pos.ne',
    Real.log_rpow hl' (2 * υ), add_comm]

/-- At the base tier `l = 1`, the un-approximated beamforming logarithmic link rate equals
`W₁ * Real.log (M₁ ^ 2 * P₀)` and is strictly positive whenever `0 < W₁` and `1 < M₁ ^ 2 * P₀`. -/
theorem beamformingLinkRate_one {W₁ ψ M₁ υ P₀ : ℝ} (hW : 0 < W₁) (hMP : 1 < M₁ ^ 2 * P₀) :
    tierBandwidth W₁ ψ 1 * Real.log (M₁ ^ 2 * (1 : ℝ) ^ (2 * υ) * P₀) =
        W₁ * Real.log (M₁ ^ 2 * P₀) ∧
      0 < tierBandwidth W₁ ψ 1 * Real.log (M₁ ^ 2 * (1 : ℝ) ^ (2 * υ) * P₀) := by
  have heq :
      tierBandwidth W₁ ψ 1 * Real.log (M₁ ^ 2 * (1 : ℝ) ^ (2 * υ) * P₀) =
        W₁ * Real.log (M₁ ^ 2 * P₀) := by
    rw [tierBandwidth_def, Nat.cast_one, Real.one_rpow, Real.one_rpow, mul_one, mul_one]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact mul_pos hW (Real.log_pos hMP)

/-- Asymptotic logarithmic scaling `R_l^{(L, BF)} = Θ(υ * l^ψ * log l)` of the beamforming link
rate as `l → ∞`. -/
theorem beamformingLinkRate_isTheta {W₁ ψ M₁ υ P₀ : ℝ}
    (hW : 0 < W₁) (hυ : 0 < υ) (hM : 0 < M₁) (hP₀ : 0 < P₀) :
    (fun l : ℕ ↦ tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀)) =Θ[atTop]
      fun l : ℕ ↦ υ * (l : ℝ) ^ ψ * Real.log (l : ℝ) := by
  let c : ℝ := Real.log (M₁ ^ 2 * P₀)
  have hlog_tendsto : Tendsto (fun l : ℕ ↦ Real.log (l : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_const : ∀ᶠ l : ℕ in atTop, |c| ≤ υ * Real.log (l : ℝ) := by
    filter_upwards [Filter.tendsto_atTop.mp hlog_tendsto (|c| / υ)] with l hl
    exact (div_le_iff₀' hυ).mp hl
  have hev_bounds : ∀ᶠ l : ℕ in atTop,
      W₁ * (υ * (l : ℝ) ^ ψ * Real.log (l : ℝ)) ≤
          tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀) ∧
        tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀) ≤
          (3 * W₁) * (υ * (l : ℝ) ^ ψ * Real.log (l : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2, hev_const] with l hl hc
    have hl1 : 1 ≤ l := by omega
    have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpsi_pos : 0 < (l : ℝ) ^ ψ := Real.rpow_pos_of_pos hl' ψ
    have hWpsi_pos : 0 < W₁ * (l : ℝ) ^ ψ := mul_pos hW hpsi_pos
    obtain ⟨hc_lo, hc_hi⟩ := abs_le.mp hc
    rw [beamformingLinkRate_exact_log hl1 hM hP₀]
    constructor
    · calc
        W₁ * (υ * (l : ℝ) ^ ψ * Real.log (l : ℝ))
            = (W₁ * (l : ℝ) ^ ψ) * (υ * Real.log (l : ℝ)) := by ring
        _ ≤ (W₁ * (l : ℝ) ^ ψ) * (2 * υ * Real.log (l : ℝ) + c) :=
            mul_le_mul_of_nonneg_left (by linarith) hWpsi_pos.le
    · calc
        (W₁ * (l : ℝ) ^ ψ) * (2 * υ * Real.log (l : ℝ) + c)
            ≤ (W₁ * (l : ℝ) ^ ψ) * (3 * (υ * Real.log (l : ℝ))) :=
              mul_le_mul_of_nonneg_left (by linarith) hWpsi_pos.le
        _ = (3 * W₁) * (υ * (l : ℝ) ^ ψ * Real.log (l : ℝ)) := by ring
  refine ⟨IsBigO.of_bound (3 * W₁) ?_, IsBigO.of_bound W₁⁻¹ ?_⟩
  · filter_upwards [eventually_ge_atTop 2, hev_bounds] with l hl ⟨hlo, hhi⟩
    have hl_gt_one : (1 : ℝ) < (l : ℝ) := Nat.one_lt_cast.mpr (by omega)
    have hrhs_pos : 0 < υ * (l : ℝ) ^ ψ * Real.log (l : ℝ) :=
      mul_pos (mul_pos hυ (Real.rpow_pos_of_pos (zero_lt_one.trans hl_gt_one) ψ))
        (Real.log_pos hl_gt_one)
    have hlhs_nonneg :
        0 ≤ tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀) :=
      le_trans (mul_nonneg hW.le hrhs_pos.le) hlo
    rw [Real.norm_of_nonneg hlhs_nonneg, Real.norm_of_nonneg hrhs_pos.le]
    exact hhi
  · filter_upwards [eventually_ge_atTop 2, hev_bounds] with l hl ⟨hlo, _⟩
    have hl_gt_one : (1 : ℝ) < (l : ℝ) := Nat.one_lt_cast.mpr (by omega)
    have hrhs_pos : 0 < υ * (l : ℝ) ^ ψ * Real.log (l : ℝ) :=
      mul_pos (mul_pos hυ (Real.rpow_pos_of_pos (zero_lt_one.trans hl_gt_one) ψ))
        (Real.log_pos hl_gt_one)
    have hlhs_nonneg :
        0 ≤ tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀) :=
      le_trans (mul_nonneg hW.le hrhs_pos.le) hlo
    rw [Real.norm_of_nonneg hrhs_pos.le, Real.norm_of_nonneg hlhs_nonneg]
    calc
      υ * (l : ℝ) ^ ψ * Real.log (l : ℝ)
          = W₁⁻¹ * (W₁ * (υ * (l : ℝ) ^ ψ * Real.log (l : ℝ))) := by
            rw [inv_mul_cancel_left₀ hW.ne']
      _ ≤ W₁⁻¹ * (tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀)) :=
          mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hW.le)

/-- Asymptotic logarithmic scaling `R_l^{(L, BF)} = Θ(υ * l^ψ * log l)` when the tier received
power thresholds `P_l⁰ l` vary within uniform positive bounds `0 < P_min ≤ P_l⁰ l ≤ P_max`. -/
theorem beamformingLinkRate_tierPower_isTheta {W₁ ψ M₁ υ P_min P_max : ℝ} {P₀ : ℕ → ℝ}
    (hW : 0 < W₁) (hυ : 0 < υ) (hM : 0 < M₁) (hP_min : 0 < P_min)
    (hP_lo : ∀ l, 1 ≤ l → P_min ≤ P₀ l) (hP_hi : ∀ l, 1 ≤ l → P₀ l ≤ P_max) :
    (fun l : ℕ ↦ tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀ l)) =Θ[atTop]
      fun l : ℕ ↦ υ * (l : ℝ) ^ ψ * Real.log (l : ℝ) := by
  have hP_max : 0 < P_max := lt_of_lt_of_le hP_min (le_trans (hP_lo 1 le_rfl) (hP_hi 1 le_rfl))
  have hlo_theta := beamformingLinkRate_isTheta (ψ := ψ) hW hυ hM hP_min
  have hhi_theta := beamformingLinkRate_isTheta (ψ := ψ) hW hυ hM hP_max
  have hev_sand : ∀ᶠ l : ℕ in atTop,
      tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P_min) ≤
          tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀ l) ∧
        tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀ l) ≤
          tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P_max) := by
    filter_upwards [eventually_ge_atTop 1] with l hl
    have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcoeff_pos : 0 < M₁ ^ 2 * (l : ℝ) ^ (2 * υ) :=
      mul_pos (sq_pos_of_pos hM) (Real.rpow_pos_of_pos hl' (2 * υ))
    have hbw_nonneg : 0 ≤ tierBandwidth W₁ ψ l := by
      rw [tierBandwidth_def]
      exact mul_nonneg hW.le (Real.rpow_nonneg hl'.le ψ)
    constructor
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (mul_pos hcoeff_pos hP_min)
          (mul_le_mul_of_nonneg_left (hP_lo l hl) hcoeff_pos.le)) hbw_nonneg
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (mul_pos hcoeff_pos (lt_of_lt_of_le hP_min (hP_lo l hl)))
          (mul_le_mul_of_nonneg_left (hP_hi l hl) hcoeff_pos.le)) hbw_nonneg
  have hev_min_nonneg : ∀ᶠ l : ℕ in atTop,
      0 ≤ tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P_min) := by
    let c₀ : ℝ := Real.log (M₁ ^ 2 * P_min)
    have hlog_tendsto : Tendsto (fun l : ℕ ↦ Real.log (l : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 2,
      Filter.tendsto_atTop.mp hlog_tendsto (|c₀| / υ)] with l hl hc
    have hl1 : 1 ≤ l := by omega
    have hl_gt_one : (1 : ℝ) < (l : ℝ) := Nat.one_lt_cast.mpr (by omega)
    have hl' : (0 : ℝ) < (l : ℝ) := zero_lt_one.trans hl_gt_one
    have hc_le : |c₀| ≤ υ * Real.log (l : ℝ) := (div_le_iff₀' hυ).mp hc
    obtain ⟨hc_lo, _⟩ := abs_le.mp hc_le
    have hlog_pos : 0 < Real.log (l : ℝ) := Real.log_pos hl_gt_one
    rw [beamformingLinkRate_exact_log hl1 hM hP_min]
    exact mul_nonneg (mul_nonneg hW.le (Real.rpow_nonneg hl'.le ψ)) (by linarith)
  refine ⟨?_, ?_⟩
  · obtain ⟨C, _, hC_ev⟩ := hhi_theta.isBigO.exists_pos
    refine IsBigO.of_bound C ?_
    filter_upwards [hev_min_nonneg, hev_sand, hC_ev.bound] with l hmin ⟨hlo, hhi⟩ hbound
    have hmid_nonneg :
        0 ≤ tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀ l) :=
      le_trans hmin hlo
    have hmax_nonneg :
        0 ≤ tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P_max) :=
      le_trans hmid_nonneg hhi
    rw [Real.norm_of_nonneg hmid_nonneg]
    rw [Real.norm_of_nonneg hmax_nonneg] at hbound
    exact le_trans hhi hbound
  · obtain ⟨C, hC_pos, hC_ev⟩ := hlo_theta.isBigO_symm.exists_pos
    refine IsBigO.of_bound C ?_
    filter_upwards [hev_min_nonneg, hev_sand, hC_ev.bound] with l hmin ⟨hlo, _⟩ hbound
    have hmid_nonneg :
        0 ≤ tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀ l) :=
      le_trans hmin hlo
    rw [Real.norm_of_nonneg hmin] at hbound
    rw [Real.norm_of_nonneg hmid_nonneg]
    exact le_trans hbound (mul_le_mul_of_nonneg_left hlo hC_pos.le)

/-- Tier-`l` end-to-end throughput scaling
`R_l^{(BF)}(n) = Θ(υ * l^(ψ + 2 * υ / α_tier l - k) * log l)` under `O(1)` interfering cells
and `Θ(l^(k - 2 * υ / α_tier l))` relay load for tier-dependent path-loss exponents
`α_tier` (Eq. (33)). -/
theorem tierEndToEndRate_BF_tier_isTheta {W₁ ψ υ k : ℝ} {c_max : ℕ}
    {α_tier R_L Z_U : ℕ → ℝ} {Δc : ℕ → ℕ}
    (_hW : 0 < W₁) (_hυ : 0 < υ)
    (hR : R_L =Θ[atTop] fun l : ℕ ↦ υ * (l : ℝ) ^ ψ * Real.log (l : ℝ))
    (hΔc : ∀ l, 1 ≤ l → Δc l ≤ c_max)
    (hZ : Z_U =Θ[atTop] fun l : ℕ ↦ (l : ℝ) ^ (k - 2 * υ / α_tier l)) :
    (fun l : ℕ ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l)) =Θ[atTop]
      fun l : ℕ ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ) := by
  have hc_pos : (0 : ℝ) < 1 + (c_max : ℝ) := by positivity
  have hΔc_theta : (fun l : ℕ ↦ 1 + (Δc l : ℝ)) =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine ⟨IsBigO.of_bound (1 + (c_max : ℝ)) ?_, IsBigO.of_bound 1 ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with l hl
      have hnonneg : (0 : ℝ) ≤ 1 + (Δc l : ℝ) := by positivity
      have hle : 1 + (Δc l : ℝ) ≤ 1 + (c_max : ℝ) := by
        exact_mod_cast Nat.add_le_add_left (hΔc l hl) 1
      rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg zero_le_one, mul_one]
      exact hle
    · filter_upwards [eventually_ge_atTop 1] with l _
      have hge : (1 : ℝ) ≤ 1 + (Δc l : ℝ) := by
        have : (0 : ℝ) ≤ (Δc l : ℝ) := Nat.cast_nonneg _
        linarith
      rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (by positivity), one_mul]
      exact hge
  have hden :
      (fun l : ℕ ↦ (1 + (Δc l : ℝ)) * Z_U l) =Θ[atTop]
        fun l : ℕ ↦ (l : ℝ) ^ (k - 2 * υ / α_tier l) := by
    simpa [one_mul] using hΔc_theta.mul hZ
  have hdiv := hR.div hden
  have heq_rate : (fun l : ℕ ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l)) =
      fun l : ℕ ↦ R_L l / ((1 + (Δc l : ℝ)) * Z_U l) := by
    funext l
    exact tierEndToEndRate_def (R_L l) (Δc l) (Z_U l)
  rw [heq_rate]
  refine hdiv.trans_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    (υ * (l : ℝ) ^ ψ * Real.log (l : ℝ)) / (l : ℝ) ^ (k - 2 * υ / α_tier l)
        = υ * ((l : ℝ) ^ ψ / (l : ℝ) ^ (k - 2 * υ / α_tier l)) * Real.log (l : ℝ) := by
          ring
    _ = υ * (l : ℝ) ^ (ψ - (k - 2 * υ / α_tier l)) * Real.log (l : ℝ) := by
          rw [← Real.rpow_sub hl']
    _ = υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ) := by
          rw [sub_sub_eq_add_sub]

/-- Tier-`l` end-to-end throughput scaling `R_l^{(BF)}(n) = Θ(υ * l^(ψ + 2 * υ / α - k) * log l)`
under `O(1)` interfering cells and `Θ(l^(k - 2 * υ / α))` relay load (Eq. (33)). -/
theorem tierEndToEndRate_BF_isTheta {W₁ ψ υ k α : ℝ} {c_max : ℕ}
    {R_L Z_U : ℕ → ℝ} {Δc : ℕ → ℕ}
    (hW : 0 < W₁) (hυ : 0 < υ) (_hα : 0 < α)
    (hR : R_L =Θ[atTop] fun l : ℕ ↦ υ * (l : ℝ) ^ ψ * Real.log (l : ℝ))
    (hΔc : ∀ l, 1 ≤ l → Δc l ≤ c_max)
    (hZ : Z_U =Θ[atTop] fun l : ℕ ↦ (l : ℝ) ^ (k - 2 * υ / α)) :
    (fun l : ℕ ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l)) =Θ[atTop]
      fun l : ℕ ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (l : ℝ) :=
  tierEndToEndRate_BF_tier_isTheta (α_tier := fun _ ↦ α) hW hυ hR hΔc hZ

/-! ### 4. Multi-Tier Beamforming Per-Node Throughput (Theorem 3) -/

/-- Decomposition of the multi-tier throughput `multiTierThroughput` on `1 ≤ l ≤ L` (for `L ≥ 2`)
into the minimum of the base-tier throughput `f 1` and the infimum over tiers `2 ≤ l ≤ L`. -/
theorem multiTierThroughput_eq_min_one_ge_two {L : ℕ} (hL1 : 1 ≤ L) (hL2 : 2 ≤ L)
    (f : ℕ → ℝ) :
    multiTierThroughput hL1 f =
      min (f 1) ((Finset.Icc 2 L).inf' (Finset.nonempty_Icc.mpr hL2) f) := by
  have hsplit : Finset.Icc 1 L = insert 1 (Finset.Icc 2 L) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [multiTierThroughput_def]
  simp only [hsplit]
  rw [Finset.inf'_insert (Finset.nonempty_Icc.mpr hL2)]

/-- Uniform two-sided bounds for the multi-tier beamforming per-node throughput over tiers
`2 ≤ l ≤ L` for every `L ≥ 2`. -/
theorem multiTierThroughput_BF_ge_two_bounds {ψ υ k c₁ c₂ : ℝ}
    {α_tier R_L Z_U : ℕ → ℝ} {Δc : ℕ → ℕ}
    (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hbound : ∀ l : ℕ, 2 ≤ l →
      c₁ * (υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ)) ≤
          tierEndToEndRate (R_L l) (Δc l) (Z_U l) ∧
        tierEndToEndRate (R_L l) (Δc l) (Z_U l) ≤
          c₂ * (υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ)))
    {L : ℕ} (hL : 2 ≤ L) :
    c₁ * ((Finset.Icc 2 L).inf' (Finset.nonempty_Icc.mpr hL)
          (fun l ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ))) ≤
        (Finset.Icc 2 L).inf' (Finset.nonempty_Icc.mpr hL)
          (fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l)) ∧
      (Finset.Icc 2 L).inf' (Finset.nonempty_Icc.mpr hL)
          (fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l)) ≤
        c₂ * ((Finset.Icc 2 L).inf' (Finset.nonempty_Icc.mpr hL)
          (fun l ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ))) := by
  have hc₂ : 0 ≤ c₂ := le_trans hc₁.le hc
  let hs := Finset.nonempty_Icc.mpr hL
  let g : ℕ → ℝ := fun l ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ)
  let r : ℕ → ℝ := fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l)
  constructor
  · rw [Finset.le_inf'_iff]
    intro l hl
    have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
    exact le_trans (mul_le_mul_of_nonneg_left (Finset.inf'_le g hl) hc₁.le) (hbound l hl2).1
  · obtain ⟨l₀, hl₀, hmin⟩ := Finset.exists_mem_eq_inf' hs g
    have hl₀2 : 2 ≤ l₀ := (Finset.mem_Icc.mp hl₀).1
    calc
      (Finset.Icc 2 L).inf' hs r ≤ r l₀ := Finset.inf'_le r hl₀
      _ ≤ c₂ * g l₀ := (hbound l₀ hl₀2).2
      _ = c₂ * (Finset.Icc 2 L).inf' hs g := by rw [← hmin]

/-- **Theorem 3 (Beamforming, tiers `2 ≤ l ≤ L(n)`)**: Under uniform
`Θ(υ * l^(ψ + 2 * υ / α_l - k) * log l)` per-tier end-to-end rate bounds for `l ≥ 2`, the
minimum beamforming throughput across tiers `2 ≤ l ≤ L(n)` scales as
`Θ(min_{2 ≤ l ≤ L(n)} υ * l^(ψ + 2 * υ / α_l - k) * log l)` for any tier-count schedule
`L(n) ≥ 2`. -/
theorem thm_multiTier_beamforming_throughput_ge_two {ψ υ k c₁ c₂ : ℝ}
    {α_tier R_L Z_U : ℕ → ℝ} {Δc : ℕ → ℕ}
    (hυ : 0 < υ) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hbound : ∀ l : ℕ, 2 ≤ l →
      c₁ * (υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ)) ≤
          tierEndToEndRate (R_L l) (Δc l) (Z_U l) ∧
        tierEndToEndRate (R_L l) (Δc l) (Z_U l) ≤
          c₂ * (υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ)))
    {L : ℕ → ℕ} (hL : ∀ n, 2 ≤ L n) :
    (fun n : ℕ ↦ (Finset.Icc 2 (L n)).inf' (Finset.nonempty_Icc.mpr (hL n))
        (fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l))) =Θ[atTop]
      fun n : ℕ ↦ (Finset.Icc 2 (L n)).inf' (Finset.nonempty_Icc.mpr (hL n))
        (fun l ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ)) := by
  refine ⟨IsBigO.of_bound c₂ ?_, IsBigO.of_bound c₁⁻¹ ?_⟩
  · refine Eventually.of_forall fun n ↦ ?_
    obtain ⟨hlo, hhi⟩ := multiTierThroughput_BF_ge_two_bounds hc₁ hc hbound (hL n)
    have hB_pos : 0 < (Finset.Icc 2 (L n)).inf' (Finset.nonempty_Icc.mpr (hL n))
        (fun l ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ)) := by
      rw [Finset.lt_inf'_iff]
      intro l hl
      have hl_gt_one : (1 : ℝ) < (l : ℝ) :=
        Nat.one_lt_cast.mpr (by have := (Finset.mem_Icc.mp hl).1; omega)
      exact mul_pos (mul_pos hυ (Real.rpow_pos_of_pos (zero_lt_one.trans hl_gt_one) _))
        (Real.log_pos hl_gt_one)
    have hA_nonneg : 0 ≤ (Finset.Icc 2 (L n)).inf' (Finset.nonempty_Icc.mpr (hL n))
        (fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l)) :=
      le_trans (mul_nonneg hc₁.le hB_pos.le) hlo
    rw [Real.norm_of_nonneg hA_nonneg, Real.norm_of_nonneg hB_pos.le]
    exact hhi
  · refine Eventually.of_forall fun n ↦ ?_
    obtain ⟨hlo, _⟩ := multiTierThroughput_BF_ge_two_bounds hc₁ hc hbound (hL n)
    have hB_pos : 0 < (Finset.Icc 2 (L n)).inf' (Finset.nonempty_Icc.mpr (hL n))
        (fun l ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ)) := by
      rw [Finset.lt_inf'_iff]
      intro l hl
      have hl_gt_one : (1 : ℝ) < (l : ℝ) :=
        Nat.one_lt_cast.mpr (by have := (Finset.mem_Icc.mp hl).1; omega)
      exact mul_pos (mul_pos hυ (Real.rpow_pos_of_pos (zero_lt_one.trans hl_gt_one) _))
        (Real.log_pos hl_gt_one)
    have hA_nonneg : 0 ≤ (Finset.Icc 2 (L n)).inf' (Finset.nonempty_Icc.mpr (hL n))
        (fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l)) :=
      le_trans (mul_nonneg hc₁.le hB_pos.le) hlo
    rw [Real.norm_of_nonneg hB_pos.le, Real.norm_of_nonneg hA_nonneg]
    calc
      (Finset.Icc 2 (L n)).inf' (Finset.nonempty_Icc.mpr (hL n))
          (fun l ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ))
          = c₁⁻¹ * (c₁ * (Finset.Icc 2 (L n)).inf' (Finset.nonempty_Icc.mpr (hL n))
              (fun l ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ))) := by
            rw [inv_mul_cancel_left₀ hc₁.ne']
      _ ≤ c₁⁻¹ * (Finset.Icc 2 (L n)).inf' (Finset.nonempty_Icc.mpr (hL n))
            (fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l)) :=
          mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hc₁.le)

/-- Private helper: promotes an asymptotic `=Θ[atTop]` equivalence between positive functions
`f` and `g` on `2 ≤ l` to uniform two-sided constant bounds for all `2 ≤ l`. -/
private lemma uniform_bounds_ge_two_of_isTheta {f g : ℕ → ℝ}
    (hf_pos : ∀ l, 2 ≤ l → 0 < f l) (hg_pos : ∀ l, 2 ≤ l → 0 < g l)
    (hΘ : f =Θ[atTop] g) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ l, 2 ≤ l → c₁ * g l ≤ f l ∧ f l ≤ c₂ * g l := by
  obtain ⟨c₂', hc₂'_pos, hc₂'_ev⟩ := hΘ.isBigO.exists_pos
  obtain ⟨c₁_inv, hc₁_inv_pos, hc₁_inv_ev⟩ := hΘ.isBigO_symm.exists_pos
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hc₂'_ev.bound
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hc₁_inv_ev.bound
  let N₀ := max 2 (max N₁ N₂)
  let s := Finset.Icc 2 N₀
  have hs : s.Nonempty := Finset.nonempty_Icc.mpr (le_max_left 2 _)
  let ratio : ℕ → ℝ := fun l ↦ f l / g l
  have hratio_pos : ∀ l ∈ s, 0 < ratio l := by
    intro l hl
    have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
    exact div_pos (hf_pos l hl2) (hg_pos l hl2)
  let c₁ := min c₁_inv⁻¹ (s.inf' hs ratio)
  let c₂ := max c₂' (s.sup' hs ratio)
  have hc₁_pos : 0 < c₁ :=
    lt_min (inv_pos.mpr hc₁_inv_pos) ((Finset.lt_inf'_iff hs).mpr hratio_pos)
  have hc₁_le_c₂ : c₁ ≤ c₂ := by
    have h2_mem : 2 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 2 _⟩
    exact le_trans (le_trans (min_le_right _ _) (Finset.inf'_le ratio h2_mem))
      (le_trans (Finset.le_sup' ratio h2_mem) (le_max_right _ _))
  refine ⟨c₁, c₂, hc₁_pos, hc₁_le_c₂, fun l hl ↦ ?_⟩
  have hg_l : 0 < g l := hg_pos l hl
  by_cases hlN : l ≤ N₀
  · have hmem : l ∈ s := Finset.mem_Icc.mpr ⟨hl, hlN⟩
    have hlo_r : c₁ ≤ ratio l := le_trans (min_le_right _ _) (Finset.inf'_le ratio hmem)
    have hhi_r : ratio l ≤ c₂ := le_trans (Finset.le_sup' ratio hmem) (le_max_right _ _)
    exact ⟨(le_div_iff₀ hg_l).mp hlo_r, (div_le_iff₀ hg_l).mp hhi_r⟩
  · push Not at hlN
    have hl1 : N₁ ≤ l := le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 2 _)) hlN.le
    have hl2 : N₂ ≤ l := le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 2 _)) hlN.le
    have hhi_norm := hN₁ l hl1
    have hlo_norm := hN₂ l hl2
    rw [Real.norm_of_nonneg (hf_pos l hl).le, Real.norm_of_nonneg hg_l.le] at hhi_norm hlo_norm
    constructor
    · have h1 : c₁_inv⁻¹ * g l ≤ f l := by
        calc
          c₁_inv⁻¹ * g l ≤ c₁_inv⁻¹ * (c₁_inv * f l) :=
            mul_le_mul_of_nonneg_left hlo_norm (inv_nonneg.mpr hc₁_inv_pos.le)
          _ = f l := inv_mul_cancel_left₀ hc₁_inv_pos.ne' _
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hg_l.le) h1
    · exact le_trans hhi_norm (mul_le_mul_of_nonneg_right (le_max_left _ _) hg_l.le)

/-- End-to-end derivation of Theorem 3 over tiers `2 ≤ l ≤ L(n)` with tier-dependent path-loss
exponents `α_tier` and received power thresholds `P₀` (Eqs. (32)–(34)). -/
theorem thm_multiTier_beamforming_throughput_ge_two_tier_of_isTheta
    {W₁ ψ M₁ υ k P_min P_max : ℝ} {c_max : ℕ}
    {P₀ α_tier R_L Z_U : ℕ → ℝ} {Δc : ℕ → ℕ}
    (hW : 0 < W₁) (hυ : 0 < υ) (hM : 0 < M₁) (hP_min : 0 < P_min)
    (hP_lo : ∀ l, 1 ≤ l → P_min ≤ P₀ l) (hP_hi : ∀ l, 1 ≤ l → P₀ l ≤ P_max)
    (hR_pos : ∀ l, 2 ≤ l → 0 < R_L l)
    (hR : R_L =Θ[atTop]
      fun l : ℕ ↦ tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀ l))
    (hΔc : ∀ l, 2 ≤ l → Δc l ≤ c_max)
    (hZ_pos : ∀ l, 2 ≤ l → 0 < Z_U l)
    (hZ : Z_U =Θ[atTop] fun l : ℕ ↦ (l : ℝ) ^ (k - 2 * υ / α_tier l))
    {L : ℕ → ℕ} (hL : ∀ n, 2 ≤ L n) :
    (fun n : ℕ ↦ (Finset.Icc 2 (L n)).inf' (Finset.nonempty_Icc.mpr (hL n))
        (fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l))) =Θ[atTop]
      fun n : ℕ ↦ (Finset.Icc 2 (L n)).inf' (Finset.nonempty_Icc.mpr (hL n))
        (fun l ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ)) := by
  have hlink : R_L =Θ[atTop] fun l : ℕ ↦ υ * (l : ℝ) ^ ψ * Real.log (l : ℝ) :=
    hR.trans (beamformingLinkRate_tierPower_isTheta hW hυ hM hP_min hP_lo hP_hi)
  have hΔc' : ∀ l, 1 ≤ l → (if 2 ≤ l then Δc l else 0) ≤ c_max := by
    intro l _
    split_ifs with hl2
    · exact hΔc l hl2
    · exact Nat.zero_le c_max
  have htier_aux := tierEndToEndRate_BF_tier_isTheta (k := k) hW hυ hlink hΔc' hZ
  have htier :
      (fun l : ℕ ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l)) =Θ[atTop]
        fun l : ℕ ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ) := by
    refine (htier_aux.symm.trans_eventuallyEq ?_).symm
    filter_upwards [eventually_ge_atTop 2] with l hl
    simp [hl]
  have hrate_pos : ∀ l, 2 ≤ l → 0 < tierEndToEndRate (R_L l) (Δc l) (Z_U l) := by
    intro l hl
    rw [tierEndToEndRate_def]
    exact div_pos (hR_pos l hl) (mul_pos (by positivity) (hZ_pos l hl))
  have htarget_pos : ∀ l : ℕ, 2 ≤ l →
      0 < υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ) := by
    intro l hl
    have hl_gt_one : (1 : ℝ) < (l : ℝ) := Nat.one_lt_cast.mpr (by omega)
    exact mul_pos (mul_pos hυ (Real.rpow_pos_of_pos (zero_lt_one.trans hl_gt_one) _))
      (Real.log_pos hl_gt_one)
  obtain ⟨c₁, c₂, hc₁_pos, hc₁_le_c₂, hbound⟩ :=
    uniform_bounds_ge_two_of_isTheta hrate_pos htarget_pos htier
  exact thm_multiTier_beamforming_throughput_ge_two hυ hc₁_pos hc₁_le_c₂ hbound hL

/-- End-to-end derivation of Theorem 3 over tiers `2 ≤ l ≤ L(n)` for constant path-loss exponent
`α` and received power threshold `P₀` (matching Section V.B). -/
theorem thm_multiTier_beamforming_throughput_ge_two_of_isTheta
    {W₁ ψ M₁ υ k α P₀ : ℝ} {c_max : ℕ}
    {R_L Z_U : ℕ → ℝ} {Δc : ℕ → ℕ}
    (hW : 0 < W₁) (hυ : 0 < υ) (hM : 0 < M₁) (hP₀ : 0 < P₀) (_hα : 0 < α)
    (hR_pos : ∀ l, 2 ≤ l → 0 < R_L l)
    (hR : R_L =Θ[atTop]
      fun l : ℕ ↦ tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀))
    (hΔc : ∀ l, 2 ≤ l → Δc l ≤ c_max)
    (hZ_pos : ∀ l, 2 ≤ l → 0 < Z_U l)
    (hZ : Z_U =Θ[atTop] fun l : ℕ ↦ (l : ℝ) ^ (k - 2 * υ / α))
    {L : ℕ → ℕ} (hL : ∀ n, 2 ≤ L n) :
    (fun n : ℕ ↦ (Finset.Icc 2 (L n)).inf' (Finset.nonempty_Icc.mpr (hL n))
        (fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l))) =Θ[atTop]
      fun n : ℕ ↦ (Finset.Icc 2 (L n)).inf' (Finset.nonempty_Icc.mpr (hL n))
        (fun l ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (l : ℝ)) :=
  thm_multiTier_beamforming_throughput_ge_two_tier_of_isTheta
    (P₀ := fun _ ↦ P₀) (α_tier := fun _ ↦ α) hW hυ hM hP₀
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hR_pos hR hΔc hZ_pos hZ hL

/-- **Theorem 3 (Beamforming, full tier range `1 ≤ l ≤ L`)**: Using the
un-approximated logarithmic link rate
`R_exact l = tierBandwidth W₁ ψ l * Real.log (M₁^2 * l^(2 * υ) * P_l^0 l)` across all tiers
`1 ≤ l ≤ L`:
1. The base-tier (`l = 1`) end-to-end rate equals
   `W₁ * Real.log (M₁^2 * P_1^0) / ((1 + Δc 1) * Z_U 1)` and is strictly positive whenever
   `0 < W₁`, `1 < M₁^2 * P_1^0`, and `0 < Z_U 1`.
2. For every `L ≥ 1`, the full multi-tier throughput `multiTierThroughput` across `1 ≤ l ≤ L`
   is strictly positive.
3. For every `L ≥ 2`, `multiTierThroughput` across `1 ≤ l ≤ L` is sandwiched between
   `min (R_1) (c₁ * inf'_{2 ≤ l ≤ L} (υ * l^(ψ + 2 * υ / α_l - k) * log l))` and
   `min (R_1) (c₂ * inf'_{2 ≤ l ≤ L} (υ * l^(ψ + 2 * υ / α_l - k) * log l))`. -/
theorem thm_multiTier_beamforming_throughput_exact {W₁ ψ M₁ υ k c₁ c₂ : ℝ}
    {P₀ α_tier Z_U : ℕ → ℝ} {Δc : ℕ → ℕ}
    (hW : 0 < W₁) (hυ : 0 < υ) (hMP₁ : 1 < M₁ ^ 2 * P₀ 1)
    (hZ₁ : 0 < Z_U 1) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hbound : ∀ l : ℕ, 2 ≤ l →
      c₁ * (υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ)) ≤
          tierEndToEndRate
            (tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀ l))
            (Δc l) (Z_U l) ∧
        tierEndToEndRate
            (tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀ l))
            (Δc l) (Z_U l) ≤
          c₂ * (υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ))) :
    let R_tier : ℕ → ℝ := fun l ↦
      tierEndToEndRate
        (tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀ l))
        (Δc l) (Z_U l)
    R_tier 1 = W₁ * Real.log (M₁ ^ 2 * P₀ 1) / ((1 + (Δc 1 : ℝ)) * Z_U 1) ∧
      0 < R_tier 1 ∧
      (∀ {L : ℕ} (hL : 1 ≤ L), 0 < multiTierThroughput hL R_tier) ∧
      (∀ {L : ℕ} (hL1 : 1 ≤ L) (hL2 : 2 ≤ L),
        min (R_tier 1) (c₁ * (Finset.Icc 2 L).inf' (Finset.nonempty_Icc.mpr hL2)
          (fun l ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ))) ≤
          multiTierThroughput hL1 R_tier ∧
        multiTierThroughput hL1 R_tier ≤
          min (R_tier 1) (c₂ * (Finset.Icc 2 L).inf' (Finset.nonempty_Icc.mpr hL2)
            (fun l ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ)))) := by
  intro R_tier
  have hrate1_eq : R_tier 1 = W₁ * Real.log (M₁ ^ 2 * P₀ 1) / ((1 + (Δc 1 : ℝ)) * Z_U 1) := by
    dsimp [R_tier]
    rw [tierEndToEndRate_def, Nat.cast_one,
      (beamformingLinkRate_one (ψ := ψ) (υ := υ) hW hMP₁).1]
  have hrate1_pos : 0 < R_tier 1 := by
    rw [hrate1_eq]
    exact div_pos (mul_pos hW (Real.log_pos hMP₁)) (mul_pos (by positivity) hZ₁)
  refine ⟨hrate1_eq, hrate1_pos, ?_, ?_⟩
  · intro L hL
    rw [multiTierThroughput_def, Finset.lt_inf'_iff]
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    rcases eq_or_lt_of_le hl1 with rfl | hl_gt
    · exact hrate1_pos
    · have hl2 : 2 ≤ l := hl_gt
      have hl_gt_one : (1 : ℝ) < (l : ℝ) := Nat.one_lt_cast.mpr hl2
      have htarget_pos :
          0 < υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ) :=
        mul_pos (mul_pos hυ (Real.rpow_pos_of_pos (zero_lt_one.trans hl_gt_one) _))
          (Real.log_pos hl_gt_one)
      exact lt_of_lt_of_le (mul_pos hc₁ htarget_pos) (hbound l hl2).1
  · intro L hL1 hL2
    rw [multiTierThroughput_eq_min_one_ge_two hL1 hL2]
    obtain ⟨hlo, hhi⟩ := multiTierThroughput_BF_ge_two_bounds hc₁ hc hbound hL2
    exact ⟨min_le_min_left (R_tier 1) hlo, min_le_min_left (R_tier 1) hhi⟩

/-- **Theorem 3 (Beamforming, full tier range `1 ≤ l ≤ L(n)`, end-to-end `=Θ[atTop]`)**:
Combining `beamformingLinkRate_tierPower_isTheta`, `tierEndToEndRate_BF_tier_isTheta`, and
`thm_multiTier_beamforming_throughput_exact` for tier-dependent `α_tier` and `P₀`, the exact
multi-tier beamforming throughput over `1 ≤ l ≤ L(n)` is strictly positive for all `n` and
scales as `Θ(min (R_1) (inf'_{2 ≤ l ≤ L(n)} υ * l^(ψ + 2 * υ / α_l - k) * log l))`. -/
theorem thm_multiTier_beamforming_throughput_exact_of_isTheta
    {W₁ ψ M₁ υ k P_min P_max : ℝ} {c_max : ℕ}
    {P₀ α_tier Z_U : ℕ → ℝ} {Δc : ℕ → ℕ}
    (hW : 0 < W₁) (hυ : 0 < υ) (hM : 0 < M₁) (hP_min : 0 < P_min)
    (hP_lo : ∀ l, 1 ≤ l → P_min ≤ P₀ l) (hP_hi : ∀ l, 1 ≤ l → P₀ l ≤ P_max)
    (hMP_gt : ∀ l : ℕ, 1 ≤ l → 1 < M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀ l)
    (hΔc : ∀ l, 1 ≤ l → Δc l ≤ c_max)
    (hZ_pos : ∀ l, 1 ≤ l → 0 < Z_U l)
    (hZ : Z_U =Θ[atTop] fun l : ℕ ↦ (l : ℝ) ^ (k - 2 * υ / α_tier l))
    {L : ℕ → ℕ} (hL : ∀ n, 2 ≤ L n) :
    let R_tier : ℕ → ℝ := fun l ↦
      tierEndToEndRate
        (tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀ l))
        (Δc l) (Z_U l)
    R_tier 1 = W₁ * Real.log (M₁ ^ 2 * P₀ 1) / ((1 + (Δc 1 : ℝ)) * Z_U 1) ∧
      0 < R_tier 1 ∧
      (∀ n, 0 < multiTierThroughput (Nat.le_of_succ_le (hL n)) R_tier) ∧
      (fun n : ℕ ↦ multiTierThroughput (Nat.le_of_succ_le (hL n)) R_tier) =Θ[atTop]
        fun n : ℕ ↦ min (R_tier 1)
          ((Finset.Icc 2 (L n)).inf' (Finset.nonempty_Icc.mpr (hL n))
            (fun l ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ))) := by
  intro R_tier
  have hMP₁ : 1 < M₁ ^ 2 * P₀ 1 := by simpa using hMP_gt 1 le_rfl
  let R_L : ℕ → ℝ := fun l ↦
    tierBandwidth W₁ ψ l * Real.log (M₁ ^ 2 * (l : ℝ) ^ (2 * υ) * P₀ l)
  have hR_pos : ∀ l, 2 ≤ l → 0 < R_L l := by
    intro l hl
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [R_L]
    rw [tierBandwidth_def]
    exact mul_pos (mul_pos hW (Real.rpow_pos_of_pos hl_pos _))
      (Real.log_pos (hMP_gt l (by omega)))
  have hlink : R_L =Θ[atTop] fun l : ℕ ↦ υ * (l : ℝ) ^ ψ * Real.log (l : ℝ) :=
    beamformingLinkRate_tierPower_isTheta hW hυ hM hP_min hP_lo hP_hi
  have htier :
      R_tier =Θ[atTop]
        fun l : ℕ ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ) :=
    tierEndToEndRate_BF_tier_isTheta (k := k) hW hυ hlink hΔc hZ
  have hrate_pos : ∀ l, 2 ≤ l → 0 < R_tier l := by
    intro l hl
    dsimp only [R_tier]
    rw [tierEndToEndRate_def]
    exact div_pos (hR_pos l hl) (mul_pos (by positivity) (hZ_pos l (by omega)))
  have htarget_pos : ∀ l : ℕ, 2 ≤ l →
      0 < υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ) := by
    intro l hl
    have hl_gt_one : (1 : ℝ) < (l : ℝ) := Nat.one_lt_cast.mpr (by omega)
    exact mul_pos (mul_pos hυ (Real.rpow_pos_of_pos (zero_lt_one.trans hl_gt_one) _))
      (Real.log_pos hl_gt_one)
  obtain ⟨c₁, c₂, hc₁_pos, hc₁_le_c₂, hbound⟩ :=
    uniform_bounds_ge_two_of_isTheta hrate_pos htarget_pos htier
  obtain ⟨hr1_eq, hr1_pos, hpos_all, hsand⟩ :=
    thm_multiTier_beamforming_throughput_exact hW hυ hMP₁ (hZ_pos 1 le_rfl)
      hc₁_pos hc₁_le_c₂ hbound
  refine ⟨hr1_eq, hr1_pos, fun n ↦ hpos_all (Nat.le_of_succ_le (hL n)), ?_⟩
  let c₁' : ℝ := min c₁ 1
  let c₂' : ℝ := max c₂ 1
  have hc₁'_pos : 0 < c₁' := lt_min hc₁_pos zero_lt_one
  have hc₁'_le_one : c₁' ≤ 1 := min_le_right _ _
  have hc₁'_le_c₁ : c₁' ≤ c₁ := min_le_left _ _
  have hone_le_c₂' : 1 ≤ c₂' := le_max_right _ _
  have hc₂_le_c₂' : c₂ ≤ c₂' := le_max_left _ _
  refine ⟨IsBigO.of_bound c₂' ?_, IsBigO.of_bound c₁'⁻¹ ?_⟩
  · refine Eventually.of_forall fun n ↦ ?_
    have hL1 : 1 ≤ L n := Nat.le_of_succ_le (hL n)
    let B := (Finset.Icc 2 (L n)).inf' (Finset.nonempty_Icc.mpr (hL n))
      (fun l ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ))
    have hB_pos : 0 < B := (Finset.lt_inf'_iff _).mpr fun l hl ↦
      htarget_pos l (Finset.mem_Icc.mp hl).1
    have hmin_pos : 0 < min (R_tier 1) B := lt_min hr1_pos hB_pos
    have hA_pos : 0 < multiTierThroughput hL1 R_tier := hpos_all hL1
    rw [Real.norm_of_nonneg hA_pos.le, Real.norm_of_nonneg hmin_pos.le]
    have hhi := (hsand hL1 (hL n)).2
    have hmul : min (R_tier 1) (c₂ * B) ≤ c₂' * min (R_tier 1) B := by
      rw [mul_min_of_nonneg _ _ (by positivity)]
      exact le_min (le_trans (min_le_left _ _) (le_mul_of_one_le_left hr1_pos.le hone_le_c₂'))
        (le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_right hc₂_le_c₂' hB_pos.le))
    exact le_trans hhi hmul
  · refine Eventually.of_forall fun n ↦ ?_
    have hL1 : 1 ≤ L n := Nat.le_of_succ_le (hL n)
    let B := (Finset.Icc 2 (L n)).inf' (Finset.nonempty_Icc.mpr (hL n))
      (fun l ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α_tier l - k) * Real.log (l : ℝ))
    have hB_pos : 0 < B := (Finset.lt_inf'_iff _).mpr fun l hl ↦
      htarget_pos l (Finset.mem_Icc.mp hl).1
    have hmin_pos : 0 < min (R_tier 1) B := lt_min hr1_pos hB_pos
    have hA_pos : 0 < multiTierThroughput hL1 R_tier := hpos_all hL1
    rw [Real.norm_of_nonneg hmin_pos.le, Real.norm_of_nonneg hA_pos.le]
    have hlo := (hsand hL1 (hL n)).1
    have hmul : c₁' * min (R_tier 1) B ≤ min (R_tier 1) (c₁ * B) := by
      rw [mul_min_of_nonneg _ _ hc₁'_pos.le]
      exact min_le_min (mul_le_of_le_one_left hr1_pos.le hc₁'_le_one)
        (mul_le_mul_of_nonneg_right hc₁'_le_c₁ hB_pos.le)
    calc
      min (R_tier 1) B = c₁'⁻¹ * (c₁' * min (R_tier 1) B) := by
        rw [inv_mul_cancel_left₀ hc₁'_pos.ne']
      _ ≤ c₁'⁻¹ * multiTierThroughput hL1 R_tier :=
        mul_le_mul_of_nonneg_left (le_trans hmul hlo) (inv_nonneg.mpr hc₁'_pos.le)

end Papers.arxiv_2310_20227
