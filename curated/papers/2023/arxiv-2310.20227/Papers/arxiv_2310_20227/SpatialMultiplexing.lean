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
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Spatial Multiplexing Throughput Analysis (Section IV.C.1 & Theorem 2)

This module formalizes Section IV.C.1 and Theorem 2 of Lei, Tang, and Wang,
*Achieving Scalable Capacity in Wireless Mesh Networks* (`arXiv:2310.20227v1`), under standard
Lean axioms:
1. Adjacent-tier cell area ratios `tierCellRatio` and optimal $D$-hop routing thresholds
   `tierHopThreshold` (Eq. (23)), including `(tierHopThreshold k l)^2 = tierCellRatio k l`,
   `Real.sqrt (tierCellRatio k l) = tierHopThreshold k l`, and two-sided bounds on `(1, 2^(k/2)]`.
2. Hop conservation across tier nodes and flows (Eq. (22)), exact evaluation of the expected
   spatial-multiplexing relay load `expectedTierRelayLoadSM` at `D_l = tierHopThreshold k l`, and
   its asymptotic order `Θ(l^k)` (Eqs. (22)–(24)).
3. Same-tier and inter-tier MIMO degrees of freedom, link transmission rate scaling
   `Θ(M₁ * W₁ * l^(ψ + υ))` (Eq. (26)), and tier-`l` end-to-end rate scaling `Θ(l^(ψ + υ - k))`
   under `O(1)` interfering cells (Eqs. (25)–(27)).
4. Uniform two-sided bounds and asymptotic equivalence for the multi-tier per-node throughput
   `multiTierThroughput` under spatial multiplexing (Theorem 2, Eq. (28)).

## Main declarations

* `tierCellRatio_eq_div_area`, `one_lt_tierCellRatio`, `tierCellRatio_le_two_rpow`.
* `tierHopThreshold_sq`, `sqrt_tierCellRatio`, `one_lt_tierHopThreshold`, `tierHopThreshold_le`,
  `rpow_mul_tierHopThreshold`.
* `hop_conservation_sum`, `expectedTierRelayLoadSM_at_optThreshold`,
  `expectedTierRelayLoadSM_bounds`, `expectedTierRelayLoadSM_isTheta`.
* `mimoDoF_sameTier`, `mimoDoF_interTier`, `spatialMultiplexingLinkRate_isTheta`,
  `tierEndToEndRate_SM_isTheta`.
* `multiTierThroughput_mono`, `multiTierThroughput_const_mul`, `multiTierThroughput_pos`,
  `multiTierThroughput_SM_bounds`, `thm_multiTier_spatialMultiplexing_throughput`,
  `thm_multiTier_spatialMultiplexing_throughput_of_architecture`.

## Source correspondence

* `main.tex` (`arXiv:2310.20227v1`):
  * Section IV.C (`Achievable Per-Node Throughput`, Theorem 2):
    `multiTierThroughput_SM_bounds`, `thm_multiTier_spatialMultiplexing_throughput`,
    `thm_multiTier_spatialMultiplexing_throughput_of_architecture`.
  * Section IV.C.1 (`Spatial Multiplexing`, Eqs. (21)–(28)):
    `tierCellRatio_eq_div_area`, `tierHopThreshold_sq`, `sqrt_tierCellRatio`,
    `hop_conservation_sum`, `expectedTierRelayLoadSM_at_optThreshold`,
    `expectedTierRelayLoadSM_isTheta`, `mimoDoF_sameTier`, `mimoDoF_interTier`,
    `spatialMultiplexingLinkRate_isTheta`, `tierEndToEndRate_SM_isTheta`.
-/

public section

namespace Papers.arxiv_2310_20227

open Filter Asymptotics

/-! ### 1. Cell Area Ratio & Optimal $D$-Hop Threshold (Eq. (23)) -/

/-- For every tier `l ≥ 1`, the adjacent-tier cell ratio `tierCellRatio k l` is strictly
positive. -/
theorem tierCellRatio_pos (k : ℝ) {l : ℕ} (hl : 1 ≤ l) : 0 < tierCellRatio k l := by
  rw [tierCellRatio_def]
  have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  exact Real.rpow_pos_of_pos (by positivity) k

/-- For every tier `l ≥ 1`, `tierCellRatio k l` equals the normalized cell area ratio
`tierCellArea k (l + 1) / tierCellArea k l`. -/
theorem tierCellRatio_eq_div_area (k : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    tierCellRatio k l = tierCellArea k (l + 1) / tierCellArea k l := by
  rw [tierCellRatio_def, tierCellArea_def, tierCellArea_def]
  have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase : 1 + 1 / (l : ℝ) = ((l + 1 : ℕ) : ℝ) / (l : ℝ) := by
    push_cast
    field_simp
  rw [hbase, Real.div_rpow (by positivity) hl'.le]

/-- For `k > 0` and `l ≥ 1`, the adjacent-tier cell ratio exceeds `1`. -/
theorem one_lt_tierCellRatio {k : ℝ} {l : ℕ} (hk : 0 < k) (hl : 1 ≤ l) :
    1 < tierCellRatio k l := by
  rw [tierCellRatio_def]
  have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgt : 1 < 1 + 1 / (l : ℝ) := by
    have : 0 < 1 / (l : ℝ) := one_div_pos.mpr hl'
    linarith
  exact Real.one_lt_rpow hgt hk

/-- For `k > 0` and `l ≥ 1`, the adjacent-tier cell ratio is bounded above by `2^k`. -/
theorem tierCellRatio_le_two_rpow {k : ℝ} {l : ℕ} (hk : 0 < k) (hl : 1 ≤ l) :
    tierCellRatio k l ≤ (2 : ℝ) ^ k := by
  rw [tierCellRatio_def]
  have hl_one : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl
  have hle : 1 + 1 / (l : ℝ) ≤ 2 := by
    have : 1 / (l : ℝ) ≤ 1 := div_le_one_of_le₀ hl_one (by positivity)
    linarith
  exact Real.rpow_le_rpow (by positivity) hle hk.le

/-- The optimal $D$-hop threshold `tierHopThreshold k l` is nonnegative for every `l`. -/
theorem tierHopThreshold_nonneg (k : ℝ) (l : ℕ) : 0 ≤ tierHopThreshold k l := by
  rw [tierHopThreshold_def]
  exact Real.rpow_nonneg (by positivity) _

/-- The optimal $D$-hop threshold `tierHopThreshold k l` is strictly positive for `l ≥ 1`. -/
theorem tierHopThreshold_pos (k : ℝ) {l : ℕ} (hl : 1 ≤ l) : 0 < tierHopThreshold k l := by
  rw [tierHopThreshold_def]
  have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Squared optimal $D$-hop threshold identity `(tierHopThreshold k l)^2 = tierCellRatio k l`
for `l ≥ 1` (Eq. (23)). -/
theorem tierHopThreshold_sq (k : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    (tierHopThreshold k l) ^ 2 = tierCellRatio k l := by
  rw [tierHopThreshold_def, tierCellRatio_def]
  have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnonneg : (0 : ℝ) ≤ 1 + 1 / (l : ℝ) := by positivity
  calc
    ((1 + 1 / (l : ℝ)) ^ (k / 2)) ^ 2
        = ((1 + 1 / (l : ℝ)) ^ (k / 2)) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ = (1 + 1 / (l : ℝ)) ^ ((k / 2) * ((2 : ℕ) : ℝ)) := by rw [← Real.rpow_mul hnonneg]
    _ = (1 + 1 / (l : ℝ)) ^ k := by push_cast; ring_nf

/-- Square-root characterization `Real.sqrt (tierCellRatio k l) = tierHopThreshold k l`
for `l ≥ 1` (Eq. (23)). -/
theorem sqrt_tierCellRatio (k : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    Real.sqrt (tierCellRatio k l) = tierHopThreshold k l := by
  rw [← tierHopThreshold_sq k hl, Real.sqrt_sq (tierHopThreshold_nonneg k l)]

/-- For `k > 0` and `l ≥ 1`, the optimal $D$-hop threshold satisfies `1 < tierHopThreshold k l`. -/
theorem one_lt_tierHopThreshold {k : ℝ} {l : ℕ} (hk : 0 < k) (hl : 1 ≤ l) :
    1 < tierHopThreshold k l := by
  rw [tierHopThreshold_def]
  have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgt : 1 < 1 + 1 / (l : ℝ) := by
    have : 0 < 1 / (l : ℝ) := one_div_pos.mpr hl'
    linarith
  exact Real.one_lt_rpow hgt (half_pos hk)

/-- For `k > 0` and `l ≥ 1`, the optimal $D$-hop threshold satisfies
`tierHopThreshold k l ≤ 2^(k / 2)`. -/
theorem tierHopThreshold_le {k : ℝ} {l : ℕ} (hk : 0 < k) (hl : 1 ≤ l) :
    tierHopThreshold k l ≤ (2 : ℝ) ^ (k / 2) := by
  rw [tierHopThreshold_def]
  have hl_one : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl
  have hle : 1 + 1 / (l : ℝ) ≤ 2 := by
    have : 1 / (l : ℝ) ≤ 1 := div_le_one_of_le₀ hl_one (by positivity)
    linarith
  exact Real.rpow_le_rpow (by positivity) hle (half_pos hk).le

/-- Exact algebraic identity `l^k * tierHopThreshold k l = (l^2 + l)^(k / 2)` for `l ≥ 1`. -/
theorem rpow_mul_tierHopThreshold (k : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    (l : ℝ) ^ k * tierHopThreshold k l = ((l : ℝ) ^ 2 + (l : ℝ)) ^ (k / 2) := by
  rw [tierHopThreshold_def]
  have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlk : (l : ℝ) ^ k = ((l : ℝ) ^ 2) ^ (k / 2) := by
    calc
      (l : ℝ) ^ k = (l : ℝ) ^ ((2 : ℝ) * (k / 2)) := by ring_nf
      _ = ((l : ℝ) ^ (2 : ℝ)) ^ (k / 2) := Real.rpow_mul hl'.le 2 (k / 2)
      _ = ((l : ℝ) ^ 2) ^ (k / 2) := by norm_cast
  have hprod : (l : ℝ) ^ 2 * (1 + 1 / (l : ℝ)) = (l : ℝ) ^ 2 + (l : ℝ) := by
    field_simp
  rw [hlk, ← Real.mul_rpow (by positivity) (by positivity), hprod]

/-! ### 2. Hop Conservation & Expected Relay Load under Spatial Multiplexing -/

/-- Hop-conservation sum identity across tier-`l` relay nodes and active flows (Eq. (22)):
if `∑ i, Z i = ∑ j, H j` and `1 ≤ n_l`, then `(n_l : ℝ) * ((1 / (n_l : ℝ)) * ∑ i, Z i) = ∑ j, H j`.
-/
theorem hop_conservation_sum {n_l N_l : ℕ} (hn : 1 ≤ n_l)
    (Z : Fin n_l → ℝ) (H : Fin N_l → ℝ)
    (hsum : ∑ i, Z i = ∑ j, H j) :
    (n_l : ℝ) * ((1 / (n_l : ℝ)) * ∑ i, Z i) = ∑ j, H j := by
  have hn_ne : (n_l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    (n_l : ℝ) * ((1 / (n_l : ℝ)) * ∑ i, Z i)
        = ((n_l : ℝ) * (1 / (n_l : ℝ))) * ∑ i, Z i := by ring
    _ = 1 * ∑ i, Z i := by rw [mul_one_div_cancel hn_ne]
    _ = ∑ j, H j := by rw [one_mul, hsum]

/-- Evaluation of `expectedTierRelayLoadSM` at the optimal threshold `D_l = tierHopThreshold k l`
and recurrence relation `Q_next = (1 - ξ_l) * Q_l` for `l ≥ 1`. -/
theorem expectedTierRelayLoadSM_at_optThreshold (k ζ_u ζ_s Q_l ξ_l : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    expectedTierRelayLoadSM k ζ_u ζ_s Q_l ((1 - ξ_l) * Q_l) (tierHopThreshold k l) l =
      (l : ℝ) ^ k * tierHopThreshold k l * Q_l * ((1 - ξ_l) * ζ_u + ξ_l * ζ_s) := by
  rw [expectedTierRelayLoadSM_def, sqrt_tierCellRatio k hl]
  ring

/-- Explicit two-sided constants for `expectedTierRelayLoadSM` at `D_l = tierHopThreshold k l`
for every tier `l ≥ 1`. -/
theorem expectedTierRelayLoadSM_bounds {k q_min q_max ζ_min ζ_max : ℝ}
    {Q ξ ζ_u ζ_s : ℕ → ℝ}
    (hk : 0 < k) (hq_min : 0 < q_min) (hζ_min : 0 < ζ_min)
    (hQ : ∀ l, 1 ≤ l → q_min ≤ Q l ∧ Q l ≤ q_max)
    (hξ : ∀ l, 1 ≤ l → 0 ≤ ξ l ∧ ξ l ≤ 1)
    (hζ_u : ∀ l, 1 ≤ l → ζ_min ≤ ζ_u l ∧ ζ_u l ≤ ζ_max)
    (hζ_s : ∀ l, 1 ≤ l → ζ_min ≤ ζ_s l ∧ ζ_s l ≤ ζ_max)
    {l : ℕ} (hl : 1 ≤ l) :
    (q_min * ζ_min) * (l : ℝ) ^ k ≤
        expectedTierRelayLoadSM k (ζ_u l) (ζ_s l) (Q l) ((1 - ξ l) * Q l)
          (tierHopThreshold k l) l ∧
      expectedTierRelayLoadSM k (ζ_u l) (ζ_s l) (Q l) ((1 - ξ l) * Q l)
          (tierHopThreshold k l) l ≤
        ((2 : ℝ) ^ (k / 2) * q_max * ζ_max) * (l : ℝ) ^ k := by
  rw [expectedTierRelayLoadSM_at_optThreshold k (ζ_u l) (ζ_s l) (Q l) (ξ l) hl]
  obtain ⟨hQl_lo, hQl_hi⟩ := hQ l hl
  obtain ⟨hξl_lo, hξl_hi⟩ := hξ l hl
  obtain ⟨hζu_lo, hζu_hi⟩ := hζ_u l hl
  obtain ⟨hζs_lo, hζs_hi⟩ := hζ_s l hl
  have h1ξ : 0 ≤ 1 - ξ l := sub_nonneg.mpr hξl_hi
  have hmix_lo : ζ_min ≤ (1 - ξ l) * ζ_u l + ξ l * ζ_s l := by nlinarith
  have hmix_hi : (1 - ξ l) * ζ_u l + ξ l * ζ_s l ≤ ζ_max := by nlinarith
  have hD_lo : 1 ≤ tierHopThreshold k l := (one_lt_tierHopThreshold hk hl).le
  have hD_hi : tierHopThreshold k l ≤ (2 : ℝ) ^ (k / 2) := tierHopThreshold_le hk hl
  have hlk_nonneg : 0 ≤ (l : ℝ) ^ k := Real.rpow_nonneg (Nat.cast_nonneg l) k
  have hprod_lo : q_min * ζ_min ≤
      tierHopThreshold k l * Q l * ((1 - ξ l) * ζ_u l + ξ l * ζ_s l) := by
    have hD_nonneg : 0 ≤ tierHopThreshold k l := tierHopThreshold_nonneg k l
    have h1 : 1 * q_min ≤ tierHopThreshold k l * Q l :=
      mul_le_mul hD_lo hQl_lo hq_min.le hD_nonneg
    have h2 : (1 * q_min) * ζ_min ≤
        (tierHopThreshold k l * Q l) * ((1 - ξ l) * ζ_u l + ξ l * ζ_s l) :=
      mul_le_mul h1 hmix_lo hζ_min.le (mul_nonneg hD_nonneg (le_trans hq_min.le hQl_lo))
    linarith
  have hprod_hi : tierHopThreshold k l * Q l * ((1 - ξ l) * ζ_u l + ξ l * ζ_s l) ≤
      (2 : ℝ) ^ (k / 2) * q_max * ζ_max := by
    have hQl_nonneg : 0 ≤ Q l := le_trans hq_min.le hQl_lo
    have hmix_nonneg : 0 ≤ (1 - ξ l) * ζ_u l + ξ l * ζ_s l := le_trans hζ_min.le hmix_lo
    have h1 : tierHopThreshold k l * Q l ≤ (2 : ℝ) ^ (k / 2) * q_max :=
      mul_le_mul hD_hi hQl_hi hQl_nonneg (by positivity)
    exact mul_le_mul h1 hmix_hi hmix_nonneg
      (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (le_trans (le_trans hq_min.le hQl_lo) hQl_hi))
  constructor
  · calc
      (q_min * ζ_min) * (l : ℝ) ^ k
          = (l : ℝ) ^ k * (q_min * ζ_min) := by ring
      _ ≤ (l : ℝ) ^ k * (tierHopThreshold k l * Q l * ((1 - ξ l) * ζ_u l + ξ l * ζ_s l)) :=
          mul_le_mul_of_nonneg_left hprod_lo hlk_nonneg
      _ = (l : ℝ) ^ k * tierHopThreshold k l * Q l * ((1 - ξ l) * ζ_u l + ξ l * ζ_s l) := by ring
  · calc
      (l : ℝ) ^ k * tierHopThreshold k l * Q l * ((1 - ξ l) * ζ_u l + ξ l * ζ_s l)
          = (l : ℝ) ^ k * (tierHopThreshold k l * Q l * ((1 - ξ l) * ζ_u l + ξ l * ζ_s l)) := by
            ring
      _ ≤ (l : ℝ) ^ k * ((2 : ℝ) ^ (k / 2) * q_max * ζ_max) :=
          mul_le_mul_of_nonneg_left hprod_hi hlk_nonneg
      _ = ((2 : ℝ) ^ (k / 2) * q_max * ζ_max) * (l : ℝ) ^ k := by ring

/-- Asymptotic order `E[Z_{l,i}^{(SM)}] = Θ(l^k)` for the expected per-node relay load at the
optimal $D$-hop threshold (Eq. (24)). -/
theorem expectedTierRelayLoadSM_isTheta {k q_min q_max ζ_min ζ_max : ℝ}
    {Q ξ ζ_u ζ_s : ℕ → ℝ}
    (hk : 0 < k) (hq_min : 0 < q_min) (hq : q_min ≤ q_max)
    (hζ_min : 0 < ζ_min) (hζ : ζ_min ≤ ζ_max)
    (hQ : ∀ l, 1 ≤ l → q_min ≤ Q l ∧ Q l ≤ q_max)
    (hξ : ∀ l, 1 ≤ l → 0 ≤ ξ l ∧ ξ l ≤ 1)
    (hζ_u : ∀ l, 1 ≤ l → ζ_min ≤ ζ_u l ∧ ζ_u l ≤ ζ_max)
    (hζ_s : ∀ l, 1 ≤ l → ζ_min ≤ ζ_s l ∧ ζ_s l ≤ ζ_max) :
    (fun l : ℕ ↦
      expectedTierRelayLoadSM k (ζ_u l) (ζ_s l) (Q l) ((1 - ξ l) * Q l)
        (tierHopThreshold k l) l) =Θ[atTop] (fun l : ℕ ↦ (l : ℝ) ^ k) := by
  have hq_max : 0 < q_max := lt_of_lt_of_le hq_min hq
  have hζ_max : 0 < ζ_max := lt_of_lt_of_le hζ_min hζ
  have hc_lo_pos : 0 < q_min * ζ_min := mul_pos hq_min hζ_min
  have hc_hi_pos : 0 < (2 : ℝ) ^ (k / 2) * q_max * ζ_max := by positivity
  have hev : ∀ᶠ l : ℕ in atTop,
      (q_min * ζ_min) * (l : ℝ) ^ k ≤
          expectedTierRelayLoadSM k (ζ_u l) (ζ_s l) (Q l) ((1 - ξ l) * Q l)
            (tierHopThreshold k l) l ∧
        expectedTierRelayLoadSM k (ζ_u l) (ζ_s l) (Q l) ((1 - ξ l) * Q l)
            (tierHopThreshold k l) l ≤
          ((2 : ℝ) ^ (k / 2) * q_max * ζ_max) * (l : ℝ) ^ k :=
    eventually_atTop.mpr ⟨1, fun _ hl ↦
      expectedTierRelayLoadSM_bounds hk hq_min hζ_min hQ hξ hζ_u hζ_s hl⟩
  refine ⟨IsBigO.of_bound ((2 : ℝ) ^ (k / 2) * q_max * ζ_max) ?_,
    IsBigO.of_bound (q_min * ζ_min)⁻¹ ?_⟩
  · filter_upwards [hev] with l ⟨hlo, hhi⟩
    have hlk_nonneg : 0 ≤ (l : ℝ) ^ k := Real.rpow_nonneg (Nat.cast_nonneg l) k
    have hf_nonneg : 0 ≤ expectedTierRelayLoadSM k (ζ_u l) (ζ_s l) (Q l) ((1 - ξ l) * Q l)
        (tierHopThreshold k l) l :=
      le_trans (mul_nonneg hc_lo_pos.le hlk_nonneg) hlo
    rw [Real.norm_of_nonneg hf_nonneg, Real.norm_of_nonneg hlk_nonneg]
    exact hhi
  · filter_upwards [hev] with l ⟨hlo, _⟩
    have hlk_nonneg : 0 ≤ (l : ℝ) ^ k := Real.rpow_nonneg (Nat.cast_nonneg l) k
    have hf_nonneg : 0 ≤ expectedTierRelayLoadSM k (ζ_u l) (ζ_s l) (Q l) ((1 - ξ l) * Q l)
        (tierHopThreshold k l) l :=
      le_trans (mul_nonneg hc_lo_pos.le hlk_nonneg) hlo
    rw [Real.norm_of_nonneg hlk_nonneg, Real.norm_of_nonneg hf_nonneg]
    calc
      (l : ℝ) ^ k = (q_min * ζ_min)⁻¹ * ((q_min * ζ_min) * (l : ℝ) ^ k) := by
        rw [inv_mul_cancel_left₀ hc_lo_pos.ne']
      _ ≤ (q_min * ζ_min)⁻¹ *
            expectedTierRelayLoadSM k (ζ_u l) (ζ_s l) (Q l) ((1 - ξ l) * Q l)
              (tierHopThreshold k l) l :=
        mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hc_lo_pos.le)

/-! ### 3. MIMO Spatial Multiplexing Link Rate & Tier End-to-End Rate -/

/-- Same-tier MIMO degrees of freedom `min M_l M_l = M_l`. -/
theorem mimoDoF_sameTier (M₁ υ : ℝ) (l : ℕ) :
    min (tierAntennaCount M₁ υ l) (tierAntennaCount M₁ υ l) = tierAntennaCount M₁ υ l :=
  min_self _

/-- Inter-tier MIMO degrees of freedom `min M_l M_{l+1} = M_l` for `M₁ > 0`, `υ ≥ 0`, `l ≥ 1`. -/
theorem mimoDoF_interTier {M₁ υ : ℝ} {l : ℕ} (hM : 0 < M₁) (hυ : 0 ≤ υ) (hl : 1 ≤ l) :
    min (tierAntennaCount M₁ υ l) (tierAntennaCount M₁ υ (l + 1)) = tierAntennaCount M₁ υ l := by
  apply min_eq_left
  rw [tierAntennaCount_def, tierAntennaCount_def]
  have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (l : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ l
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl'.le hle hυ) hM.le

/-- Product identity `M_l * W_l = M₁ * W₁ * l^(ψ + υ)` for `l ≥ 1`. -/
theorem tierAntennaCount_mul_tierBandwidth (M₁ W₁ υ ψ : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    tierAntennaCount M₁ υ l * tierBandwidth W₁ ψ l = M₁ * W₁ * (l : ℝ) ^ (ψ + υ) := by
  rw [tierAntennaCount_def, tierBandwidth_def]
  have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    (M₁ * (l : ℝ) ^ υ) * (W₁ * (l : ℝ) ^ ψ)
        = M₁ * W₁ * ((l : ℝ) ^ ψ * (l : ℝ) ^ υ) := by ring
    _ = M₁ * W₁ * (l : ℝ) ^ (ψ + υ) := by rw [← Real.rpow_add hl']

/-- Achievable spatial-multiplexing link rate scaling `R_l^{(L,SM)} = Θ(M₁ * W₁ * l^(ψ + υ))`
(Eq. (26)). -/
theorem spatialMultiplexingLinkRate_isTheta (M₁ W₁ ψ υ : ℝ) {R_L : ℕ → ℝ}
    (hR : R_L =Θ[atTop] fun l : ℕ ↦ tierAntennaCount M₁ υ l * tierBandwidth W₁ ψ l) :
    R_L =Θ[atTop] fun l : ℕ ↦ M₁ * W₁ * (l : ℝ) ^ (ψ + υ) := by
  refine hR.trans_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop 1] with l hl
  exact tierAntennaCount_mul_tierBandwidth M₁ W₁ υ ψ hl

/-- Tier-`l` end-to-end throughput scaling `R_l^{(SM)}(n) = Θ(l^(ψ + υ - k))` under `O(1)`
interfering cells and `Θ(l^k)` relay load (Eq. (27)). -/
theorem tierEndToEndRate_SM_isTheta {M₁ W₁ ψ υ k : ℝ} {c_max : ℕ}
    {R_L Z_U : ℕ → ℝ} {Δc : ℕ → ℕ}
    (hM : 0 < M₁) (hW : 0 < W₁)
    (hR : R_L =Θ[atTop] fun l : ℕ ↦ M₁ * W₁ * (l : ℝ) ^ (ψ + υ))
    (hΔc : ∀ l, 1 ≤ l → Δc l ≤ c_max)
    (hZ : Z_U =Θ[atTop] fun l : ℕ ↦ (l : ℝ) ^ k) :
    (fun l : ℕ ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l)) =Θ[atTop]
      fun l : ℕ ↦ (l : ℝ) ^ (ψ + υ - k) := by
  have hMW_ne : M₁ * W₁ ≠ 0 := mul_ne_zero hM.ne' hW.ne'
  have hnum : R_L =Θ[atTop] fun l : ℕ ↦ (l : ℝ) ^ (ψ + υ) := by
    refine hR.trans ⟨IsBigO.of_bound |M₁ * W₁| ?_, IsBigO.of_bound |M₁ * W₁|⁻¹ ?_⟩
    · refine Eventually.of_forall fun l ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    · refine Eventually.of_forall fun l ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul (M₁ * W₁),
        inv_mul_cancel_left₀ (abs_ne_zero.mpr hMW_ne)]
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
  have hden : (fun l : ℕ ↦ (1 + (Δc l : ℝ)) * Z_U l) =Θ[atTop] fun l : ℕ ↦ (l : ℝ) ^ k := by
    simpa [one_mul] using hΔc_theta.mul hZ
  have hdiv := hnum.div hden
  have heq_rate : (fun l : ℕ ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l)) =
      fun l : ℕ ↦ R_L l / ((1 + (Δc l : ℝ)) * Z_U l) := by
    funext l
    exact tierEndToEndRate_def (R_L l) (Δc l) (Z_U l)
  rw [heq_rate]
  refine hdiv.trans_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (Real.rpow_sub hl' (ψ + υ) k).symm

/-! ### 4. Multi-Tier Per-Node Throughput (Theorem 2, Eq. (28)) -/

/-- Monotonicity of `multiTierThroughput` on `Finset.Icc 1 L`. -/
theorem multiTierThroughput_mono {L : ℕ} (hL : 1 ≤ L) {f g : ℕ → ℝ}
    (hfg : ∀ l ∈ Finset.Icc 1 L, f l ≤ g l) :
    multiTierThroughput hL f ≤ multiTierThroughput hL g := by
  rw [multiTierThroughput_def, multiTierThroughput_def, Finset.le_inf'_iff]
  intro l hl
  exact le_trans (Finset.inf'_le f hl) (hfg l hl)

/-- Nonnegative scalar multiplication commutes with `multiTierThroughput`. -/
theorem multiTierThroughput_const_mul {L : ℕ} (hL : 1 ≤ L) {c : ℝ} (hc : 0 ≤ c) (g : ℕ → ℝ) :
    multiTierThroughput hL (fun l ↦ c * g l) = c * multiTierThroughput hL g := by
  rw [multiTierThroughput_def, multiTierThroughput_def]
  apply le_antisymm
  · obtain ⟨l₀, hl₀, hmin⟩ :=
      Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.mpr hL) g
    calc
      (Finset.Icc 1 L).inf' (Finset.nonempty_Icc.mpr hL) (fun l ↦ c * g l)
          ≤ c * g l₀ := Finset.inf'_le (fun l ↦ c * g l) hl₀
      _ = c * (Finset.Icc 1 L).inf' (Finset.nonempty_Icc.mpr hL) g := by rw [← hmin]
  · rw [Finset.le_inf'_iff]
    intro l hl
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le g hl) hc

/-- Positivity of `multiTierThroughput` when every tier rate on `1 ≤ l ≤ L` is positive. -/
theorem multiTierThroughput_pos {L : ℕ} (hL : 1 ≤ L) {g : ℕ → ℝ}
    (hg : ∀ l ∈ Finset.Icc 1 L, 0 < g l) :
    0 < multiTierThroughput hL g := by
  rw [multiTierThroughput_def, Finset.lt_inf'_iff]
  exact hg

/-- Uniform two-sided bounds for the multi-tier per-node throughput under spatial multiplexing
across every tier count `L ≥ 1` (Eq. (28)). -/
theorem multiTierThroughput_SM_bounds {ψ υ k c₁ c₂ : ℝ}
    {R_L Z_U : ℕ → ℝ} {Δc : ℕ → ℕ}
    (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hbound : ∀ l : ℕ, 1 ≤ l →
      c₁ * (l : ℝ) ^ (ψ + υ - k) ≤ tierEndToEndRate (R_L l) (Δc l) (Z_U l) ∧
        tierEndToEndRate (R_L l) (Δc l) (Z_U l) ≤ c₂ * (l : ℝ) ^ (ψ + υ - k))
    {L : ℕ} (hL : 1 ≤ L) :
    c₁ * multiTierThroughput hL (fun l ↦ (l : ℝ) ^ (ψ + υ - k)) ≤
        multiTierThroughput hL (fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l)) ∧
      multiTierThroughput hL (fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l)) ≤
        c₂ * multiTierThroughput hL (fun l ↦ (l : ℝ) ^ (ψ + υ - k)) := by
  have hc₂ : 0 ≤ c₂ := le_trans hc₁.le hc
  constructor
  · calc
      c₁ * multiTierThroughput hL (fun l ↦ (l : ℝ) ^ (ψ + υ - k))
          = multiTierThroughput hL (fun l ↦ c₁ * (l : ℝ) ^ (ψ + υ - k)) :=
            (multiTierThroughput_const_mul hL hc₁.le _).symm
      _ ≤ multiTierThroughput hL (fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l)) := by
            refine multiTierThroughput_mono hL fun l hl ↦ ?_
            exact (hbound l (Finset.mem_Icc.mp hl).1).1
  · calc
      multiTierThroughput hL (fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l))
          ≤ multiTierThroughput hL (fun l ↦ c₂ * (l : ℝ) ^ (ψ + υ - k)) := by
            refine multiTierThroughput_mono hL fun l hl ↦ ?_
            exact (hbound l (Finset.mem_Icc.mp hl).1).2
      _ = c₂ * multiTierThroughput hL (fun l ↦ (l : ℝ) ^ (ψ + υ - k)) :=
            multiTierThroughput_const_mul hL hc₂ _

/-- **Theorem 2 (Spatial Multiplexing)**: Under uniform `Θ(l^(ψ + υ - k))`
per-tier end-to-end rate bounds, the multi-tier per-node throughput `multiTierThroughput` scales
as `Θ(min_{1 ≤ l ≤ L(n)} l^(ψ + υ - k))` for any tier-count schedule `L(n) ≥ 1`. -/
theorem thm_multiTier_spatialMultiplexing_throughput {ψ υ k c₁ c₂ : ℝ}
    {R_L Z_U : ℕ → ℝ} {Δc : ℕ → ℕ}
    (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hbound : ∀ l : ℕ, 1 ≤ l →
      c₁ * (l : ℝ) ^ (ψ + υ - k) ≤ tierEndToEndRate (R_L l) (Δc l) (Z_U l) ∧
        tierEndToEndRate (R_L l) (Δc l) (Z_U l) ≤ c₂ * (l : ℝ) ^ (ψ + υ - k))
    {L : ℕ → ℕ} (hL : ∀ n, 1 ≤ L n) :
    (fun n : ℕ ↦
      multiTierThroughput (hL n) (fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l))) =Θ[atTop]
    (fun n : ℕ ↦
      multiTierThroughput (hL n) (fun l ↦ (l : ℝ) ^ (ψ + υ - k))) := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc
  refine ⟨IsBigO.of_bound c₂ ?_, IsBigO.of_bound c₁⁻¹ ?_⟩
  · refine Eventually.of_forall fun n ↦ ?_
    obtain ⟨hlo, hhi⟩ := multiTierThroughput_SM_bounds hc₁ hc hbound (hL n)
    have hB_pos : 0 < multiTierThroughput (hL n) (fun l ↦ (l : ℝ) ^ (ψ + υ - k)) := by
      refine multiTierThroughput_pos (hL n) fun l hl ↦ ?_
      have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hl).1; omega)
      exact Real.rpow_pos_of_pos hl' _
    have hA_nonneg : 0 ≤ multiTierThroughput (hL n)
        (fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l)) :=
      le_trans (mul_nonneg hc₁.le hB_pos.le) hlo
    rw [Real.norm_of_nonneg hA_nonneg, Real.norm_of_nonneg hB_pos.le]
    exact hhi
  · refine Eventually.of_forall fun n ↦ ?_
    obtain ⟨hlo, _⟩ := multiTierThroughput_SM_bounds hc₁ hc hbound (hL n)
    have hB_pos : 0 < multiTierThroughput (hL n) (fun l ↦ (l : ℝ) ^ (ψ + υ - k)) := by
      refine multiTierThroughput_pos (hL n) fun l hl ↦ ?_
      have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hl).1; omega)
      exact Real.rpow_pos_of_pos hl' _
    have hA_nonneg : 0 ≤ multiTierThroughput (hL n)
        (fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l)) :=
      le_trans (mul_nonneg hc₁.le hB_pos.le) hlo
    rw [Real.norm_of_nonneg hB_pos.le, Real.norm_of_nonneg hA_nonneg]
    calc
      multiTierThroughput (hL n) (fun l ↦ (l : ℝ) ^ (ψ + υ - k))
          = c₁⁻¹ * (c₁ * multiTierThroughput (hL n) (fun l ↦ (l : ℝ) ^ (ψ + υ - k))) := by
            rw [inv_mul_cancel_left₀ hc₁.ne']
      _ ≤ c₁⁻¹ * multiTierThroughput (hL n)
            (fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l)) :=
          mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hc₁.le)

/-- End-to-end derivation of Theorem 2 directly from the Table I scaling laws,
positive per-tier link rates, `O(1)` interfering cells, and `Θ(l^k)` relay loads. -/
theorem thm_multiTier_spatialMultiplexing_throughput_of_architecture
    {M₁ W₁ ψ υ k : ℝ} {c_max : ℕ}
    {R_L Z_U : ℕ → ℝ} {Δc : ℕ → ℕ}
    (hM : 0 < M₁) (hW : 0 < W₁)
    (hR_pos : ∀ l, 1 ≤ l → 0 < R_L l)
    (hR : R_L =Θ[atTop] fun l : ℕ ↦ tierAntennaCount M₁ υ l * tierBandwidth W₁ ψ l)
    (hΔc : ∀ l, 1 ≤ l → Δc l ≤ c_max)
    (hZ_pos : ∀ l, 1 ≤ l → 0 < Z_U l)
    (hZ : Z_U =Θ[atTop] fun l : ℕ ↦ (l : ℝ) ^ k)
    {L : ℕ → ℕ} (hL : ∀ n, 1 ≤ L n) :
    (fun n : ℕ ↦
      multiTierThroughput (hL n) (fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l))) =Θ[atTop]
    (fun n : ℕ ↦
      multiTierThroughput (hL n) (fun l ↦ (l : ℝ) ^ (ψ + υ - k))) := by
  have hlink := spatialMultiplexingLinkRate_isTheta M₁ W₁ ψ υ hR
  have htier := tierEndToEndRate_SM_isTheta hM hW hlink hΔc hZ
  have hrate_pos : ∀ l, 1 ≤ l → 0 < tierEndToEndRate (R_L l) (Δc l) (Z_U l) := by
    intro l hl
    rw [tierEndToEndRate_def]
    exact div_pos (hR_pos l hl) (mul_pos (by positivity) (hZ_pos l hl))
  obtain ⟨c₂', hc₂'_pos, hc₂'_ev⟩ := htier.isBigO.exists_pos
  obtain ⟨c₁_inv, hc₁_inv_pos, hc₁_inv_ev⟩ := htier.isBigO_symm.exists_pos
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hc₂'_ev.bound
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hc₁_inv_ev.bound
  let N₀ := max 1 (max N₁ N₂)
  let s := Finset.Icc 1 N₀
  have hs : s.Nonempty := Finset.nonempty_Icc.mpr (le_max_left 1 _)
  let ratio : ℕ → ℝ := fun l ↦ tierEndToEndRate (R_L l) (Δc l) (Z_U l) / (l : ℝ) ^ (ψ + υ - k)
  have hratio_pos : ∀ l ∈ s, 0 < ratio l := by
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos (hrate_pos l hl1) (Real.rpow_pos_of_pos hl' _)
  let c₁ := min c₁_inv⁻¹ (s.inf' hs ratio)
  let c₂ := max c₂' (s.sup' hs ratio)
  have hc₁_pos : 0 < c₁ :=
    lt_min (inv_pos.mpr hc₁_inv_pos) ((Finset.lt_inf'_iff hs).mpr hratio_pos)
  have hc₁_le_c₂ : c₁ ≤ c₂ := by
    have h1_mem : 1 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 _⟩
    have h1 : c₁ ≤ ratio 1 := le_trans (min_le_right _ _) (Finset.inf'_le ratio h1_mem)
    have h2 : ratio 1 ≤ c₂ := le_trans (Finset.le_sup' ratio h1_mem) (le_max_right _ _)
    exact le_trans h1 h2
  refine thm_multiTier_spatialMultiplexing_throughput hc₁_pos hc₁_le_c₂ (fun l hl ↦ ?_) hL
  have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_pos : 0 < (l : ℝ) ^ (ψ + υ - k) := Real.rpow_pos_of_pos hl' _
  by_cases hlN : l ≤ N₀
  · have hmem : l ∈ s := Finset.mem_Icc.mpr ⟨hl, hlN⟩
    have hlo_r : c₁ ≤ ratio l := le_trans (min_le_right _ _) (Finset.inf'_le ratio hmem)
    have hhi_r : ratio l ≤ c₂ := le_trans (Finset.le_sup' ratio hmem) (le_max_right _ _)
    exact ⟨(le_div_iff₀ hpow_pos).mp hlo_r, (div_le_iff₀ hpow_pos).mp hhi_r⟩
  · push Not at hlN
    have hl1 : N₁ ≤ l := le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 1 _)) hlN.le
    have hl2 : N₂ ≤ l := le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 1 _)) hlN.le
    have hhi_norm := hN₁ l hl1
    have hlo_norm := hN₂ l hl2
    rw [Real.norm_of_nonneg (hrate_pos l hl).le,
      Real.norm_of_nonneg hpow_pos.le] at hhi_norm hlo_norm
    constructor
    · have h1 : c₁_inv⁻¹ * (l : ℝ) ^ (ψ + υ - k) ≤
          tierEndToEndRate (R_L l) (Δc l) (Z_U l) := by
        calc
          c₁_inv⁻¹ * (l : ℝ) ^ (ψ + υ - k)
              ≤ c₁_inv⁻¹ * (c₁_inv * tierEndToEndRate (R_L l) (Δc l) (Z_U l)) :=
                mul_le_mul_of_nonneg_left hlo_norm (inv_nonneg.mpr hc₁_inv_pos.le)
          _ = tierEndToEndRate (R_L l) (Δc l) (Z_U l) :=
                inv_mul_cancel_left₀ hc₁_inv_pos.ne' _
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hpow_pos.le) h1
    · exact le_trans hhi_norm (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_pos.le)

end Papers.arxiv_2310_20227
