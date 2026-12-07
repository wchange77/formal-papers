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
# Scalability Conditions & Case Study (Section V)

This module formalizes Section V of Lei, Tang, and Wang, *Achieving Scalable Capacity in Wireless
Mesh Networks* (`arXiv:2310.20227v1`), under standard Lean axioms:
1. Tier-wise scalability characterization
   `multiTierThroughput hL R_tier ≥ c ↔ ∀ l ∈ Icc 1 L, c ≤ R_tier l` and uniform asymptotic
   scalability across tiers `1 ≤ l ≤ L(n)` (Section V, Eq. (35)).
2. Sufficiency and necessity of the spatial multiplexing scalability condition `ψ + υ ≥ k`
   (`IsScalableSM`, Section V.A, Eq. (36)): when `ψ + υ ≥ k`, `l^(ψ + υ - k) ≥ 1` for all `l ≥ 1`
   and multi-tier throughput is `Θ(1)`; when `ψ + υ < k`, `(L : ℝ)^(ψ + υ - k) → 0` as `L → ∞`
   and `Ω(1)` scalability fails.
3. Monotonicity, sufficiency, and necessity of the beamforming scalability condition
   `ψ + 2 * υ / α ≥ k` (`IsScalableBF`, Section V.B, Eq. (37)): when `ψ + 2 * υ / α ≥ k` and
   `υ > 0`, `l ↦ υ * l^(ψ + 2 * υ / α - k) * log l` is monotone increasing for `l ≥ 2` and
   bounded below by `υ * log 2 > 0`, yielding `Θ(1)` throughput when combined with a positive
   base-tier rate; when `ψ + 2 * υ / α < k`, `υ * L^(ψ + 2 * υ / α - k) * log L → 0` as `L → ∞`
   and `Ω(1)` scalability fails. Also proves the relay-exponent comparison between spatial
   multiplexing and beamforming across `α > 2` and `0 < α < 2`.
4. Positivity and divergence to `+∞` of the resource scaling exponents `(ψ + 1) / k`, `υ / k`, and
   `α_L / 2` under `k ≥ 2`, `ψ ≥ 1`, `υ ≥ 1`, `α_L > 0`, and `IsScalableSM ψ υ k`
   (Section V.C).
5. Numerical verification of the `n = 10,000`, `3`-tier spatial multiplexing case study (`k = 8`,
   `ψ = 4`, `υ = 4`, `α = 3`, `P₀ ≈ -78 dBm`, Section V.D, Table II), including the exact tier-3
   minimum transmit power `≈ 131.6 W` (`≥ 130 W`).
6. Genuine-carrier counterexample demonstrating why Theorem 3 / Eq. (34) cannot apply the
   asymptotic proxy `υ * l^(ψ + 2 * υ / α - k) * log l` at tier `l = 1` (`log 1 = 0`).

## Main declarations

* `multiTierThroughput_ge_iff`, `multiTierThroughput_scalable_iff_tiers_scalable`.
* `smTierExponent_ge_one_of_isScalableSM`, `multiTierThroughput_SM_model_eq_one`,
  `multiTier_SM_scalable_of_isScalableSM`, `tendsto_smTierExponent_zero_of_lt`,
  `tendsto_multiTierThroughput_SM_zero_of_lt`, `not_sm_scalable_of_lt`.
* `bfTierFactor_monotoneOn`, `bfTierFactor_monotone_and_lowerBound`,
  `multiTier_BF_scalable_of_isScalableBF`, `tendsto_bfTierFactor_zero_of_lt`,
  `not_bf_scalable_of_lt`, `sm_vs_bf_relayExponent_comparison`.
* `resource_exponents_pos_of_scalable`, `resource_scaling_tendsto_atTop_of_scalable`.
* `caseStudy_isScalableSM`, `caseStudy_bandwidths`, `caseStudy_antennas`,
  `caseStudy_nodeCounts`, `caseStudy_distances`, `caseStudy_minPowers_exact`.
* `counterexample_thm_BF_simplified_formula_at_one`,
  `counterexample_thm_BF_simplified_formula_eq_zero`, `counterexample_thm_BF_caseStudy_params`.

## Source correspondence

* `main.tex` (`arXiv:2310.20227v1`):
  * Section V (`Scalability Conditions`, Eq. (35)):
    `multiTierThroughput_ge_iff`, `multiTierThroughput_scalable_iff_tiers_scalable`.
  * Section V.A (`Spatial Multiplexing`, Eq. (36)):
    `smTierExponent_ge_one_of_isScalableSM`, `multiTierThroughput_SM_model_eq_one`,
    `multiTier_SM_scalable_of_isScalableSM`, `tendsto_smTierExponent_zero_of_lt`,
    `tendsto_multiTierThroughput_SM_zero_of_lt`, `not_sm_scalable_of_lt`.
  * Section V.B (`Beamforming`, Eq. (37)):
    `bfTierFactor_monotoneOn`, `bfTierFactor_monotone_and_lowerBound`,
    `multiTier_BF_scalable_of_isScalableBF`, `tendsto_bfTierFactor_zero_of_lt`,
    `not_bf_scalable_of_lt`, `sm_vs_bf_relayExponent_comparison`.
  * Section V.C (`Clarification on Scalability of Mesh Networks`):
    `resource_exponents_pos_of_scalable`, `resource_scaling_tendsto_atTop_of_scalable`.
  * Section V.D (`Case Study`, Table II):
    `caseStudy_isScalableSM`, `caseStudy_bandwidths`, `caseStudy_antennas`,
    `caseStudy_nodeCounts`, `caseStudy_distances`, `caseStudy_minPowers_exact`.

## Formalization Notes

See `README.md#formalization-notes` regarding Theorem 3 / Eq. (34) at `l = 1`
(`counterexample_thm_BF_simplified_formula_at_one`) and the Table II tier-3 transmit power entry
(`caseStudy_minPowers_exact`).
-/

public section

namespace Papers.arxiv_2310_20227

open Filter Asymptotics

/-! ### 1. Tier-Wise Scalability Characterization (Section V, Eq. (35)) -/

/-- A multi-tier mesh network achieves per-node throughput at least `c` if and only if every tier
`1 ≤ l ≤ L` achieves end-to-end rate at least `c` (Eq. (35)). -/
theorem multiTierThroughput_ge_iff {L : ℕ} (hL : 1 ≤ L) (R_tier : ℕ → ℝ) (c : ℝ) :
    c ≤ multiTierThroughput hL R_tier ↔ ∀ l ∈ Finset.Icc 1 L, c ≤ R_tier l := by
  rw [multiTierThroughput_def, Finset.le_inf'_iff]

/-- Uniform `Ω(1)` throughput scalability of a multi-tier mesh network holds if and only if there
is a single positive constant `c > 0` eventually bounding `R_tier n l` from below simultaneously
across all tiers `1 ≤ l ≤ L(n)` (Eq. (35)). -/
theorem multiTierThroughput_scalable_iff_tiers_scalable
    {L : ℕ → ℕ} (hL : ∀ n, 1 ≤ L n) (R_tier : ℕ → ℕ → ℝ) :
    (∃ c > 0, ∀ᶠ n in atTop, c ≤ multiTierThroughput (hL n) (R_tier n)) ↔
      (∃ c > 0, ∀ᶠ n in atTop, ∀ l ∈ Finset.Icc 1 (L n), c ≤ R_tier n l) := by
  simp_rw [multiTierThroughput_ge_iff]

/-! ### 2. Spatial Multiplexing Scalability Condition (Section V.A, Eq. (36)) -/

/-- Under the spatial multiplexing scalability condition `IsScalableSM ψ υ k` (`ψ + υ ≥ k`),
every tier `l ≥ 1` has `l^(ψ + υ - k) ≥ 1`. -/
theorem smTierExponent_ge_one_of_isScalableSM {ψ υ k : ℝ} (hSM : IsScalableSM ψ υ k)
    {l : ℕ} (hl : 1 ≤ l) :
    (1 : ℝ) ≤ (l : ℝ) ^ (ψ + υ - k) := by
  rw [isScalableSM_def] at hSM
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl
  exact Real.one_le_rpow hl1 (sub_nonneg.mpr hSM)

/-- When `IsScalableSM ψ υ k` holds, the canonical spatial multiplexing tier-rate profile
`l ↦ l^(ψ + υ - k)` attains its minimum at `l = 1`, so `multiTierThroughput` equals `1` for
every `L ≥ 1`. -/
theorem multiTierThroughput_SM_model_eq_one {ψ υ k : ℝ} (hSM : IsScalableSM ψ υ k)
    {L : ℕ} (hL : 1 ≤ L) :
    multiTierThroughput hL (fun l ↦ (l : ℝ) ^ (ψ + υ - k)) = 1 := by
  apply le_antisymm
  · rw [multiTierThroughput_def]
    have h1_mem : 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨le_rfl, hL⟩
    calc
      (Finset.Icc 1 L).inf' (Finset.nonempty_Icc.mpr hL) (fun l ↦ (l : ℝ) ^ (ψ + υ - k))
          ≤ ((1 : ℕ) : ℝ) ^ (ψ + υ - k) := Finset.inf'_le _ h1_mem
      _ = 1 := by simp
  · rw [multiTierThroughput_ge_iff]
    intro l hl
    exact smTierExponent_ge_one_of_isScalableSM hSM (Finset.mem_Icc.mp hl).1

/-- **Sufficiency of Eq. (36)**: If `IsScalableSM ψ υ k` (`ψ + υ ≥ k`) and the
per-tier end-to-end rates satisfy uniform two-sided `Θ(l^(ψ + υ - k))` bounds across
`1 ≤ l ≤ L(n)`, then the multi-tier per-node throughput scales as `Θ(1)`. -/
theorem multiTier_SM_scalable_of_isScalableSM {ψ υ k c₁ c₂ : ℝ}
    (hSM : IsScalableSM ψ υ k) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    {L : ℕ → ℕ} (hL : ∀ n, 1 ≤ L n) {R_tier : ℕ → ℕ → ℝ}
    (hbound : ∀ n : ℕ, ∀ l : ℕ, 1 ≤ l → l ≤ L n →
      c₁ * (l : ℝ) ^ (ψ + υ - k) ≤ R_tier n l ∧ R_tier n l ≤ c₂ * (l : ℝ) ^ (ψ + υ - k)) :
    (fun n : ℕ ↦ multiTierThroughput (hL n) (R_tier n)) =Θ[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc
  have hlo : ∀ n : ℕ, c₁ ≤ multiTierThroughput (hL n) (R_tier n) := by
    intro n
    rw [multiTierThroughput_ge_iff]
    intro l hl
    obtain ⟨hl1, hlL⟩ := Finset.mem_Icc.mp hl
    have hexp_ge : (1 : ℝ) ≤ (l : ℝ) ^ (ψ + υ - k) :=
      smTierExponent_ge_one_of_isScalableSM hSM hl1
    calc
      c₁ = c₁ * 1 := (mul_one c₁).symm
      _ ≤ c₁ * (l : ℝ) ^ (ψ + υ - k) := mul_le_mul_of_nonneg_left hexp_ge hc₁.le
      _ ≤ R_tier n l := (hbound n l hl1 hlL).1
  have hhi : ∀ n : ℕ, multiTierThroughput (hL n) (R_tier n) ≤ c₂ := by
    intro n
    rw [multiTierThroughput_def]
    have h1_mem : 1 ∈ Finset.Icc 1 (L n) := Finset.mem_Icc.mpr ⟨le_rfl, hL n⟩
    calc
      (Finset.Icc 1 (L n)).inf' (Finset.nonempty_Icc.mpr (hL n)) (R_tier n)
          ≤ R_tier n 1 := Finset.inf'_le (R_tier n) h1_mem
      _ ≤ c₂ * ((1 : ℕ) : ℝ) ^ (ψ + υ - k) := (hbound n 1 le_rfl (hL n)).2
      _ = c₂ := by simp
  refine ⟨IsBigO.of_bound c₂ ?_, IsBigO.of_bound c₁⁻¹ ?_⟩
  · refine Eventually.of_forall fun n ↦ ?_
    have hnonneg : 0 ≤ multiTierThroughput (hL n) (R_tier n) := le_trans hc₁.le (hlo n)
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg zero_le_one, mul_one]
    exact hhi n
  · refine Eventually.of_forall fun n ↦ ?_
    have hnonneg : 0 ≤ multiTierThroughput (hL n) (R_tier n) := le_trans hc₁.le (hlo n)
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg hnonneg]
    calc
      (1 : ℝ) = c₁⁻¹ * c₁ := (inv_mul_cancel₀ hc₁.ne').symm
      _ ≤ c₁⁻¹ * multiTierThroughput (hL n) (R_tier n) :=
        mul_le_mul_of_nonneg_left (hlo n) (inv_nonneg.mpr hc₁.le)

/-- When `ψ + υ < k`, the spatial multiplexing tier factor `(L : ℝ)^(ψ + υ - k)` converges to `0`
as `L → ∞`. -/
theorem tendsto_smTierExponent_zero_of_lt {ψ υ k : ℝ} (hlt : ψ + υ < k) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (ψ + υ - k)) atTop (nhds 0) := by
  have hneg : 0 < k - (ψ + υ) := sub_pos.mpr hlt
  have hrew : (fun L : ℕ ↦ (L : ℝ) ^ (ψ + υ - k)) =
      fun L : ℕ ↦ (L : ℝ) ^ (-(k - (ψ + υ))) := by
    ext L
    ring_nf
  rw [hrew]
  exact (tendsto_rpow_neg_atTop hneg).comp tendsto_natCast_atTop_atTop

/-- When `ψ + υ < k` and `L(n) → ∞`, the canonical spatial multiplexing multi-tier throughput
converges to `0`. -/
theorem tendsto_multiTierThroughput_SM_zero_of_lt {ψ υ k : ℝ} (hlt : ψ + υ < k)
    {L : ℕ → ℕ} (hL : ∀ n, 1 ≤ L n) (hL_top : Tendsto L atTop atTop) :
    Tendsto (fun n : ℕ ↦ multiTierThroughput (hL n) (fun l ↦ (l : ℝ) ^ (ψ + υ - k)))
      atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_smTierExponent_zero_of_lt hlt).comp hL_top) (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [multiTierThroughput_def, Finset.le_inf'_iff]
    intro l hl
    have hl' : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hl).1; omega)
    exact Real.rpow_nonneg hl'.le _
  · rw [multiTierThroughput_def]
    have hL_mem : L n ∈ Finset.Icc 1 (L n) := Finset.mem_Icc.mpr ⟨hL n, le_rfl⟩
    exact Finset.inf'_le (fun l : ℕ ↦ (l : ℝ) ^ (ψ + υ - k)) hL_mem

/-- **Necessity of Eq. (36)**: If `ψ + υ < k` and `L(n) → ∞`, then no positive
constant `c > 0` can eventually bound `multiTierThroughput (hL n) (fun l ↦ l^(ψ + υ - k))` from
below; thus `Ω(1)` scalability fails. -/
theorem not_sm_scalable_of_lt {ψ υ k : ℝ} (hlt : ψ + υ < k)
    {L : ℕ → ℕ} (hL : ∀ n, 1 ≤ L n) (hL_top : Tendsto L atTop atTop) :
    ¬ ∃ c > 0, ∀ᶠ n in atTop,
      c ≤ multiTierThroughput (hL n) (fun l ↦ (l : ℝ) ^ (ψ + υ - k)) := by
  rintro ⟨c, hc_pos, hev⟩
  have htend := tendsto_multiTierThroughput_SM_zero_of_lt hlt hL hL_top
  have hlt_ev : ∀ᶠ n in atTop,
      multiTierThroughput (hL n) (fun l ↦ (l : ℝ) ^ (ψ + υ - k)) < c :=
    htend.eventually (gt_mem_nhds hc_pos)
  obtain ⟨n, hge, hlt_n⟩ := (hev.and hlt_ev).exists
  exact not_lt_of_ge hge hlt_n

/-! ### 3. Beamforming Scalability Condition (Section V.B, Eq. (37)) -/

/-- Under the beamforming scalability condition `IsScalableBF ψ υ α k` (`ψ + 2 * υ / α ≥ k`)
with `υ > 0`, the upper-tier beamforming factor `l ↦ υ * l^(ψ + 2 * υ / α - k) * log l` is
monotone increasing on `{l : ℕ | 2 ≤ l}`. -/
theorem bfTierFactor_monotoneOn {ψ υ α k : ℝ} (hBF : IsScalableBF ψ υ α k) (hυ : 0 < υ) :
    MonotoneOn (fun l : ℕ ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (l : ℝ))
      {l : ℕ | 2 ≤ l} := by
  rw [isScalableBF_def] at hBF
  have hexp : 0 ≤ ψ + 2 * υ / α - k := sub_nonneg.mpr hBF
  intro a ha b _ hab
  have ha2 : 2 ≤ a := ha
  have ha1 : (1 : ℝ) < (a : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have ha_pos : (0 : ℝ) < (a : ℝ) := zero_lt_one.trans ha1
  have hab_real : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  have hrpow_le : (a : ℝ) ^ (ψ + 2 * υ / α - k) ≤ (b : ℝ) ^ (ψ + 2 * υ / α - k) :=
    Real.rpow_le_rpow ha_pos.le hab_real hexp
  have hlog_le : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log ha_pos hab_real
  have hlog_nonneg : 0 ≤ Real.log (a : ℝ) := (Real.log_pos ha1).le
  have hrpow_nonneg : 0 ≤ (b : ℝ) ^ (ψ + 2 * υ / α - k) :=
    Real.rpow_nonneg (ha_pos.le.trans hab_real) _
  dsimp only
  rw [mul_assoc υ, mul_assoc υ]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hrpow_le hlog_le hlog_nonneg hrpow_nonneg) hυ.le

/-- Under `IsScalableBF ψ υ α k` and `υ > 0`, the upper-tier beamforming factor
`l ↦ υ * l^(ψ + 2 * υ / α - k) * log l` is monotone on `{l : ℕ | 2 ≤ l}` and bounded below by
`υ * log 2` for every `l ≥ 2`. -/
theorem bfTierFactor_monotone_and_lowerBound {ψ υ α k : ℝ} (hBF : IsScalableBF ψ υ α k)
    (hυ : 0 < υ) {l : ℕ} (hl : 2 ≤ l) :
    υ * Real.log 2 ≤ υ * (l : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (l : ℝ) ∧
      MonotoneOn (fun m : ℕ ↦ υ * (m : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (m : ℝ))
        {m : ℕ | 2 ≤ m} := by
  have hmono := bfTierFactor_monotoneOn hBF hυ
  refine ⟨?_, hmono⟩
  have hle := hmono (show (2 : ℕ) ≤ 2 from le_rfl) hl hl
  have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (ψ + 2 * υ / α - k) := by
    rw [isScalableBF_def] at hBF
    exact Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hBF)
  have h2_val :
      υ * Real.log 2 ≤ υ * ((2 : ℕ) : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log ((2 : ℕ) : ℝ) := by
    push_cast
    calc
      υ * Real.log 2 = υ * 1 * Real.log 2 := by ring
      _ ≤ υ * (2 : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2_ge hυ.le)
          (Real.log_pos (by norm_num)).le
  exact le_trans h2_val hle

/-- **Sufficiency of Eq. (37)**: If `IsScalableBF ψ υ α k` (`ψ + 2 * υ / α ≥ k`),
`0 < υ`, `0 < W₁`, `1 < M₁^2 * P₁₀`, and `R_tier n` matches `Θ(W₁ * log(M₁^2 * P₁₀))` at tier `1`
and `Θ(υ * l^(ψ + 2 * υ / α - k) * log l)` for `2 ≤ l ≤ L(n)`, then the multi-tier per-node
throughput scales as `Θ(1)`. -/
theorem multiTier_BF_scalable_of_isScalableBF {ψ υ α k W₁ M₁ P₁₀ c₁ c₂ : ℝ}
    (hBF : IsScalableBF ψ υ α k) (hυ : 0 < υ) (hW : 0 < W₁) (hMP₁ : 1 < M₁ ^ 2 * P₁₀)
    (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    {L : ℕ → ℕ} (hL : ∀ n, 1 ≤ L n) {R_tier : ℕ → ℕ → ℝ}
    (hbound1 : ∀ n : ℕ,
      c₁ * (W₁ * Real.log (M₁ ^ 2 * P₁₀)) ≤ R_tier n 1 ∧
        R_tier n 1 ≤ c₂ * (W₁ * Real.log (M₁ ^ 2 * P₁₀)))
    (hbound2 : ∀ n : ℕ, ∀ l : ℕ, 2 ≤ l → l ≤ L n →
      c₁ * (υ * (l : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (l : ℝ)) ≤ R_tier n l ∧
        R_tier n l ≤ c₂ * (υ * (l : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (l : ℝ))) :
    (fun n : ℕ ↦ multiTierThroughput (hL n) (R_tier n)) =Θ[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc
  have hbase_pos : 0 < W₁ * Real.log (M₁ ^ 2 * P₁₀) := mul_pos hW (Real.log_pos hMP₁)
  have hlog2_pos : 0 < υ * Real.log 2 := mul_pos hυ (Real.log_pos (by norm_num))
  let c_min := min (c₁ * (W₁ * Real.log (M₁ ^ 2 * P₁₀))) (c₁ * (υ * Real.log 2))
  let c_max := c₂ * (W₁ * Real.log (M₁ ^ 2 * P₁₀))
  have hc_min_pos : 0 < c_min := lt_min (mul_pos hc₁ hbase_pos) (mul_pos hc₁ hlog2_pos)
  have hc_max_pos : 0 < c_max := mul_pos hc₂ hbase_pos
  have hlo : ∀ n : ℕ, c_min ≤ multiTierThroughput (hL n) (R_tier n) := by
    intro n
    rw [multiTierThroughput_ge_iff]
    intro l hl
    obtain ⟨hl1, hlL⟩ := Finset.mem_Icc.mp hl
    rcases eq_or_lt_of_le hl1 with rfl | hl_gt
    · exact le_trans (min_le_left _ _) (hbound1 n).1
    · have hl2 : 2 ≤ l := hl_gt
      have hfac := (bfTierFactor_monotone_and_lowerBound hBF hυ hl2).1
      exact le_trans (min_le_right _ _)
        (le_trans (mul_le_mul_of_nonneg_left hfac hc₁.le) (hbound2 n l hl2 hlL).1)
  have hhi : ∀ n : ℕ, multiTierThroughput (hL n) (R_tier n) ≤ c_max := by
    intro n
    rw [multiTierThroughput_def]
    have h1_mem : 1 ∈ Finset.Icc 1 (L n) := Finset.mem_Icc.mpr ⟨le_rfl, hL n⟩
    exact le_trans (Finset.inf'_le (R_tier n) h1_mem) (hbound1 n).2
  refine ⟨IsBigO.of_bound c_max ?_, IsBigO.of_bound c_min⁻¹ ?_⟩
  · refine Eventually.of_forall fun n ↦ ?_
    have hnonneg : 0 ≤ multiTierThroughput (hL n) (R_tier n) := le_trans hc_min_pos.le (hlo n)
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg zero_le_one, mul_one]
    exact hhi n
  · refine Eventually.of_forall fun n ↦ ?_
    have hnonneg : 0 ≤ multiTierThroughput (hL n) (R_tier n) := le_trans hc_min_pos.le (hlo n)
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg hnonneg]
    calc
      (1 : ℝ) = c_min⁻¹ * c_min := (inv_mul_cancel₀ hc_min_pos.ne').symm
      _ ≤ c_min⁻¹ * multiTierThroughput (hL n) (R_tier n) :=
        mul_le_mul_of_nonneg_left (hlo n) (inv_nonneg.mpr hc_min_pos.le)

/-- When `ψ + 2 * υ / α < k`, the upper-tier beamforming rate factor
`υ * (L : ℝ)^(ψ + 2 * υ / α - k) * log L` converges to `0` as `L → ∞`. -/
theorem tendsto_bfTierFactor_zero_of_lt {ψ υ α k : ℝ} (hlt : ψ + 2 * υ / α < k) :
    Tendsto (fun L : ℕ ↦ υ * (L : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (L : ℝ))
      atTop (nhds 0) := by
  have hδ : 0 < k - (ψ + 2 * υ / α) := sub_pos.mpr hlt
  have htend_real : Tendsto (fun x : ℝ ↦ υ * (x ^ (ψ + 2 * υ / α - k) * Real.log x))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (k - (ψ + 2 * υ / α))) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero
    have h2 : (fun x : ℝ ↦ Real.log x / x ^ (k - (ψ + 2 * υ / α))) =ᶠ[atTop]
        (fun x : ℝ ↦ x ^ (ψ + 2 * υ / α - k) * Real.log x) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hexp : ψ + 2 * υ / α - k = -(k - (ψ + 2 * υ / α)) := by ring
      rw [hexp, Real.rpow_neg hx.le, inv_mul_eq_div]
    have h3 : Tendsto (fun x : ℝ ↦ x ^ (ψ + 2 * υ / α - k) * Real.log x) atTop (nhds 0) :=
      h1.congr' h2
    simpa using h3.const_mul υ
  have hrew : (fun L : ℕ ↦ υ * (L : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (L : ℝ)) =
      fun L : ℕ ↦ υ * ((L : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (L : ℝ)) := by
    ext L
    ring
  rw [hrew]
  exact htend_real.comp tendsto_natCast_atTop_atTop

/-- **Necessity of Eq. (37)**: If `ψ + 2 * υ / α < k` and `L(n) → ∞`, then the
upper-tier beamforming factor converges to `0` and, whenever upper-tier rates `R_tier n l`
(`l ≥ 2`) are bounded above by `c₂ * (υ * l^(ψ + 2 * υ / α - k) * log l)`, no positive
constant `c > 0` can eventually bound `multiTierThroughput (hL n) (R_tier n)` from below; thus
`Ω(1)` scalability fails. -/
theorem not_bf_scalable_of_lt {ψ υ α k : ℝ} (hlt : ψ + 2 * υ / α < k)
    {L : ℕ → ℕ} (hL : ∀ n, 1 ≤ L n) (hL_top : Tendsto L atTop atTop) :
    Tendsto (fun n : ℕ ↦ υ * (L n : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (L n : ℝ))
        atTop (nhds 0) ∧
      ∀ {c₂ : ℝ} {R_tier : ℕ → ℕ → ℝ},
        (∀ n : ℕ, ∀ l : ℕ, 2 ≤ l → l ≤ L n →
          R_tier n l ≤ c₂ * (υ * (l : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (l : ℝ))) →
        ¬ ∃ c > 0, ∀ᶠ n in atTop, c ≤ multiTierThroughput (hL n) (R_tier n) := by
  have htend_fac : Tendsto
      (fun n : ℕ ↦ υ * (L n : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (L n : ℝ))
      atTop (nhds 0) :=
    (tendsto_bfTierFactor_zero_of_lt hlt).comp hL_top
  refine ⟨htend_fac, fun {c₂} {R_tier} hupper2 ⟨c, hc_pos, hev⟩ ↦ ?_⟩
  have htend_hi : Tendsto
      (fun n : ℕ ↦ c₂ * (υ * (L n : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (L n : ℝ)))
      atTop (nhds 0) := by
    simpa using htend_fac.const_mul c₂
  have hL_ge2 : ∀ᶠ n in atTop, 2 ≤ L n := hL_top.eventually (eventually_ge_atTop 2)
  have hlt_ev : ∀ᶠ n in atTop,
      c₂ * (υ * (L n : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (L n : ℝ)) < c :=
    htend_hi.eventually (gt_mem_nhds hc_pos)
  obtain ⟨n, hge, hL2, hlt_n⟩ := (hev.and (hL_ge2.and hlt_ev)).exists
  have hmem : L n ∈ Finset.Icc 1 (L n) := Finset.mem_Icc.mpr ⟨hL n, le_rfl⟩
  have hthroughput_le : multiTierThroughput (hL n) (R_tier n) ≤ R_tier n (L n) := by
    rw [multiTierThroughput_def]
    exact Finset.inf'_le (R_tier n) hmem
  have hR_le : R_tier n (L n) ≤
      c₂ * (υ * (L n : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (L n : ℝ)) :=
    hupper2 n (L n) hL2 le_rfl
  exact not_lt_of_ge (le_trans hge (le_trans hthroughput_le hR_le)) hlt_n

/-- Comparison between spatial multiplexing (`ψ + υ`) and beamforming (`ψ + 2 * υ / α`) critical
relay-node decay exponents (Section V.B): for `υ > 0`, beamforming requires a strictly smaller
exponent `k` when `α > 2` (and a strictly larger exponent when `0 < α < 2`). -/
theorem sm_vs_bf_relayExponent_comparison (ψ υ α : ℝ) (hυ : 0 < υ) :
    (2 < α → ψ + 2 * υ / α < ψ + υ) ∧
      (0 < α → α < 2 → ψ + υ < ψ + 2 * υ / α) := by
  refine ⟨fun hα ↦ ?_, fun hα0 hα2 ↦ ?_⟩
  · have hdiv : 2 * υ / α < υ := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < α)]
      have hmul : 2 * υ < υ * α := by
        calc
          2 * υ = υ * 2 := by ring
          _ < υ * α := mul_lt_mul_of_pos_left hα hυ
      linarith
    linarith
  · have hdiv : υ < 2 * υ / α := by
      rw [lt_div_iff₀ hα0]
      have hmul : υ * α < 2 * υ := by
        calc
          υ * α < υ * 2 := mul_lt_mul_of_pos_left hα2 hυ
          _ = 2 * υ := by ring
      linarith
    linarith

/-! ### 4. Unlimited Resource Divergence Under Scalability (Section V.C) -/

/-- Under the node-convergence requirement `k ≥ 2`, non-trivial bandwidth/antenna scaling
`ψ ≥ 1`, `υ ≥ 1`, positive top-tier path-loss exponent `α_L > 0`, and scalability
`IsScalableSM ψ υ k`, all three resource growth exponents `(ψ + 1) / k` (total bandwidth),
`υ / k` (maximum antennas), and `α_L / 2` (top-tier transmit power) are strictly positive
(Section V.C). -/
theorem resource_exponents_pos_of_scalable {ψ υ k α_L : ℝ}
    (hk : 2 ≤ k) (hψ : 1 ≤ ψ) (hυ : 1 ≤ υ) (hα : 0 < α_L)
    (hSM : IsScalableSM ψ υ k) :
    0 < (ψ + 1) / k ∧ 0 < υ / k ∧ 0 < α_L / 2 := by
  rw [isScalableSM_def] at hSM
  have hk_pos : 0 < k := by linarith
  have hsum_pos : 0 < ψ + υ := by linarith
  have h1 : 0 < (ψ + 1) / k :=
    lt_of_lt_of_le (div_pos (by linarith) hsum_pos)
      (div_le_div_of_nonneg_left (by linarith) hk_pos hSM)
  have h2 : 0 < υ / k :=
    lt_of_lt_of_le (div_pos (by linarith) hsum_pos)
      (div_le_div_of_nonneg_left (by linarith) hk_pos hSM)
  exact ⟨h1, h2, half_pos hα⟩

/-- Consequently, as the network size `n → ∞`, the total bandwidth scaling `n^((ψ + 1) / k)`,
maximum antenna scaling `n^(υ / k)`, and top-tier transmit power scaling `n^(α_L / 2)` all
diverge to `+∞` (Section V.C). -/
theorem resource_scaling_tendsto_atTop_of_scalable {ψ υ k α_L : ℝ}
    (hk : 2 ≤ k) (hψ : 1 ≤ ψ) (hυ : 1 ≤ υ) (hα : 0 < α_L)
    (hSM : IsScalableSM ψ υ k) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((ψ + 1) / k)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (υ / k)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α_L / 2)) atTop atTop := by
  obtain ⟨h1, h2, h3⟩ := resource_exponents_pos_of_scalable hk hψ hυ hα hSM
  exact ⟨(tendsto_rpow_atTop h1).comp tendsto_natCast_atTop_atTop,
    (tendsto_rpow_atTop h2).comp tendsto_natCast_atTop_atTop,
    (tendsto_rpow_atTop h3).comp tendsto_natCast_atTop_atTop⟩

/-! ### 5. Numerical Case Study Verification (Section V.D, Table II) -/

/-- The case study parameters `k = 8`, `ψ = 4`, `υ = 4` satisfy the spatial multiplexing
scalability condition `IsScalableSM 4 4 8`. -/
theorem caseStudy_isScalableSM : IsScalableSM 4 4 8 := by
  rw [isScalableSM_def]
  norm_num

/-- Tier bandwidths (in MHz) for `W₁ = 10` and `ψ = 4`: `W₁ = 10`, `W₂ = 160`, `W₃ = 810`
(Table II). -/
theorem caseStudy_bandwidths :
    tierBandwidth 10 4 1 = 10 ∧
      tierBandwidth 10 4 2 = 160 ∧
      tierBandwidth 10 4 3 = 810 := by
  simp only [tierBandwidth_def]
  norm_num

/-- Per-node antenna counts for `M₁ = 1` and `υ = 4`: `M₁ = 1`, `M₂ = 16`, `M₃ = 81`
(Table II). -/
theorem caseStudy_antennas :
    tierAntennaCount 1 4 1 = 1 ∧
      tierAntennaCount 1 4 2 = 16 ∧
      tierAntennaCount 1 4 3 = 81 := by
  simp only [tierAntennaCount_def]
  norm_num

/-- Tier node counts `n_l = 10000 / l^8`: `n₁ = 10000`, `39 < n₂ < 40` (reported as `39`), and
`1 < n₃ < 2` (rounded up to `2` in Table II). -/
theorem caseStudy_nodeCounts :
    tierNodeCount 10000 8 1 = 10000 ∧
      (39 < tierNodeCount 10000 8 2 ∧ tierNodeCount 10000 8 2 < 40) ∧
      (1 < tierNodeCount 10000 8 3 ∧ tierNodeCount 10000 8 3 < 2) := by
  simp only [tierNodeCount_def]
  norm_num

/-- Neighboring relay distances (in meters) for `d₁ = 50` and `k = 8`: `d₁ = 50`, `d₂ = 800`,
`d₃ = 4050`, and exact adjacent-tier ratio `d₃ / d₂ = (3 / 2)^4 = 81 / 16`. -/
theorem caseStudy_distances :
    tierNeighborDist 50 8 1 = 50 ∧
      tierNeighborDist 50 8 2 = 800 ∧
      tierNeighborDist 50 8 3 = 4050 ∧
      tierNeighborDist 50 8 3 / tierNeighborDist 50 8 2 = (3 / 2 : ℝ) ^ 4 := by
  simp only [tierNeighborDist_def]
  norm_num

/-- Minimum required per-antenna transmit powers (in watts) for `P₀ = 1 / 63095734448`
(`≈ -78 dBm` in W) and `P₀' = 1000 / 63095734448` (`≈ -48 dBm` in W, normalized so `P₁ ≈ 1 mW`),
with `d₁ = 50 m`, `α = 3`, `k = 8`, and antenna gains `C₁ = 2` (`3 dB`), `C₂ = 4` (`6 dB`),
`C₃ = 8` (`9 dB`): at `P₀`, `P₁ ≤ 1 mW`, `2 mW ≤ P₂ ≤ 2.1 mW`, and `0.13 W ≤ P₃ ≤ 0.14 W`;
at `P₀'`, `P₁ ≤ 1 mW`, `2 W ≤ P₂ ≤ 2.1 W`, and `130 W ≤ P₃` (clarifying the Table II entries
`1 mW`, `2 W`, `13 W`). -/
theorem caseStudy_minPowers_exact :
    let P₀ : ℝ := 1 / 63095734448
    let P₀' : ℝ := 1000 / 63095734448
    tierMinPower P₀ 50 3 2 8 1 ≤ 1 / 1000 ∧
      (2 / 1000 ≤ tierMinPower P₀ 50 3 4 8 2 ∧ tierMinPower P₀ 50 3 4 8 2 ≤ 21 / 10000) ∧
      (13 / 100 ≤ tierMinPower P₀ 50 3 8 8 3 ∧ tierMinPower P₀ 50 3 8 8 3 ≤ 14 / 100) ∧
      tierMinPower P₀' 50 3 2 8 1 ≤ 1 / 1000 ∧
      (2 ≤ tierMinPower P₀' 50 3 4 8 2 ∧ tierMinPower P₀' 50 3 4 8 2 ≤ 21 / 10) ∧
      130 ≤ tierMinPower P₀' 50 3 8 8 3 := by
  dsimp only
  simp only [tierMinPower_def, tierNeighborDist_def]
  norm_num

/-! ### 6. Genuine-Carrier Counterexample at `l = 1` for Theorem 3 -/

/-- **Counterexample to unguarded `l = 1` evaluation in Theorem 3 / Eq. (34)**: For every
parameter tuple `(ψ, υ, α, k)` and every `L ≥ 1`, evaluating `multiTierThroughput` on the
un-guarded asymptotic formula `l ↦ υ * l^(ψ + 2 * υ / α - k) * log l` over `1 ≤ l ≤ L` yields a
value `≤ 0` because `Real.log 1 = 0` at `l = 1`. -/
theorem counterexample_thm_BF_simplified_formula_at_one (ψ υ α k : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    multiTierThroughput hL
      (fun l : ℕ ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (l : ℝ)) ≤ 0 := by
  rw [multiTierThroughput_def]
  have h1_mem : 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨le_rfl, hL⟩
  calc
    (Finset.Icc 1 L).inf' (Finset.nonempty_Icc.mpr hL)
        (fun l : ℕ ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (l : ℝ))
        ≤ υ * ((1 : ℕ) : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log ((1 : ℕ) : ℝ) :=
          Finset.inf'_le _ h1_mem
    _ = 0 := by simp only [Nat.cast_one, Real.log_one, mul_zero]

/-- Whenever `υ ≥ 0` and `L ≥ 1`, the un-guarded asymptotic formula
`l ↦ υ * l^(ψ + 2 * υ / α - k) * log l` has `multiTierThroughput` identically equal to `0`
across `1 ≤ l ≤ L`. -/
theorem counterexample_thm_BF_simplified_formula_eq_zero {ψ υ α k : ℝ} (hυ : 0 ≤ υ)
    {L : ℕ} (hL : 1 ≤ L) :
    multiTierThroughput hL
      (fun l : ℕ ↦ υ * (l : ℝ) ^ (ψ + 2 * υ / α - k) * Real.log (l : ℝ)) = 0 := by
  apply le_antisymm (counterexample_thm_BF_simplified_formula_at_one ψ υ α k hL)
  rw [multiTierThroughput_ge_iff]
  intro l hl
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hl).1
  exact mul_nonneg (mul_nonneg hυ (Real.rpow_nonneg (zero_le_one.trans hl1) _))
    (Real.log_nonneg hl1)

/-- Concrete scalable beamforming instance (`ψ = 4`, `υ = 4`, `α = 3`, `k = 6`, `L = 3`) where
`IsScalableBF 4 4 3 6` holds (`6 ≤ 4 + 8 / 3`) yet the un-guarded Eq. (34) formula vanishes
identically (`= 0`) because of the `l = 1` factor `log 1 = 0`. -/
theorem counterexample_thm_BF_caseStudy_params :
    IsScalableBF 4 4 3 6 ∧
      ∀ (hL : 1 ≤ (3 : ℕ)),
        multiTierThroughput hL
          (fun l : ℕ ↦ (4 : ℝ) * (l : ℝ) ^ ((4 : ℝ) + 2 * 4 / 3 - 6) * Real.log (l : ℝ)) = 0 := by
  refine ⟨?_, fun hL ↦ counterexample_thm_BF_simplified_formula_eq_zero (by norm_num) hL⟩
  rw [isScalableBF_def]
  norm_num

end Papers.arxiv_2310_20227
