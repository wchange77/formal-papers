module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios Lampiris, Giuseppe Caire,
   "Adapt or Wait: Quality Adaptation for Cache-aided Channels", arXiv:2403.01558 (v1),
   https://arxiv.org/abs/2403.01558. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01558.Defs
public import Papers.arxiv_2403_01558.SuperpositionGdof
public import Papers.arxiv_2403_01558.MainResults
public import Papers.arxiv_2403_01558.QualityAlgorithms

public section

namespace Papers.arxiv_2403_01558

open Finset

/-!
# Worked Examples and Analytical Discrepancy Checks

This module formalizes Section VI (`exMultiRates1` and the two-type user example, Equations
(28)–(38)) and compiles exact counterexamples and sharp repairs for `README.md#formalization-notes`
from:

- Eleftherios Lampiris and Giuseppe Caire, *Adapt or Wait: Quality Adaptation for Cache-aided
  Channels*, `arXiv:2403.01558v1` (Sections IV-B and VI).

All proofs are constructive under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

/-! ## Section IV-B: Power Allocation Initialization Counterexample and Repair -/

/-- **Section IV-B Erratum (`π_0 = 1` vs `π_0 = 0`)**: In Section IV-B (line 561), initializing
`π_0 = 1` makes the first sub-signal transmit power `P_1 = P^{-π_0} - P^{-π_1} = P^{-1} - P^{-π_1}`
strictly negative whenever `0 < π_1 < 1` and `P > 1`, and makes the first GDoF rate
`π_1 - π_0 = π_1 - 1 ≠ π_1`. Initializing `π_0 = 0` yields `P_1 = P^{-0} - P^{-π_1} > 0` and
`π_1 - π_0 = π_1`, matching Equation (23) (`√(1 - P^{-π_1})`). -/
theorem errata_pi0_one_counterexample {π₁ P : ℝ} (hπ0 : 0 < π₁) (hπ1 : π₁ < 1) (hP : 1 < P) :
    P ^ (-(1 : ℝ)) - P ^ (-π₁) < 0 ∧
      π₁ - 1 ≠ π₁ ∧
      0 < P ^ (-(0 : ℝ)) - P ^ (-π₁) ∧
      π₁ - 0 = π₁ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlt : P ^ (-(1 : ℝ)) < P ^ (-π₁) :=
      Real.rpow_lt_rpow_of_exponent_lt hP (by linarith)
    linarith
  · linarith
  · have hlt : P ^ (-π₁) < P ^ (-(0 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt hP (by linarith)
    linarith
  · exact sub_zero π₁

/-! ## Section VI-A: Two-Type User Example (`K = 6, γ = 2/6, w = 2, α = 2/3`) -/

/-- Non-degraded Maddah-Ali–Niesen baseline delay `T_MAN = 4 / 3` for `K = 6, t = 2`
(Section VI-A, line 769). -/
theorem ex1_tMAN : tMAN 6 2 = 4 / 3 := by
  rw [tMAN_def]
  norm_num

/-- Non-adaptive worst-case degraded delivery time `T_deg = 8 / 5` at full quality `Q = 1` for
`K = 6, t = 2, w = 2, α = 2/3` (Section VI-A, line 769). -/
theorem ex1_tDeg : twoTypeDeliveryTime 6 2 2 (2 / 3) 1 = 8 / 5 := by
  rw [twoTypeDeliveryTime_def, tMAN_def]
  norm_num [Nat.choose]

/-- Optimal degraded-user quality `Q* = 5 / 6` restoring `T_MAN = 4 / 3` for
`K = 6, t = 2, w = 2, α = 2/3` (Section VI-A, Equation (29)). -/
theorem ex1_optQuality : twoTypeOptQuality 6 2 2 (2 / 3) = 5 / 6 := by
  rw [twoTypeOptQuality_def]
  norm_num [Nat.choose]

/-- Achievable GNDT `deliveryTime = 4 / 3 = T_MAN` for the Section VI-A two-type channel with
degraded quality `Q = 5 / 6` (Section VI-A, Equation (31)). -/
theorem ex1_deliveryTime :
    deliveryTime 6 2
      (twoTypeChannelParams 6 2 (by omega) (by omega) (2 / 3) (by norm_num) (by norm_num))
      (twoTypeQualityProfile 6 2 (by omega) (5 / 6) (by norm_num) (by norm_num)) = 4 / 3 := by
  have hcor := (corollary_max_quality_delay (K := 6) (t := 2) (w := 2)
    (by omega) (by omega) (by omega) (by norm_num : (0 : ℝ) < 2 / 3)
    (by norm_num : (2 / 3 : ℝ) ≤ 1)).2
  have hQ : twoTypeQualityProfile 6 2 (by omega) (5 / 6) (by norm_num) (by norm_num) =
      twoTypeQualityProfile 6 2 (by omega) (twoTypeOptQuality 6 2 2 (2 / 3))
        (twoTypeOptQuality_nonneg (by omega) (by omega) (by omega) (by norm_num))
        (twoTypeOptQuality_le_one 6 2 2 (2 / 3)) := by
    ext k
    simp [ex1_optQuality]
  rw [hQ, hcor, ex1_tMAN]

/-- High-power message delivery time `T_h = 4 / 3` in Section VI-A (Equation (31)). -/
theorem ex1_Th_eq :
    ((5 / 6 : ℝ) / (2 / 3)) *
      (((Nat.choose 6 3 : ℝ) - (Nat.choose 4 3 : ℝ)) / (Nat.choose 6 2 : ℝ)) = 4 / 3 := by
  norm_num [Nat.choose]

/-- **Section VI-A Erratum (`T_ℓ` Formula in Equation (32))**: Writing `choose w (Kγ + 1)`
instead of `choose (K - w) (Kγ + 1)` in the first numerator of Equation (32) yields
`T_ℓ = 22 / 15 ≠ 4 / 3` at `K = 6, Kγ = 2, w = 2, α = 2/3, Q = 5/6`. -/
theorem ex1_Tl_ne_four_thirds :
    let Tl := ((1 - (5 / 6 : ℝ)) / (1 - (2 / 3 : ℝ))) *
        (((Nat.choose 6 3 : ℝ) - (Nat.choose 2 3 : ℝ)) / (Nat.choose 6 2 : ℝ)) +
      (1 / (1 - (2 / 3 : ℝ))) *
        ((Nat.choose (6 - 2) 3 : ℝ) / (Nat.choose 6 2 : ℝ))
    Tl = 22 / 15 ∧ Tl ≠ 4 / 3 := by
  dsimp only
  constructor <;> norm_num [Nat.choose]

/-- **Section VI-A Sharp Repair (`T_ℓ = 4 / 3`)**: Replacing `choose w (Kγ + 1)` by
`choose (K - w) (Kγ + 1)` in the first term of Equation (32) yields `T_ℓ = 4 / 3 = T_MAN`. -/
theorem ex1_Tl_repaired :
    ((1 - (5 / 6 : ℝ)) / (1 - (2 / 3 : ℝ))) *
      (((Nat.choose 6 3 : ℝ) - (Nat.choose (6 - 2) 3 : ℝ)) / (Nat.choose 6 2 : ℝ)) +
    (1 / (1 - (2 / 3 : ℝ))) *
      ((Nat.choose (6 - 2) 3 : ℝ) / (Nat.choose 6 2 : ℝ)) = 4 / 3 := by
  norm_num [Nat.choose]

/-! ## Cumulative and Sub-Signal Load Expansion Helpers for `K = 6, t = 2` -/

private theorem cumulLoad_six_two_0 (Q : QualityProfile 6) :
    cumulLoad 6 2 Q ⟨0, by omega⟩ = Q.Q ⟨0, by omega⟩ * 10 := by
  rw [cumulLoad_zero]
  norm_num [Nat.choose]

private theorem cumulLoad_six_two_1 (Q : QualityProfile 6) :
    cumulLoad 6 2 Q ⟨1, by omega⟩ =
      Q.Q ⟨0, by omega⟩ * 6 + Q.Q ⟨1, by omega⟩ * 10 := by
  rw [cumulLoad_def, Finset.sum_range_succ, Finset.sum_range_one]
  rw [qualityAt_of_lt Q (by omega), qualityAt_of_lt Q (by omega)]
  norm_num [Nat.choose]

private theorem cumulLoad_six_two_2 (Q : QualityProfile 6) :
    cumulLoad 6 2 Q ⟨2, by omega⟩ =
      Q.Q ⟨0, by omega⟩ * 3 + Q.Q ⟨1, by omega⟩ * 6 + Q.Q ⟨2, by omega⟩ * 10 := by
  rw [cumulLoad_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [qualityAt_of_lt Q (by omega), qualityAt_of_lt Q (by omega), qualityAt_of_lt Q (by omega)]
  norm_num [Nat.choose]

private theorem cumulLoad_six_two_3 (Q : QualityProfile 6) :
    cumulLoad 6 2 Q ⟨3, by omega⟩ =
      Q.Q ⟨0, by omega⟩ * 1 + Q.Q ⟨1, by omega⟩ * 3 +
        Q.Q ⟨2, by omega⟩ * 6 + Q.Q ⟨3, by omega⟩ * 10 := by
  rw [cumulLoad_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  rw [qualityAt_of_lt Q (by omega), qualityAt_of_lt Q (by omega),
    qualityAt_of_lt Q (by omega), qualityAt_of_lt Q (by omega)]
  norm_num [Nat.choose]

private theorem cumulLoad_six_two_4 (Q : QualityProfile 6) :
    cumulLoad 6 2 Q ⟨4, by omega⟩ =
      Q.Q ⟨1, by omega⟩ * 1 + Q.Q ⟨2, by omega⟩ * 3 +
        Q.Q ⟨3, by omega⟩ * 6 + Q.Q ⟨4, by omega⟩ * 10 := by
  rw [cumulLoad_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [qualityAt_of_lt Q (by omega), qualityAt_of_lt Q (by omega),
    qualityAt_of_lt Q (by omega), qualityAt_of_lt Q (by omega), qualityAt_of_lt Q (by omega)]
  norm_num [Nat.choose]

private theorem cumulLoad_six_two_5 (Q : QualityProfile 6) :
    cumulLoad 6 2 Q ⟨5, by omega⟩ =
      Q.Q ⟨2, by omega⟩ * 1 + Q.Q ⟨3, by omega⟩ * 3 +
        Q.Q ⟨4, by omega⟩ * 6 + Q.Q ⟨5, by omega⟩ * 10 := by
  rw [cumulLoad_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [qualityAt_of_lt Q (by omega), qualityAt_of_lt Q (by omega), qualityAt_of_lt Q (by omega),
    qualityAt_of_lt Q (by omega), qualityAt_of_lt Q (by omega), qualityAt_of_lt Q (by omega)]
  norm_num [Nat.choose]

/-! ## Section VI-B: Multiple-Rate Worked Example (`exMultiRates1`) -/

/-- Six-user multi-rate channel strength vector `α = (4/8, 5/8, 6/8, 7/8, 1, 1)` from
Section VI-B (`exMultiRates1`, line 818). -/
@[nolint defsWithUnderscore]
noncomputable def ex2Channel : ChannelParams 6 where
  α := ![4 / 8, 5 / 8, 6 / 8, 7 / 8, 1, 1]
  α_pos k := by fin_cases k <;> norm_num
  α_le_one k := by fin_cases k <;> norm_num
  α_mono k₁ k₂ hk := by
    fin_cases k₁ <;> fin_cases k₂ <;> simp_all <;> norm_num

@[simp]
theorem ex2Channel_α_apply (k : Fin 6) :
    ex2Channel.α k = (![4 / 8, 5 / 8, 6 / 8, 7 / 8, 1, 1] : Fin 6 → ℝ) k := by
  unfold ex2Channel
  rfl

/-- Baseline Maddah-Ali–Niesen delay `T_MAN = 4 / 3` for `K = 6, γ = 1 / 3` (`t = 2`) in
Section VI-B (`exMultiRates1`, line 820). -/
theorem ex2_tMAN : tMAN 6 2 = 4 / 3 := ex1_tMAN

/-- **Section VI-B Erratum (6th Proportional Fairness Candidate Ratio, Equation (33))**:
For `k = 6`, `(20 - 10 - 6) / ((7/8) * 3 + (6/8) * 1) = 4 / (27/8) = 32 / 27 ≠ 32 / 22`.
The minimum across `k ∈ {1, ..., 6}` remains `140 / 125 = 28 / 25` at `k = 4`. -/
theorem ex2_k6_ratio_ne :
    let r6 : ℝ := ((8 / 8 : ℝ) * 20 - 10 - 6) / ((7 / 8 : ℝ) * 3 + (6 / 8 : ℝ) * 1)
    r6 = 32 / 27 ∧ r6 ≠ 32 / 22 := by
  dsimp only
  constructor <;> norm_num

/-- Explicit sum-quality maximizing profile `Q_{mΣ} = (25/32, 25/32, 51/64, 307/320, 1, 1)` for
`exMultiRates1` (Section VI-B, Equation (36)). -/
@[nolint defsWithUnderscore]
noncomputable def ex2SumQualityExplicit : QualityProfile 6 where
  Q := ![25 / 32, 25 / 32, 51 / 64, 307 / 320, 1, 1]
  Q_nonneg k := by fin_cases k <;> norm_num
  Q_le_one k := by fin_cases k <;> norm_num
  Q_mono k₁ k₂ hk := by
    fin_cases k₁ <;> fin_cases k₂ <;> simp_all <;> norm_num

@[simp]
theorem ex2SumQualityExplicit_Q_apply (k : Fin 6) :
    ex2SumQualityExplicit.Q k =
      (![25 / 32, 25 / 32, 51 / 64, 307 / 320, 1, 1] : Fin 6 → ℝ) k := by
  unfold ex2SumQualityExplicit
  rfl

/-- Cumulative information loads `L(Q_{mΣ}) = (125/16, 25/2, 15, 35/2, 6057/320, 787/40)` for
`exMultiRates1` (Section VI-B, Equation (37)). -/
theorem ex2_cumulLoad_explicit :
    cumulLoad 6 2 ex2SumQualityExplicit =
      ![125 / 16, 25 / 2, 15, 35 / 2, 6057 / 320, 787 / 40] := by
  ext k
  fin_cases k
  · rw [cumulLoad_six_two_0]; simp; norm_num
  · rw [cumulLoad_six_two_1]; simp; norm_num
  · rw [cumulLoad_six_two_2]; simp; norm_num
  · rw [cumulLoad_six_two_3]; simp; norm_num
  · rw [cumulLoad_six_two_4]; simp; norm_num
  · rw [cumulLoad_six_two_5]; simp; norm_num

/-- Exact sub-signal loads `ℓ(Q_{mΣ}) = (125/16, 75/16, 5/2, 5/2, 457/320, 239/320)` for
`exMultiRates1`, together with the discrepancy `ℓ_2 = 75/16 ≠ 175/16` against Equation (37). -/
theorem ex2_subsignalLoad_explicit :
    subsignalLoad 6 2 ex2SumQualityExplicit =
      ![125 / 16, 75 / 16, 5 / 2, 5 / 2, 457 / 320, 239 / 320] ∧
      subsignalLoad 6 2 ex2SumQualityExplicit ⟨1, by omega⟩ ≠ 175 / 16 := by
  have hdiff : ∀ n : Fin 6,
      subsignalLoad 6 2 ex2SumQualityExplicit n =
        cumulLoad 6 2 ex2SumQualityExplicit n -
          (if hk : 0 < n.1 then cumulLoad 6 2 ex2SumQualityExplicit ⟨n.1 - 1, by omega⟩ else 0) :=
    fun n => (cumulLoad_sub_prev_eq_subsignalLoad ex2SumQualityExplicit n).symm
  refine ⟨?_, ?_⟩
  · ext k
    rw [hdiff k, ex2_cumulLoad_explicit]
    fin_cases k <;> norm_num
  · rw [hdiff ⟨1, by omega⟩, ex2_cumulLoad_explicit]
    norm_num

/-- Bottleneck load-to-strength ratio `L_w(Q_{mΣ}) / α_w = 20` attained at user `w = 4` (`⟨3, _⟩`)
(and equally at `w = 2, 3`) for `exMultiRates1` (Section VI-B, Equation (37)). -/
theorem ex2_bottleneck_ratio_explicit :
    cumulLoad 6 2 ex2SumQualityExplicit ⟨3, by omega⟩ / ex2Channel.α ⟨3, by omega⟩ = 20 ∧
      ∀ k : Fin 6, cumulLoad 6 2 ex2SumQualityExplicit k / ex2Channel.α k ≤ 20 := by
  refine ⟨?_, ?_⟩
  · simp [ex2_cumulLoad_explicit]; norm_num
  · intro k
    simp only [ex2_cumulLoad_explicit, ex2Channel_α_apply]
    fin_cases k <;> norm_num

/-- All six superposition power exponents `π = (25/64, 5/8, 6/8, 7/8, 6057/6400, 787/800)` for
`exMultiRates1` (Section VI-B, Equation (38), restoring the omitted 5th exponent `6057/6400`). -/
theorem ex2_powerExponents_explicit :
    powerExponent 6 2 ex2Channel ex2SumQualityExplicit =
      ![25 / 64, 5 / 8, 6 / 8, 7 / 8, 6057 / 6400, 787 / 800] := by
  set w := bottleneckUser 6 2 ex2Channel ex2SumQualityExplicit
  have hw_le : cumulLoad 6 2 ex2SumQualityExplicit w / ex2Channel.α w ≤ 20 :=
    ex2_bottleneck_ratio_explicit.2 w
  have hw_ge : 20 ≤ cumulLoad 6 2 ex2SumQualityExplicit w / ex2Channel.α w := by
    have hbot := cumulLoad_div_α_le_bottleneck 6 2 ex2Channel ex2SumQualityExplicit ⟨3, by omega⟩
    linarith [ex2_bottleneck_ratio_explicit.1]
  have hw_ratio : cumulLoad 6 2 ex2SumQualityExplicit w / ex2Channel.α w = 20 :=
    le_antisymm hw_le hw_ge
  have hαw_ne : ex2Channel.α w ≠ 0 := ne_of_gt (ex2Channel.α_pos w)
  have hw_load : cumulLoad 6 2 ex2SumQualityExplicit w = 20 * ex2Channel.α w :=
    (div_eq_iff hαw_ne).mp hw_ratio
  ext k
  rw [powerExponent_def]
  change (cumulLoad 6 2 ex2SumQualityExplicit k / cumulLoad 6 2 ex2SumQualityExplicit w) *
      ex2Channel.α w = _
  rw [hw_load, div_mul_eq_mul_div, mul_div_mul_right _ _ hαw_ne, ex2_cumulLoad_explicit]
  fin_cases k <;> norm_num

/-! ### Proportional Fairness Evaluation (`exMultiRates1`, Section VI-B) -/

private theorem ex2_baseline_cumulLoad :
    cumulLoad 6 2 (baselineQuality ex2Channel) =
      ![5, 37 / 4, 51 / 4, 125 / 8, 145 / 8, 155 / 8] := by
  ext k
  fin_cases k
  · rw [cumulLoad_six_two_0]; simp; norm_num
  · rw [cumulLoad_six_two_1]; simp; norm_num
  · rw [cumulLoad_six_two_2]; simp; norm_num
  · rw [cumulLoad_six_two_3]; simp; norm_num
  · rw [cumulLoad_six_two_4]; simp; norm_num
  · rw [cumulLoad_six_two_5]; simp; norm_num

/-- Unsaturated proportional fairness scaling multiplier `β₀ = 160 / 155 = 32 / 31` for
`exMultiRates1` at `T_tar = T_MAN = 4 / 3`, which saturates users `5` and `6` (`α_5 = α_6 = 1`)
prior to water-filling refinement (Section V-A and Section VI-B). -/
theorem ex2_propFair_beta :
    propFairMultiplier 6 2 ex2Channel (4 / 3) = 160 / 155 := by
  have hcand : ∀ k : Fin 6,
      propFairCandidate 6 2 ex2Channel (4 / 3) k =
        (![2, 100 / 74, 120 / 102, 140 / 125, 160 / 145, 160 / 155] : Fin 6 → ℝ) k := by
    intro k
    rw [propFairCandidate_def, ex2_baseline_cumulLoad, ex2Channel_α_apply]
    fin_cases k <;> norm_num [Nat.choose]
  apply le_antisymm
  · rw [propFairMultiplier_def]
    have hle := Finset.inf'_le (propFairCandidate 6 2 ex2Channel (4 / 3))
      (Finset.mem_univ (⟨5, by omega⟩ : Fin 6))
    rw [hcand ⟨5, by omega⟩] at hle
    exact le_trans hle (by simp)
  · rw [propFairMultiplier_def, Finset.le_inf'_iff]
    intro k _
    rw [hcand k]
    rcases k with ⟨_ | _ | _ | _ | _ | _ | k, hk⟩ <;> try omega
    all_goals simp
    all_goals norm_num

/-- Initial proportionally fair quality profile `Q_0 = (16/31, 20/31, 24/31, 28/31, 1, 1)`
at `β₀ = 160 / 155 = 32 / 31`, saturating users `5` and `6`. -/
theorem ex2_propFair_initial_Q :
    (propFairProfile 6 2 ex2Channel (4 / 3) (by omega) (le_of_eq ex2_tMAN)).Q =
      ![16 / 31, 20 / 31, 24 / 31, 28 / 31, 1, 1] := by
  ext k
  rw [propFairProfile_Q, ex2_propFair_beta, ex2Channel_α_apply]
  fin_cases k <;> simp <;> norm_num

/-- Upper bound `β_wf ≤ 140 / 125 = 28 / 25` on the water-filled proportional fairness multiplier
after freezing saturated users `Q_5 = Q_6 = 1` (Section VI-B, Equation (33)). -/
theorem ex2_propFair_waterfill_le :
    propFairWaterfillMultiplier 6 2 ex2Channel (4 / 3)
      (propFairProfile 6 2 ex2Channel (4 / 3) (by omega) (le_of_eq ex2_tMAN)) ≤ 140 / 125 := by
  set Q₀ := propFairProfile 6 2 ex2Channel (4 / 3) (by omega) (le_of_eq ex2_tMAN)
  set β₁ := propFairWaterfillMultiplier 6 2 ex2Channel (4 / 3) Q₀
  set Q₁ := propFairWaterfillStep 6 2 ex2Channel (4 / 3) Q₀
  have hprev : deliveryTime 6 2 ex2Channel Q₀ ≤ 4 / 3 :=
    propFairProfile_feasible (by omega : 2 < 6) ex2Channel (le_of_eq ex2_tMAN)
  have hprop : ∀ k : Fin 6, Q₀.Q k < 1 → Q₀.Q k = (160 / 155 : ℝ) * ex2Channel.α k := by
    intro k hk
    rw [ex2_propFair_initial_Q] at hk ⊢
    rw [ex2Channel_α_apply]
    fin_cases k <;> simp at hk ⊢ <;> norm_num
  have hfeas₁ : deliveryTime 6 2 ex2Channel Q₁ ≤ 4 / 3 :=
    propFairWaterfillStep_feasible (by omega : 2 < 6) ex2Channel (4 / 3) Q₀ hprev hprop
  have hw3 := (deliveryTime_le_iff.mp hfeas₁) ⟨3, by omega⟩
  have hα3 : 0 < ex2Channel.α ⟨3, by omega⟩ := ex2Channel.α_pos ⟨3, by omega⟩
  have hC : (0 : ℝ) < (Nat.choose 6 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hmul : Q₁.Q 0 * 1 + Q₁.Q 1 * 3 + Q₁.Q 2 * 6 + Q₁.Q 3 * 10 ≤
      (4 / 3 : ℝ) * ((7 / 8 : ℝ) * 15) := by
    have hmul0 := (div_le_iff₀ (mul_pos hα3 hC)).mp hw3
    rw [cumulLoad_six_two_3, ex2Channel_α_apply] at hmul0
    have hchoose : (Nat.choose 6 2 : ℝ) = 15 := by norm_num [Nat.choose]
    rw [hchoose] at hmul0
    simpa using hmul0
  have hq0 : min (β₁ * (4 / 8)) 1 ≤ Q₁.Q 0 := by
    change min (β₁ * (4 / 8)) 1 ≤ (propFairWaterfillStep 6 2 ex2Channel (4 / 3) Q₀).Q 0
    rw [propFairWaterfillStep_Q, ex2Channel_α_apply]
    exact le_max_right _ _
  have hq1 : min (β₁ * (5 / 8)) 1 ≤ Q₁.Q 1 := by
    change min (β₁ * (5 / 8)) 1 ≤ (propFairWaterfillStep 6 2 ex2Channel (4 / 3) Q₀).Q 1
    rw [propFairWaterfillStep_Q, ex2Channel_α_apply]
    exact le_max_right _ _
  have hq2 : min (β₁ * (6 / 8)) 1 ≤ Q₁.Q 2 := by
    change min (β₁ * (6 / 8)) 1 ≤ (propFairWaterfillStep 6 2 ex2Channel (4 / 3) Q₀).Q 2
    rw [propFairWaterfillStep_Q, ex2Channel_α_apply]
    exact le_max_right _ _
  have hq3 : min (β₁ * (7 / 8)) 1 ≤ Q₁.Q 3 := by
    change min (β₁ * (7 / 8)) 1 ≤ (propFairWaterfillStep 6 2 ex2Channel (4 / 3) Q₀).Q 3
    rw [propFairWaterfillStep_Q, ex2Channel_α_apply]
    exact le_max_right _ _
  by_contra hgt
  push Not at hgt
  have hm0 : 14 / 25 < min (β₁ * (4 / 8)) 1 := lt_min (by linarith) (by norm_num)
  have hm1 : 7 / 10 < min (β₁ * (5 / 8)) 1 := lt_min (by linarith) (by norm_num)
  have hm2 : 21 / 25 < min (β₁ * (6 / 8)) 1 := lt_min (by linarith) (by norm_num)
  have hm3 : 49 / 50 < min (β₁ * (7 / 8)) 1 := lt_min (by linarith) (by norm_num)
  linarith

/-- Proportionally fair quality allocation `Q_PFO = (14/25, 7/10, 21/25, 49/50, 1, 1)` at
multiplier `β = 140 / 125 = 28 / 25` for `exMultiRates1` (Section VI-B, Equation (34)). -/
theorem ex2_propFair_Q :
    (scaledFairQuality ex2Channel (140 / 125) (by norm_num)).Q =
      ![14 / 25, 7 / 10, 21 / 25, 49 / 50, 1, 1] := by
  ext k
  rw [scaledFairQuality_Q, ex2Channel_α_apply]
  fin_cases k <;> simp <;> norm_num

/-- Feasibility `deliveryTime ≤ 4 / 3 = T_MAN` of the proportionally fair profile `Q_PFO` at
`β = 140 / 125` (Section VI-B, Equations (33)–(34)). -/
theorem ex2_propFair_Q_feasible :
    deliveryTime 6 2 ex2Channel (scaledFairQuality ex2Channel (140 / 125) (by norm_num)) ≤
      4 / 3 := by
  rw [deliveryTime_le_iff]
  intro w
  have hα : 0 < ex2Channel.α w := ex2Channel.α_pos w
  have hC : (0 : ℝ) < (Nat.choose 6 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [div_le_iff₀ (mul_pos hα hC)]
  have hchoose : (Nat.choose 6 2 : ℝ) = 15 := by norm_num [Nat.choose]
  rw [hchoose]
  rcases w with ⟨_ | _ | _ | _ | _ | _ | w, hw⟩ <;> try omega
  · rw [cumulLoad_six_two_0, ex2_propFair_Q, ex2Channel_α_apply]; simp; norm_num
  · rw [cumulLoad_six_two_1, ex2_propFair_Q, ex2Channel_α_apply]; simp; norm_num
  · rw [cumulLoad_six_two_2, ex2_propFair_Q, ex2Channel_α_apply]; simp; norm_num
  · rw [cumulLoad_six_two_3, ex2_propFair_Q, ex2Channel_α_apply]; simp; norm_num
  · rw [cumulLoad_six_two_4, ex2_propFair_Q, ex2Channel_α_apply]; simp; norm_num
  · rw [cumulLoad_six_two_5, ex2_propFair_Q, ex2Channel_α_apply]; simp; norm_num

/-! ### Sum-Quality Maximization Evaluation (`exMultiRates1`, Section VI-B) -/

private theorem ex2SumQualityExplicit_feasible :
    deliveryTime 6 2 ex2Channel ex2SumQualityExplicit ≤ 4 / 3 := by
  rw [deliveryTime_le_iff]
  intro k
  have hbot := ex2_bottleneck_ratio_explicit.2 k
  have hα : 0 < ex2Channel.α k := ex2Channel.α_pos k
  have hC : (0 : ℝ) < (Nat.choose 6 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hload : cumulLoad 6 2 ex2SumQualityExplicit k ≤ 20 * ex2Channel.α k :=
    (div_le_iff₀ hα).mp hbot
  rw [div_le_iff₀ (mul_pos hα hC)]
  have hchoose : (Nat.choose 6 2 : ℝ) = 15 := by norm_num [Nat.choose]
  rw [hchoose]
  linarith

/-- Sum-quality maximizing profile `(sumQualityProfile 6 2 ex2Channel (4/3) ...).Q` equals
`(25/32, 25/32, 51/64, 307/320, 1, 1)` for `exMultiRates1` (Section VI-B, Equation (36)). -/
theorem ex2_sumQuality_Q :
    (sumQualityProfile 6 2 ex2Channel (4 / 3) (by omega) (le_of_eq ex2_tMAN)).Q =
      ![25 / 32, 25 / 32, 51 / 64, 307 / 320, 1, 1] := by
  set Q := sumQualityProfile 6 2 ex2Channel (4 / 3) (by omega) (le_of_eq ex2_tMAN)
  have hfeas := sumQualityProfile_feasible (by omega : 2 < 6) ex2Channel (le_of_eq ex2_tMAN)
  have hopt : ∑ k : Fin 6, ex2SumQualityExplicit.Q k ≤ ∑ k : Fin 6, Q.Q k :=
    sumQualityProfile_optimal (by omega : 2 < 6) ex2Channel (le_of_eq ex2_tMAN)
      ex2SumQualityExplicit ex2SumQualityExplicit_feasible
  have hbound : ∀ w : Fin 6, cumulLoad 6 2 Q w ≤ ex2Channel.α w * 20 := by
    intro w
    have hw := (deliveryTime_le_iff.mp hfeas) w
    have hα : 0 < ex2Channel.α w := ex2Channel.α_pos w
    have hC : (0 : ℝ) < (Nat.choose 6 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hmul := (div_le_iff₀ (mul_pos hα hC)).mp hw
    have hchoose : (Nat.choose 6 2 : ℝ) = 15 := by norm_num [Nat.choose]
    rw [hchoose] at hmul
    linarith
  have hw1 : 6 * Q.Q 0 + 10 * Q.Q 1 ≤ 25 / 2 := by
    have h1 := hbound ⟨1, by omega⟩
    rw [cumulLoad_six_two_1, ex2Channel_α_apply] at h1
    simp at h1
    linarith
  have hw2 : 3 * Q.Q 0 + 6 * Q.Q 1 + 10 * Q.Q 2 ≤ 15 := by
    have h2 := hbound ⟨2, by omega⟩
    rw [cumulLoad_six_two_2, ex2Channel_α_apply] at h2
    simp at h2
    linarith
  have hw3 : Q.Q 0 + 3 * Q.Q 1 + 6 * Q.Q 2 + 10 * Q.Q 3 ≤ 35 / 2 := by
    have h3 := hbound ⟨3, by omega⟩
    rw [cumulLoad_six_two_3, ex2Channel_α_apply] at h3
    simp at h3
    linarith
  have hm01 : Q.Q 0 ≤ Q.Q 1 := Q.Q_mono (Fin.zero_le _)
  have hq4 : Q.Q 4 ≤ 1 := Q.Q_le_one 4
  have hq5 : Q.Q 5 ≤ 1 := Q.Q_le_one 5
  have hsum : 1702 / 320 ≤ Q.Q 0 + Q.Q 1 + Q.Q 2 + Q.Q 3 + Q.Q 4 + Q.Q 5 := by
    simp [Fin.sum_univ_six] at hopt
    linarith
  ext k
  fin_cases k <;> simp <;> linarith

/-- Equality between `sumQualityProfile 6 2 ex2Channel (4/3)` and `ex2SumQualityExplicit`. -/
theorem ex2_sumQuality_eq_explicit :
    sumQualityProfile 6 2 ex2Channel (4 / 3) (by omega) (le_of_eq ex2_tMAN) =
      ex2SumQualityExplicit :=
  QualityProfile.ext ex2_sumQuality_Q

/-- Cumulative loads, sub-signal loads, bottleneck ratio, and all six power exponents evaluated
directly on `sumQualityProfile 6 2 ex2Channel (4/3)` (Section VI-B, Equations (37)–(38)). -/
theorem ex2_sumQuality_loads_and_exponents :
    let Q := sumQualityProfile 6 2 ex2Channel (4 / 3) (by omega) (le_of_eq ex2_tMAN)
    cumulLoad 6 2 Q = ![125 / 16, 25 / 2, 15, 35 / 2, 6057 / 320, 787 / 40] ∧
      subsignalLoad 6 2 Q = ![125 / 16, 75 / 16, 5 / 2, 5 / 2, 457 / 320, 239 / 320] ∧
      cumulLoad 6 2 Q ⟨3, by omega⟩ / ex2Channel.α ⟨3, by omega⟩ = 20 ∧
      powerExponent 6 2 ex2Channel Q =
        ![25 / 64, 5 / 8, 6 / 8, 7 / 8, 6057 / 6400, 787 / 800] := by
  dsimp only
  rw [ex2_sumQuality_eq_explicit]
  exact ⟨ex2_cumulLoad_explicit, ex2_subsignalLoad_explicit.1,
    ex2_bottleneck_ratio_explicit.1, ex2_powerExponents_explicit⟩

/-- Iterated water-filling proportional fairness on `exMultiRates1` converges to the exact
optimal multiplier `β = 140 / 125 = 28 / 25` and profile `Q_PFO` (Section V-A & VI-B). -/
theorem ex2_propFair_waterfillIter :
    propFairWaterfillIterMultiplier 6 2 ex2Channel (4 / 3) (by omega) (le_of_eq ex2_tMAN) =
        140 / 125 ∧
      (propFairWaterfillIter 6 2 ex2Channel (4 / 3) (by omega) (le_of_eq ex2_tMAN)).Q =
        ![14 / 25, 7 / 10, 21 / 25, 49 / 50, 1, 1] := by
  have hfeas :
      deliveryTime 6 2 ex2Channel (scaledFairQuality ex2Channel (140 / 125) (by norm_num)) ≤
        4 / 3 := ex2_propFair_Q_feasible
  have hQ0_le := propFairWaterfillIter_optimal_quality (by omega : 2 < 6) ex2Channel
    (le_of_eq ex2_tMAN) (by norm_num : (0 : ℝ) ≤ 140 / 125) hfeas 0
  have hfeas_wf :
      deliveryTime 6 2 ex2Channel
        (propFairWaterfillIter 6 2 ex2Channel (4 / 3) (by omega) (le_of_eq ex2_tMAN)) ≤ 4 / 3 :=
    propFairWaterfillIter_feasible (by omega : 2 < 6) ex2Channel (le_of_eq ex2_tMAN)
  set βwf := propFairWaterfillIterMultiplier 6 2 ex2Channel (4 / 3) (by omega) (le_of_eq ex2_tMAN)
  set Qwf := propFairWaterfillIter 6 2 ex2Channel (4 / 3) (by omega) (le_of_eq ex2_tMAN)
  have hQwf_eq : Qwf = scaledFairQuality ex2Channel βwf
      (le_trans zero_le_one (propFairWaterfillIter_ge_one (by omega : 2 < 6) ex2Channel
        (le_of_eq ex2_tMAN))) :=
    propFairWaterfillIter_eq_scaledFairQuality (by omega : 2 < 6) ex2Channel (le_of_eq ex2_tMAN)
  have hβwf_ge : 140 / 125 ≤ βwf := by
    have hq : Qwf.Q 0 = min (βwf * ex2Channel.α 0) 1 := by
      rw [hQwf_eq, scaledFairQuality_Q]
    have h0 : (scaledFairQuality ex2Channel (140 / 125) (by norm_num)).Q 0 = 14 / 25 := by
      rw [ex2_propFair_Q]; rfl
    rw [h0, hq, ex2Channel_α_apply] at hQ0_le
    have hle : (14 / 25 : ℝ) ≤ βwf * (4 / 8) := le_trans hQ0_le (min_le_left _ _)
    linarith
  have hβwf_le : βwf ≤ 140 / 125 := by
    by_contra hgt
    push Not at hgt
    have hw3 := (deliveryTime_le_iff.mp hfeas_wf) ⟨3, by omega⟩
    have hα3 : 0 < ex2Channel.α ⟨3, by omega⟩ := ex2Channel.α_pos ⟨3, by omega⟩
    have hC : (0 : ℝ) < (Nat.choose 6 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hmul := (div_le_iff₀ (mul_pos hα3 hC)).mp hw3
    rw [cumulLoad_six_two_3, ex2Channel_α_apply] at hmul
    have hchoose : (Nat.choose 6 2 : ℝ) = 15 := by norm_num [Nat.choose]
    rw [hchoose] at hmul
    have hq0 : 14 / 25 < Qwf.Q 0 := by
      rw [hQwf_eq, scaledFairQuality_Q, ex2Channel_α_apply]
      have h0 : (![4 / 8, 5 / 8, 6 / 8, 7 / 8, 1, 1] : Fin 6 → ℝ) 0 = 4 / 8 := rfl
      rw [h0]
      exact lt_min (by linarith) (by norm_num)
    have hq1 : 7 / 10 < Qwf.Q 1 := by
      rw [hQwf_eq, scaledFairQuality_Q, ex2Channel_α_apply]
      have h1 : (![4 / 8, 5 / 8, 6 / 8, 7 / 8, 1, 1] : Fin 6 → ℝ) 1 = 5 / 8 := rfl
      rw [h1]
      exact lt_min (by linarith) (by norm_num)
    have hq2 : 21 / 25 < Qwf.Q 2 := by
      rw [hQwf_eq, scaledFairQuality_Q, ex2Channel_α_apply]
      have h2 : (![4 / 8, 5 / 8, 6 / 8, 7 / 8, 1, 1] : Fin 6 → ℝ) 2 = 6 / 8 := rfl
      rw [h2]
      exact lt_min (by linarith) (by norm_num)
    have hq3 : 49 / 50 < Qwf.Q 3 := by
      rw [hQwf_eq, scaledFairQuality_Q, ex2Channel_α_apply]
      have h3 : (![4 / 8, 5 / 8, 6 / 8, 7 / 8, 1, 1] : Fin 6 → ℝ) 3 = 7 / 8 := rfl
      rw [h3]
      exact lt_min (by linarith) (by norm_num)
    simp at hmul
    linarith
  have hβ_eq : βwf = 140 / 125 := le_antisymm hβwf_le hβwf_ge
  refine ⟨hβ_eq, ?_⟩
  ext k
  rw [hQwf_eq, scaledFairQuality_Q, hβ_eq, ex2Channel_α_apply]
  fin_cases k <;> simp <;> norm_num

/-- Non-vacuous witness of Theorem 1 (`theorem_general_case`) in the uncached regime `t = 0`
(`K = 6`, `ex2Channel`, `ex2SumQualityExplicit`). -/
theorem ex_t_zero_general_case :
    (∀ {P : ℝ}, 1 ≤ P →
        (∀ n : Fin 6, 0 ≤ subsignalPower 6 0 ex2Channel ex2SumQualityExplicit n P) ∧
          (∑ n : Fin 6, subsignalPower 6 0 ex2Channel ex2SumQualityExplicit n P) ≤ 1) ∧
      (∀ k n : Fin 6, n ≤ k → 0 < subsignalLoad 6 0 ex2SumQualityExplicit n →
        gndtLimit (subsignalDelay 6 0 ex2Channel ex2SumQualityExplicit k n)
          (deliveryTime 6 0 ex2Channel ex2SumQualityExplicit)) ∧
      gndtLimit
        (overallDeliveryDelay 6 0 ex2Channel ex2SumQualityExplicit (by omega)
          (fun k => by fin_cases k <;> simp [ex2SumQualityExplicit]))
        (deliveryTime 6 0 ex2Channel ex2SumQualityExplicit) :=
  theorem_general_case ex2Channel (by omega : 0 < 6)
    (fun k => by fin_cases k <;> simp [ex2SumQualityExplicit])

end Papers.arxiv_2403_01558
