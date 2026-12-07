module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Real-time Tracking of Markov Remote Sources",
   arXiv:2102.03245 (v1), https://arxiv.org/abs/2102.03245. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03245.BeliefProcess
public import Papers.arxiv_2102_03245.CausalMDP
public import Papers.arxiv_2102_03245.Defs
public import Papers.arxiv_2102_03245.MAoIIAverage
public import Papers.arxiv_2102_03245.StationaryThreshold
public import Papers.arxiv_2102_03245.ThresholdAoI
public import Papers.arxiv_2102_03245.ThresholdMAoII
public import Papers.arxiv_2102_03245.ThresholdOptimality
public import Papers.arxiv_2102_03245.WhittlePolicy

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Concrete Counterexamples for Source Formula Discrepancies and Joint Intended-Domain Witness

Concrete intended-domain parameter evaluations comparing the printed closed-form expressions in
Saad Kriouile and Mohamad Assaad, *Minimizing the Age of Incorrect Information for Real-time
Tracking of Markov Remote Sources* (`arXiv:2102.03245v1`), against the canonical Markov chain,
steady-state, Bellman, and Whittle index quantities, together with a joint multi-user
non-vacuity witness on the heterogeneous two-class network of Section V, proved under standard
Lean axioms:

* One-step MAoII increment evaluation (`counterexample_maoiiCost_step_factor`) on the symmetric
  three-state Markov source `(N = 3, p = 3/5, r = 1/5)`, contrasting `b^2 - b^1 = 12/25` with the
  printed prefactor expression `N r ((1 - r)^2 - (p - r)^2) = 36/125`.
* Steady-state and causal long-run average MAoII evaluation (`counterexample_maoiiAvgCost_paper`)
  at `(N = 3, p = 3/5, r = 1/5, ρ = 1/2, n = 1)`, quantifying the `-1/90` offset relative to
  `maoiiAvgCostPaper` arising from the geometric-tail denominator `1 - (1 - ρ)(1 - N r)`.
* Exact MAoII Whittle index and step comparisons (`counterexample_maoiiWhittleExpr_paper` and
  `counterexample_maoiiWhittleExpr_step_paper`) at `(N = 3, p = 3/5, r = 1/5, ρ = 1/2, n = 1)`.
* High-subsidy counterexamples (`counterexample_thresholdPolicy_above_whittleLimit` and
  `counterexample_increasingThresholdPolicy_above_whittleLimit`) at `(N = 2, p = 3/4, r = 1/4,
  ρ = 1/2, W = 5)` above `maoiiWhittleLimit 2 (1/2) (1/4) = 4`, showing that the always-passive
  policy achieves the global causal minimum `2` and strictly outperforms every increasing
  threshold policy `π`.
* Comprehensive joint intended-domain witness (`intended_domain_scenario1_witness`) on the
  two-user heterogeneous network of Section V Scenario 1 (`Nu = 2, M = 1`, `(N₁, p₁, r₁, ρ₁) =
  (8, 3/10, 1/10, 7/10)` and `(N₂, p₂, r₂, ρ₂) = (2, 3/5, 2/5, 1/2)`).

## Source correspondence

* `age_belief.tex` (`arXiv:2102.03245v1`):
  * App. C (`\label{lem:MAoII_increasing}`, line 1065): `counterexample_maoiiCost_step_factor`.
  * Sec. IV-C (Proposition 3, Eq. (28), lines 738–742): `counterexample_maoiiAvgCost_paper`.
  * Sec. IV-C (`\label{theo:Whittle_index_expressions}`, lines 791–796) and App. E (lines
    1162–1166, 1176–1178): `counterexample_maoiiWhittleExpr_paper`,
    `counterexample_maoiiWhittleExpr_step_paper`.
  * Sec. IV-B (`\label{theo:threshold_policy_2}`, lines 686–688) and App. C (lines 1136–1140):
    `counterexample_thresholdPolicy_above_whittleLimit`,
    `counterexample_increasingThresholdPolicy_above_whittleLimit`.
  * Sec. V (`\label{sec:num_reslt}`, Scenario 1, lines 854–858):
    `intended_domain_scenario1_witness`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2102_03245

/-! ### 1. Concrete Counterexamples Satisfying All Standing Source and Channel Assumptions -/

section Counterexamples

/-- On the intended-domain three-state Markov source `(N = 3, p = 3/5, r = 1/5)`, all standing
source assumptions hold, `maoiiCost (3/5) (1/5) j` equals the path-space expectation of
`incorrectAgeRV` under `sourceChainLaw`, and at `j = 1` the one-step increment
`maoiiCost (3/5) (1/5) 2 - maoiiCost (3/5) (1/5) 1 = 12/25` differs from the printed expression
`3 * (1/5) * ((1 - 1/5)^2 - (3/5 - 1/5)^2) = 36/125`. -/
theorem counterexample_maoiiCost_step_factor :
    (2 ≤ (3 : ℕ) ∧ 0 < (1 / 5 : ℝ) ∧ (1 / 5 : ℝ) ≤ 3 / 5 ∧
      (3 / 5 : ℝ) + ((3 : ℝ) - 1) * (1 / 5) = 1) ∧
    (∀ (x₀ : Fin 3) (j : ℕ+), ∫ ω, (incorrectAgeRV x₀ (j : ℕ) ω : ℝ)
      ∂(sourceChainLaw 3 (3 / 5) (1 / 5) (by norm_num) (by norm_num) (by norm_num) x₀) =
      maoiiCost (3 / 5) (1 / 5) j) ∧
    maoiiCost (3 / 5) (1 / 5) 2 - maoiiCost (3 / 5) (1 / 5) 1 = 12 / 25 ∧
    (3 : ℝ) * (1 / 5) * ((1 - 1 / 5) ^ 2 - (3 / 5 - 1 / 5) ^ 2) = 36 / 125 ∧
    maoiiCost (3 / 5) (1 / 5) 2 - maoiiCost (3 / 5) (1 / 5) 1 ≠
      (3 : ℝ) * (1 / 5) * ((1 - 1 / 5) ^ 2 - (3 / 5 - 1 / 5) ^ 2) := by
  have hstep : maoiiCost (3 / 5) (1 / 5) 2 - maoiiCost (3 / 5) (1 / 5) 1 = 12 / 25 := by
    have h := maoiiCost_succ_sub (N := 3) (by omega) (p := 3 / 5) (r := 1 / 5) (by norm_num) 1
    rw [show (1 : ℕ+) + 1 = 2 from rfl] at h
    rw [h]; simp only [PNat.val_ofNat]; norm_num
  refine ⟨by norm_num, fun x₀ j ↦ integral_incorrectAgeRV_eq_maoiiCost 3 (3 / 5) (1 / 5)
    (by norm_num) (by norm_num) (by norm_num) x₀ j, hstep, by norm_num, ?_⟩
  rw [hstep]; norm_num

/-- On `(N = 3, p = 3/5, r = 1/5, ρ = 1/2, n = 1, j₀ = 1)`, all standing source and channel
assumptions hold, and both the stationary average MAoII cost `thresholdSteadyAvgCost` and the
causal long-run average cost `singleCausalLongRunAvg` under `thresholdPolicy 1` differ from the
printed formula `maoiiAvgCostPaper 3 (1/2) (1/5) 1` by `-1/90`. -/
theorem counterexample_maoiiAvgCost_paper :
    (2 ≤ (3 : ℕ) ∧ 0 < (1 / 5 : ℝ) ∧ (1 / 5 : ℝ) ≤ 3 / 5 ∧
      (3 / 5 : ℝ) + ((3 : ℝ) - 1) * (1 / 5) = 1 ∧ 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1) ∧
    thresholdSteadyAvgCost (maoiiCost (3 / 5) (1 / 5)) (1 / 2) 1 -
      maoiiAvgCostPaper 3 (1 / 2) (1 / 5) 1 = -1 / 90 ∧
    thresholdSteadyAvgCost (maoiiCost (3 / 5) (1 / 5)) (1 / 2) 1 ≠
      maoiiAvgCostPaper 3 (1 / 2) (1 / 5) 1 ∧
    singleCausalLongRunAvg (1 / 2) (by norm_num) (by norm_num) (maoiiCost (3 / 5) (1 / 5)) 0
      (stationaryCausalPolicy (thresholdPolicy 1)) 1 ≠
      (maoiiAvgCostPaper 3 (1 / 2) (1 / 5) 1 : EReal) := by
  have hsteady := thresholdSteadyAvgCost_maoiiCost (N := 3) (by omega) (p := 3 / 5) (r := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (ρ := 1 / 2) (by norm_num) (by norm_num) 1
  have hcausal := singleCausalLongRunAvg_maoiiCost_thresholdPolicy (N := 3) (by omega)
    (p := 3 / 5) (r := 1 / 5) (by norm_num) (by norm_num) (by norm_num) (ρ := 1 / 2)
    (by norm_num) (by norm_num) 1 1
  have hne : maoiiAvgCost 3 (1 / 2) (1 / 5) 1 ≠ maoiiAvgCostPaper 3 (1 / 2) (1 / 5) 1 := by
    rw [ne_eq, maoiiAvgCost_eq_paper_iff (by omega) (by norm_num) (by norm_num) (by norm_num) 1]
    norm_num
  have hdiff : thresholdSteadyAvgCost (maoiiCost (3 / 5) (1 / 5)) (1 / 2) 1 -
      maoiiAvgCostPaper 3 (1 / 2) (1 / 5) 1 = -1 / 90 := by
    rw [hsteady, maoiiAvgCost_sub_paper (by omega) (by norm_num) (by norm_num) (by norm_num) 1,
      thresholdStationaryDenom_one, maoiiTailDenomR_apply, maoiiTailDenomNR_apply]
    simp only [PNat.val_ofNat]; norm_num
  refine ⟨by norm_num, hdiff, hsteady ▸ hne, ?_⟩
  rwa [hcausal, ne_eq, EReal.coe_eq_coe_iff]

/-- On `(N = 3, p = 3/5, r = 1/5, ρ = 1/2, n = 1)`, all standing assumptions and MAoII
indexability hold, while both the true Whittle index `whittleIndex` and the consecutive-threshold
intersection subsidy `thresholdIntersection` differ from the printed expression
`maoiiWhittleExprPaper 3 (1/2) (1/5) 1`. -/
theorem counterexample_maoiiWhittleExpr_paper :
    (2 ≤ (3 : ℕ) ∧ 0 < (1 / 5 : ℝ) ∧ (1 / 5 : ℝ) ≤ 3 / 5 ∧
      (3 / 5 : ℝ) + ((3 : ℝ) - 1) * (1 / 5) = 1 ∧ 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1) ∧
    IsIndexable (passiveOptimalSetBdd (maoiiCost (3 / 5) (1 / 5)) (1 / 2)) ∧
    whittleIndex (passiveOptimalSetBdd (maoiiCost (3 / 5) (1 / 5)) (1 / 2)) 1 ≠
      maoiiWhittleExprPaper 3 (1 / 2) (1 / 5) 1 ∧
    thresholdIntersection (maoiiCost (3 / 5) (1 / 5)) (1 / 2) 1 ≠
      maoiiWhittleExprPaper 3 (1 / 2) (1 / 5) 1 := by
  have hw := whittleIndex_maoiiCost (N := 3) (by omega) (p := 3 / 5) (r := 1 / 5) (by norm_num)
    (by norm_num) (by norm_num) (ρ := 1 / 2) (by norm_num) (by norm_num) 1
  have hint := thresholdIntersection_maoiiCost (N := 3) (by omega) (p := 3 / 5) (r := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (ρ := 1 / 2) (by norm_num) (by norm_num) 1
  have hne :
      maoiiWhittleExpr 3 (1 / 2) (1 / 5) 1 ≠ maoiiWhittleExprPaper 3 (1 / 2) (1 / 5) 1 := by
    rw [ne_eq, maoiiWhittleExpr_eq_paper_iff (by omega) (by norm_num) (by norm_num)
      (by norm_num) 1]; norm_num
  exact ⟨by norm_num, isIndexable_maoiiCost (N := 3) (by omega) (p := 3 / 5) (r := 1 / 5)
    (by norm_num) (by norm_num) (by norm_num) (ρ := 1 / 2) (by norm_num) (by norm_num),
    hw ▸ hne, hint ▸ hne⟩

/-- On `(N = 3, p = 3/5, r = 1/5, ρ = 1/2, n = 1)`, all standing assumptions hold, and the true
Whittle-index step increment `maoiiWhittleExpr 3 (1/2) (1/5) 2 - maoiiWhittleExpr 3 (1/2) (1/5) 1
= 29/50` differs from the printed appendix step expression (`74/125`). -/
theorem counterexample_maoiiWhittleExpr_step_paper :
    (2 ≤ (3 : ℕ) ∧ 0 < (1 / 5 : ℝ) ∧ (1 / 5 : ℝ) ≤ 3 / 5 ∧
      (3 / 5 : ℝ) + ((3 : ℝ) - 1) * (1 / 5) = 1 ∧ 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1) ∧
    maoiiWhittleExpr 3 (1 / 2) (1 / 5) 2 - maoiiWhittleExpr 3 (1 / 2) (1 / 5) 1 = 29 / 50 ∧
    ((1 : ℝ) * (1 / 2) + 1) * ((1 - 1 / 5) ^ 3 - (1 - 3 * (1 / 5)) ^ 3) +
      ((1 : ℝ) * (1 / 2) + 1) * (1 - 1 / 2) / (1 - (1 - 1 / 2) * (1 - 1 / 5)) * (1 / 5) *
        (3 * (1 - 3 * (1 / 5)) ^ 3 - (1 - 1 / 5) ^ 3) = 74 / 125 ∧
    maoiiWhittleExpr 3 (1 / 2) (1 / 5) 2 - maoiiWhittleExpr 3 (1 / 2) (1 / 5) 1 ≠
      ((1 : ℝ) * (1 / 2) + 1) * ((1 - 1 / 5) ^ 3 - (1 - 3 * (1 / 5)) ^ 3) +
        ((1 : ℝ) * (1 / 2) + 1) * (1 - 1 / 2) / (1 - (1 - 1 / 2) * (1 - 1 / 5)) * (1 / 5) *
          (3 * (1 - 3 * (1 / 5)) ^ 3 - (1 - 1 / 5) ^ 3) := by
  have hstep : maoiiWhittleExpr 3 (1 / 2) (1 / 5) 2 - maoiiWhittleExpr 3 (1 / 2) (1 / 5) 1 =
      29 / 50 := by
    have h := maoiiWhittleExpr_succ_sub (N := 3) (by omega) (ρ := 1 / 2) (r := 1 / 5)
      (by norm_num) (by norm_num) (by norm_num) 1
    rw [show (1 : ℕ+) + 1 = 2 from rfl] at h
    rw [h, maoiiTailDenomR_apply, maoiiTailDenomNR_apply]
    simp only [PNat.val_ofNat, Nat.cast_one]; norm_num
  refine ⟨by norm_num, hstep, by norm_num, ?_⟩
  rw [hstep]; norm_num

/-- On `(N = 2, p = 3/4, r = 1/4, ρ = 1/2, W = 5)`, all standing source, channel, and subsidy
sign assumptions hold (`0 ≤ W` and `maoiiWhittleLimit 2 (1/2) (1/4) = 4 ≤ 5`), the always-passive
policy `fun _ ↦ false` attains the global minimum `(2 : EReal)` over all `SingleCausalPolicy`
policies, and `fun _ ↦ false` strictly outperforms `thresholdPolicy n` for every finite threshold
`n : ℕ+` and initial state `j₀ : ℕ+`. -/
theorem counterexample_thresholdPolicy_above_whittleLimit :
    (2 ≤ (2 : ℕ) ∧ 0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ 3 / 4 ∧
      (3 / 4 : ℝ) + ((2 : ℝ) - 1) * (1 / 4) = 1 ∧
      0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 ∧ 0 ≤ (5 : ℝ)) ∧
    maoiiWhittleLimit 2 (1 / 2) (1 / 4) = 4 ∧
    (∀ j₀ : ℕ+, singleCausalLongRunAvg (1 / 2) (by norm_num) (by norm_num)
      (maoiiCost (3 / 4) (1 / 4)) 5 (stationaryCausalPolicy (fun _ ↦ false)) j₀ = (2 : EReal)) ∧
    (∀ (φ : SingleCausalPolicy) (j₀ : ℕ+), (2 : EReal) ≤ singleCausalLongRunAvg (1 / 2)
      (by norm_num) (by norm_num) (maoiiCost (3 / 4) (1 / 4)) 5 φ j₀) ∧
    (∀ n j₀ : ℕ+, singleCausalLongRunAvg (1 / 2) (by norm_num) (by norm_num)
        (maoiiCost (3 / 4) (1 / 4)) 5 (stationaryCausalPolicy (fun _ ↦ false)) j₀ <
      singleCausalLongRunAvg (1 / 2) (by norm_num) (by norm_num) (maoiiCost (3 / 4) (1 / 4)) 5
        (stationaryCausalPolicy (thresholdPolicy n)) j₀) := by
  have hlim : maoiiWhittleLimit 2 (1 / 2) (1 / 4) = 4 := by rw [maoiiWhittleLimit_apply]; norm_num
  have hclim : maoiiCostLimit 2 (1 / 4) = 2 := by rw [maoiiCostLimit_def]; norm_num
  have hW : maoiiWhittleLimit 2 (1 / 2) (1 / 4) ≤ 5 := by linarith
  refine ⟨by norm_num, hlim, fun j₀ ↦ ?_, fun φ j₀ ↦ ?_, fun n j₀ ↦
    passive_strictly_beats_threshold_of_whittleLimit_le (N := 2) (by omega) (p := 3 / 4)
      (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (ρ := 1 / 2) (by norm_num)
      (by norm_num) hW n j₀⟩
  · rw [singleCausalLongRunAvg_passive_maoii (N := 2) (by omega) (p := 3 / 4) (r := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 5 j₀, hclim]; rfl
  · have hle := maoiiCostLimit_le_singleCausalLongRunAvg_of_whittleLimit_le (N := 2) (by omega)
      (p := 3 / 4) (r := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (ρ := 1 / 2)
      (by norm_num) (by norm_num) hW φ j₀
    rwa [hclim] at hle

/-- On `(N = 2, p = 3/4, r = 1/4, ρ = 1/2, W = 5)`, all standing assumptions hold (`0 ≤ W`), and
every stationary policy `π : ℕ+ → Bool` satisfying `IsIncreasingThresholdPolicy π` has strictly
larger causal long-run average cost than `stationaryCausalPolicy (fun _ ↦ false)` and neither
attains the causal infimum over `SingleCausalPolicy` nor admits a bounded canonical Bellman
solution. -/
theorem counterexample_increasingThresholdPolicy_above_whittleLimit :
    (2 ≤ (2 : ℕ) ∧ 0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ 3 / 4 ∧
      (3 / 4 : ℝ) + ((2 : ℝ) - 1) * (1 / 4) = 1 ∧
      0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 ∧ 0 ≤ (5 : ℝ)) ∧
    ∀ π : ℕ+ → Bool, IsIncreasingThresholdPolicy π →
      singleCausalLongRunAvg (1 / 2) (by norm_num) (by norm_num) (maoiiCost (3 / 4) (1 / 4)) 5
          (stationaryCausalPolicy (fun _ ↦ false)) 1 <
        singleCausalLongRunAvg (1 / 2) (by norm_num) (by norm_num) (maoiiCost (3 / 4) (1 / 4)) 5
          (stationaryCausalPolicy π) 1 ∧
      (¬ ∀ φ : SingleCausalPolicy,
        singleCausalLongRunAvg (1 / 2) (by norm_num) (by norm_num) (maoiiCost (3 / 4) (1 / 4)) 5
            (stationaryCausalPolicy π) 1 ≤
          singleCausalLongRunAvg (1 / 2) (by norm_num) (by norm_num) (maoiiCost (3 / 4) (1 / 4))
            5 φ 1) ∧
      ¬ ∃ (θ B : ℝ) (V : ℕ+ → ℝ), (∀ k, |V k| ≤ B) ∧
        IsCanonicalPolicy (fun k _ ↦ -maoiiCost (3 / 4) (1 / 4) k) (fun _ d ↦ boolInd d)
          (slotExpectationOp (1 / 2)) 5 (-θ) (fun k ↦ -V k) π := by
  have ⟨hassump, _, _, _, hbeat⟩ := counterexample_thresholdPolicy_above_whittleLimit
  refine ⟨hassump, fun π hπ ↦ ?_⟩
  obtain ⟨n, rfl⟩ := isIncreasingThresholdPolicy_iff.mp hπ
  have hlt := hbeat n 1
  refine ⟨hlt,
    fun hopt ↦ (hlt.trans_le (hopt (stationaryCausalPolicy (fun _ ↦ false)))).false, ?_⟩
  rintro ⟨θ, B, V, hB, hCan⟩
  have hW : maoiiWhittleLimit 2 (1 / 2) (1 / 4) ≤ 5 := by rw [maoiiWhittleLimit_apply]; norm_num
  have hCanP := isCanonicalPolicy_passive_maoii (N := 2) (by omega) (p := 3 / 4) (r := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (ρ := 1 / 2) (by norm_num) hW
  have hBP : ∀ k : ℕ+, |-maoiiPassiveRelVal 2 (1 / 4) k| ≤ 1 / (1 / 4 : ℝ) ^ 2 := fun k ↦ by
    rw [abs_neg]; exact abs_maoiiPassiveRelVal_le (by omega) (by norm_num) (by norm_num) k
  have hK : ∀ d : Bool, IsMarkovExpectationOp (slotExpectationOp (1 / 2) d) :=
    fun d ↦ isMarkovExpectationOp_slotExpectationOp (by norm_num) (by norm_num) d
  have hθ : θ = maoiiCostLimit 2 (1 / 4) := neg_inj.mp
    (acoe_gain_unique_finite hK hCan.1 (fun k ↦ by simpa only [abs_neg] using hB k) hCanP.1 hBP)
  have hval := singleCausalLongRunAvg_stationary_eq_of_satisfiesPolicyPoisson_linear (1 / 2)
    (by norm_num) (by norm_num) hCan.2 (C₁ := 0) (C₀ := B) (fun k ↦ by simpa using hB k) 1
    (tendsto_iterate_threshold_age_div (by norm_num) (by norm_num) n 1)
  have hvalP := singleCausalLongRunAvg_passive_maoii (N := 2) (by omega) (p := 3 / 4) (r := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (ρ := 1 / 2) (by norm_num) (by norm_num) 5 1
  rw [hval, hθ, hvalP] at hlt
  exact lt_irrefl _ hlt

end Counterexamples

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness on Section V Scenario 1 -/

section IntendedDomainWitness

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i :=
  fun i ↦ Fin.cases h0 (fun j ↦ Fin.cases h1 (fun k ↦ k.elim0) j) i

/-- Comprehensive joint intended-domain non-vacuity witness for the two-user heterogeneous network
of Section V Scenario 1 (`Nu = 2, M = 1`, User 0: `(N₁, p₁, r₁, ρ₁) = (8, 3/10, 1/10, 7/10)`,
User 1: `(N₂, p₂, r₂, ρ₂) = (2, 3/5, 2/5, 1/2)`), verifying simultaneously filtered source Markov
chains and `incorrectAgeRV` expectations, unique threshold stationary distributions, optimal
increasing threshold policies for both AoI and MAoII with the multi-user Lagrangian weak-duality
lower bound, indexability and distinct closed-form Whittle indices, and exact feasibility and
channel utilization (`multiCausalLongRunActive = 1`) for WIP-AoI and WIP-MAoII. -/
theorem intended_domain_scenario1_witness :
    let N : Fin 2 → ℕ := Fin.cons 8 (Fin.cons 2 Fin.elim0)
    let p : Fin 2 → ℝ := Fin.cons (3 / 10) (Fin.cons (3 / 5) Fin.elim0)
    let r : Fin 2 → ℝ := Fin.cons (1 / 10) (Fin.cons (2 / 5) Fin.elim0)
    let ρ : Fin 2 → ℝ := Fin.cons (7 / 10) (Fin.cons (1 / 2) Fin.elim0)
    let idxAoI : Fin 2 → ℕ+ → ℝ := fun i ↦ whittleIndex (passiveOptimalSetLinear aoiCost (ρ i))
    let idxMAoII : Fin 2 → ℕ+ → ℝ := fun i ↦
      whittleIndex (passiveOptimalSetBdd (maoiiCost (p i) (r i)) (ρ i))
    (∀ i, 2 ≤ N i) ∧ (∀ i, r i ≤ p i) ∧
    ∃ (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 < r i)
      (hsum : ∀ i, p i + ((N i : ℝ) - 1) * r i = 1)
      (hρ₀ : ∀ i, 0 < ρ i) (hρ₁ : ∀ i, ρ i ≤ 1),
      (∀ (i : Fin 2) (x₀ : Fin (N i)),
        TauCeti.Probability.IsMarkovChain Filtration.piLE (fun t (ω : ℕ → Fin (N i)) ↦ ω t)
          (sourceKernel (N i) (p i) (r i) (hp i) (hr i).le (hsum i))
          (sourceChainLaw (N i) (p i) (r i) (hp i) (hr i).le (hsum i) x₀) ∧
        ∀ j : ℕ+, ∫ ω, (incorrectAgeRV x₀ (j : ℕ) ω : ℝ)
          ∂(sourceChainLaw (N i) (p i) (r i) (hp i) (hr i).le (hsum i) x₀) =
          maoiiCost (p i) (r i) j) ∧
      (∀ (i : Fin 2) (n : ℕ+),
        (thresholdKernel (ρ i) (hρ₀ i).le (hρ₁ i) n).Invariant
          (thresholdStationaryPMF (ρ i) (hρ₀ i) (hρ₁ i) n).toMeasure ∧
        ∀ π : PMF ℕ+, (thresholdKernel (ρ i) (hρ₀ i).le (hρ₁ i) n).Invariant π.toMeasure →
          π = thresholdStationaryPMF (ρ i) (hρ₀ i) (hρ₁ i) n) ∧
      ((∀ (i : Fin 2) {W : ℝ}, 0 ≤ W → ∃ n : ℕ+,
          IsIncreasingThresholdPolicy (thresholdPolicy n) ∧
          IsCanonicalPolicy (fun k _ ↦ -aoiCost k) (fun _ d ↦ boolInd d) (slotExpectationOp (ρ i))
            W (-thresholdGain aoiCost (ρ i) W n) (fun k ↦ -thresholdRelVal aoiCost (ρ i) W n k)
            (thresholdPolicy n) ∧
          ∀ (φ : SingleCausalPolicy) (j₀ : ℕ+),
            singleCausalLongRunAvg (ρ i) (hρ₀ i).le (hρ₁ i) aoiCost W
              (stationaryCausalPolicy (thresholdPolicy n)) j₀ ≤
            singleCausalLongRunAvg (ρ i) (hρ₀ i).le (hρ₁ i) aoiCost W φ j₀) ∧
        (∀ i : Fin 2, (1 : ℝ) < maoiiWhittleLimit (N i) (ρ i) (r i)) ∧
        ∃ (n : Fin 2 → ℕ+) (B : Fin 2 → ℝ),
          (∀ i, IsIncreasingThresholdPolicy (thresholdPolicy (n i))) ∧
          (∀ i k, |thresholdRelVal (maoiiCost (p i) (r i)) (ρ i) 1 (n i) k| ≤ B i) ∧
          (∀ i, IsCanonicalPolicy (fun k _ ↦ -maoiiCost (p i) (r i) k) (fun _ d ↦ boolInd d)
            (slotExpectationOp (ρ i)) 1 (-thresholdGain (maoiiCost (p i) (r i)) (ρ i) 1 (n i))
            (fun k ↦ -thresholdRelVal (maoiiCost (p i) (r i)) (ρ i) 1 (n i) k)
            (thresholdPolicy (n i))) ∧
          (∀ (i : Fin 2) (φ : SingleCausalPolicy) (j₀ : ℕ+),
            singleCausalLongRunAvg (ρ i) (hρ₀ i).le (hρ₁ i) (maoiiCost (p i) (r i)) 1
              (stationaryCausalPolicy (thresholdPolicy (n i))) j₀ ≤
            singleCausalLongRunAvg (ρ i) (hρ₀ i).le (hρ₁ i) (maoiiCost (p i) (r i)) 1 φ j₀) ∧
          ∀ (φ : MultiCausalPolicy 2) (j₀ : Fin 2 → ℕ+),
            IsRelaxedResourceFeasible ρ (fun i ↦ (hρ₀ i).le) hρ₁ 1 φ j₀ →
              (((∑ i : Fin 2, thresholdGain (maoiiCost (p i) (r i)) (ρ i) 1 (n i)) - 1 : ℝ) :
                EReal) ≤
              multiCausalLongRunCost ρ (fun i ↦ (hρ₀ i).le) hρ₁
                (fun i ↦ maoiiCost (p i) (r i)) φ j₀) ∧
      ((∀ i : Fin 2,
          IsIndexable (passiveOptimalSetLinear aoiCost (ρ i)) ∧
          IsIndexable (passiveOptimalSetBdd (maoiiCost (p i) (r i)) (ρ i)) ∧
          ∀ j : ℕ+, idxAoI i j = aoiWhittleExpr (ρ i) j ∧
            idxMAoII i j = maoiiWhittleExpr (N i) (ρ i) (r i) j ∧ 0 < idxMAoII i j) ∧
        idxAoI 1 2 < idxAoI 0 2 ∧ idxMAoII 0 1 ≠ idxMAoII 1 1) ∧
      (IsInstantResourceFeasible 1 (whittleSchedulingPolicy 1 idxAoI) ∧
        IsInstantResourceFeasible 1 (whittleSchedulingPolicy 1 idxMAoII) ∧
        ∀ j₀ : Fin 2 → ℕ+,
          IsRelaxedResourceFeasible ρ (fun i ↦ (hρ₀ i).le) hρ₁ 1
            (whittleSchedulingPolicy 1 idxAoI) j₀ ∧
          IsRelaxedResourceFeasible ρ (fun i ↦ (hρ₀ i).le) hρ₁ 1
            (whittleSchedulingPolicy 1 idxMAoII) j₀ ∧
          multiCausalLongRunActive ρ (fun i ↦ (hρ₀ i).le) hρ₁
            (whittleSchedulingPolicy 1 idxAoI) j₀ = 1 ∧
          multiCausalLongRunActive ρ (fun i ↦ (hρ₀ i).le) hρ₁
            (whittleSchedulingPolicy 1 idxMAoII) j₀ = 1) := by
  classical
  intro N p r ρ idxAoI idxMAoII
  have hN : ∀ i, 2 ≤ N i := forall_fin_two (by simp [N]) (by simp [N])
  have hp : ∀ i, 0 ≤ p i := forall_fin_two (by simp [p]; norm_num) (by simp [p]; norm_num)
  have hr : ∀ i, 0 < r i := forall_fin_two (by simp [r]) (by simp [r])
  have hrp : ∀ i, r i ≤ p i :=
    forall_fin_two (by simp [r, p]; norm_num) (by simp [r, p]; norm_num)
  have hsum : ∀ i, p i + ((N i : ℝ) - 1) * r i = 1 :=
    forall_fin_two (by simp [N, p, r]; norm_num) (by simp [N, p, r]; norm_num)
  have hρ₀ : ∀ i, 0 < ρ i := forall_fin_two (by simp [ρ]) (by simp [ρ])
  have hρ₁ : ∀ i, ρ i ≤ 1 := forall_fin_two (by simp [ρ]; norm_num) (by simp [ρ]; norm_num)
  have hWlim : ∀ i : Fin 2, (1 : ℝ) < maoiiWhittleLimit (N i) (ρ i) (r i) :=
    forall_fin_two (by simp [N, ρ, r, maoiiWhittleLimit_apply]; norm_num)
      (by simp [N, ρ, r, maoiiWhittleLimit_apply]; norm_num)
  have hoptM := fun i : Fin 2 ↦
    exists_optimal_increasingThreshold_maoii (hN i) (hr i) (hrp i) (hsum i) (hρ₀ i) (hρ₁ i)
      (hWlim i)
  choose n hInc hBex hCanM hCausalM using hoptM
  choose B hB using hBex
  refine ⟨hN, hrp, hp, hr, hsum, hρ₀, hρ₁,
    fun i x₀ ↦ ⟨isMarkovChain_sourceChainLaw (N i) (p i) (r i) (hp i) (hr i).le (hsum i) x₀,
      integral_incorrectAgeRV_eq_maoiiCost (N i) (p i) (r i) (hp i) (hr i).le (hsum i) x₀⟩,
    fun i m ↦ ⟨invariant_thresholdStationaryPMF (hρ₀ i) (hρ₁ i) m,
      unique_invariant_thresholdStationaryPMF (hρ₀ i) (hρ₁ i) m⟩,
    ⟨fun i {W} hW ↦ exists_optimal_increasingThreshold_aoi (hρ₀ i) (hρ₁ i) hW,
      hWlim, n, B, hInc, hB, hCanM, hCausalM, fun φ j₀ hfeas ↦ ?_⟩,
    ⟨fun i ↦ ⟨isIndexable_aoiCost (hρ₀ i) (hρ₁ i),
      isIndexable_maoiiCost (hN i) (hr i) (hrp i) (hsum i) (hρ₀ i) (hρ₁ i), fun j ↦ ?_⟩,
      ?_, ?_⟩,
    ⟨isInstantResourceFeasible_whittleSchedulingPolicy 1 idxAoI,
      isInstantResourceFeasible_whittleSchedulingPolicy 1 idxMAoII, fun j₀ ↦
      ⟨isRelaxedResourceFeasible_whittleSchedulingPolicy ρ (fun i ↦ (hρ₀ i).le) hρ₁ 1 idxAoI j₀,
        isRelaxedResourceFeasible_whittleSchedulingPolicy ρ (fun i ↦ (hρ₀ i).le) hρ₁ 1 idxMAoII
          j₀, ?_, ?_⟩⟩⟩
  · simpa only [Nat.cast_one, mul_one] using
      le_multiCausalLongRunCost_of_satisfiesACOE_bdd ρ (fun i ↦ (hρ₀ i).le) hρ₁
        (cost := fun i ↦ maoiiCost (p i) (r i)) (W := 1) zero_le_one (M := 1)
        (fun i ↦ (hCanM i).1) hB hfeas
  · have hwA : idxAoI i j = aoiWhittleExpr (ρ i) j := whittleIndex_aoiCost (hρ₀ i) (hρ₁ i) j
    have hwM : idxMAoII i j = maoiiWhittleExpr (N i) (ρ i) (r i) j :=
      whittleIndex_maoiiCost (hN i) (hr i) (hrp i) (hsum i) (hρ₀ i) (hρ₁ i) j
    have hNr : (N i : ℝ) * r i ≤ 1 := (source_param_bounds (hN i) (hr i) (hrp i) (hsum i)).1
    exact ⟨hwA, hwM, hwM.symm ▸ maoiiWhittleExpr_pos (hN i) (hρ₀ i) (hρ₁ i) (hr i) hNr j⟩
  · rw [show idxAoI 1 2 = aoiWhittleExpr (ρ 1) 2 from whittleIndex_aoiCost (hρ₀ 1) (hρ₁ 1) 2,
      show idxAoI 0 2 = aoiWhittleExpr (ρ 0) 2 from whittleIndex_aoiCost (hρ₀ 0) (hρ₁ 0) 2]
    simp [ρ, aoiWhittleExpr_apply]; norm_num
  · rw [show idxMAoII 0 1 = maoiiWhittleExpr (N 0) (ρ 0) (r 0) 1 from
        whittleIndex_maoiiCost (hN 0) (hr 0) (hrp 0) (hsum 0) (hρ₀ 0) (hρ₁ 0) 1,
      show idxMAoII 1 1 = maoiiWhittleExpr (N 1) (ρ 1) (r 1) 1 from
        whittleIndex_maoiiCost (hN 1) (hr 1) (hrp 1) (hsum 1) (hρ₀ 1) (hρ₁ 1) 1]
    simp [N, ρ, r, maoiiWhittleExpr_apply, maoiiTailDenomR_apply, maoiiTailDenomNR_apply]
    norm_num
  · simpa using multiCausalLongRunActive_whittleSchedulingPolicy ρ (fun i ↦ (hρ₀ i).le) hρ₁
      (by omega : 1 ≤ 2) idxAoI j₀
  · simpa using multiCausalLongRunActive_whittleSchedulingPolicy ρ (fun i ↦ (hρ₀ i).le) hρ₁
      (by omega : 1 ≤ 2) idxMAoII j₀

end IntendedDomainWitness

end Papers.arxiv_2102_03245
