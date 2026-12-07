module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianji He, Yulin Shao, Fen Hou,
   "Accelerating Heterogeneous Agent Collaboration in Dynamic Edge Networks", arXiv:2607.18244
   (v1), https://arxiv.org/abs/2607.18244. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2607_18244.Stage2Bandwidth

/-!
# Stage 2 Boundary Regime and Threshold Policy Counterexample Witnesses

This module constructs concrete physical-domain counterexample witnesses for boundary regimes and
statement discrepancies in the Stage-2 threshold scheduling characterization (Theorem 2,
`\label{thm:stage2_policy}`, `Main.tex:598-635`) and its KKT derivation in Appendix B
(`\label{sec:AppB}`, `Main.tex:949-1063`) of Tianji He, Yulin Shao, and Fen Hou,
*Accelerating Heterogeneous Agent Collaboration in Dynamic Edge Networks* (`arXiv:2607.18244v1`),
verified under standard Lean axioms. Every witness satisfies all standing physical assumptions
(`0 < M`, `mInService.card ≤ M`, `0 < B`, `0 < β`, `1 ≤ numTokens`, `IsFeasibleSNR γTh γ`,
`0 < commDelay numTokens bw γ`, `0 < tq`, `0 ≤ τ`, `0 ≤ lamS`, and `0 ≤ μ`).

## Main declarations

* `Papers.«arxiv-2607.18244».errata_case3_lagrangian_suboptimal`,
  `Papers.«arxiv-2607.18244».errata_case3_lagrangian_suboptimal_neg_w`:
  abundant-capacity Lagrangian suboptimality under priced bandwidth (`8 < 23` and `0 < 7`).
* `Papers.«arxiv-2607.18244».errata_case3_binary_primal_le_two`,
  `Papers.«arxiv-2607.18244».errata_case3_primal_suboptimal`:
  abundant-capacity constrained primal suboptimality (`≤ 2` on `{0, 2}` vs. `29 / 10` on `![2, 1]`).
* `Papers.«arxiv-2607.18244».errata_case3_boundary_slackness_nonzero`:
  equality-boundary complementary-slackness witness with `lamS = 1 ≠ 0`.
* `Papers.«arxiv-2607.18244».errata_case1_case2_guard_overlap`:
  full-server guard-overlap witness (`mInService.card = M = 1`, `oCand = {0}`).
* `Papers.«arxiv-2607.18244».errata_competitive_tie_no_threshold_multiplier`:
  symmetric competitive tie-breaking witness (`16` vs. uniform threshold ceiling `14`).

## Source correspondence

* Theorem 2 (`\label{thm:stage2_policy}`, Cases 1–3, `Main.tex:598-635`) and Appendix B
  (`\label{sec:AppB}`, `\label{eq:case1_rule}`, `\label{eq:case2_rule}`,
  `\label{eq:case3_rule_new}`, `Main.tex:949-1063`): `errata_case3_lagrangian_suboptimal`,
  `errata_case3_lagrangian_suboptimal_neg_w`, `errata_case3_binary_primal_le_two`,
  `errata_case3_primal_suboptimal`, `errata_case3_boundary_slackness_nonzero`,
  `errata_case1_case2_guard_overlap`, `errata_competitive_tie_no_threshold_multiplier`.

## Boundary regime notes

1. **Case 3 exclusion of queue placement under binding bandwidth (`Main.tex:622-630, 1040-1060`)**:
   when `|\mathcal{O}_t| ≤ M - |\mathcal{M}_t|` holds while the bandwidth budget `B` is tight
   (`μ > 0`), `w̄_{i,t} = β TQ_{i,t} - μ B_{i,t}` can be negative, making queue placement (`α = 1`)
   strictly superior to `{0, 2}` in both the Lagrangian and constrained primal problems; at
   `|\mathcal{O}_t| = M - |\mathcal{M}_t|`, complementary slackness alone also allows `λ_s > 0`.
2. **Case 1 / Case 2 guard overlap and symmetric competitive ties (`Main.tex:603-620, 958-1038`)**:
   when `|\mathcal{M}_t| = M` and `|\mathcal{O}_t| ≥ 1`, both `|\mathcal{M}_t| = M` and
   `|\mathcal{O}_t| > M - |\mathcal{M}_t|` hold simultaneously; Case 1 requires
   `|\mathcal{M}_t| < M` plus complementary-slackness tie-breaking on boundary indifference sets.
-/

@[expose] public section

namespace Papers.arxiv_2607_18244

open Real

/-! ### Shared Unit-SNR Channel Evaluation Helpers -/

private lemma logb_two_one_add_one : Real.logb 2 (1 + (1 : ℝ)) = 1 := by
  have htwo : (1 : ℝ) + 1 = 2 := by norm_num
  rw [htwo]; exact Real.logb_self_eq_one (by norm_num)

private lemma shannonRate_bw_one (bw : ℝ) : shannonRate bw 1 = bw := by
  rw [shannonRate_def, logb_two_one_add_one, mul_one]

private lemma commDelay_one_bw_one (bw : ℝ) : commDelay 1 bw 1 = 32 / bw := by
  rw [commDelay_def, shannonRate_bw_one]; ring

private lemma isFeasibleSNR_one_one : IsFeasibleSNR 1 1 := by rw [isFeasibleSNR_iff]; norm_num

private lemma optimalBandwidth_one_one_eight_one : optimalBandwidth 1 1 8 1 = 2 := by
  rw [optimalBandwidth_def, logb_two_one_add_one]
  have hval : (32 * (1 : ℝ) * 1) / (8 * 1) = (2 : ℝ) ^ 2 := by norm_num
  rw [hval, Real.sqrt_sq (by norm_num)]

/-! ### Abundant-Capacity Lagrangian Suboptimality under Priced Bandwidth -/

section Case3LagrangianCounterexamples

/-- Counterexample witness in the abundant-server-capacity regime
(`oCand.card ≤ M - mInService.card`) under positive bandwidth shadow price `μ = 8` and optimal
bandwidth `bw = 2 = B`: all physical positivity and Stage-2 feasibility conditions hold,
`0 ≤ w = 8`, and `wBar = -15 < 0`, so `abundantThresholdAction w = 2` yields strictly smaller
per-request and joint Stage-2 Lagrangian values than queue placement `1 : Fin 3` (`8 < 23`). -/
theorem errata_case3_lagrangian_suboptimal :
    let oCand : Finset (Fin 1) := Finset.univ; let mInService : Finset (Fin 1) := ∅
    let M : ℕ := 2; let B : ℝ := 2; let β : ℝ := 1; let numTokens : ℝ := 1
    let γTh : ℝ := 1; let γ : ℝ := 1; let tq : ℝ := 1; let τ : ℝ := 0
    let lamS : ℝ := 0; let μ : ℝ := 8; let qCoarse : Fin 2 → ℝ := ![0, 40]
    let bw : ℝ := optimalBandwidth β numTokens μ γ; let tc : ℝ := commDelay numTokens bw γ
    let w : ℝ := offloadGainW qCoarse β tc μ bw; let wBar : ℝ := queueGainWBar β tq μ bw
    let qMod : Fin 3 → ℝ := stage2ModifiedQ qCoarse β tc tq τ
    0 < M ∧ mInService.card ≤ M ∧ oCand.card ≤ M - mInService.card ∧
      0 < B ∧ 0 < β ∧ 1 ≤ numTokens ∧ IsFeasibleSNR γTh γ ∧
      0 < tc ∧ 0 < tq ∧ 0 ≤ τ ∧ 0 ≤ lamS ∧ 0 ≤ μ ∧
      bw = 2 ∧ tc = 16 ∧ w = 8 ∧ 0 ≤ w ∧ wBar = -15 ∧ wBar < 0 ∧
      IsStage2Feasible oCand mInService M B (fun _ ↦ abundantThresholdAction w) (fun _ ↦ bw) ∧
      IsStage2Feasible oCand mInService M B (fun _ ↦ 1) (fun _ ↦ bw) ∧
      abundantThresholdAction w = 2 ∧
      stage2RequestLagrangian qMod lamS μ bw (abundantThresholdAction w) = 8 ∧
      stage2RequestLagrangian qMod lamS μ bw 1 = 23 ∧
      stage2RequestLagrangian qMod lamS μ bw (abundantThresholdAction w) <
        stage2RequestLagrangian qMod lamS μ bw 1 ∧
      stage2Lagrangian oCand mInService M B (fun _ ↦ qMod) lamS μ
          (fun _ ↦ abundantThresholdAction w) (fun _ ↦ bw) <
        stage2Lagrangian oCand mInService M B (fun _ ↦ qMod) lamS μ
          (fun _ ↦ 1) (fun _ ↦ bw) := by
  intro oCand mInService M B β numTokens γTh γ tq τ lamS μ qCoarse bw tc w wBar qMod
  have hbw : bw = 2 := optimalBandwidth_one_one_eight_one
  have htc : tc = 16 := by change commDelay 1 bw 1 = 16; rw [hbw, commDelay_one_bw_one]; norm_num
  have hw : w = 8 := by
    change offloadGainW ![0, 40] 1 tc 8 bw = 8; rw [offloadGainW_def, htc, hbw]; norm_num
  have hwBar : wBar = -15 := by
    change queueGainWBar 1 1 8 bw = -15; rw [queueGainWBar_def, hbw]; norm_num
  have habund : abundantThresholdAction w = 2 := by
    rw [abundantThresholdAction_eq_two_iff, hw]; norm_num
  have hfeas2 : IsStage2Feasible oCand mInService M B
      (fun _ ↦ abundantThresholdAction w) (fun _ ↦ bw) := by
    rw [isStage2Feasible_iff_indicator_sums, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [oCand, mInService, M, B, habund, hbw, ↓reduceIte, Finset.card_empty]
    exact ⟨by decide, by norm_num, fun _ _ _ ↦ by norm_num, by norm_num⟩
  have hfeas1 : IsStage2Feasible oCand mInService M B (fun _ ↦ 1) (fun _ ↦ bw) := by
    rw [isStage2Feasible_iff_indicator_sums, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [oCand, mInService, M, B]
  have hL2 : stage2RequestLagrangian qMod lamS μ bw (abundantThresholdAction w) = 8 := by
    rw [habund, stage2RequestLagrangian_two]
    change stage2ModifiedQ ![0, 40] 1 tc 1 0 2 - 0 - 8 * bw = 8
    rw [stage2ModifiedQ_two, htc, hbw]; norm_num
  have hL1 : stage2RequestLagrangian qMod lamS μ bw 1 = 23 := by
    rw [stage2RequestLagrangian_one]; change stage2ModifiedQ ![0, 40] 1 tc 1 0 1 = 23
    rw [stage2ModifiedQ_one, htc]; norm_num
  have hLagLt : stage2Lagrangian oCand mInService M B (fun _ ↦ qMod) lamS μ
      (fun _ ↦ abundantThresholdAction w) (fun _ ↦ bw) <
      stage2Lagrangian oCand mInService M B (fun _ ↦ qMod) lamS μ (fun _ ↦ 1) (fun _ ↦ bw) := by
    rw [stage2Lagrangian_eq_sum_requestLagrangian, stage2Lagrangian_eq_sum_requestLagrangian,
      Fin.sum_univ_one, Fin.sum_univ_one, hL2, hL1]; linarith
  exact ⟨by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
    isFeasibleSNR_one_one, by linarith, by norm_num, by norm_num, by norm_num, by norm_num,
    hbw, htc, hw, by linarith, hwBar, by linarith, hfeas2, hfeas1, habund, hL2, hL1,
    by linarith, hLagLt⟩

/-- Companion abundant-server-capacity counterexample witness in the negative-gain regime
`wBar < w < 0` (`w = -8`, `wBar = -15`): `abundantThresholdAction w = 0` selects local execution
with per-request Lagrangian `0`, whereas queue placement `1 : Fin 3` achieves strictly larger
per-request Lagrangian `7` and strictly larger total `stage2Lagrangian`. -/
theorem errata_case3_lagrangian_suboptimal_neg_w :
    let oCand : Finset (Fin 1) := Finset.univ; let mInService : Finset (Fin 1) := ∅
    let M : ℕ := 2; let B : ℝ := 2; let β : ℝ := 1; let numTokens : ℝ := 1
    let γTh : ℝ := 1; let γ : ℝ := 1; let tq : ℝ := 1; let τ : ℝ := 0
    let lamS : ℝ := 0; let μ : ℝ := 8; let qCoarse : Fin 2 → ℝ := ![0, 24]
    let bw : ℝ := optimalBandwidth β numTokens μ γ; let tc : ℝ := commDelay numTokens bw γ
    let w : ℝ := offloadGainW qCoarse β tc μ bw; let wBar : ℝ := queueGainWBar β tq μ bw
    let qMod : Fin 3 → ℝ := stage2ModifiedQ qCoarse β tc tq τ
    0 < M ∧ mInService.card ≤ M ∧ oCand.card ≤ M - mInService.card ∧
      0 < B ∧ 0 < β ∧ 1 ≤ numTokens ∧ IsFeasibleSNR γTh γ ∧
      0 < tc ∧ 0 < tq ∧ 0 ≤ τ ∧ 0 ≤ lamS ∧ 0 ≤ μ ∧
      bw = 2 ∧ tc = 16 ∧ w = -8 ∧ w < 0 ∧ wBar = -15 ∧ wBar < w ∧
      IsStage2Feasible oCand mInService M B (fun _ ↦ abundantThresholdAction w) (fun _ ↦ bw) ∧
      IsStage2Feasible oCand mInService M B (fun _ ↦ 1) (fun _ ↦ bw) ∧
      abundantThresholdAction w = 0 ∧
      stage2RequestLagrangian qMod lamS μ bw (abundantThresholdAction w) = 0 ∧
      stage2RequestLagrangian qMod lamS μ bw 1 = 7 ∧
      stage2RequestLagrangian qMod lamS μ bw (abundantThresholdAction w) <
        stage2RequestLagrangian qMod lamS μ bw 1 ∧
      stage2Lagrangian oCand mInService M B (fun _ ↦ qMod) lamS μ
          (fun _ ↦ abundantThresholdAction w) (fun _ ↦ bw) <
        stage2Lagrangian oCand mInService M B (fun _ ↦ qMod) lamS μ
          (fun _ ↦ 1) (fun _ ↦ bw) := by
  intro oCand mInService M B β numTokens γTh γ tq τ lamS μ qCoarse bw tc w wBar qMod
  have hbw : bw = 2 := optimalBandwidth_one_one_eight_one
  have htc : tc = 16 := by change commDelay 1 bw 1 = 16; rw [hbw, commDelay_one_bw_one]; norm_num
  have hw : w = -8 := by
    change offloadGainW ![0, 24] 1 tc 8 bw = -8; rw [offloadGainW_def, htc, hbw]; norm_num
  have hwBar : wBar = -15 := by
    change queueGainWBar 1 1 8 bw = -15; rw [queueGainWBar_def, hbw]; norm_num
  have habund : abundantThresholdAction w = 0 := by
    rw [abundantThresholdAction_eq_zero_iff, hw]; norm_num
  have hfeas0 : IsStage2Feasible oCand mInService M B
      (fun _ ↦ abundantThresholdAction w) (fun _ ↦ bw) := by
    rw [isStage2Feasible_iff_indicator_sums, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [oCand, mInService, M, B, habund]
  have hfeas1 : IsStage2Feasible oCand mInService M B (fun _ ↦ 1) (fun _ ↦ bw) := by
    rw [isStage2Feasible_iff_indicator_sums, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [oCand, mInService, M, B]
  have hL0 : stage2RequestLagrangian qMod lamS μ bw (abundantThresholdAction w) = 0 := by
    rw [habund, stage2RequestLagrangian_zero]; change stage2ModifiedQ ![0, 24] 1 tc 1 0 0 = 0
    rw [stage2ModifiedQ_zero]; norm_num
  have hL1 : stage2RequestLagrangian qMod lamS μ bw 1 = 7 := by
    rw [stage2RequestLagrangian_one]; change stage2ModifiedQ ![0, 24] 1 tc 1 0 1 = 7
    rw [stage2ModifiedQ_one, htc]; norm_num
  have hLagLt : stage2Lagrangian oCand mInService M B (fun _ ↦ qMod) lamS μ
      (fun _ ↦ abundantThresholdAction w) (fun _ ↦ bw) <
      stage2Lagrangian oCand mInService M B (fun _ ↦ qMod) lamS μ (fun _ ↦ 1) (fun _ ↦ bw) := by
    rw [stage2Lagrangian_eq_sum_requestLagrangian, stage2Lagrangian_eq_sum_requestLagrangian,
      Fin.sum_univ_one, Fin.sum_univ_one, hL0, hL1]; linarith
  exact ⟨by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
    isFeasibleSNR_one_one, by linarith, by norm_num, by norm_num, by norm_num, by norm_num,
    hbw, htc, hw, by linarith, hwBar, by linarith, hfeas0, hfeas1, habund, hL0, hL1,
    by linarith, hLagLt⟩

end Case3LagrangianCounterexamples

/-! ### Abundant-Capacity Primal Constrained Optimization Suboptimality -/

section Case3PrimalCounterexample

/-- Universal primal upper bound on the two-candidate abundant-capacity instance (`M = 2`,
`B = 32`, `qCoarse = ![0, 3]`): every Stage-2 feasible schedule `(α, bw)` whose actions lie in
`{0, 2}` achieves constrained primal objective at most `2`. -/
theorem errata_case3_binary_primal_le_two {α : Fin 2 → Fin 3} {bw : Fin 2 → ℝ}
    (hbin : ∀ i : Fin 2, α i = 0 ∨ α i = 2)
    (hfeas : IsStage2Feasible Finset.univ ∅ 2 32 α bw) :
    stage2PrimalObj Finset.univ
      (fun i ↦ stage2ModifiedQ ![0, 3] 1 (commDelay 1 (bw i) 1) (1 / 10) 0) α ≤ 2 := by
  rw [isStage2Feasible_iff_indicator_sums] at hfeas; rcases hfeas with ⟨_, _, hpos, hbw_sum⟩
  rw [Fin.sum_univ_two] at hbw_sum; rw [stage2PrimalObj_def, Fin.sum_univ_two]
  rcases hbin 0 with h0 | h0 <;> rcases hbin 1 with h1 | h1
  · rw [h0, h1, stage2ModifiedQ_zero, stage2ModifiedQ_zero]; norm_num
  · have hb1_pos : 0 < bw 1 := hpos 1 (Finset.mem_univ 1) h1
    have hb1_le : bw 1 ≤ 32 := by simp [h0, h1] at hbw_sum; linarith
    have htc1 : 1 ≤ commDelay 1 (bw 1) 1 := by
      rw [commDelay_one_bw_one, one_le_div hb1_pos]; exact hb1_le
    rw [h0, h1, stage2ModifiedQ_zero, stage2ModifiedQ_two]; norm_num at *; linarith
  · have hb0_pos : 0 < bw 0 := hpos 0 (Finset.mem_univ 0) h0
    have hb0_le : bw 0 ≤ 32 := by simp [h0, h1] at hbw_sum; linarith
    have htc0 : 1 ≤ commDelay 1 (bw 0) 1 := by
      rw [commDelay_one_bw_one, one_le_div hb0_pos]; exact hb0_le
    rw [h0, h1, stage2ModifiedQ_two, stage2ModifiedQ_zero]; norm_num at *; linarith
  · have hb0_pos : 0 < bw 0 := hpos 0 (Finset.mem_univ 0) h0
    have hb1_pos : 0 < bw 1 := hpos 1 (Finset.mem_univ 1) h1
    have hsum_le : bw 0 + bw 1 ≤ 32 := by simpa [h0, h1] using hbw_sum
    have hprod_pos : 0 < bw 0 * bw 1 := mul_pos hb0_pos hb1_pos
    have hdelay_sum : 4 ≤ commDelay 1 (bw 0) 1 + commDelay 1 (bw 1) 1 := by
      rw [commDelay_one_bw_one, commDelay_one_bw_one,
        div_add_div _ _ hb0_pos.ne' hb1_pos.ne', le_div_iff₀ hprod_pos]
      nlinarith [sq_nonneg (bw 0 - bw 1),
        mul_nonneg (add_pos hb0_pos hb1_pos).le (sub_nonneg.mpr hsum_le)]
    rw [h0, h1, stage2ModifiedQ_two, stage2ModifiedQ_two]; norm_num; linarith

/-- Constrained primal suboptimality witness in the abundant-server-capacity regime
(`oCand.card = 2 ≤ 2 = M - mInService.card`, `B = 32`): every Stage-2 feasible binary `{0, 2}`
schedule achieves primal objective at most `2`, whereas the feasible schedule `![2, 1]` with
bandwidth vector `![32, 16]` achieves primal objective `29 / 10 > 2`. -/
theorem errata_case3_primal_suboptimal :
    let oCand : Finset (Fin 2) := Finset.univ; let mInService : Finset (Fin 2) := ∅
    let M : ℕ := 2; let B : ℝ := 32; let β : ℝ := 1; let numTokens : ℝ := 1
    let γTh : ℝ := 1; let γ : ℝ := 1; let tq : ℝ := 1 / 10; let τ : ℝ := 0
    let qCoarse : Fin 2 → ℝ := ![0, 3]
    let αBetter : Fin 2 → Fin 3 := ![2, 1]; let bwBetter : Fin 2 → ℝ := ![32, 16]
    0 < M ∧ mInService.card ≤ M ∧ oCand.card ≤ M - mInService.card ∧
      0 < B ∧ 0 < β ∧ 1 ≤ numTokens ∧ IsFeasibleSNR γTh γ ∧
      (∀ i : Fin 2, 0 < commDelay numTokens (bwBetter i) γ) ∧ 0 < tq ∧ 0 ≤ τ ∧
      (∀ (α : Fin 2 → Fin 3) (bw : Fin 2 → ℝ),
        (∀ i : Fin 2, α i = 0 ∨ α i = 2) →
        IsStage2Feasible oCand mInService M B α bw →
        stage2PrimalObj oCand
          (fun i ↦ stage2ModifiedQ qCoarse β (commDelay numTokens (bw i) γ) tq τ) α ≤ 2) ∧
      IsStage2Feasible oCand mInService M B αBetter bwBetter ∧
      stage2PrimalObj oCand
        (fun i ↦ stage2ModifiedQ qCoarse β (commDelay numTokens (bwBetter i) γ) tq τ) αBetter =
        29 / 10 ∧
      2 < stage2PrimalObj oCand
        (fun i ↦ stage2ModifiedQ qCoarse β (commDelay numTokens (bwBetter i) γ) tq τ) αBetter := by
  dsimp only
  have htc_pos : ∀ i : Fin 2, 0 < commDelay 1 (![(32 : ℝ), 16] i) 1 := fun i ↦ by
    fin_cases i <;> rw [commDelay_one_bw_one] <;> norm_num
  have hfeasBetter : IsStage2Feasible (Finset.univ : Finset (Fin 2)) ∅ 2 32 ![2, 1] ![32, 16] := by
    rw [isStage2Feasible_iff_indicator_sums, Fin.sum_univ_two, Fin.sum_univ_two]
    refine ⟨by decide, by norm_num, fun i _ hi ↦ ?_, by norm_num⟩
    fin_cases i
    · norm_num
    · simp at hi
  have hvalBetter : stage2PrimalObj (Finset.univ : Finset (Fin 2))
      (fun i ↦ stage2ModifiedQ ![0, 3] 1 (commDelay 1 (![(32 : ℝ), 16] i) 1) (1 / 10) 0)
      ![2, 1] = 29 / 10 := by
    rw [stage2PrimalObj_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, commDelay_one_bw_one,
      stage2ModifiedQ_two, stage2ModifiedQ_one]; norm_num
  exact ⟨by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
    isFeasibleSNR_one_one, htc_pos, by norm_num, by norm_num,
    fun _ _ hbin hfeas ↦ errata_case3_binary_primal_le_two hbin hfeas,
    hfeasBetter, hvalBetter, by linarith⟩

end Case3PrimalCounterexample

/-! ### Boundary Complementary Slackness at Exact Capacity Equality -/

section BoundaryComplementarySlackness

/-- Boundary counterexample witness at `oCand.card = M - mInService.card = 1`: immediate admission
`α = fun _ ↦ 2` with full bandwidth `bw = fun _ ↦ 32` is Stage-2 feasible, maximizes the
per-request Lagrangian at `lamS = 1`, and satisfies server-concurrency complementary slackness with
`lamS ≠ 0`, demonstrating that non-strict `oCand.card ≤ M - mInService.card` does not force
`lamS = 0` by complementary slackness alone. -/
theorem errata_case3_boundary_slackness_nonzero :
    let oCand : Finset (Fin 1) := Finset.univ; let mInService : Finset (Fin 1) := ∅
    let M : ℕ := 1; let B : ℝ := 32; let β : ℝ := 1; let numTokens : ℝ := 1
    let γTh : ℝ := 1; let γ : ℝ := 1; let tq : ℝ := 2; let τ : ℝ := 0
    let lamS : ℝ := 1; let μ : ℝ := 0; let qCoarse : Fin 2 → ℝ := ![0, 10]
    let α : Fin 1 → Fin 3 := fun _ ↦ 2; let bw : Fin 1 → ℝ := fun _ ↦ 32
    let qMod : Fin 3 → ℝ := stage2ModifiedQ qCoarse β (commDelay numTokens (bw 0) γ) tq τ
    0 < M ∧ mInService.card ≤ M ∧ oCand.card ≤ M - mInService.card ∧
      oCand.card = M - mInService.card ∧
      0 < B ∧ 0 < β ∧ 1 ≤ numTokens ∧ IsFeasibleSNR γTh γ ∧
      0 < commDelay numTokens (bw 0) γ ∧ 0 < tq ∧ 0 ≤ τ ∧ 0 < lamS ∧ 0 ≤ μ ∧
      IsStage2Feasible oCand mInService M B α bw ∧
      (∀ a : Fin 3, stage2RequestLagrangian qMod lamS μ (bw 0) a ≤
        stage2RequestLagrangian qMod lamS μ (bw 0) (α 0)) ∧
      lamS * (((admittedSet oCand α).card : ℝ) - ((M - mInService.card : ℕ) : ℝ)) = 0 ∧
      lamS ≠ 0 := by
  dsimp only
  have htc : commDelay 1 32 1 = 1 := by rw [commDelay_one_bw_one]; norm_num
  have hfeas : IsStage2Feasible (Finset.univ : Finset (Fin 1)) ∅ 1 32
      (fun _ ↦ (2 : Fin 3)) (fun _ ↦ 32) := by rw [isStage2Feasible_iff_indicator_sums]; simp
  have hopt : ∀ a : Fin 3,
      stage2RequestLagrangian (stage2ModifiedQ ![0, 10] 1 (commDelay 1 32 1) 2 0) 1 0 32 a ≤
        stage2RequestLagrangian (stage2ModifiedQ ![0, 10] 1 (commDelay 1 32 1) 2 0) 1 0 32 2 :=
    fun a ↦ by fin_cases a <;> simp [htc] <;> norm_num
  have hslack : (1 : ℝ) *
      (((admittedSet (Finset.univ : Finset (Fin 1)) (fun _ ↦ (2 : Fin 3))).card : ℝ) -
        ((1 - (∅ : Finset (Fin 1)).card : ℕ) : ℝ)) = 0 := by
    rw [card_admittedSet_cast_eq_sum_indicator, Fin.sum_univ_one]; simp
  exact ⟨by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
    isFeasibleSNR_one_one, by linarith, by norm_num, by norm_num, by norm_num, by norm_num,
    hfeas, hopt, hslack, one_ne_zero⟩

end BoundaryComplementarySlackness

/-! ### Full-Server Guard Overlap and Symmetric Competitive Tie-Breaking -/

section CompetitiveAndFullServerBoundary

/-- Guard-overlap counterexample witness at full server occupancy (`mInService.card = M = 1` with
`mInService = {1}` and `oCand = {0}` on `Fin 2`): both `mInService.card = M` and
`M - mInService.card < oCand.card` hold simultaneously, `fullyOccupiedThresholdAction` assigns `1`
and satisfies `IsStage2Feasible`, whereas `competitiveThresholdAction` at `lamS = 0` assigns `2`
and violates `IsStage2Feasible` for every bandwidth vector `bw' : Fin 2 → ℝ`. -/
theorem errata_case1_case2_guard_overlap :
    let M : ℕ := 1; let mInService : Finset (Fin 2) := {1}; let oCand : Finset (Fin 2) := {0}
    let B : ℝ := 32; let β : ℝ := 1; let numTokens : ℝ := 1
    let γTh : ℝ := 1; let γ : ℝ := 1; let tq : ℝ := 2; let τ : ℝ := 0
    let lamS : ℝ := 0; let μ : ℝ := 0; let bw : Fin 2 → ℝ := fun _ ↦ 32
    let qCoarse : Fin 2 → ℝ := ![0, 10]; let tc : ℝ := commDelay numTokens 32 γ
    let w : ℝ := offloadGainW qCoarse β tc μ 32; let wBar : ℝ := queueGainWBar β tq μ 32
    0 < M ∧ mInService.card ≤ M ∧ Disjoint oCand mInService ∧
      0 < B ∧ 0 < β ∧ 1 ≤ numTokens ∧ IsFeasibleSNR γTh γ ∧
      0 < tc ∧ 0 < tq ∧ 0 ≤ τ ∧ 0 ≤ lamS ∧ 0 ≤ μ ∧
      mInService.card = M ∧ M - mInService.card < oCand.card ∧
      (M : ℝ) - (mInService.card : ℝ) < (oCand.card : ℝ) ∧
      competitiveThresholdAction w wBar lamS = 2 ∧
      fullyOccupiedThresholdAction w wBar = 1 ∧
      competitiveThresholdAction w wBar lamS ≠ fullyOccupiedThresholdAction w wBar ∧
      IsStage2Feasible oCand mInService M B (fun _ ↦ fullyOccupiedThresholdAction w wBar) bw ∧
      (∀ bw' : Fin 2 → ℝ,
        ¬ IsStage2Feasible oCand mInService M B
          (fun _ ↦ competitiveThresholdAction w wBar lamS) bw') := by
  intro M mInService oCand B β numTokens γTh γ tq τ lamS μ bw qCoarse tc w wBar
  have htc : tc = 1 := by change commDelay 1 32 1 = 1; rw [commDelay_one_bw_one]; norm_num
  have hw : w = 9 := by
    change offloadGainW ![0, 10] 1 tc 0 32 = 9; rw [offloadGainW_def, htc]; norm_num
  have hwBar : wBar = 2 := by change queueGainWBar 1 2 0 32 = 2; rw [queueGainWBar_def]; norm_num
  have hcomp : competitiveThresholdAction w wBar lamS = 2 := by
    rw [competitiveThresholdAction_eq_two_iff, hw, hwBar]; norm_num [lamS]
  have hfull : fullyOccupiedThresholdAction w wBar = 1 := by
    rw [fullyOccupiedThresholdAction_eq_one_iff, hw, hwBar]; norm_num
  have hfeasFull : IsStage2Feasible oCand mInService M B
      (fun _ ↦ fullyOccupiedThresholdAction w wBar) bw := by
    rw [isStage2Feasible_iff_indicator_sums]; simp [oCand, mInService, M, B, hfull]
  have hinfeasComp : ∀ bw' : Fin 2 → ℝ,
      ¬ IsStage2Feasible oCand mInService M B
        (fun _ ↦ competitiveThresholdAction w wBar lamS) bw' := fun _ hfeas ↦ by
    rw [isStage2Feasible_iff_indicator_sums] at hfeas
    rcases hfeas with ⟨_, hcard, _, _⟩
    simp [oCand, mInService, M, hcomp] at hcard; linarith
  exact ⟨by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
    isFeasibleSNR_one_one, by linarith, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by norm_num [M, mInService, oCand], hcomp, hfull,
    by rw [hcomp, hfull]; decide, hfeasFull, hinfeasComp⟩

/-- Symmetric competitive-admission counterexample witness (`M = 1`, `mInService = ∅`,
`oCand = Finset.univ` on `Fin 2`, `B = 64`, symmetric reference bandwidth `bw = fun _ ↦ 32`):
the asymmetric tie-broken schedule `![2, 1]` is Stage-2 feasible and achieves primal objective `16`,
whereas for every multiplier pair `(lamS, μ)`, applying `competitiveThresholdAction` uniformly
across the two identical candidates yields either an infeasible schedule (admitting both candidates)
or a schedule with primal objective at most `14 < 16`. -/
theorem errata_competitive_tie_no_threshold_multiplier :
    let oCand : Finset (Fin 2) := Finset.univ; let mInService : Finset (Fin 2) := ∅
    let M : ℕ := 1; let B : ℝ := 64; let β : ℝ := 1; let numTokens : ℝ := 1
    let γTh : ℝ := 1; let γ : ℝ := 1; let tq : ℝ := 2; let τ : ℝ := 0
    let qCoarse : Fin 2 → ℝ := ![0, 10]; let bw : Fin 2 → ℝ := fun _ ↦ 32
    let tc : ℝ := commDelay numTokens 32 γ
    let qMod : Fin 3 → ℝ := stage2ModifiedQ qCoarse β tc tq τ
    0 < M ∧ mInService.card < M ∧ 0 < M - mInService.card ∧
      M - mInService.card < oCand.card ∧
      0 < B ∧ 0 < β ∧ 1 ≤ numTokens ∧ IsFeasibleSNR γTh γ ∧
      0 < tc ∧ 0 < tq ∧ 0 ≤ τ ∧
      IsStage2Feasible oCand mInService M B ![2, 1] bw ∧
      stage2PrimalObj oCand (fun _ ↦ qMod) ![2, 1] = 16 ∧
      (∀ lamS μ : ℝ,
        let αSym : Fin 2 → Fin 3 :=
          fun _ ↦ competitiveThresholdAction (offloadGainW qCoarse β tc μ 32)
            (queueGainWBar β tq μ 32) lamS
        ¬ IsStage2Feasible oCand mInService M B αSym bw ∨
          (stage2PrimalObj oCand (fun _ ↦ qMod) αSym ≤ 14 ∧
            stage2PrimalObj oCand (fun _ ↦ qMod) αSym <
              stage2PrimalObj oCand (fun _ ↦ qMod) ![2, 1])) := by
  dsimp only
  have htc : commDelay 1 32 1 = 1 := by rw [commDelay_one_bw_one]; norm_num
  have hfeasAsym : IsStage2Feasible (Finset.univ : Finset (Fin 2)) ∅ 1 64 ![2, 1] (fun _ ↦ 32) := by
    rw [isStage2Feasible_iff_indicator_sums, Fin.sum_univ_two, Fin.sum_univ_two]
    exact ⟨by decide, by norm_num, fun _ _ _ ↦ by norm_num, by norm_num⟩
  have hvalAsym : stage2PrimalObj (Finset.univ : Finset (Fin 2))
      (fun _ ↦ stage2ModifiedQ ![0, 10] 1 (commDelay 1 32 1) 2 0) ![2, 1] = 16 := by
    rw [stage2PrimalObj_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, stage2ModifiedQ_two,
      stage2ModifiedQ_one, htc]; norm_num
  refine ⟨by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
    isFeasibleSNR_one_one, by linarith, by norm_num, by norm_num, hfeasAsym, hvalAsym, ?_⟩
  intro lamS μ
  generalize competitiveThresholdAction
    (offloadGainW ![0, 10] 1 (commDelay 1 32 1) μ 32) (queueGainWBar 1 2 μ 32) lamS = a0
  fin_cases a0
  · right; dsimp only
    rw [hvalAsym, stage2PrimalObj_def, Fin.sum_univ_two]
    simp only [Fin.zero_eta, stage2ModifiedQ_zero]; norm_num
  · right; dsimp only
    rw [hvalAsym, stage2PrimalObj_def, Fin.sum_univ_two]
    simp only [Fin.mk_one, stage2ModifiedQ_one, htc]; norm_num
  · left; intro hfeas
    rw [isStage2Feasible_iff_indicator_sums, Fin.sum_univ_two] at hfeas
    rcases hfeas with ⟨_, hcard, _, _⟩; norm_num at hcard

end CompetitiveAndFullServerBoundary

end Papers.arxiv_2607_18244
