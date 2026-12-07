module

/- Source paper attribution (adapted work):
   Adapted from: James Flagg and Esteban A. Hernandez-Vargas, "A Control-Theoretic
   Approach for Resource-Aware Consensus in Multi-Agent AI", arXiv:2608.25099 (v1),
   https://arxiv.org/abs/2608.25099. Copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2608_25099.BenchmarkTopologies
public import Papers.arxiv_2608_25099.Certificates

/-!
# Certificate-to-Algorithm Soundness and Benchmark Consensus Verification

This module connects the consensus-budget safety certificates of Section IV to the executable
norm-threshold adaptive consensus procedure (`Algorithm 1`) and verifies the numerical benchmark
results from Section V (Subsections V.A–V.B) of James Flagg and Esteban A. Hernandez-Vargas,
*A Control-Theoretic Approach for Resource-Aware Consensus in Multi-Agent AI*
(`arXiv:2608.25099v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2608_25099`:

* **Certificate-to-algorithm soundness**:
  * `runAdaptiveConsensus_sound_of_mem_consensusBudgetCertRegion`: when `(X₀, b₀)` belongs to
    `consensusBudgetCertRegion` in the two-phase regime `0 < ε < η < D(X₀)` with `0 < c₂ ≤ c₁`,
    `runAdaptiveConsensus` terminates in `.consensus` at some round
    `K ≤ totalConsensusSteps W₁ W₂ η ε X₀` with augmented state in `epsConsensusSafeSet`.
  * `runAdaptiveConsensus_sound_of_mem_clampedCertRegion`: all-regime soundness (without requiring
    `η < D(X₀)`) guaranteeing consensus termination in `epsConsensusSafeSet` whenever `(X₀, b₀)`
    belongs to `clampedCertRegion`.
* **Five-agent six-feature benchmark bounds and trade-off inequalities**:
  * `benchmark5_log_ratio_le_cost_ratio`: spectral-to-cost ratio inequality
    `log λ₁ / log λ₂ ≤ 600 / 100` for `completeWeightMatrix5` and `ringWeightMatrix5`.
  * `benchmark5_highPhaseSteps`, `benchmark5_lowPhaseSteps`, `benchmark5_totalConsensusSteps`,
    `benchmark5_adaptiveCostBound`, `benchmark5_certBudgetBound`, `benchmark5_completeRounds`,
    `benchmark5_ringRounds`: exact evaluations `K₁ = 1`, `K₂ = 4`, `K* = 5`, `B* = 1000`,
    `K_cmpl = 2`, and `K_ring = 8` on `table3InitialBelief`.
  * `benchmark5_topology_tradeoff`: all four discrete round and cost trade-off inequalities
    `K_cmpl ≤ K* ≤ K_ring` and `K_ring * 100 ≤ B* ≤ K_cmpl * 600` on the benchmark configuration.
* **Well-funded strategies and tight-budget failure run**:
  * `benchmark5_wellFunded_mem_certRegion`, `benchmark5_wellFunded_certified_consensus`,
    `benchmark5_wellFunded_exact_run`: certified membership in `consensusBudgetCertRegion`,
    safe-set reachability within `K* = 5` rounds, and exact four-round adaptive termination at
    remaining budget `1100` (`900` tokens spent) for `b₀ = 2000`.
  * `benchmark5_completeOnly_exact_run`, `benchmark5_ringOnly_exact_run`: exact single-topology
    executions on `table3InitialBelief` with `b₀ = 2000` — complete-only (`K₅`) reaches `ε = 0.03`
    consensus at first-hit round `K = 2` with remaining budget `800` (`1200` tokens), and ring-only
    (`C₅`) reaches `ε = 0.03` consensus at first-hit round `K = 7` with remaining budget `1300`
    (`700` tokens), sandwiching adaptive execution in both rounds (`2 < 4 < 7`) and expenditure
    (`700 < 900 < 1200`).
  * `benchmark5_tightBudget_notMem_certRegion`, `benchmark5_tightBudget_triggers_budgetFail`:
    non-membership in `consensusBudgetCertRegion` for `b₀ = 650 < B* = 1000` and exact `budgetFail`
    termination after one communication round with remaining budget `50 < c₂ = 100`.

## Source correspondence

Corresponds to `arXiv:2608.25099v1` (`main.tex`):
* `\label{thm:cert}` and `\label{alg:consensus}` (Section IV and Section V, Algorithm 1):
  `runAdaptiveConsensus_sound_of_mem_consensusBudgetCertRegion`,
  `runAdaptiveConsensus_sound_of_mem_clampedCertRegion`.
* `\label{thm:rac}`, and
  `\label{tab:summary}` (Section V.A–V.B, Tables V–VI): `benchmark5_log_ratio_le_cost_ratio`,
  `benchmark5_highPhaseSteps`, `benchmark5_lowPhaseSteps`, `benchmark5_totalConsensusSteps`,
  `benchmark5_adaptiveCostBound`, `benchmark5_certBudgetBound`, `benchmark5_completeRounds`,
  `benchmark5_ringRounds`, `benchmark5_topology_tradeoff`,
  `benchmark5_wellFunded_mem_certRegion`, `benchmark5_wellFunded_certified_consensus`,
  `benchmark5_wellFunded_exact_run`, `benchmark5_completeOnly_exact_run`,
  `benchmark5_ringOnly_exact_run`, `benchmark5_tightBudget_notMem_certRegion`,
  `benchmark5_tightBudget_triggers_budgetFail`.

## Formalization Notes

On the two-decimal `5 × 6` initial belief matrix printed in Table IV (`\label{tab:init_belief}`,
where `D(X₀)^2 = 26938 / 250000 = 0.107752`, `D(X₀) ≈ 0.3283`, versus the `D(0) ≈ 0.3009` float
sample reported in Table V), every theoretical ceiling bound in Section V.A–V.B evaluates to the
reported values (`K₁ = 1`, `K₂ = 4`, `K* = 5`, `B* = 1000`, `K_cmpl = 2`, `K_ring = 8`), while on
the exact Table IV entries the well-funded adaptive trajectory (`b₀ = 2000`) crosses `ε = 0.03` at
round `K = 4` (`900` tokens, remaining budget `1100`), complete-only crosses at `K = 2` (`1200`
tokens, remaining budget `800`), ring-only crosses at `K = 7` (`700` tokens, remaining budget
`1300`), and the tight-budget trajectory (`b₀ = 650`) halts with `BudgetFail` at round index
`k = 1` after one communication round (`b₁ = 50 < c₂ = 100`). In addition, Table V and Section
V.B prose swap the numeric mode labels `1` and `2` relative to
Table III and Algorithm 1.
-/

@[expose] public section

namespace Papers.arxiv_2608_25099

open Matrix
open scoped BigOperators

/-! ### 1. General Certificate-to-Algorithm Soundness -/

section CertificateSoundness

variable {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]

private lemma normThresholdBudget_antitone_of_pos (W₁ W₂ : Matrix n n ℝ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (η : ℝ) (X₀ : Matrix n d ℝ) (b₀ : ℝ) :
    Antitone (fun k ↦ normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ k) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [normThresholdBudget_succ]
  split_ifs <;> linarith

private lemma exists_consensus_le_of_mem_epsConsensusSafeSet (W₁ W₂ : Matrix n n ℝ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (η : ℝ) {ε : ℝ} {X₀ : Matrix n d ℝ} {b₀ : ℝ} {K_max : ℕ}
    (hsafe : normThresholdState W₁ W₂ c₁ c₂ η X₀ b₀ K_max ∈ epsConsensusSafeSet n d ε) :
    ∃ K ≤ K_max,
      runAdaptiveConsensus W₁ W₂ c₁ c₂ η ε X₀ b₀ =
        .consensus (normThresholdBelief W₁ W₂ η X₀ K)
          (normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ K) K ∧
      normThresholdState W₁ W₂ c₁ c₂ η X₀ b₀ K ∈ epsConsensusSafeSet n d ε := by
  classical
  rw [mem_epsConsensusSafeSet, normThresholdState_fst, normThresholdState_snd] at hsafe
  obtain ⟨hD_max, hb_max⟩ := hsafe
  have hanti := normThresholdBudget_antitone_of_pos W₁ W₂ hc₁ hc₂ η X₀ b₀
  have hex : ∃ k, disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k) ≤ ε := ⟨K_max, hD_max⟩
  let K := Nat.find hex
  have hK_le : K ≤ K_max := Nat.find_min' hex hD_max
  have hHit : disagreementLevel (normThresholdBelief W₁ W₂ η X₀ K) ≤ ε := Nat.find_spec hex
  have hBefore : ∀ j < K, ε < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ j) :=
    fun j hj ↦ lt_of_not_ge (Nat.find_min hex hj)
  have hBudget : ∀ j < K,
      (if η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ j) then c₁ else c₂) ≤
        normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ j := by
    intro j hj
    have hj1 : 0 ≤ normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ (j + 1) :=
      hb_max.trans (hanti ((Nat.succ_le_of_lt hj).trans hK_le))
    rw [normThresholdBudget_succ] at hj1
    linarith
  have hb₀ : 0 ≤ b₀ := by
    simpa using hb_max.trans (hanti (Nat.zero_le K_max))
  exact ⟨K, hK_le,
    runAdaptiveConsensus_eq_consensus_of_first_hit W₁ W₂ hc₁ hc₂ η hHit hBefore hBudget,
    normThresholdState_mem_epsConsensusSafeSet_of_first_hit W₁ W₂ c₁ c₂ η hb₀ hHit hBudget⟩

/-- Soundness of `runAdaptiveConsensus` on `consensusBudgetCertRegion`: when both communication
modes are doubly stochastic with contraction rates in `(0, 1)`, `0 < ε < η < D(X₀)`,
`0 < c₂ ≤ c₁`, and `(X₀, b₀)` lies in `consensusBudgetCertRegion`, the executable adaptive
consensus procedure terminates in `.consensus` at some round `K ≤ totalConsensusSteps W₁ W₂ η ε X₀`
whose augmented state belongs to `epsConsensusSafeSet n d ε`. -/
theorem runAdaptiveConsensus_sound_of_mem_consensusBudgetCertRegion
    {W₁ W₂ : Matrix n n ℝ} (hW₁ : W₁ ∈ doublyStochastic ℝ n)
    (hW₂ : W₂ ∈ doublyStochastic ℝ n) (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate₁_lt : consensusContractionRate W₁ < 1) (hrate₂_pos : 0 < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : ε < η)
    {X₀ : Matrix n d ℝ} (hD₀ : η < disagreementLevel X₀) {c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (hc : c₂ ≤ c₁) {b₀ : ℝ} (hcert : (X₀, b₀) ∈ consensusBudgetCertRegion n d W₁ W₂ c₁ c₂ η ε) :
    ∃ K ≤ totalConsensusSteps W₁ W₂ η ε X₀,
      runAdaptiveConsensus W₁ W₂ c₁ c₂ η ε X₀ b₀ =
        .consensus (normThresholdBelief W₁ W₂ η X₀ K)
          (normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ K) K ∧
      normThresholdState W₁ W₂ c₁ c₂ η X₀ b₀ K ∈ epsConsensusSafeSet n d ε := by
  have hcert_out := consensus_budget_certificate hW₁ hW₂ hrate₁_pos hrate₁_lt hrate₂_pos hrate₂_lt
    hε hη hD₀ hc₂ hc hcert
  exact exists_consensus_le_of_mem_epsConsensusSafeSet W₁ W₂ (hc₂.trans_le hc) hc₂ η hcert_out.1

/-- All-regime soundness of `runAdaptiveConsensus` on `clampedCertRegion`: without requiring
`η < disagreementLevel X₀`, whenever both communication modes are doubly stochastic with
contraction rates in `(0, 1)`, `0 < ε < η`, `0 < c₂ ≤ c₁`, and `(X₀, b₀)` lies in
`clampedCertRegion`, the executable adaptive consensus procedure terminates in `.consensus` at some
round `K : ℕ` whose augmented state belongs to `epsConsensusSafeSet n d ε`. -/
theorem runAdaptiveConsensus_sound_of_mem_clampedCertRegion
    {W₁ W₂ : Matrix n n ℝ} (hW₁ : W₁ ∈ doublyStochastic ℝ n)
    (hW₂ : W₂ ∈ doublyStochastic ℝ n) (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate₁_lt : consensusContractionRate W₁ < 1) (hrate₂_pos : 0 < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : ε < η)
    {c₁ c₂ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ ≤ c₁) {X₀ : Matrix n d ℝ} {b₀ : ℝ}
    (hcert : (X₀, b₀) ∈ clampedCertRegion n d W₁ W₂ c₁ c₂ η ε) :
    ∃ K : ℕ,
      runAdaptiveConsensus W₁ W₂ c₁ c₂ η ε X₀ b₀ =
        .consensus (normThresholdBelief W₁ W₂ η X₀ K)
          (normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ K) K ∧
      normThresholdState W₁ W₂ c₁ c₂ η X₀ b₀ K ∈ epsConsensusSafeSet n d ε := by
  obtain ⟨K_max, hsafe⟩ := exists_mem_epsConsensusSafeSet_of_mem_clampedCertRegion hW₁ hW₂
    hrate₁_pos hrate₁_lt hrate₂_pos hrate₂_lt hε hη hc hcert
  obtain ⟨K, -, hrun, hK_safe⟩ :=
    exists_consensus_le_of_mem_epsConsensusSafeSet W₁ W₂ (hc₂.trans_le hc) hc₂ η hsafe
  exact ⟨K, hrun, hK_safe⟩

end CertificateSoundness

/-! ### 2. Five-Agent Six-Feature Benchmark Bounds and Trade-Off Verification -/

section BenchmarkBounds

private lemma ceil_log_div_eq_succ_of_pow_bounds {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr_pos : 0 < r) (hr_lt : r < 1) {k : ℕ} (hle : r ^ (k + 1) * b ≤ a)
    (hlt : a < r ^ k * b) :
    ⌈Real.log (a / b) / Real.log r⌉₊ = k + 1 := by
  have hlogr : Real.log r < 0 := Real.log_neg hr_pos hr_lt
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff_of_neg hlogr, ← Real.log_pow r (k + 1)]
    exact Real.log_le_log (pow_pos hr_pos _) ((le_div_iff₀ hb).mpr hle)
  · rw [← Nat.lt_iff_add_one_le, Nat.lt_ceil, lt_div_iff_of_neg hlogr, ← Real.log_pow r k]
    exact Real.log_lt_log (div_pos ha hb) ((div_lt_iff₀ hb).mpr hlt)

/-- Benchmark cost-to-contraction ratio inequality `log λ₁ / log λ₂ ≤ 600 / 100` for
`completeWeightMatrix5` (`λ₁ = 0.25`) and `ringWeightMatrix5` (`λ₂ = (5 + √5) / 10 ≈ 0.7236`). -/
theorem benchmark5_log_ratio_le_cost_ratio :
    Real.log (consensusContractionRate completeWeightMatrix5) /
      Real.log (consensusContractionRate ringWeightMatrix5) ≤ (600 : ℝ) / 100 := by
  have hr_gt := consensusContractionRate_ringWeightMatrix5_gt
  have hr_lt := consensusContractionRate_ringWeightMatrix5_lt
  have hr_pos : 0 < consensusContractionRate ringWeightMatrix5 := by linarith
  have hlog_neg : Real.log (consensusContractionRate ringWeightMatrix5) < 0 :=
    Real.log_neg hr_pos (by linarith)
  rw [consensusContractionRate_completeWeightMatrix5, div_le_iff_of_neg hlog_neg,
    show (600 : ℝ) / 100 = (6 : ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (pow_pos hr_pos 6) ?_
  calc consensusContractionRate ringWeightMatrix5 ^ 6
      ≤ (0.7237 : ℝ) ^ 6 := pow_le_pow_left₀ hr_pos.le hr_lt.le 6
    _ ≤ 1 / 4 := by norm_num

/-- High-disagreement phase round bound `K₁ = 1` on the five-agent benchmark (`η = 0.1`). -/
theorem benchmark5_highPhaseSteps :
    highPhaseSteps completeWeightMatrix5 (1 / 10) table3InitialBelief = 1 := by
  obtain ⟨hD_gt, hD_lt⟩ := disagreementLevel_table3InitialBelief_bounds
  rw [highPhaseSteps_def, consensusContractionRate_completeWeightMatrix5]
  exact ceil_log_div_eq_succ_of_pow_bounds (by norm_num) (by linarith) (by norm_num) (by norm_num)
    (k := 0) (by linarith) (by linarith)

/-- Low-disagreement phase round bound `K₂ = 4` on the five-agent benchmark
(`η = 0.1`, `ε = 0.03`). -/
theorem benchmark5_lowPhaseSteps :
    lowPhaseSteps ringWeightMatrix5 (1 / 10) (3 / 100) = 4 := by
  obtain ⟨hr_gt, hr_lt⟩ := consensusContractionRate_ringWeightMatrix5_bounds
  have hr_pos : 0 < consensusContractionRate ringWeightMatrix5 := by linarith
  rw [lowPhaseSteps_def]
  refine ceil_log_div_eq_succ_of_pow_bounds (by norm_num) (by norm_num) hr_pos (by linarith)
    (k := 3) ?_ ?_
  · calc consensusContractionRate ringWeightMatrix5 ^ 4 * (1 / 10)
        ≤ (0.7237 : ℝ) ^ 4 * (1 / 10) := by
          gcongr
      _ ≤ 3 / 100 := by norm_num
  · calc (3 / 100 : ℝ)
        < (0.7236 : ℝ) ^ 3 * (1 / 10) := by norm_num
      _ ≤ consensusContractionRate ringWeightMatrix5 ^ 3 * (1 / 10) := by
          gcongr

/-- Total certified consensus round bound `K* = 5` on the five-agent benchmark. -/
theorem benchmark5_totalConsensusSteps :
    totalConsensusSteps completeWeightMatrix5 ringWeightMatrix5 (1 / 10) (3 / 100)
      table3InitialBelief = 5 := by
  rw [totalConsensusSteps_def, benchmark5_highPhaseSteps, benchmark5_lowPhaseSteps]

/-- Certified adaptive token expenditure bound `B* = 1000` on the five-agent benchmark
(`c₁ = 600`, `c₂ = 100`). -/
theorem benchmark5_adaptiveCostBound :
    adaptiveCostBound completeWeightMatrix5 ringWeightMatrix5 600 100 (1 / 10) (3 / 100)
      table3InitialBelief = 1000 := by
  rw [adaptiveCostBound_def, benchmark5_highPhaseSteps, benchmark5_lowPhaseSteps]
  norm_num

/-- Certificate boundary evaluation `B*(D(X₀)) = 1000` on the five-agent benchmark. -/
theorem benchmark5_certBudgetBound :
    certBudgetBound completeWeightMatrix5 ringWeightMatrix5 600 100 (1 / 10) (3 / 100)
      (disagreementLevel table3InitialBelief) = 1000 := by
  obtain ⟨hD_gt, -⟩ := disagreementLevel_table3InitialBelief_bounds
  obtain ⟨hr_gt, hr_lt⟩ := consensusContractionRate_ringWeightMatrix5_bounds
  rw [certBudgetBound_eq_adaptiveCostBound
    (by rw [consensusContractionRate_completeWeightMatrix5]; norm_num)
    (by rw [consensusContractionRate_completeWeightMatrix5]; norm_num)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by linarith),
    benchmark5_adaptiveCostBound]

/-- Complete-graph-only round bound `K_cmpl = 2` on the five-agent benchmark (`ε = 0.03`). -/
theorem benchmark5_completeRounds :
    completeRounds completeWeightMatrix5 (3 / 100) table3InitialBelief = 2 := by
  obtain ⟨hD_gt, hD_lt⟩ := disagreementLevel_table3InitialBelief_bounds
  rw [completeRounds_def, consensusContractionRate_completeWeightMatrix5]
  exact ceil_log_div_eq_succ_of_pow_bounds (by norm_num) (by linarith) (by norm_num) (by norm_num)
    (k := 1) (by linarith) (by linarith)

/-- Ring-graph-only round bound `K_ring = 8` on the five-agent benchmark (`ε = 0.03`). -/
theorem benchmark5_ringRounds :
    ringRounds ringWeightMatrix5 (3 / 100) table3InitialBelief = 8 := by
  obtain ⟨hD_gt, hD_lt⟩ := disagreementLevel_table3InitialBelief_bounds
  obtain ⟨hr_gt, hr_lt⟩ := consensusContractionRate_ringWeightMatrix5_bounds
  have hr_pos : 0 < consensusContractionRate ringWeightMatrix5 := by linarith
  have hD_pos : 0 < disagreementLevel table3InitialBelief := by linarith
  rw [ringRounds_def]
  refine ceil_log_div_eq_succ_of_pow_bounds (by norm_num) hD_pos hr_pos (by linarith) (k := 7) ?_ ?_
  · calc consensusContractionRate ringWeightMatrix5 ^ 8 * disagreementLevel table3InitialBelief
        ≤ (0.7237 : ℝ) ^ 8 * (329 / 1000) := by
          gcongr
      _ ≤ 3 / 100 := by norm_num
  · calc (3 / 100 : ℝ)
        < (0.7236 : ℝ) ^ 7 * (328 / 1000) := by norm_num
      _ ≤ consensusContractionRate ringWeightMatrix5 ^ 7 *
            disagreementLevel table3InitialBelief := by
          gcongr

/-- All four discrete topology trade-off inequalities hold on the five-agent benchmark:
`K_cmpl ≤ K* ≤ K_ring` (`2 ≤ 5 ≤ 8`) and `K_ring * 100 ≤ B* ≤ K_cmpl * 600`
(`800 ≤ 1000 ≤ 1200`). -/
theorem benchmark5_topology_tradeoff :
    completeRounds completeWeightMatrix5 (3 / 100) table3InitialBelief ≤
        totalConsensusSteps completeWeightMatrix5 ringWeightMatrix5 (1 / 10) (3 / 100)
          table3InitialBelief ∧
      totalConsensusSteps completeWeightMatrix5 ringWeightMatrix5 (1 / 10) (3 / 100)
          table3InitialBelief ≤
        ringRounds ringWeightMatrix5 (3 / 100) table3InitialBelief ∧
      (ringRounds ringWeightMatrix5 (3 / 100) table3InitialBelief : ℝ) * 100 ≤
        adaptiveCostBound completeWeightMatrix5 ringWeightMatrix5 600 100 (1 / 10) (3 / 100)
          table3InitialBelief ∧
      adaptiveCostBound completeWeightMatrix5 ringWeightMatrix5 600 100 (1 / 10) (3 / 100)
          table3InitialBelief ≤
        (completeRounds completeWeightMatrix5 (3 / 100) table3InitialBelief : ℝ) * 600 := by
  rw [benchmark5_completeRounds, benchmark5_totalConsensusSteps, benchmark5_ringRounds,
    benchmark5_adaptiveCostBound]
  norm_num

end BenchmarkBounds

/-! ### 3. Well-Funded Certified Execution and Tight-Budget Failure Execution -/

section BenchmarkExecutions

/-- The well-funded benchmark initial pair `(table3InitialBelief, 2000)` belongs to
`consensusBudgetCertRegion` (`B* = 1000 ≤ 2000`). -/
theorem benchmark5_wellFunded_mem_certRegion :
    (table3InitialBelief, (2000 : ℝ)) ∈
      consensusBudgetCertRegion (Fin 5) (Fin 6) completeWeightMatrix5 ringWeightMatrix5 600 100
        (1 / 10) (3 / 100) := by
  rw [mem_consensusBudgetCertRegion, benchmark5_certBudgetBound]
  norm_num

/-- Joint intended-domain certificate and algorithm verification for the well-funded benchmark run
(`b₀ = 2000`): the closed-loop state at `K* = 5` lies in `epsConsensusSafeSet`, and
`runAdaptiveConsensus` terminates in `.consensus` at some round `K ≤ 5` within
`epsConsensusSafeSet`. -/
theorem benchmark5_wellFunded_certified_consensus :
    normThresholdState completeWeightMatrix5 ringWeightMatrix5 600 100 (1 / 10)
        table3InitialBelief 2000 5 ∈
      epsConsensusSafeSet (Fin 5) (Fin 6) (3 / 100) ∧
    ∃ K ≤ 5,
      runAdaptiveConsensus completeWeightMatrix5 ringWeightMatrix5 600 100 (1 / 10) (3 / 100)
          table3InitialBelief 2000 =
        .consensus
          (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10)
            table3InitialBelief K)
          (normThresholdBudget completeWeightMatrix5 ringWeightMatrix5 600 100 (1 / 10)
            table3InitialBelief 2000 K) K ∧
      normThresholdState completeWeightMatrix5 ringWeightMatrix5 600 100 (1 / 10)
          table3InitialBelief 2000 K ∈
        epsConsensusSafeSet (Fin 5) (Fin 6) (3 / 100) := by
  obtain ⟨hD_gt, -⟩ := disagreementLevel_table3InitialBelief_bounds
  obtain ⟨hr_gt, hr_lt⟩ := consensusContractionRate_ringWeightMatrix5_bounds
  have hcert_thm := consensus_budget_certificate
    completeWeightMatrix5_mem_doublyStochastic ringWeightMatrix5_mem_doublyStochastic
    (by rw [consensusContractionRate_completeWeightMatrix5]; norm_num)
    (by rw [consensusContractionRate_completeWeightMatrix5]; norm_num)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by linarith)
    (by norm_num) (by norm_num) benchmark5_wellFunded_mem_certRegion
  have hsound := runAdaptiveConsensus_sound_of_mem_consensusBudgetCertRegion
    completeWeightMatrix5_mem_doublyStochastic ringWeightMatrix5_mem_doublyStochastic
    (by rw [consensusContractionRate_completeWeightMatrix5]; norm_num)
    (by rw [consensusContractionRate_completeWeightMatrix5]; norm_num)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by linarith)
    (by norm_num) (by norm_num) benchmark5_wellFunded_mem_certRegion
  rw [benchmark5_totalConsensusSteps] at hcert_thm hsound
  exact ⟨hcert_thm.1, hsound⟩

private lemma benchmark5_disagreement_step0_gt :
    (1 / 10 : ℝ) <
      disagreementLevel
        (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10)
          table3InitialBelief 0) := by
  obtain ⟨hD_gt, -⟩ := disagreementLevel_table3InitialBelief_bounds
  rw [normThresholdBelief_zero]
  linarith

private noncomputable def benchmark5Centered0 : Matrix (Fin 5) (Fin 6) ℝ :=
  (1 / 500 : ℝ) • Matrix.of ![
    ![  21,   56,   48,  -92,  -19,  -46],
    ![ -69, -104,   48, -112,   76,  -21],
    ![  16,  -59,   -7,  133,  -54,   69],
    ![ 131,    6,  -37,  -17,   26,  -26],
    ![ -99,  101,  -52,   88,  -29,   24]
  ]

private noncomputable def benchmark5Centered2 : Matrix (Fin 5) (Fin 6) ℝ :=
  (1 / 2000 : ℝ) • Matrix.of ![
    ![ -21,   33,   28,  -60,   -2,  -27],
    ![ -34,  -63,   37,  -59,   31,   -8],
    ![  22,  -55,   -2,   54,  -12,   32],
    ![  62,   12,  -34,   34,   -1,    3],
    ![ -29,   73,  -29,   31,  -16,    0]
  ]

private noncomputable def benchmark5Centered3 : Matrix (Fin 5) (Fin 6) ℝ :=
  (1 / 10000 : ℝ) • Matrix.of ![
    ![-126,  109,   92, -208,    9,  -89],
    ![-101, -211,  137, -183,   79,  -19],
    ![  94, -216,   -3,  137,   -6,   91],
    ![ 179,   54, -133,  187,  -31,   41],
    ![ -46,  264,  -93,   67,  -51,  -24]
  ]

private noncomputable def benchmark5Centered4 : Matrix (Fin 5) (Fin 6) ℝ :=
  (1 / 10000 : ℝ) • Matrix.of ![
    ![-105,   76,   64, -148,   11,  -62],
    ![ -67, -148,  100, -124,   48,  -11],
    ![  72, -161,   -1,   83,    6,   59],
    ![ 117,   42,  -99,  153,  -30,   38],
    ![ -17,  191,  -64,   36,  -35,  -24]
  ]

private lemma consensusProjMatrix_mul_table3InitialBelief :
    consensusProjMatrix (Fin 5) * table3InitialBelief = benchmark5Centered0 := by
  ext i j
  have hproj : (consensusProjMatrix (Fin 5) * table3InitialBelief) i j =
      table3InitialBelief i j -
        (∑ k : Fin 5, table3InitialBelief k j) / (Fintype.card (Fin 5) : ℝ) := by
    simpa [Matrix.mul_apply, mulVec, dotProduct] using
      consensusProjMatrix_mulVec_apply (fun k : Fin 5 ↦ table3InitialBelief k j) i
  rw [hproj, Fintype.card_fin, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [benchmark5Centered0, table3InitialBelief_def] <;> norm_num

private lemma benchmark5_centered_step1 :
    consensusProjMatrix (Fin 5) *
        normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10) table3InitialBelief 1 =
      (1 / 4 : ℝ) • benchmark5Centered0 := by
  rw [normThresholdBelief_succ_of_gt benchmark5_disagreement_step0_gt, normThresholdBelief_zero,
    ← Matrix.mul_assoc,
    consensusProjMatrix_mul_comm_of_mem_doublyStochastic completeWeightMatrix5_mem_doublyStochastic,
    Matrix.mul_assoc, ← consensusProjMatrix_mul_table3InitialBelief]
  ext i j
  let v : EuclideanSpace ℝ (Fin 5) :=
    WithLp.toLp 2 (fun k : Fin 5 ↦ (consensusProjMatrix (Fin 5) * table3InitialBelief) k j)
  have hv_eq : v = Matrix.toEuclideanLin (consensusProjMatrix (Fin 5))
      (WithLp.toLp 2 fun k : Fin 5 ↦ table3InitialBelief k j) := by
    ext k; simp [v, Matrix.toLpLin_apply, Matrix.mul_apply, mulVec, dotProduct]
  have hv_mem : v ∈ disagreementSubspace (Fin 5) :=
    hv_eq ▸ toEuclideanLin_consensusProjMatrix_mem_disagreementSubspace _
  have hlin := toEuclideanLin_uniformMixMatrix_of_mem_disagreementSubspace (3 / 4) hv_mem
  rw [← completeWeightMatrix5_eq_uniformMixMatrix,
    show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at hlin
  have hi := congrFun (congrArg WithLp.ofLp hlin) i
  simpa [v, Matrix.toLpLin_apply, Matrix.mul_apply, mulVec, dotProduct] using hi

private lemma benchmark5_disagreement_step1_bounds :
    (3 / 100 : ℝ) <
        disagreementLevel
          (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10)
            table3InitialBelief 1) ∧
      disagreementLevel
          (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10)
            table3InitialBelief 1) <
        1 / 10 := by
  obtain ⟨hD_gt, hD_lt⟩ := disagreementLevel_table3InitialBelief_bounds
  rw [normThresholdBelief_succ_of_gt benchmark5_disagreement_step0_gt, normThresholdBelief_zero,
    disagreementLevel_completeWeightMatrix5_mul]
  constructor <;> linarith

private lemma benchmark5_centered_ring_succ (k : ℕ) (hk : 1 ≤ k) :
    consensusProjMatrix (Fin 5) *
        normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10)
          table3InitialBelief (k + 1) =
      ringWeightMatrix5 *
        (consensusProjMatrix (Fin 5) *
          normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10)
            table3InitialBelief k) := by
  have hk_le :
      disagreementLevel
          (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10)
            table3InitialBelief k) ≤
        1 / 10 :=
    (disagreementLevel_normThresholdBelief_antitone
      completeWeightMatrix5_mem_doublyStochastic ringWeightMatrix5_mem_doublyStochastic
      (1 / 10) table3InitialBelief hk).trans benchmark5_disagreement_step1_bounds.2.le
  rw [normThresholdBelief_succ_of_le hk_le, ← Matrix.mul_assoc,
    consensusProjMatrix_mul_comm_of_mem_doublyStochastic ringWeightMatrix5_mem_doublyStochastic,
    Matrix.mul_assoc]

private lemma benchmark5_centered_step2 :
    consensusProjMatrix (Fin 5) *
        normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10) table3InitialBelief 2 =
      benchmark5Centered2 := by
  rw [benchmark5_centered_ring_succ 1 le_rfl, benchmark5_centered_step1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [benchmark5Centered0, benchmark5Centered2, Matrix.mul_apply, Fin.sum_univ_five,
      ringWeightMatrix5_def, rowCirculant_apply] <;>
    norm_num

private lemma benchmark5_centered_step3 :
    consensusProjMatrix (Fin 5) *
        normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10) table3InitialBelief 3 =
      benchmark5Centered3 := by
  rw [benchmark5_centered_ring_succ 2 (by decide), benchmark5_centered_step2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [benchmark5Centered2, benchmark5Centered3, Matrix.mul_apply, Fin.sum_univ_five,
      ringWeightMatrix5_def, rowCirculant_apply] <;>
    norm_num

private lemma benchmark5_centered_step4 :
    consensusProjMatrix (Fin 5) *
        normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10) table3InitialBelief 4 =
      benchmark5Centered4 := by
  rw [benchmark5_centered_ring_succ 3 (by decide), benchmark5_centered_step3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [benchmark5Centered3, benchmark5Centered4, Matrix.mul_apply, Fin.sum_univ_five,
      ringWeightMatrix5_def, rowCirculant_apply] <;>
    norm_num

private lemma benchmark5_disagreement_steps234 :
    (3 / 100 : ℝ) <
        disagreementLevel
          (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10)
            table3InitialBelief 2) ∧
      (3 / 100 : ℝ) <
        disagreementLevel
          (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10)
            table3InitialBelief 3) ∧
      disagreementLevel
          (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10)
            table3InitialBelief 4) ≤
        3 / 100 := by
  have hsq₂ : disagreementLevel
      (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10)
        table3InitialBelief 2) ^ 2 = 19891 / 10000000 := by
    rw [disagreementLevel_sq, benchmark5_centered_step2, Fintype.card_fin]
    simp only [benchmark5Centered2, Fin.sum_univ_five, Fin.sum_univ_six]
    norm_num
  have hsq₃ : disagreementLevel
      (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10)
        table3InitialBelief 3) ^ 2 = 11551 / 12500000 := by
    rw [disagreementLevel_sq, benchmark5_centered_step3, Fintype.card_fin]
    simp only [benchmark5Centered3, Fin.sum_univ_five, Fin.sum_univ_six]
    norm_num
  have hsq₄ : disagreementLevel
      (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10)
        table3InitialBelief 4) ^ 2 = 118721 / 250000000 := by
    rw [disagreementLevel_sq, benchmark5_centered_step4, Fintype.card_fin]
    simp only [benchmark5Centered4, Fin.sum_univ_five, Fin.sum_univ_six]
    norm_num
  have hnn₂ := disagreementLevel_nonneg
    (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10) table3InitialBelief 2)
  have hnn₃ := disagreementLevel_nonneg
    (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10) table3InitialBelief 3)
  have hnn₄ := disagreementLevel_nonneg
    (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10) table3InitialBelief 4)
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Exact execution of `runAdaptiveConsensus` on `table3InitialBelief` with well-funded initial
budget `b₀ = 2000`: one `K₅` round (`600` tokens) followed by three `C₅` rounds (`3 × 100` tokens)
reaches `ε = 0.03` consensus at round `K = 4 < K* = 5` with remaining budget `1100`. -/
theorem benchmark5_wellFunded_exact_run :
    runAdaptiveConsensus completeWeightMatrix5 ringWeightMatrix5 600 100 (1 / 10) (3 / 100)
        table3InitialBelief 2000 =
      .consensus
        (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10)
          table3InitialBelief 4) 1100 4 := by
  obtain ⟨hD₁_gt, hD₁_lt⟩ := benchmark5_disagreement_step1_bounds
  obtain ⟨hD₂_gt, hD₃_gt, hD₄_le⟩ := benchmark5_disagreement_steps234
  have hgt0 := benchmark5_disagreement_step0_gt
  have hle1 :
      disagreementLevel
        (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10)
          table3InitialBelief 1) ≤ 1 / 10 := hD₁_lt.le
  have hle2 :
      disagreementLevel
        (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10)
          table3InitialBelief 2) ≤ 1 / 10 :=
    (disagreementLevel_normThresholdBelief_antitone
      completeWeightMatrix5_mem_doublyStochastic ringWeightMatrix5_mem_doublyStochastic
      (1 / 10) table3InitialBelief (by decide : 1 ≤ 2)).trans hle1
  have hle3 :
      disagreementLevel
        (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10)
          table3InitialBelief 3) ≤ 1 / 10 :=
    (disagreementLevel_normThresholdBelief_antitone
      completeWeightMatrix5_mem_doublyStochastic ringWeightMatrix5_mem_doublyStochastic
      (1 / 10) table3InitialBelief (by decide : 1 ≤ 3)).trans hle1
  have hb1 : normThresholdBudget completeWeightMatrix5 ringWeightMatrix5 600 100 (1 / 10)
      table3InitialBelief 2000 1 = 1400 := by
    rw [normThresholdBudget_succ_of_gt hgt0, normThresholdBudget_zero]; norm_num
  have hb2 : normThresholdBudget completeWeightMatrix5 ringWeightMatrix5 600 100 (1 / 10)
      table3InitialBelief 2000 2 = 1300 := by
    rw [normThresholdBudget_succ_of_le hle1, hb1]; norm_num
  have hb3 : normThresholdBudget completeWeightMatrix5 ringWeightMatrix5 600 100 (1 / 10)
      table3InitialBelief 2000 3 = 1200 := by
    rw [normThresholdBudget_succ_of_le hle2, hb2]; norm_num
  have hb4 : normThresholdBudget completeWeightMatrix5 ringWeightMatrix5 600 100 (1 / 10)
      table3InitialBelief 2000 4 = 1100 := by
    rw [normThresholdBudget_succ_of_le hle3, hb3]; norm_num
  have hrun := runAdaptiveConsensus_eq_consensus_of_first_hit
    completeWeightMatrix5 ringWeightMatrix5 (c₁ := 600) (c₂ := 100) (by norm_num) (by norm_num)
    (1 / 10) (ε := 3 / 100) (X₀ := table3InitialBelief) (b₀ := 2000) (K := 4) hD₄_le
    (fun j hj ↦ by
      interval_cases j
      · linarith
      · exact hD₁_gt
      · exact hD₂_gt
      · exact hD₃_gt)
    (fun j hj ↦ by
      interval_cases j
      · rw [ite_eq_left hgt0, normThresholdBudget_zero]; norm_num
      · rw [ite_eq_right (not_lt.mpr hle1), hb1]; norm_num
      · rw [ite_eq_right (not_lt.mpr hle2), hb2]; norm_num
      · rw [ite_eq_right (not_lt.mpr hle3), hb3]; norm_num)
  rwa [hb4] at hrun

/-- The tight-budget benchmark initial pair `(table3InitialBelief, 650)` lies outside
`consensusBudgetCertRegion` (`b₀ = 650 < B* = 1000`). -/
theorem benchmark5_tightBudget_notMem_certRegion :
    (table3InitialBelief, (650 : ℝ)) ∉
      consensusBudgetCertRegion (Fin 5) (Fin 6) completeWeightMatrix5 ringWeightMatrix5 600 100
        (1 / 10) (3 / 100) := by
  rw [mem_consensusBudgetCertRegion, benchmark5_certBudgetBound]
  norm_num

/-- On the tight-budget benchmark (`b₀ = 650 < B* = 1000`), `runAdaptiveConsensus` executes one
`K₅` communication round (`b₁ = 650 - 600 = 50`) and then halts in `.budgetFail` at round `1`
because `b₁ = 50 < c₂ = 100` while `D(X₁) > 0.03`. -/
theorem benchmark5_tightBudget_triggers_budgetFail :
    runAdaptiveConsensus completeWeightMatrix5 ringWeightMatrix5 600 100 (1 / 10) (3 / 100)
        table3InitialBelief 650 =
      .budgetFail (completeWeightMatrix5 * table3InitialBelief) 50 1 := by
  obtain ⟨hD₁_gt, hD₁_lt⟩ := benchmark5_disagreement_step1_bounds
  have hgt0 := benchmark5_disagreement_step0_gt
  have hX₁ : normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 (1 / 10)
      table3InitialBelief 1 = completeWeightMatrix5 * table3InitialBelief := by
    rw [normThresholdBelief_succ_of_gt hgt0, normThresholdBelief_zero]
  have hb₁ : normThresholdBudget completeWeightMatrix5 ringWeightMatrix5 600 100 (1 / 10)
      table3InitialBelief 650 1 = 50 := by
    rw [normThresholdBudget_succ_of_gt hgt0, normThresholdBudget_zero]; norm_num
  have hrun := runAdaptiveConsensus_eq_budgetFail_of_first_exhaust
    completeWeightMatrix5 ringWeightMatrix5 (c₁ := 600) (c₂ := 100) (by norm_num) (by norm_num)
    (1 / 10) (ε := 3 / 100) (X₀ := table3InitialBelief) (b₀ := 650) (K := 1)
    (fun j hj ↦ by
      interval_cases j
      · linarith
      · exact hD₁_gt)
    (fun j hj ↦ by
      interval_cases j
      rw [ite_eq_left hgt0, normThresholdBudget_zero]; norm_num)
    (by
      rw [hb₁, ite_eq_right (not_lt.mpr hD₁_lt.le)]
      norm_num)
  rwa [hX₁, hb₁] at hrun

private lemma disagreementLevel_pow_completeWeightMatrix5 {d : Type*} [Fintype d]
    (X : Matrix (Fin 5) d ℝ) (k : ℕ) :
    disagreementLevel (completeWeightMatrix5 ^ k * X) = (1 / 4 : ℝ) ^ k * disagreementLevel X := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' completeWeightMatrix5 m, Matrix.mul_assoc,
      disagreementLevel_completeWeightMatrix5_mul, ih, pow_succ', mul_assoc]

/-- Exact complete-only (`K₅` throughout, `c₁ = 600`, `b₀ = 2000`) benchmark execution on
`table3InitialBelief`: `ε = 0.03` consensus is first reached at round `K = 2` with remaining budget
`800` (`1200` tokens spent), landing in `epsConsensusSafeSet` and matching `runAdaptiveConsensus` at
threshold `η = 0`. -/
theorem benchmark5_completeOnly_exact_run :
    (∀ j < 2, (3 / 100 : ℝ) < disagreementLevel (completeWeightMatrix5 ^ j * table3InitialBelief)) ∧
      disagreementLevel (completeWeightMatrix5 ^ 2 * table3InitialBelief) ≤ 3 / 100 ∧
      (completeWeightMatrix5 ^ 2 * table3InitialBelief, (800 : ℝ)) ∈
        epsConsensusSafeSet (Fin 5) (Fin 6) (3 / 100) ∧
      runAdaptiveConsensus completeWeightMatrix5 ringWeightMatrix5 600 100 0 (3 / 100)
          table3InitialBelief 2000 =
        .consensus (completeWeightMatrix5 ^ 2 * table3InitialBelief) 800 2 := by
  obtain ⟨hD_gt, hD_lt⟩ := disagreementLevel_table3InitialBelief_bounds
  have hD₀ : (3 / 100 : ℝ) < disagreementLevel (completeWeightMatrix5 ^ 0 * table3InitialBelief) :=
    by rw [disagreementLevel_pow_completeWeightMatrix5]; linarith
  have hD₁ : (3 / 100 : ℝ) < disagreementLevel (completeWeightMatrix5 ^ 1 * table3InitialBelief) :=
    by rw [disagreementLevel_pow_completeWeightMatrix5]; linarith
  have hD₂ : disagreementLevel (completeWeightMatrix5 ^ 2 * table3InitialBelief) ≤ 3 / 100 := by
    rw [disagreementLevel_pow_completeWeightMatrix5]; linarith
  have hX₁ : normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 0 table3InitialBelief 1 =
      completeWeightMatrix5 ^ 1 * table3InitialBelief := by
    have hgt : (0 : ℝ) <
        disagreementLevel
          (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 0 table3InitialBelief 0) :=
      by rw [normThresholdBelief_zero]; linarith
    rw [normThresholdBelief_succ_of_gt hgt, normThresholdBelief_zero, pow_one]
  have hX₂ : normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 0 table3InitialBelief 2 =
      completeWeightMatrix5 ^ 2 * table3InitialBelief := by
    have hgt : (0 : ℝ) <
        disagreementLevel
          (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 0 table3InitialBelief 1) :=
      by rw [hX₁]; linarith
    rw [normThresholdBelief_succ_of_gt hgt, hX₁, pow_two, Matrix.mul_assoc, pow_one]
  have hb₁ : normThresholdBudget completeWeightMatrix5 ringWeightMatrix5 600 100 0
      table3InitialBelief 2000 1 = 1400 := by
    have hgt : (0 : ℝ) <
        disagreementLevel
          (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 0 table3InitialBelief 0) :=
      by rw [normThresholdBelief_zero]; linarith
    rw [normThresholdBudget_succ_of_gt hgt, normThresholdBudget_zero]; norm_num
  have hb₂ : normThresholdBudget completeWeightMatrix5 ringWeightMatrix5 600 100 0
      table3InitialBelief 2000 2 = 800 := by
    have hgt : (0 : ℝ) <
        disagreementLevel
          (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 0 table3InitialBelief 1) :=
      by rw [hX₁]; linarith
    rw [normThresholdBudget_succ_of_gt hgt, hb₁]; norm_num
  have hrun := runAdaptiveConsensus_eq_consensus_of_first_hit
    completeWeightMatrix5 ringWeightMatrix5 (c₁ := 600) (c₂ := 100) (by norm_num) (by norm_num) 0
    (ε := 3 / 100) (X₀ := table3InitialBelief) (b₀ := 2000) (K := 2) (by rwa [hX₂])
    (fun j hj ↦ by
      interval_cases j
      · simpa using hD₀
      · rwa [hX₁])
    (fun j hj ↦ by
      interval_cases j
      · rw [normThresholdBelief_zero, ite_eq_left (by linarith), normThresholdBudget_zero]; norm_num
      · rw [hX₁, ite_eq_left (by linarith), hb₁]; norm_num)
  rw [hX₂, hb₂] at hrun
  exact ⟨fun j hj ↦ by interval_cases j <;> assumption, hD₂,
    ⟨hD₂, by norm_num⟩, hrun⟩

private noncomputable def benchmark5RingCentered6 : Matrix (Fin 5) (Fin 6) ℝ :=
  (1 / 62500 : ℝ) • Matrix.of ![
    ![-1071,   704,  592, -1388,  129, -574],
    ![ -601, -1376,  952, -1128,  404,  -89],
    ![  704, -1551,   -3,   697,  114,  521],
    ![ 1039,   414, -953,  1547, -326,  406],
    ![  -71,  1809, -588,   272, -321, -264]
  ]

private noncomputable def benchmark5RingCentered7 : Matrix (Fin 5) (Fin 6) ℝ :=
  (1 / 62500 : ℝ) • Matrix.of ![
    ![-777,   509,  428, -1004,   94, -415],
    ![-434,  -995,  689,  -815,  291,  -64],
    ![ 510, -1123,   -2,   502,   84,  376],
    ![ 750,   300, -690,  1122, -237,  295],
    ![ -49,  1309, -425,   195, -232, -192]
  ]

private lemma ringWeightMatrix5_pow_three :
    ringWeightMatrix5 ^ 3 = Matrix.rowCirculant ![9 / 25, 6 / 25, 2 / 25, 2 / 25, 6 / 25] := by
  have h2 :
      ringWeightMatrix5 ^ 2 = Matrix.rowCirculant ![11 / 25, 6 / 25, 1 / 25, 1 / 25, 6 / 25] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_five, ringWeightMatrix5_def,
        rowCirculant_apply] <;> norm_num
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five, ringWeightMatrix5_def, rowCirculant_apply] <;>
    norm_num

private lemma ringWeightMatrix5_pow_six :
    ringWeightMatrix5 ^ 6 =
      Matrix.rowCirculant ![161 / 625, 136 / 625, 96 / 625, 96 / 625, 136 / 625] := by
  rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add, ringWeightMatrix5_pow_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five, rowCirculant_apply] <;> norm_num

private lemma consensusProjMatrix_mul_pow_ringWeightMatrix5 (k : ℕ) :
    consensusProjMatrix (Fin 5) * ringWeightMatrix5 ^ k =
      ringWeightMatrix5 ^ k * consensusProjMatrix (Fin 5) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      consensusProjMatrix_mul_comm_of_mem_doublyStochastic ringWeightMatrix5_mem_doublyStochastic,
      ← Matrix.mul_assoc]

private lemma benchmark5_ringOnly_centered_step6 :
    consensusProjMatrix (Fin 5) * (ringWeightMatrix5 ^ 6 * table3InitialBelief) =
      benchmark5RingCentered6 := by
  rw [← Matrix.mul_assoc, consensusProjMatrix_mul_pow_ringWeightMatrix5 6, Matrix.mul_assoc,
    consensusProjMatrix_mul_table3InitialBelief, ringWeightMatrix5_pow_six]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [benchmark5Centered0, benchmark5RingCentered6, Matrix.mul_apply, Fin.sum_univ_five,
      rowCirculant_apply] <;> norm_num

private lemma benchmark5_ringOnly_centered_step7 :
    consensusProjMatrix (Fin 5) * (ringWeightMatrix5 ^ 7 * table3InitialBelief) =
      benchmark5RingCentered7 := by
  rw [pow_succ' ringWeightMatrix5 6, Matrix.mul_assoc, ← Matrix.mul_assoc (consensusProjMatrix _),
    consensusProjMatrix_mul_comm_of_mem_doublyStochastic ringWeightMatrix5_mem_doublyStochastic,
    Matrix.mul_assoc, benchmark5_ringOnly_centered_step6]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [benchmark5RingCentered6, benchmark5RingCentered7, Matrix.mul_apply,
      Fin.sum_univ_five, ringWeightMatrix5_def, rowCirculant_apply] <;> norm_num

/-- Exact ring-only (`C₅` throughout, `c₂ = 100`, `b₀ = 2000`) benchmark execution on
`table3InitialBelief`: `ε = 0.03` consensus is first reached at round `K = 7` with remaining budget
`1300` (`700` tokens spent), landing in `epsConsensusSafeSet` and matching `runAdaptiveConsensus` at
threshold `η = 1`. -/
theorem benchmark5_ringOnly_exact_run :
    (∀ j < 7, (3 / 100 : ℝ) < disagreementLevel (ringWeightMatrix5 ^ j * table3InitialBelief)) ∧
      disagreementLevel (ringWeightMatrix5 ^ 7 * table3InitialBelief) ≤ 3 / 100 ∧
      (ringWeightMatrix5 ^ 7 * table3InitialBelief, (1300 : ℝ)) ∈
        epsConsensusSafeSet (Fin 5) (Fin 6) (3 / 100) ∧
      runAdaptiveConsensus completeWeightMatrix5 ringWeightMatrix5 600 100 1 (3 / 100)
          table3InitialBelief 2000 =
        .consensus (ringWeightMatrix5 ^ 7 * table3InitialBelief) 1300 7 := by
  have hsq₆ : disagreementLevel (ringWeightMatrix5 ^ 6 * table3InitialBelief) ^ 2 =
      2123509 / 1953125000 := by
    rw [disagreementLevel_sq, benchmark5_ringOnly_centered_step6, Fintype.card_fin]
    simp only [benchmark5RingCentered6, Fin.sum_univ_five, Fin.sum_univ_six]
    norm_num
  have hsq₇ : disagreementLevel (ringWeightMatrix5 ^ 7 * table3InitialBelief) ^ 2 =
      5559371 / 9765625000 := by
    rw [disagreementLevel_sq, benchmark5_ringOnly_centered_step7, Fintype.card_fin]
    simp only [benchmark5RingCentered7, Fin.sum_univ_five, Fin.sum_univ_six]
    norm_num
  have hnn₆ := disagreementLevel_nonneg (ringWeightMatrix5 ^ 6 * table3InitialBelief)
  have hnn₇ := disagreementLevel_nonneg (ringWeightMatrix5 ^ 7 * table3InitialBelief)
  have hD₆_gt : (3 / 100 : ℝ) < disagreementLevel (ringWeightMatrix5 ^ 6 * table3InitialBelief) :=
    by nlinarith
  have hD₇_le : disagreementLevel (ringWeightMatrix5 ^ 7 * table3InitialBelief) ≤ 3 / 100 := by
    nlinarith
  have hanti_pow : Antitone (fun k ↦ disagreementLevel (ringWeightMatrix5 ^ k *
      table3InitialBelief)) :=
    antitone_nat_of_succ_le fun k ↦ by
      rw [pow_succ', Matrix.mul_assoc]
      exact disagreementLevel_mul_le_of_mem_doublyStochastic ringWeightMatrix5_mem_doublyStochastic
        _
  have hBefore : ∀ j < 7,
      (3 / 100 : ℝ) < disagreementLevel (ringWeightMatrix5 ^ j * table3InitialBelief) :=
    fun j hj ↦ hD₆_gt.trans_le (hanti_pow (Nat.le_of_lt_succ hj))
  obtain ⟨_, hD₀_lt⟩ := disagreementLevel_table3InitialBelief_bounds
  have hD₀_le1 : disagreementLevel table3InitialBelief ≤ 1 := by linarith
  have htraj : ∀ k,
      normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 1 table3InitialBelief k =
        ringWeightMatrix5 ^ k * table3InitialBelief := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hm_le :
          disagreementLevel
            (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 1 table3InitialBelief m) ≤
            1 := by
        simpa using
          (disagreementLevel_normThresholdBelief_antitone
            completeWeightMatrix5_mem_doublyStochastic ringWeightMatrix5_mem_doublyStochastic 1
            table3InitialBelief (Nat.zero_le m)).trans (by simpa using hD₀_le1)
      rw [normThresholdBelief_succ_of_le hm_le, ih, pow_succ', Matrix.mul_assoc]
  have hbud : ∀ k,
      normThresholdBudget completeWeightMatrix5 ringWeightMatrix5 600 100 1 table3InitialBelief
          2000 k = 2000 - (k : ℝ) * 100 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hm_le :
          disagreementLevel
            (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 1 table3InitialBelief m) ≤
            1 := by
        rw [htraj m]; exact (hanti_pow (Nat.zero_le m)).trans (by simpa using hD₀_le1)
      rw [normThresholdBudget_succ_of_le hm_le, ih]; push_cast; ring
  have hrun := runAdaptiveConsensus_eq_consensus_of_first_hit
    completeWeightMatrix5 ringWeightMatrix5 (c₁ := 600) (c₂ := 100) (by norm_num) (by norm_num) 1
    (ε := 3 / 100) (X₀ := table3InitialBelief) (b₀ := 2000) (K := 7) (by rwa [htraj 7])
    (fun j hj ↦ by rw [htraj j]; exact hBefore j hj)
    (fun j hj ↦ by
      have hj_le :
          disagreementLevel
            (normThresholdBelief completeWeightMatrix5 ringWeightMatrix5 1 table3InitialBelief j) ≤
            1 := by
        rw [htraj j]; exact (hanti_pow (Nat.zero_le j)).trans (by simpa using hD₀_le1)
      rw [ite_eq_right (not_lt.mpr hj_le), hbud j]
      have hj_r : (j : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ hj
      linarith)
  rw [htraj 7, hbud 7] at hrun
  norm_num at hrun
  exact ⟨hBefore, hD₇_le, ⟨hD₇_le, by norm_num⟩, hrun⟩

end BenchmarkExecutions

end Papers.arxiv_2608_25099
