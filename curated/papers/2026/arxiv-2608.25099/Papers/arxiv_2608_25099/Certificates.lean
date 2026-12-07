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

public import Papers.arxiv_2608_25099.ConsensusFramework

/-!
# Consensus Time Bounds, Topology Trade-Offs, and Budget Safety Certificates

This module formalizes Section IV (*Consensus and Budget Certificates*) of James Flagg and
Esteban A. Hernandez-Vargas, *A Control-Theoretic Approach for Resource-Aware Consensus in
Multi-Agent AI* (`arXiv:2608.25099v1`), establishing phase round counts, resource-aware consensus
guarantees, adaptive-versus-fixed topology trade-offs, consensus-budget safety certificates, an
all-regime clamped certificate, and five concrete counterexamples documenting statement
discrepancies in `arXiv:2608.25099v1`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2608_25099`:

* **Round counts & power bounds**: `highPhaseSteps`, `lowPhaseSteps`, `totalConsensusSteps`,
  `adaptiveCostBound`, `completeRounds`, `ringRounds`, positivity (`*_pos`), `Int.ceil` casts
  (`natCast_int_*`), and contraction bounds (`pow_*_mul_le`, `lt_pow_of_lt_highPhaseSteps`).
* **Resource-aware consensus**: `disagreementLevel_normThresholdBelief_le_highPhase`,
  `disagreementLevel_normThresholdBelief_highPhaseSteps_le`,
  `normThresholdSignal_eq_one_of_ge_highPhaseSteps`,
  `disagreementLevel_normThresholdBelief_le_lowPhase`,
  `disagreementLevel_normThresholdBelief_totalConsensusSteps_le`,
  `normThresholdBudget_totalConsensusSteps`, `normThresholdBudget_sub_le_adaptiveCostBound`,
  `normThresholdBudget_sub_eq_adaptiveCostBound_of_forall_gt`, `resource_aware_consensus`.
* **Topology trade-off**: continuous unrounded surrogates (`unroundedHighSteps`,
  `unroundedLowSteps`, `unroundedTotalSteps`, `unroundedCompleteRounds`, `unroundedRingRounds`,
  `unroundedAdaptiveCost`) with continuous bounds, unconditional discrete bounds
  (`completeRounds_le_totalConsensusSteps`, `totalConsensusSteps_le_ringRounds_succ`,
  `ringRounds_mul_lt_adaptiveCostBound_add`, `adaptiveCostBound_lt_completeRounds_mul_add`),
  slack-conditioned sharp bounds (`*_of_slack`), and
  `disagreementLevel_pow_{complete,ring}Rounds_mul_le`.
* **Certificates & discrepancy witnesses**: `certBudgetBound`,
  `certBudgetBound_eq_adaptiveCostBound`, `consensusBudgetCertRegion`,
  `mem_consensusBudgetCertRegion`, `consensus_budget_certificate`, all-regime clamped
  certificates (`clampedCertBudgetBound`, `clampedCertRegion`, `mem_clampedCertRegion`,
  `exists_mem_epsConsensusSafeSet_of_mem_clampedCertRegion`), and `errata_*` witnesses.

## Source correspondence

Corresponds to `arXiv:2608.25099v1` (`main.tex`, Section IV):
* `\label{eq:Ks}`, `\label{thm:rac}`: `highPhaseSteps`, `lowPhaseSteps`, `totalConsensusSteps`,
  `adaptiveCostBound`, `disagreementLevel_normThresholdBelief_le_highPhase`,
  `disagreementLevel_normThresholdBelief_le_lowPhase`,
  `disagreementLevel_normThresholdBelief_totalConsensusSteps_le`,
  `normThresholdBudget_sub_le_adaptiveCostBound`, `resource_aware_consensus`.
* `\label{cor:tradeoff}`: `completeRounds`, `ringRounds`,
  `unroundedCompleteRounds_lt_unroundedTotalSteps`, `unroundedTotalSteps_lt_unroundedRingRounds`,
  `unroundedRingRounds_mul_le_unroundedAdaptiveCost`,
  `unroundedAdaptiveCost_le_unroundedCompleteRounds_mul`, `completeRounds_le_totalConsensusSteps`,
  `totalConsensusSteps_le_ringRounds_succ`, `ringRounds_mul_lt_adaptiveCostBound_add`,
  `adaptiveCostBound_lt_completeRounds_mul_add`, `totalConsensusSteps_le_ringRounds_of_slack`,
  `ringRounds_mul_le_adaptiveCostBound_of_slack`,
  `adaptiveCostBound_le_completeRounds_mul_of_slack`.
* `\label{def:cert}`, `\label{thm:cert}`: `certBudgetBound`, `consensusBudgetCertRegion`,
  `consensus_budget_certificate`, `clampedCertBudgetBound`, `clampedCertRegion`,
  `exists_mem_epsConsensusSafeSet_of_mem_clampedCertRegion`.

## Formalization Notes

Five statement discrepancies in Section IV of `arXiv:2608.25099v1` are documented via concrete
symmetric row-circulant doubly stochastic witnesses alongside their sharp repaired forms:
1. Early switching before `K₁` when `X₀` lies in a faster eigenspace of `W₁` turns `B* = K₁ c₁ +
   K₂ c₂` (`\label{thm:rac}`(4)) into an upper bound `b₀ - b_{K*} ≤ B*` under `c₂ ≤ c₁`
   (`errata_early_switch_cost_strict_lt`).
2. Without `c₂ ≤ c₁`, early switching into a costlier Mode 2 (`0 < c₁ < c₂`) can exhaust the
   certified budget `B*(D(X₀))` so that `b_{K*} < 0` in `\label{thm:cert}`
   (`errata_inverted_cost_budget_fail`).
3. Using the unclamped integer ceiling in `B*(D)` when `ε < D(X₀) < η` makes
   the first term negative and can admit `(X₀, 50) ∈ Ω_cert` (`b₀ = 50 > 0`) even though the
   trajectory never enters `Ω_ε` (`errata_subthreshold_cert_vacuous`); `clampedCertRegion`
   certifies all initial disagreement regimes.
4. Subadditivity rounding of `⌈·⌉` in `\label{cor:tradeoff}` allows `K* = K_ring + 1 > K_ring` and
   `B* > K_cmpl c₁` (`errata_tradeoff_ring_and_cmpl_ceiling`).
5. Ceiling rounding of `K_ring` in `\label{cor:tradeoff}` allows `B* < K_ring c₂` even when
   `log λ₁ / log λ₂ < c₁ / c₂` (`errata_tradeoff_ring_cost_ceiling`).
-/

@[expose] public section

namespace Papers.arxiv_2608_25099

open Matrix
open scoped BigOperators

/-! ### 1. Round Counts, Cost Bounds, and Logarithmic Ceiling Lemmas -/

section RoundCounts

/-- High-disagreement phase round bound `K₁ = ⌈log(η / D(X₀)) / log λ₁⌉₊`. -/
noncomputable def highPhaseSteps {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    (W₁ : Matrix n n ℝ) (η : ℝ) (X₀ : Matrix n d ℝ) : ℕ :=
  ⌈Real.log (η / disagreementLevel X₀) / Real.log (consensusContractionRate W₁)⌉₊

theorem highPhaseSteps_def {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    (W₁ : Matrix n n ℝ) (η : ℝ) (X₀ : Matrix n d ℝ) :
    highPhaseSteps W₁ η X₀ =
      ⌈Real.log (η / disagreementLevel X₀) / Real.log (consensusContractionRate W₁)⌉₊ := rfl

/-- Low-disagreement phase round bound `K₂ = ⌈log(ε / η) / log λ₂⌉₊`. -/
noncomputable def lowPhaseSteps {n : Type*} [Fintype n] (W₂ : Matrix n n ℝ) (η ε : ℝ) : ℕ :=
  ⌈Real.log (ε / η) / Real.log (consensusContractionRate W₂)⌉₊

theorem lowPhaseSteps_def {n : Type*} [Fintype n] (W₂ : Matrix n n ℝ) (η ε : ℝ) :
    lowPhaseSteps W₂ η ε = ⌈Real.log (ε / η) / Real.log (consensusContractionRate W₂)⌉₊ := rfl

/-- Total certified consensus round bound `K* = K₁ + K₂`. -/
noncomputable def totalConsensusSteps {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    (W₁ W₂ : Matrix n n ℝ) (η ε : ℝ) (X₀ : Matrix n d ℝ) : ℕ :=
  highPhaseSteps W₁ η X₀ + lowPhaseSteps W₂ η ε

theorem totalConsensusSteps_def {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    (W₁ W₂ : Matrix n n ℝ) (η ε : ℝ) (X₀ : Matrix n d ℝ) :
    totalConsensusSteps W₁ W₂ η ε X₀ = highPhaseSteps W₁ η X₀ + lowPhaseSteps W₂ η ε := rfl

/-- Certified adaptive token expenditure bound `B* = K₁ c₁ + K₂ c₂`. -/
noncomputable def adaptiveCostBound {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η ε : ℝ) (X₀ : Matrix n d ℝ) : ℝ :=
  (highPhaseSteps W₁ η X₀ : ℝ) * c₁ + (lowPhaseSteps W₂ η ε : ℝ) * c₂

theorem adaptiveCostBound_def {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η ε : ℝ) (X₀ : Matrix n d ℝ) :
    adaptiveCostBound W₁ W₂ c₁ c₂ η ε X₀ =
      (highPhaseSteps W₁ η X₀ : ℝ) * c₁ + (lowPhaseSteps W₂ η ε : ℝ) * c₂ := rfl

/-- Single-topology round bound `K_cmpl = ⌈log(ε / D(X₀)) / log λ₁⌉₊` under Mode 1 alone. -/
noncomputable def completeRounds {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    (W₁ : Matrix n n ℝ) (ε : ℝ) (X₀ : Matrix n d ℝ) : ℕ :=
  ⌈Real.log (ε / disagreementLevel X₀) / Real.log (consensusContractionRate W₁)⌉₊

theorem completeRounds_def {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    (W₁ : Matrix n n ℝ) (ε : ℝ) (X₀ : Matrix n d ℝ) :
    completeRounds W₁ ε X₀ =
      ⌈Real.log (ε / disagreementLevel X₀) / Real.log (consensusContractionRate W₁)⌉₊ := rfl

/-- Single-topology round bound `K_ring = ⌈log(ε / D(X₀)) / log λ₂⌉₊` under Mode 2 alone. -/
noncomputable def ringRounds {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    (W₂ : Matrix n n ℝ) (ε : ℝ) (X₀ : Matrix n d ℝ) : ℕ :=
  ⌈Real.log (ε / disagreementLevel X₀) / Real.log (consensusContractionRate W₂)⌉₊

theorem ringRounds_def {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    (W₂ : Matrix n n ℝ) (ε : ℝ) (X₀ : Matrix n d ℝ) :
    ringRounds W₂ ε X₀ =
      ⌈Real.log (ε / disagreementLevel X₀) / Real.log (consensusContractionRate W₂)⌉₊ := rfl

private lemma log_div_log_pos {a b r : ℝ} (ha : 0 < a) (hab : a < b) (hr_pos : 0 < r)
    (hr_lt : r < 1) : 0 < Real.log (a / b) / Real.log r :=
  div_pos_of_neg_of_neg
    (Real.log_neg (div_pos ha (ha.trans hab)) ((div_lt_one (ha.trans hab)).mpr hab))
    (Real.log_neg hr_pos hr_lt)

private lemma natCast_int_ceil_log_div {a b r : ℝ} (ha : 0 < a) (hab : a < b) (hr_pos : 0 < r)
    (hr_lt : r < 1) :
    ((⌈Real.log (a / b) / Real.log r⌉₊ : ℕ) : ℤ) = ⌈Real.log (a / b) / Real.log r⌉ :=
  Int.natCast_ceil_eq_ceil (log_div_log_pos ha hab hr_pos hr_lt).le

private lemma pow_ceil_log_div_mul_le {a b r : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hr_pos : 0 < r)
    (hr_lt : r < 1) : r ^ ⌈Real.log (a / b) / Real.log r⌉₊ * b ≤ a := by
  rcases le_or_gt b a with hba | hab
  · exact (mul_le_of_le_one_left hb (pow_le_one₀ hr_pos.le hr_lt.le)).trans hba
  · have hb_pos : 0 < b := ha.trans hab
    have hlogr : Real.log r < 0 := Real.log_neg hr_pos hr_lt
    set K := ⌈Real.log (a / b) / Real.log r⌉₊
    have hlog_le : Real.log (r ^ K) ≤ Real.log (a / b) := by
      rw [Real.log_pow]; exact (div_le_iff_of_neg hlogr).mp (Nat.le_ceil _)
    exact (le_div_iff₀ hb_pos).mp
      ((Real.log_le_log_iff (pow_pos hr_pos K) (div_pos ha hb_pos)).mp hlog_le)

private lemma lt_pow_of_lt_ceil_log_div {a b r : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hr_pos : 0 < r)
    (hr_lt : r < 1) {k : ℕ} (hk : k < ⌈Real.log (a / b) / Real.log r⌉₊) : a < r ^ k * b := by
  have hlogr : Real.log r < 0 := Real.log_neg hr_pos hr_lt
  have hk_lt : (k : ℝ) < Real.log (a / b) / Real.log r := Nat.lt_ceil.mp hk
  have hdiv_pos : 0 < Real.log (a / b) / Real.log r := (Nat.cast_nonneg k).trans_lt hk_lt
  have hlog_ab_neg : Real.log (a / b) < 0 :=
    (div_pos_iff.mp hdiv_pos).resolve_left (fun h ↦ absurd h.2 (not_lt_of_gt hlogr)) |>.1
  have hb_ne : b ≠ 0 := by intro hb0; simp [hb0] at hlog_ab_neg
  have hb_pos : 0 < b := hb.lt_of_ne' hb_ne
  have hlog_lt : Real.log (a / b) < Real.log (r ^ k) := by
    rw [Real.log_pow]; exact (lt_div_iff_of_neg hlogr).mp hk_lt
  exact (div_lt_iff₀ hb_pos).mp
    ((Real.log_lt_log_iff (div_pos ha hb_pos) (pow_pos hr_pos k)).mp hlog_lt)

/-- When `0 < η < D(X₀)` and `0 < λ₁ < 1`, the high-disagreement phase count `K₁` is strictly
positive. -/
theorem highPhaseSteps_pos {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    {W₁ : Matrix n n ℝ} {η : ℝ} {X₀ : Matrix n d ℝ} (hη : 0 < η)
    (hD₀ : η < disagreementLevel X₀) (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate₁_lt : consensusContractionRate W₁ < 1) : 0 < highPhaseSteps W₁ η X₀ :=
  Nat.ceil_pos.mpr (log_div_log_pos hη hD₀ hrate₁_pos hrate₁_lt)

/-- When `0 < ε < η` and `0 < λ₂ < 1`, the low-disagreement phase count `K₂` is strictly
positive. -/
theorem lowPhaseSteps_pos {n : Type*} [Fintype n] {W₂ : Matrix n n ℝ} {η ε : ℝ} (hε : 0 < ε)
    (hη : ε < η) (hrate₂_pos : 0 < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) : 0 < lowPhaseSteps W₂ η ε :=
  Nat.ceil_pos.mpr (log_div_log_pos hε hη hrate₂_pos hrate₂_lt)

/-- When `0 < η < D(X₀)` and `0 < λ₁ < 1`, the total round count `K* = K₁ + K₂` is strictly
positive. -/
theorem totalConsensusSteps_pos {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    {W₁ : Matrix n n ℝ} (W₂ : Matrix n n ℝ) {η : ℝ} (ε : ℝ) {X₀ : Matrix n d ℝ} (hη : 0 < η)
    (hD₀ : η < disagreementLevel X₀) (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate₁_lt : consensusContractionRate W₁ < 1) : 0 < totalConsensusSteps W₁ W₂ η ε X₀ :=
  Nat.add_pos_left (highPhaseSteps_pos hη hD₀ hrate₁_pos hrate₁_lt) _

/-- Compatibility of `highPhaseSteps` (`Nat.ceil`) with `Int.ceil` when `0 < η < D(X₀)` and
`0 < λ₁ < 1`. -/
theorem natCast_int_highPhaseSteps {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    {W₁ : Matrix n n ℝ} {η : ℝ} {X₀ : Matrix n d ℝ} (hη : 0 < η)
    (hD₀ : η < disagreementLevel X₀) (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate₁_lt : consensusContractionRate W₁ < 1) :
    ((highPhaseSteps W₁ η X₀ : ℕ) : ℤ) =
      ⌈Real.log (η / disagreementLevel X₀) / Real.log (consensusContractionRate W₁)⌉ :=
  natCast_int_ceil_log_div hη hD₀ hrate₁_pos hrate₁_lt

/-- Compatibility of `lowPhaseSteps` (`Nat.ceil`) with `Int.ceil` when `0 < ε < η` and
`0 < λ₂ < 1`. -/
theorem natCast_int_lowPhaseSteps {n : Type*} [Fintype n] {W₂ : Matrix n n ℝ} {η ε : ℝ}
    (hε : 0 < ε) (hη : ε < η) (hrate₂_pos : 0 < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) :
    ((lowPhaseSteps W₂ η ε : ℕ) : ℤ) =
      ⌈Real.log (ε / η) / Real.log (consensusContractionRate W₂)⌉ :=
  natCast_int_ceil_log_div hε hη hrate₂_pos hrate₂_lt

/-- Compatibility of `completeRounds` (`Nat.ceil`) with `Int.ceil` when `0 < ε < D(X₀)` and
`0 < λ₁ < 1`. -/
theorem natCast_int_completeRounds {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    {W₁ : Matrix n n ℝ} {ε : ℝ} {X₀ : Matrix n d ℝ} (hε : 0 < ε)
    (hD₀ : ε < disagreementLevel X₀) (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate₁_lt : consensusContractionRate W₁ < 1) :
    ((completeRounds W₁ ε X₀ : ℕ) : ℤ) =
      ⌈Real.log (ε / disagreementLevel X₀) / Real.log (consensusContractionRate W₁)⌉ :=
  natCast_int_ceil_log_div hε hD₀ hrate₁_pos hrate₁_lt

/-- Compatibility of `ringRounds` (`Nat.ceil`) with `Int.ceil` when `0 < ε < D(X₀)` and
`0 < λ₂ < 1`. -/
theorem natCast_int_ringRounds {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    {W₂ : Matrix n n ℝ} {ε : ℝ} {X₀ : Matrix n d ℝ} (hε : 0 < ε)
    (hD₀ : ε < disagreementLevel X₀) (hrate₂_pos : 0 < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) :
    ((ringRounds W₂ ε X₀ : ℕ) : ℤ) =
      ⌈Real.log (ε / disagreementLevel X₀) / Real.log (consensusContractionRate W₂)⌉ :=
  natCast_int_ceil_log_div hε hD₀ hrate₂_pos hrate₂_lt

/-- Fundamental contraction-power bound `λ₁^{K₁} D(X₀) ≤ η` at the end of the high-disagreement
phase. -/
theorem pow_highPhaseSteps_mul_le {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    {W₁ : Matrix n n ℝ} {η : ℝ} (hη : 0 < η) (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate₁_lt : consensusContractionRate W₁ < 1) (X₀ : Matrix n d ℝ) :
    consensusContractionRate W₁ ^ highPhaseSteps W₁ η X₀ * disagreementLevel X₀ ≤ η :=
  pow_ceil_log_div_mul_le hη (disagreementLevel_nonneg X₀) hrate₁_pos hrate₁_lt

/-- Minimality of `highPhaseSteps`: for every `k < K₁`, `η < λ₁^k D(X₀)`. -/
theorem lt_pow_of_lt_highPhaseSteps {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    {W₁ : Matrix n n ℝ} {η : ℝ} (hη : 0 < η) (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate₁_lt : consensusContractionRate W₁ < 1) {X₀ : Matrix n d ℝ} {k : ℕ}
    (hk : k < highPhaseSteps W₁ η X₀) :
    η < consensusContractionRate W₁ ^ k * disagreementLevel X₀ :=
  lt_pow_of_lt_ceil_log_div hη (disagreementLevel_nonneg X₀) hrate₁_pos hrate₁_lt hk

/-- Fundamental contraction-power bound `λ₂^{K₂} η ≤ ε` across the low-disagreement phase. -/
theorem pow_lowPhaseSteps_mul_le {n : Type*} [Fintype n] {W₂ : Matrix n n ℝ} {η ε : ℝ}
    (hε : 0 < ε) (hη : ε < η) (hrate₂_pos : 0 < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) :
    consensusContractionRate W₂ ^ lowPhaseSteps W₂ η ε * η ≤ ε :=
  pow_ceil_log_div_mul_le hε (hε.trans hη).le hrate₂_pos hrate₂_lt

/-- Contraction-power bound `λ₁^{K_cmpl} D(X₀) ≤ ε` for Mode-1-only execution. -/
theorem pow_completeRounds_mul_le {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    {W₁ : Matrix n n ℝ} {ε : ℝ} (hε : 0 < ε) (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate₁_lt : consensusContractionRate W₁ < 1) (X₀ : Matrix n d ℝ) :
    consensusContractionRate W₁ ^ completeRounds W₁ ε X₀ * disagreementLevel X₀ ≤ ε :=
  pow_ceil_log_div_mul_le hε (disagreementLevel_nonneg X₀) hrate₁_pos hrate₁_lt

/-- Contraction-power bound `λ₂^{K_ring} D(X₀) ≤ ε` for Mode-2-only execution. -/
theorem pow_ringRounds_mul_le {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    {W₂ : Matrix n n ℝ} {ε : ℝ} (hε : 0 < ε) (hrate₂_pos : 0 < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) (X₀ : Matrix n d ℝ) :
    consensusContractionRate W₂ ^ ringRounds W₂ ε X₀ * disagreementLevel X₀ ≤ ε :=
  pow_ceil_log_div_mul_le hε (disagreementLevel_nonneg X₀) hrate₂_pos hrate₂_lt

end RoundCounts

/-! ### 2. Resource-Aware Consensus Guarantees -/

section ResourceAwareConsensus

variable {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]

private lemma disagreementLevel_normThresholdBelief_le_of_forall_gt {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ n) {η : ℝ} {X₀ : Matrix n d ℝ} {k : ℕ}
    (hall : ∀ j < k, η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ j)) :
    disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k) ≤
      consensusContractionRate W₁ ^ k * disagreementLevel X₀ := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep := disagreementLevel_normThresholdBelief_succ_le_of_gt (W₂ := W₂) hW₁
      (hall m (Nat.lt_succ_self m))
    have hprev := ih fun j hj ↦ hall j (Nat.lt_succ_of_lt hj)
    calc disagreementLevel (normThresholdBelief W₁ W₂ η X₀ (m + 1))
        ≤ consensusContractionRate W₁ *
            disagreementLevel (normThresholdBelief W₁ W₂ η X₀ m) := hstep
      _ ≤ consensusContractionRate W₁ *
            (consensusContractionRate W₁ ^ m * disagreementLevel X₀) :=
          mul_le_mul_of_nonneg_left hprev (consensusContractionRate_nonneg W₁)
      _ = consensusContractionRate W₁ ^ (m + 1) * disagreementLevel X₀ := by
          rw [pow_succ', mul_assoc]

private lemma disagreementLevel_normThresholdBelief_add_le_of_le {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ n) (hW₂ : W₂ ∈ doublyStochastic ℝ n) {η : ℝ}
    {X₀ : Matrix n d ℝ} {k₀ : ℕ}
    (hk₀ : disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k₀) ≤ η) (m : ℕ) :
    disagreementLevel (normThresholdBelief W₁ W₂ η X₀ (k₀ + m)) ≤
      consensusContractionRate W₂ ^ m * disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k₀) := by
  induction m with
  | zero => simp
  | succ j ih =>
    have hj_le : disagreementLevel (normThresholdBelief W₁ W₂ η X₀ (k₀ + j)) ≤ η :=
      (disagreementLevel_normThresholdBelief_antitone hW₁ hW₂ η X₀ (Nat.le_add_right k₀ j)).trans
        hk₀
    have hstep := disagreementLevel_normThresholdBelief_succ_le_of_le (W₁ := W₁) hW₂ hj_le
    calc disagreementLevel (normThresholdBelief W₁ W₂ η X₀ (k₀ + (j + 1)))
        = disagreementLevel (normThresholdBelief W₁ W₂ η X₀ (k₀ + j + 1)) := by rw [Nat.add_assoc]
      _ ≤ consensusContractionRate W₂ *
            disagreementLevel (normThresholdBelief W₁ W₂ η X₀ (k₀ + j)) := hstep
      _ ≤ consensusContractionRate W₂ *
            (consensusContractionRate W₂ ^ j *
              disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k₀)) :=
          mul_le_mul_of_nonneg_left ih (consensusContractionRate_nonneg W₂)
      _ = consensusContractionRate W₂ ^ (j + 1) *
            disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k₀) := by rw [pow_succ', mul_assoc]

/-- High-disagreement phase contraction guarantee: for every `k < highPhaseSteps W₁ η X₀`,
`D(X_k) ≤ λ₁^k D(X₀)`. -/
theorem disagreementLevel_normThresholdBelief_le_highPhase {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ n) (hW₂ : W₂ ∈ doublyStochastic ℝ n)
    (hrate₁_pos : 0 < consensusContractionRate W₁) (hrate₁_lt : consensusContractionRate W₁ < 1)
    {η : ℝ} (hη : 0 < η) {X₀ : Matrix n d ℝ} {k : ℕ} (hk : k < highPhaseSteps W₁ η X₀) :
    disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k) ≤
      consensusContractionRate W₁ ^ k * disagreementLevel X₀ := by
  by_cases hall : ∀ j < k, η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ j)
  · exact disagreementLevel_normThresholdBelief_le_of_forall_gt hW₁ hall
  · push Not at hall
    obtain ⟨j, hjk, hj_le⟩ := hall
    exact ((disagreementLevel_normThresholdBelief_antitone hW₁ hW₂ η X₀ hjk.le).trans hj_le).trans
      (lt_pow_of_lt_highPhaseSteps hη hrate₁_pos hrate₁_lt hk).le

/-- Threshold crossing at round `K₁`: `D(X_{K₁}) ≤ η`. -/
theorem disagreementLevel_normThresholdBelief_highPhaseSteps_le {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ n) (hW₂ : W₂ ∈ doublyStochastic ℝ n)
    (hrate₁_pos : 0 < consensusContractionRate W₁) (hrate₁_lt : consensusContractionRate W₁ < 1)
    {η : ℝ} (hη : 0 < η) (X₀ : Matrix n d ℝ) :
    disagreementLevel (normThresholdBelief W₁ W₂ η X₀ (highPhaseSteps W₁ η X₀)) ≤ η := by
  by_cases hall :
      ∀ j < highPhaseSteps W₁ η X₀, η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ j)
  · exact (disagreementLevel_normThresholdBelief_le_of_forall_gt hW₁ hall).trans
      (pow_highPhaseSteps_mul_le hη hrate₁_pos hrate₁_lt X₀)
  · push Not at hall
    obtain ⟨j, hjK, hj_le⟩ := hall
    exact (disagreementLevel_normThresholdBelief_antitone hW₁ hW₂ η X₀ hjK.le).trans hj_le

/-- Mode 2 (`σ_k = 1` in `Fin 2`) remains active for every round `k ≥ highPhaseSteps W₁ η X₀`. -/
theorem normThresholdSignal_eq_one_of_ge_highPhaseSteps {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ n) (hW₂ : W₂ ∈ doublyStochastic ℝ n)
    (hrate₁_pos : 0 < consensusContractionRate W₁) (hrate₁_lt : consensusContractionRate W₁ < 1)
    {η : ℝ} (hη : 0 < η) {X₀ : Matrix n d ℝ} {k : ℕ} (hk : highPhaseSteps W₁ η X₀ ≤ k) :
    normThresholdSignal W₁ W₂ η X₀ k = 1 :=
  normThresholdSignal_of_le
    ((disagreementLevel_normThresholdBelief_antitone hW₁ hW₂ η X₀ hk).trans
      (disagreementLevel_normThresholdBelief_highPhaseSteps_le hW₁ hW₂ hrate₁_pos hrate₁_lt hη X₀))

/-- Low-disagreement phase contraction guarantee: for every `k ≥ highPhaseSteps W₁ η X₀`,
`D(X_k) ≤ λ₂^{k - K₁} η`. -/
theorem disagreementLevel_normThresholdBelief_le_lowPhase {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ n) (hW₂ : W₂ ∈ doublyStochastic ℝ n)
    (hrate₁_pos : 0 < consensusContractionRate W₁) (hrate₁_lt : consensusContractionRate W₁ < 1)
    {η : ℝ} (hη : 0 < η) {X₀ : Matrix n d ℝ} {k : ℕ} (hk : highPhaseSteps W₁ η X₀ ≤ k) :
    disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k) ≤
      consensusContractionRate W₂ ^ (k - highPhaseSteps W₁ η X₀) * η := by
  set K₁ := highPhaseSteps W₁ η X₀
  have hK₁_le := disagreementLevel_normThresholdBelief_highPhaseSteps_le
    (W₂ := W₂) hW₁ hW₂ hrate₁_pos hrate₁_lt hη X₀
  have hadd := disagreementLevel_normThresholdBelief_add_le_of_le hW₁ hW₂ hK₁_le (k - K₁)
  rw [Nat.add_sub_of_le hk] at hadd
  exact hadd.trans
    (mul_le_mul_of_nonneg_left hK₁_le (pow_nonneg (consensusContractionRate_nonneg W₂) (k - K₁)))

/-- Finite-time `ε`-consensus guarantee at `K* = K₁ + K₂`: `D(X_{K*}) ≤ ε`. -/
theorem disagreementLevel_normThresholdBelief_totalConsensusSteps_le {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ n) (hW₂ : W₂ ∈ doublyStochastic ℝ n)
    (hrate₁_pos : 0 < consensusContractionRate W₁) (hrate₁_lt : consensusContractionRate W₁ < 1)
    (hrate₂_pos : 0 < consensusContractionRate W₂) (hrate₂_lt : consensusContractionRate W₂ < 1)
    {ε η : ℝ} (hε : 0 < ε) (hη : ε < η) (X₀ : Matrix n d ℝ) :
    disagreementLevel (normThresholdBelief W₁ W₂ η X₀ (totalConsensusSteps W₁ W₂ η ε X₀)) ≤ ε := by
  have hle : highPhaseSteps W₁ η X₀ ≤ totalConsensusSteps W₁ W₂ η ε X₀ := Nat.le_add_right _ _
  have hlow := disagreementLevel_normThresholdBelief_le_lowPhase hW₁ hW₂ hrate₁_pos hrate₁_lt
    (hε.trans hη) hle
  rw [totalConsensusSteps_def, Nat.add_sub_cancel_left] at hlow
  exact hlow.trans (pow_lowPhaseSteps_mul_le hε hη hrate₂_pos hrate₂_lt)

private lemma sub_normThresholdBudget_totalConsensusSteps_eq {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ n) (hW₂ : W₂ ∈ doublyStochastic ℝ n)
    (hrate₁_pos : 0 < consensusContractionRate W₁) (hrate₁_lt : consensusContractionRate W₁ < 1)
    {η : ℝ} (hη : 0 < η) (c₁ c₂ ε : ℝ) (X₀ : Matrix n d ℝ) (b₀ : ℝ) :
    b₀ - normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ (totalConsensusSteps W₁ W₂ η ε X₀) =
      (∑ j ∈ Finset.range (highPhaseSteps W₁ η X₀),
          if η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ j) then c₁ else c₂) +
        (lowPhaseSteps W₂ η ε : ℝ) * c₂ := by
  rw [normThresholdBudget_eq_sub_sum_ite, sub_sub_cancel, totalConsensusSteps_def,
    Finset.sum_range_add]
  congr 1
  have hsecond :
      (∑ j ∈ Finset.range (lowPhaseSteps W₂ η ε),
          if η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ (highPhaseSteps W₁ η X₀ + j))
          then c₁ else c₂) = ∑ _j ∈ Finset.range (lowPhaseSteps W₂ η ε), c₂ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_le :
        disagreementLevel (normThresholdBelief W₁ W₂ η X₀ (highPhaseSteps W₁ η X₀ + j)) ≤ η :=
      (disagreementLevel_normThresholdBelief_antitone hW₁ hW₂ η X₀ (Nat.le_add_right _ _)).trans
        (disagreementLevel_normThresholdBelief_highPhaseSteps_le hW₁ hW₂ hrate₁_pos hrate₁_lt hη
          X₀)
    simp [not_lt.mpr hj_le]
  rw [hsecond, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Unconditional cumulative token expenditure bound across `K*` rounds for arbitrary per-round
costs `c₁, c₂ : ℝ`: total expenditure is at most `K₁ * max c₁ c₂ + K₂ * c₂`. -/
theorem normThresholdBudget_totalConsensusSteps {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ n) (hW₂ : W₂ ∈ doublyStochastic ℝ n)
    (hrate₁_pos : 0 < consensusContractionRate W₁) (hrate₁_lt : consensusContractionRate W₁ < 1)
    {η : ℝ} (hη : 0 < η) (c₁ c₂ ε : ℝ) (X₀ : Matrix n d ℝ) (b₀ : ℝ) :
    b₀ - normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ (totalConsensusSteps W₁ W₂ η ε X₀) ≤
      (highPhaseSteps W₁ η X₀ : ℝ) * max c₁ c₂ + (lowPhaseSteps W₂ η ε : ℝ) * c₂ := by
  rw [sub_normThresholdBudget_totalConsensusSteps_eq hW₁ hW₂ hrate₁_pos hrate₁_lt hη c₁ c₂ ε X₀ b₀]
  gcongr
  calc (∑ j ∈ Finset.range (highPhaseSteps W₁ η X₀),
          if η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ j) then c₁ else c₂)
      ≤ ∑ _j ∈ Finset.range (highPhaseSteps W₁ η X₀), max c₁ c₂ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
    _ = (highPhaseSteps W₁ η X₀ : ℝ) * max c₁ c₂ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Under the dense-versus-sparse cost ordering `c₂ ≤ c₁`, cumulative token expenditure over `K*`
rounds is bounded above by `adaptiveCostBound W₁ W₂ c₁ c₂ η ε X₀`. -/
theorem normThresholdBudget_sub_le_adaptiveCostBound {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ n) (hW₂ : W₂ ∈ doublyStochastic ℝ n)
    (hrate₁_pos : 0 < consensusContractionRate W₁) (hrate₁_lt : consensusContractionRate W₁ < 1)
    {η : ℝ} (hη : 0 < η) {c₁ c₂ : ℝ} (hc : c₂ ≤ c₁) (ε : ℝ) (X₀ : Matrix n d ℝ) (b₀ : ℝ) :
    b₀ - normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ (totalConsensusSteps W₁ W₂ η ε X₀) ≤
      adaptiveCostBound W₁ W₂ c₁ c₂ η ε X₀ := by
  have h := normThresholdBudget_totalConsensusSteps hW₁ hW₂ hrate₁_pos hrate₁_lt hη c₁ c₂ ε X₀ b₀
  rwa [max_eq_left hc, ← adaptiveCostBound_def] at h

/-- Exact cumulative expenditure identity `b₀ - b_{K*} = B*` when Mode 1 remains active on every
round `k < K₁`. -/
theorem normThresholdBudget_sub_eq_adaptiveCostBound_of_forall_gt {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ n) (hW₂ : W₂ ∈ doublyStochastic ℝ n)
    (hrate₁_pos : 0 < consensusContractionRate W₁) (hrate₁_lt : consensusContractionRate W₁ < 1)
    {η : ℝ} (hη : 0 < η) (c₁ c₂ ε : ℝ) {X₀ : Matrix n d ℝ} (b₀ : ℝ)
    (hall : ∀ k < highPhaseSteps W₁ η X₀,
      η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k)) :
    b₀ - normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ (totalConsensusSteps W₁ W₂ η ε X₀) =
      adaptiveCostBound W₁ W₂ c₁ c₂ η ε X₀ := by
  rw [sub_normThresholdBudget_totalConsensusSteps_eq hW₁ hW₂ hrate₁_pos hrate₁_lt hη c₁ c₂ ε X₀
    b₀, adaptiveCostBound_def]
  congr 1
  have hfirst :
      (∑ j ∈ Finset.range (highPhaseSteps W₁ η X₀),
          if η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ j) then c₁ else c₂) =
        ∑ _j ∈ Finset.range (highPhaseSteps W₁ η X₀), c₁ :=
    Finset.sum_congr rfl fun j hj ↦ by simp [hall j (Finset.mem_range.mp hj)]
  rw [hfirst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Resource-aware consensus theorem combining positivity of `K₁`, high-disagreement contraction
on `[0, K₁)`, low-disagreement contraction for `k ≥ K₁`, `ε`-consensus at `K* = K₁ + K₂`, and the
certified token expenditure upper bound `B* = K₁ c₁ + K₂ c₂` under `c₂ ≤ c₁`. -/
theorem resource_aware_consensus {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ n) (hW₂ : W₂ ∈ doublyStochastic ℝ n)
    (hrate₁_pos : 0 < consensusContractionRate W₁) (hrate₁_lt : consensusContractionRate W₁ < 1)
    (hrate₂_pos : 0 < consensusContractionRate W₂) (hrate₂_lt : consensusContractionRate W₂ < 1)
    {ε η : ℝ} (hε : 0 < ε) (hη : ε < η) {X₀ : Matrix n d ℝ} (hD₀ : η < disagreementLevel X₀)
    {c₁ c₂ : ℝ} (hc : c₂ ≤ c₁) (b₀ : ℝ) :
    0 < highPhaseSteps W₁ η X₀ ∧
      (∀ k < highPhaseSteps W₁ η X₀,
        disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k) ≤
          consensusContractionRate W₁ ^ k * disagreementLevel X₀) ∧
      (∀ k ≥ highPhaseSteps W₁ η X₀,
        disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k) ≤
          consensusContractionRate W₂ ^ (k - highPhaseSteps W₁ η X₀) * η) ∧
      disagreementLevel (normThresholdBelief W₁ W₂ η X₀ (totalConsensusSteps W₁ W₂ η ε X₀)) ≤ ε ∧
      b₀ - normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ (totalConsensusSteps W₁ W₂ η ε X₀) ≤
        adaptiveCostBound W₁ W₂ c₁ c₂ η ε X₀ := by
  have hη_pos : 0 < η := hε.trans hη
  exact ⟨highPhaseSteps_pos hη_pos hD₀ hrate₁_pos hrate₁_lt,
    fun _ ↦ disagreementLevel_normThresholdBelief_le_highPhase hW₁ hW₂ hrate₁_pos hrate₁_lt hη_pos,
    fun _ ↦ disagreementLevel_normThresholdBelief_le_lowPhase hW₁ hW₂ hrate₁_pos hrate₁_lt hη_pos,
    disagreementLevel_normThresholdBelief_totalConsensusSteps_le hW₁ hW₂ hrate₁_pos hrate₁_lt
      hrate₂_pos hrate₂_lt hε hη X₀,
    normThresholdBudget_sub_le_adaptiveCostBound hW₁ hW₂ hrate₁_pos hrate₁_lt hη_pos hc ε X₀ b₀⟩

end ResourceAwareConsensus

/-! ### 3. Topology Trade-Off: Continuous, Discrete, and Slack Bounds -/

section TopologyTradeOff

variable {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]

/-- Mode-1-only execution reaches `ε`-consensus in `completeRounds W₁ ε X₀` rounds. -/
theorem disagreementLevel_pow_completeRounds_mul_le {W₁ : Matrix n n ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ n) (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate₁_lt : consensusContractionRate W₁ < 1) {ε : ℝ} (hε : 0 < ε) (X₀ : Matrix n d ℝ) :
    disagreementLevel (W₁ ^ completeRounds W₁ ε X₀ * X₀) ≤ ε :=
  (disagreementLevel_pow_mul_le hW₁ X₀ _).trans
    (pow_completeRounds_mul_le hε hrate₁_pos hrate₁_lt X₀)

/-- Mode-2-only execution reaches `ε`-consensus in `ringRounds W₂ ε X₀` rounds. -/
theorem disagreementLevel_pow_ringRounds_mul_le {W₂ : Matrix n n ℝ}
    (hW₂ : W₂ ∈ doublyStochastic ℝ n) (hrate₂_pos : 0 < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) {ε : ℝ} (hε : 0 < ε) (X₀ : Matrix n d ℝ) :
    disagreementLevel (W₂ ^ ringRounds W₂ ε X₀ * X₀) ≤ ε :=
  (disagreementLevel_pow_mul_le hW₂ X₀ _).trans
    (pow_ringRounds_mul_le hε hrate₂_pos hrate₂_lt X₀)

/-- Unrounded high-disagreement phase duration `log(η / D(X₀)) / log λ₁`. -/
noncomputable def unroundedHighSteps (W₁ : Matrix n n ℝ) (η : ℝ) (X₀ : Matrix n d ℝ) : ℝ :=
  Real.log (η / disagreementLevel X₀) / Real.log (consensusContractionRate W₁)

theorem unroundedHighSteps_def (W₁ : Matrix n n ℝ) (η : ℝ) (X₀ : Matrix n d ℝ) :
    unroundedHighSteps W₁ η X₀ =
      Real.log (η / disagreementLevel X₀) / Real.log (consensusContractionRate W₁) := rfl

/-- Unrounded low-disagreement phase duration `log(ε / η) / log λ₂`. -/
noncomputable def unroundedLowSteps {m : Type*} [Fintype m] (W₂ : Matrix m m ℝ) (η ε : ℝ) : ℝ :=
  Real.log (ε / η) / Real.log (consensusContractionRate W₂)

theorem unroundedLowSteps_def {m : Type*} [Fintype m] (W₂ : Matrix m m ℝ) (η ε : ℝ) :
    unroundedLowSteps W₂ η ε = Real.log (ε / η) / Real.log (consensusContractionRate W₂) := rfl

/-- Unrounded total adaptive duration `log(η / D(X₀)) / log λ₁ + log(ε / η) / log λ₂`. -/
noncomputable def unroundedTotalSteps (W₁ W₂ : Matrix n n ℝ) (η ε : ℝ) (X₀ : Matrix n d ℝ) : ℝ :=
  unroundedHighSteps W₁ η X₀ + unroundedLowSteps W₂ η ε

theorem unroundedTotalSteps_def (W₁ W₂ : Matrix n n ℝ) (η ε : ℝ) (X₀ : Matrix n d ℝ) :
    unroundedTotalSteps W₁ W₂ η ε X₀ = unroundedHighSteps W₁ η X₀ + unroundedLowSteps W₂ η ε := rfl

/-- Unrounded Mode-1-only duration `log(ε / D(X₀)) / log λ₁`. -/
noncomputable def unroundedCompleteRounds (W₁ : Matrix n n ℝ) (ε : ℝ) (X₀ : Matrix n d ℝ) : ℝ :=
  Real.log (ε / disagreementLevel X₀) / Real.log (consensusContractionRate W₁)

theorem unroundedCompleteRounds_def (W₁ : Matrix n n ℝ) (ε : ℝ) (X₀ : Matrix n d ℝ) :
    unroundedCompleteRounds W₁ ε X₀ =
      Real.log (ε / disagreementLevel X₀) / Real.log (consensusContractionRate W₁) := rfl

/-- Unrounded Mode-2-only duration `log(ε / D(X₀)) / log λ₂`. -/
noncomputable def unroundedRingRounds (W₂ : Matrix n n ℝ) (ε : ℝ) (X₀ : Matrix n d ℝ) : ℝ :=
  Real.log (ε / disagreementLevel X₀) / Real.log (consensusContractionRate W₂)

theorem unroundedRingRounds_def (W₂ : Matrix n n ℝ) (ε : ℝ) (X₀ : Matrix n d ℝ) :
    unroundedRingRounds W₂ ε X₀ =
      Real.log (ε / disagreementLevel X₀) / Real.log (consensusContractionRate W₂) := rfl

/-- Unrounded adaptive communication cost. -/
noncomputable def unroundedAdaptiveCost (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η ε : ℝ)
    (X₀ : Matrix n d ℝ) : ℝ :=
  unroundedHighSteps W₁ η X₀ * c₁ + unroundedLowSteps W₂ η ε * c₂

theorem unroundedAdaptiveCost_def (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η ε : ℝ) (X₀ : Matrix n d ℝ) :
    unroundedAdaptiveCost W₁ W₂ c₁ c₂ η ε X₀ =
      unroundedHighSteps W₁ η X₀ * c₁ + unroundedLowSteps W₂ η ε * c₂ := rfl

private lemma log_div_split {ε η D : ℝ} (hε : 0 < ε) (hη : 0 < η) (hD : 0 < D) :
    Real.log (ε / D) = Real.log (η / D) + Real.log (ε / η) := by
  have hmul : ε / D = (η / D) * (ε / η) := by field_simp
  rw [hmul, Real.log_mul (div_pos hη hD).ne' (div_pos hε hη).ne']

private lemma div_log_lt_div_log_of_neg {u r₁ r₂ : ℝ} (hu : u < 0) (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) (hr₂ : r₂ < 1) : u / Real.log r₁ < u / Real.log r₂ := by
  have hL₁ : Real.log r₁ < 0 := Real.log_neg hr₁ (hr.trans hr₂)
  have hL₂ : Real.log r₂ < 0 := Real.log_neg (hr₁.trans hr) hr₂
  have hneg : 0 < (-u) / (-Real.log r₂) - (-u) / (-Real.log r₁) := sub_pos.mpr
    (div_lt_div_of_pos_left (neg_pos.mpr hu) (neg_pos.mpr hL₂)
      (neg_lt_neg (Real.log_lt_log hr₁ hr)))
  have heq1 : u / Real.log r₁ = (-u) / (-Real.log r₁) := (neg_div_neg_eq u (Real.log r₁)).symm
  have heq2 : u / Real.log r₂ = (-u) / (-Real.log r₂) := (neg_div_neg_eq u (Real.log r₂)).symm
  linarith

private lemma unroundedHighSteps_pos {W₁ : Matrix n n ℝ} {η : ℝ} {X₀ : Matrix n d ℝ}
    (hη : 0 < η) (hD₀ : η < disagreementLevel X₀) (hr₁_p : 0 < consensusContractionRate W₁)
    (hr₁_l : consensusContractionRate W₁ < 1) : 0 < unroundedHighSteps W₁ η X₀ :=
  log_div_log_pos hη hD₀ hr₁_p hr₁_l

private lemma unroundedRingRounds_split (W₂ : Matrix n n ℝ) {ε η : ℝ} {X₀ : Matrix n d ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hD : 0 < disagreementLevel X₀) :
    unroundedRingRounds W₂ ε X₀ =
      Real.log (η / disagreementLevel X₀) / Real.log (consensusContractionRate W₂) +
        unroundedLowSteps W₂ η ε := by
  rw [unroundedRingRounds_def, unroundedLowSteps_def, log_div_split hε hη hD, add_div]

private lemma unroundedCompleteRounds_split (W₁ : Matrix n n ℝ) {ε η : ℝ} {X₀ : Matrix n d ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hD : 0 < disagreementLevel X₀) :
    unroundedCompleteRounds W₁ ε X₀ =
      unroundedHighSteps W₁ η X₀ + Real.log (ε / η) / Real.log (consensusContractionRate W₁) := by
  rw [unroundedCompleteRounds_def, unroundedHighSteps_def, log_div_split hε hη hD, add_div]

private lemma highPhaseSteps_lt_unrounded_add_one {W₁ : Matrix n n ℝ} {η : ℝ}
    {X₀ : Matrix n d ℝ} (hη : 0 < η) (hD₀ : η < disagreementLevel X₀)
    (hr₁_p : 0 < consensusContractionRate W₁) (hr₁_l : consensusContractionRate W₁ < 1) :
    (highPhaseSteps W₁ η X₀ : ℝ) < unroundedHighSteps W₁ η X₀ + 1 := by
  rw [highPhaseSteps_def, ← unroundedHighSteps_def]
  exact Nat.ceil_lt_add_one (unroundedHighSteps_pos hη hD₀ hr₁_p hr₁_l).le

omit [DecidableEq n] in
private lemma lowPhaseSteps_lt_unrounded_add_one {W₂ : Matrix n n ℝ} {η ε : ℝ} (hε : 0 < ε)
    (hη : ε < η) (hr₂_p : 0 < consensusContractionRate W₂)
    (hr₂_l : consensusContractionRate W₂ < 1) :
    (lowPhaseSteps W₂ η ε : ℝ) < unroundedLowSteps W₂ η ε + 1 := by
  rw [lowPhaseSteps_def, ← unroundedLowSteps_def]
  exact Nat.ceil_lt_add_one (log_div_log_pos hε hη hr₂_p hr₂_l).le

/-- Continuous round trade-off (lower inequality): when `0 < λ₁ < λ₂ < 1` and `0 < ε < η < D(X₀)`,
the unrounded Mode-1 duration is strictly smaller than the unrounded adaptive duration. -/
theorem unroundedCompleteRounds_lt_unroundedTotalSteps {W₁ W₂ : Matrix n n ℝ}
    (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate : consensusContractionRate W₁ < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : ε < η)
    {X₀ : Matrix n d ℝ} (hD₀ : η < disagreementLevel X₀) :
    unroundedCompleteRounds W₁ ε X₀ < unroundedTotalSteps W₁ W₂ η ε X₀ := by
  have hη_pos : 0 < η := hε.trans hη
  rw [unroundedCompleteRounds_split W₁ hε hη_pos (hη_pos.trans hD₀), unroundedTotalSteps_def,
    unroundedLowSteps_def]
  linarith [div_log_lt_div_log_of_neg
    (Real.log_neg (div_pos hε hη_pos) ((div_lt_one hη_pos).mpr hη)) hrate₁_pos hrate hrate₂_lt]

/-- Continuous round trade-off (upper inequality): when `0 < λ₁ < λ₂ < 1` and `0 < ε < η < D(X₀)`,
the unrounded adaptive duration is strictly smaller than the unrounded Mode-2 duration. -/
theorem unroundedTotalSteps_lt_unroundedRingRounds {W₁ W₂ : Matrix n n ℝ}
    (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate : consensusContractionRate W₁ < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : ε < η)
    {X₀ : Matrix n d ℝ} (hD₀ : η < disagreementLevel X₀) :
    unroundedTotalSteps W₁ W₂ η ε X₀ < unroundedRingRounds W₂ ε X₀ := by
  have hη_pos : 0 < η := hε.trans hη
  have hD_pos : 0 < disagreementLevel X₀ := hη_pos.trans hD₀
  rw [unroundedRingRounds_split W₂ hε hη_pos hD_pos, unroundedTotalSteps_def,
    unroundedHighSteps_def]
  have hlt := div_log_lt_div_log_of_neg
    (Real.log_neg (div_pos hη_pos hD_pos) ((div_lt_one hD_pos).mpr hD₀)) hrate₁_pos hrate hrate₂_lt
  linarith

/-- Continuous cost trade-off (lower inequality): when `0 < λ₁ < λ₂ < 1`, `0 < ε < η < D(X₀)`,
`0 < c₂`, and `log λ₁ / log λ₂ ≤ c₁ / c₂`, the unrounded Mode-2 cost is at most the unrounded
adaptive cost. -/
theorem unroundedRingRounds_mul_le_unroundedAdaptiveCost {W₁ W₂ : Matrix n n ℝ}
    (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate : consensusContractionRate W₁ < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : ε < η)
    {X₀ : Matrix n d ℝ} (hD₀ : η < disagreementLevel X₀) {c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (hc_ratio :
      Real.log (consensusContractionRate W₁) / Real.log (consensusContractionRate W₂) ≤ c₁ / c₂) :
    unroundedRingRounds W₂ ε X₀ * c₂ ≤ unroundedAdaptiveCost W₁ W₂ c₁ c₂ η ε X₀ := by
  have hη_pos : 0 < η := hε.trans hη
  have hrate₁_lt : consensusContractionRate W₁ < 1 := hrate.trans hrate₂_lt
  have hu_pos := unroundedHighSteps_pos hη_pos hD₀ hrate₁_pos hrate₁_lt
  have hterm :
      Real.log (η / disagreementLevel X₀) / Real.log (consensusContractionRate W₂) * c₂ ≤
        unroundedHighSteps W₁ η X₀ * c₁ := by
    have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀ hc₂).mp hc_ratio) hu_pos.le
    have hsimp :
        unroundedHighSteps W₁ η X₀ *
          (Real.log (consensusContractionRate W₁) / Real.log (consensusContractionRate W₂) * c₂) =
        Real.log (η / disagreementLevel X₀) / Real.log (consensusContractionRate W₂) * c₂ := by
      rw [unroundedHighSteps_def]; field_simp [(Real.log_neg hrate₁_pos hrate₁_lt).ne]
    rwa [hsimp] at hmul
  rw [unroundedRingRounds_split W₂ hε hη_pos (hη_pos.trans hD₀), add_mul,
    unroundedAdaptiveCost_def]
  linarith

/-- Continuous cost trade-off (upper inequality): when `0 < λ₁ < λ₂ < 1`, `0 < ε < η < D(X₀)`,
`0 < c₂`, and `log λ₁ / log λ₂ ≤ c₁ / c₂`, the unrounded adaptive cost is at most the unrounded
Mode-1 cost. -/
theorem unroundedAdaptiveCost_le_unroundedCompleteRounds_mul {W₁ W₂ : Matrix n n ℝ}
    (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate : consensusContractionRate W₁ < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : ε < η)
    {X₀ : Matrix n d ℝ} (hD₀ : η < disagreementLevel X₀) {c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (hc_ratio :
      Real.log (consensusContractionRate W₁) / Real.log (consensusContractionRate W₂) ≤ c₁ / c₂) :
    unroundedAdaptiveCost W₁ W₂ c₁ c₂ η ε X₀ ≤ unroundedCompleteRounds W₁ ε X₀ * c₁ := by
  have hη_pos : 0 < η := hε.trans hη
  have hrate₁_lt : consensusContractionRate W₁ < 1 := hrate.trans hrate₂_lt
  have hv_pos := log_div_log_pos hε hη hrate₁_pos hrate₁_lt
  have hterm :
      unroundedLowSteps W₂ η ε * c₂ ≤
        Real.log (ε / η) / Real.log (consensusContractionRate W₁) * c₁ := by
    have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀ hc₂).mp hc_ratio) hv_pos.le
    have hsimp :
        Real.log (ε / η) / Real.log (consensusContractionRate W₁) *
          (Real.log (consensusContractionRate W₁) / Real.log (consensusContractionRate W₂) * c₂) =
        unroundedLowSteps W₂ η ε * c₂ := by
      rw [unroundedLowSteps_def]; field_simp [(Real.log_neg hrate₁_pos hrate₁_lt).ne]
    rwa [hsimp] at hmul
  rw [unroundedCompleteRounds_split W₁ hε hη_pos (hη_pos.trans hD₀), add_mul,
    unroundedAdaptiveCost_def]
  linarith

/-- Unconditional discrete round lower bound: `K_cmpl ≤ K*` whenever `0 < λ₁ < λ₂ < 1` and
`0 < ε < η < D(X₀)`. -/
theorem completeRounds_le_totalConsensusSteps {W₁ W₂ : Matrix n n ℝ}
    (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate : consensusContractionRate W₁ < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : ε < η)
    {X₀ : Matrix n d ℝ} (hD₀ : η < disagreementLevel X₀) :
    completeRounds W₁ ε X₀ ≤ totalConsensusSteps W₁ W₂ η ε X₀ := by
  have hlt := unroundedCompleteRounds_lt_unroundedTotalSteps hrate₁_pos hrate hrate₂_lt hε hη hD₀
  rw [completeRounds_def, totalConsensusSteps_def, highPhaseSteps_def, lowPhaseSteps_def]
  rw [unroundedCompleteRounds_def, unroundedTotalSteps_def, unroundedHighSteps_def,
    unroundedLowSteps_def] at hlt
  refine Nat.ceil_le.mpr ?_; push_cast
  exact hlt.le.trans (add_le_add (Nat.le_ceil _) (Nat.le_ceil _))

/-- Unconditional discrete round upper bound: `K* ≤ K_ring + 1` whenever `0 < λ₁ < λ₂ < 1` and
`0 < ε < η < D(X₀)`. -/
theorem totalConsensusSteps_le_ringRounds_succ {W₁ W₂ : Matrix n n ℝ}
    (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate : consensusContractionRate W₁ < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : ε < η)
    {X₀ : Matrix n d ℝ} (hD₀ : η < disagreementLevel X₀) :
    totalConsensusSteps W₁ W₂ η ε X₀ ≤ ringRounds W₂ ε X₀ + 1 := by
  have hK₁ := highPhaseSteps_lt_unrounded_add_one (hε.trans hη) hD₀ hrate₁_pos
    (hrate.trans hrate₂_lt)
  have hK₂ := lowPhaseSteps_lt_unrounded_add_one hε hη (hrate₁_pos.trans hrate) hrate₂_lt
  have hKr : unroundedRingRounds W₂ ε X₀ ≤ (ringRounds W₂ ε X₀ : ℝ) := by
    rw [ringRounds_def, ← unroundedRingRounds_def]; exact Nat.le_ceil _
  have hlt := unroundedTotalSteps_lt_unroundedRingRounds hrate₁_pos hrate hrate₂_lt hε hη hD₀
  have hreal :
      ((totalConsensusSteps W₁ W₂ η ε X₀ : ℕ) : ℝ) < ((ringRounds W₂ ε X₀ + 2 : ℕ) : ℝ) := by
    rw [totalConsensusSteps_def]; push_cast; rw [unroundedTotalSteps_def] at hlt; linarith
  exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hreal)

/-- Unconditional discrete cost lower bound accounting for ceiling rounding of `K_ring`:
`K_ring * c₂ < B* + c₂`. -/
theorem ringRounds_mul_lt_adaptiveCostBound_add {W₁ W₂ : Matrix n n ℝ}
    (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate : consensusContractionRate W₁ < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : ε < η)
    {X₀ : Matrix n d ℝ} (hD₀ : η < disagreementLevel X₀) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc_ratio :
      Real.log (consensusContractionRate W₁) / Real.log (consensusContractionRate W₂) ≤ c₁ / c₂) :
    (ringRounds W₂ ε X₀ : ℝ) * c₂ < adaptiveCostBound W₁ W₂ c₁ c₂ η ε X₀ + c₂ := by
  have hKr : (ringRounds W₂ ε X₀ : ℝ) < unroundedRingRounds W₂ ε X₀ + 1 := by
    rw [ringRounds_def, ← unroundedRingRounds_def]
    exact Nat.ceil_lt_add_one
      (log_div_log_pos hε (hη.trans hD₀) (hrate₁_pos.trans hrate) hrate₂_lt).le
  have hunr := unroundedRingRounds_mul_le_unroundedAdaptiveCost hrate₁_pos hrate hrate₂_lt hε hη hD₀
    hc₂ hc_ratio
  have hK₁ : unroundedHighSteps W₁ η X₀ * c₁ ≤ (highPhaseSteps W₁ η X₀ : ℝ) * c₁ := by
    rw [highPhaseSteps_def, ← unroundedHighSteps_def]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hc₁.le
  have hK₂ : unroundedLowSteps W₂ η ε * c₂ ≤ (lowPhaseSteps W₂ η ε : ℝ) * c₂ := by
    rw [lowPhaseSteps_def, ← unroundedLowSteps_def]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hc₂.le
  rw [adaptiveCostBound_def]; rw [unroundedAdaptiveCost_def] at hunr
  nlinarith [mul_lt_mul_of_pos_right hKr hc₂]

/-- Unconditional discrete cost upper bound accounting for ceiling rounding of `K₁` and `K₂`:
`B* < K_cmpl * c₁ + c₁ + c₂`. -/
theorem adaptiveCostBound_lt_completeRounds_mul_add {W₁ W₂ : Matrix n n ℝ}
    (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate : consensusContractionRate W₁ < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : ε < η)
    {X₀ : Matrix n d ℝ} (hD₀ : η < disagreementLevel X₀) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc_ratio :
      Real.log (consensusContractionRate W₁) / Real.log (consensusContractionRate W₂) ≤ c₁ / c₂) :
    adaptiveCostBound W₁ W₂ c₁ c₂ η ε X₀ < (completeRounds W₁ ε X₀ : ℝ) * c₁ + c₁ + c₂ := by
  have hK₁ := mul_lt_mul_of_pos_right (highPhaseSteps_lt_unrounded_add_one (hε.trans hη) hD₀
    hrate₁_pos (hrate.trans hrate₂_lt)) hc₁
  have hK₂ := mul_lt_mul_of_pos_right (lowPhaseSteps_lt_unrounded_add_one hε hη
    (hrate₁_pos.trans hrate) hrate₂_lt) hc₂
  have hunr := unroundedAdaptiveCost_le_unroundedCompleteRounds_mul hrate₁_pos hrate hrate₂_lt hε hη
    hD₀ hc₂ hc_ratio
  have hKc : unroundedCompleteRounds W₁ ε X₀ * c₁ ≤ (completeRounds W₁ ε X₀ : ℝ) * c₁ := by
    rw [completeRounds_def, ← unroundedCompleteRounds_def]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hc₁.le
  rw [adaptiveCostBound_def]; rw [unroundedAdaptiveCost_def] at hunr; linarith

/-- Sufficient-slack condition guaranteeing the exact discrete round bound `K* ≤ K_ring`. -/
theorem totalConsensusSteps_le_ringRounds_of_slack {W₁ W₂ : Matrix n n ℝ}
    (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate : consensusContractionRate W₁ < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : ε < η)
    {X₀ : Matrix n d ℝ} (hD₀ : η < disagreementLevel X₀)
    (hslack :
      1 ≤ Real.log (η / disagreementLevel X₀) / Real.log (consensusContractionRate W₂) -
        Real.log (η / disagreementLevel X₀) / Real.log (consensusContractionRate W₁)) :
    totalConsensusSteps W₁ W₂ η ε X₀ ≤ ringRounds W₂ ε X₀ := by
  have hη_pos : 0 < η := hε.trans hη
  have hK₁ := highPhaseSteps_lt_unrounded_add_one hη_pos hD₀ hrate₁_pos (hrate.trans hrate₂_lt)
  have hK₂ := lowPhaseSteps_lt_unrounded_add_one hε hη (hrate₁_pos.trans hrate) hrate₂_lt
  have hKr : unroundedRingRounds W₂ ε X₀ ≤ (ringRounds W₂ ε X₀ : ℝ) := by
    rw [ringRounds_def, ← unroundedRingRounds_def]; exact Nat.le_ceil _
  have hsplit := unroundedRingRounds_split W₂ hε hη_pos (hη_pos.trans hD₀)
  have hreal :
      ((totalConsensusSteps W₁ W₂ η ε X₀ : ℕ) : ℝ) < ((ringRounds W₂ ε X₀ + 1 : ℕ) : ℝ) := by
    rw [totalConsensusSteps_def]; push_cast; rw [unroundedHighSteps_def] at hK₁; linarith
  exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hreal)

/-- Sufficient-slack condition guaranteeing the exact discrete cost lower bound
`K_ring * c₂ ≤ B*`. -/
theorem ringRounds_mul_le_adaptiveCostBound_of_slack {W₁ W₂ : Matrix n n ℝ}
    (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate : consensusContractionRate W₁ < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : ε < η)
    {X₀ : Matrix n d ℝ} (hD₀ : η < disagreementLevel X₀) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hslack :
      c₂ ≤ (Real.log (η / disagreementLevel X₀) / Real.log (consensusContractionRate W₁)) * c₁ -
        (Real.log (η / disagreementLevel X₀) / Real.log (consensusContractionRate W₂)) * c₂) :
    (ringRounds W₂ ε X₀ : ℝ) * c₂ ≤ adaptiveCostBound W₁ W₂ c₁ c₂ η ε X₀ := by
  have hη_pos : 0 < η := hε.trans hη
  have hKr : (ringRounds W₂ ε X₀ : ℝ) * c₂ < (unroundedRingRounds W₂ ε X₀ + 1) * c₂ := by
    rw [ringRounds_def, ← unroundedRingRounds_def]
    exact mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (log_div_log_pos hε (hη.trans hD₀) (hrate₁_pos.trans hrate) hrate₂_lt).le) hc₂
  have hsplit := congrArg (· * c₂) (unroundedRingRounds_split W₂ hε hη_pos (hη_pos.trans hD₀))
  have hK₁ :
      (Real.log (η / disagreementLevel X₀) / Real.log (consensusContractionRate W₁)) * c₁ ≤
        (highPhaseSteps W₁ η X₀ : ℝ) * c₁ := by
    rw [highPhaseSteps_def]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hc₁.le
  have hK₂ : unroundedLowSteps W₂ η ε * c₂ ≤ (lowPhaseSteps W₂ η ε : ℝ) * c₂ := by
    rw [lowPhaseSteps_def, ← unroundedLowSteps_def]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hc₂.le
  rw [adaptiveCostBound_def]; linarith

/-- Sufficient-slack condition guaranteeing the exact discrete cost upper bound
`B* ≤ K_cmpl * c₁`. -/
theorem adaptiveCostBound_le_completeRounds_mul_of_slack {W₁ W₂ : Matrix n n ℝ}
    (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate : consensusContractionRate W₁ < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : ε < η)
    {X₀ : Matrix n d ℝ} (hD₀ : η < disagreementLevel X₀) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hslack :
      c₁ + c₂ ≤ (Real.log (ε / η) / Real.log (consensusContractionRate W₁)) * c₁ -
        (Real.log (ε / η) / Real.log (consensusContractionRate W₂)) * c₂) :
    adaptiveCostBound W₁ W₂ c₁ c₂ η ε X₀ ≤ (completeRounds W₁ ε X₀ : ℝ) * c₁ := by
  have hη_pos : 0 < η := hε.trans hη
  have hK₁ := mul_lt_mul_of_pos_right (highPhaseSteps_lt_unrounded_add_one hη_pos hD₀
    hrate₁_pos (hrate.trans hrate₂_lt)) hc₁
  have hK₂ := mul_lt_mul_of_pos_right (lowPhaseSteps_lt_unrounded_add_one hε hη
    (hrate₁_pos.trans hrate) hrate₂_lt) hc₂
  have hsplit := congrArg (· * c₁) (unroundedCompleteRounds_split W₁ hε hη_pos (hη_pos.trans hD₀))
  have hKc : unroundedCompleteRounds W₁ ε X₀ * c₁ ≤ (completeRounds W₁ ε X₀ : ℝ) * c₁ := by
    rw [completeRounds_def, ← unroundedCompleteRounds_def]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hc₁.le
  rw [adaptiveCostBound_def]; rw [unroundedLowSteps_def] at hK₂; linarith

end TopologyTradeOff

/-! ### 4. Consensus-Budget Certificate Region and All-Regime Clamped Certificate -/

section Certificates

/-- Certificate boundary function `B*(D) = ⌈log(η / D) / log λ₁⌉ c₁ + ⌈log(ε / η) / log λ₂⌉ c₂`
defined via `Int.ceil`. -/
noncomputable def certBudgetBound {n : Type*} [Fintype n] (W₁ W₂ : Matrix n n ℝ)
    (c₁ c₂ η ε D : ℝ) : ℝ :=
  (⌈Real.log (η / D) / Real.log (consensusContractionRate W₁)⌉ : ℝ) * c₁ +
    (⌈Real.log (ε / η) / Real.log (consensusContractionRate W₂)⌉ : ℝ) * c₂

theorem certBudgetBound_def {n : Type*} [Fintype n] (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η ε D : ℝ) :
    certBudgetBound W₁ W₂ c₁ c₂ η ε D =
      (⌈Real.log (η / D) / Real.log (consensusContractionRate W₁)⌉ : ℝ) * c₁ +
        (⌈Real.log (ε / η) / Real.log (consensusContractionRate W₂)⌉ : ℝ) * c₂ := rfl

/-- When `0 < ε < η < D(X₀)` and `0 < λ₁, λ₂ < 1`, `certBudgetBound` at `D(X₀)` equals
`adaptiveCostBound`. -/
theorem certBudgetBound_eq_adaptiveCostBound {n d : Type*} [Fintype n] [DecidableEq n]
    [Fintype d] {W₁ W₂ : Matrix n n ℝ} (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate₁_lt : consensusContractionRate W₁ < 1) (hrate₂_pos : 0 < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : ε < η)
    {X₀ : Matrix n d ℝ} (hD₀ : η < disagreementLevel X₀) (c₁ c₂ : ℝ) :
    certBudgetBound W₁ W₂ c₁ c₂ η ε (disagreementLevel X₀) =
      adaptiveCostBound W₁ W₂ c₁ c₂ η ε X₀ := by
  rw [certBudgetBound_def, adaptiveCostBound_def,
    ← natCast_int_highPhaseSteps (hε.trans hη) hD₀ hrate₁_pos hrate₁_lt,
    ← natCast_int_lowPhaseSteps hε hη hrate₂_pos hrate₂_lt]
  push_cast; rfl

/-- Consensus-budget certificate region `Ω_cert = {(X, b) | 0 ≤ b ∧ B*(D(X)) ≤ b}`. -/
def consensusBudgetCertRegion (n d : Type*) [Fintype n] [DecidableEq n] [Fintype d]
    (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η ε : ℝ) : Set (Matrix n d ℝ × ℝ) :=
  {z | 0 ≤ z.2 ∧ certBudgetBound W₁ W₂ c₁ c₂ η ε (disagreementLevel z.1) ≤ z.2}

theorem consensusBudgetCertRegion_def (n d : Type*) [Fintype n] [DecidableEq n] [Fintype d]
    (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η ε : ℝ) :
    consensusBudgetCertRegion n d W₁ W₂ c₁ c₂ η ε =
      {z | 0 ≤ z.2 ∧ certBudgetBound W₁ W₂ c₁ c₂ η ε (disagreementLevel z.1) ≤ z.2} := rfl

@[simp, grind =]
theorem mem_consensusBudgetCertRegion {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    {W₁ W₂ : Matrix n n ℝ} {c₁ c₂ η ε : ℝ} {z : Matrix n d ℝ × ℝ} :
    z ∈ consensusBudgetCertRegion n d W₁ W₂ c₁ c₂ η ε ↔
      0 ≤ z.2 ∧ certBudgetBound W₁ W₂ c₁ c₂ η ε (disagreementLevel z.1) ≤ z.2 := Iff.rfl

private lemma normThresholdBudget_strictAnti {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    (W₁ W₂ : Matrix n n ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (η : ℝ)
    (X₀ : Matrix n d ℝ) (b₀ : ℝ) :
    StrictAnti (fun k ↦ normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ k) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_; rw [normThresholdBudget_succ]; split_ifs <;> linarith

/-- Consensus-budget certificate theorem: if `(X₀, b₀) ∈ Ω_cert` under `0 < ε < η < D(X₀)`,
`0 < λ₁, λ₂ < 1`, and `0 < c₂ ≤ c₁`, then the closed-loop state reaches the `ε`-consensus safe set
`Ω_ε` at round `K*`, and the remaining budget stays nonnegative at every round `k ≤ K*`. -/
theorem consensus_budget_certificate {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    {W₁ W₂ : Matrix n n ℝ} (hW₁ : W₁ ∈ doublyStochastic ℝ n)
    (hW₂ : W₂ ∈ doublyStochastic ℝ n) (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate₁_lt : consensusContractionRate W₁ < 1) (hrate₂_pos : 0 < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : ε < η)
    {X₀ : Matrix n d ℝ} (hD₀ : η < disagreementLevel X₀) {c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (hc : c₂ ≤ c₁) {b₀ : ℝ} (hcert : (X₀, b₀) ∈ consensusBudgetCertRegion n d W₁ W₂ c₁ c₂ η ε) :
    normThresholdState W₁ W₂ c₁ c₂ η X₀ b₀ (totalConsensusSteps W₁ W₂ η ε X₀) ∈
        epsConsensusSafeSet n d ε ∧
      ∀ k ≤ totalConsensusSteps W₁ W₂ η ε X₀,
        0 ≤ normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ k := by
  have hb_cert : adaptiveCostBound W₁ W₂ c₁ c₂ η ε X₀ ≤ b₀ := by
    rw [← certBudgetBound_eq_adaptiveCostBound hrate₁_pos hrate₁_lt hrate₂_pos hrate₂_lt hε hη hD₀
      c₁ c₂]
    exact hcert.2
  have hb_end : 0 ≤ normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ (totalConsensusSteps W₁ W₂ η ε X₀) := by
    linarith [normThresholdBudget_sub_le_adaptiveCostBound hW₁ hW₂ hrate₁_pos hrate₁_lt
      (hε.trans hη) hc ε X₀ b₀]
  have hD_end := disagreementLevel_normThresholdBelief_totalConsensusSteps_le hW₁ hW₂ hrate₁_pos
    hrate₁_lt hrate₂_pos hrate₂_lt hε hη X₀
  refine ⟨?_, fun k hk ↦ hb_end.trans
    ((normThresholdBudget_strictAnti W₁ W₂ (hc₂.trans_le hc) hc₂ η X₀ b₀).antitone hk)⟩
  rw [mem_epsConsensusSafeSet, normThresholdState_fst, normThresholdState_snd]
  exact ⟨hD_end, hb_end⟩

/-- All-regime clamped certificate boundary function covering `D ≤ ε` (zero rounds),
`ε < D ≤ η` (Mode-2-only rounds), and `η < D` (two-phase rounds). -/
noncomputable def clampedCertBudgetBound {n : Type*} [Fintype n] (W₁ W₂ : Matrix n n ℝ)
    (c₁ c₂ η ε D : ℝ) : ℝ :=
  if D ≤ ε then 0
  else if D ≤ η then (⌈Real.log (ε / D) / Real.log (consensusContractionRate W₂)⌉₊ : ℝ) * c₂
  else (⌈Real.log (η / D) / Real.log (consensusContractionRate W₁)⌉₊ : ℝ) * c₁ +
    (⌈Real.log (ε / η) / Real.log (consensusContractionRate W₂)⌉₊ : ℝ) * c₂

theorem clampedCertBudgetBound_def {n : Type*} [Fintype n] (W₁ W₂ : Matrix n n ℝ)
    (c₁ c₂ η ε D : ℝ) :
    clampedCertBudgetBound W₁ W₂ c₁ c₂ η ε D =
      if D ≤ ε then 0
      else if D ≤ η then (⌈Real.log (ε / D) / Real.log (consensusContractionRate W₂)⌉₊ : ℝ) * c₂
      else (⌈Real.log (η / D) / Real.log (consensusContractionRate W₁)⌉₊ : ℝ) * c₁ +
        (⌈Real.log (ε / η) / Real.log (consensusContractionRate W₂)⌉₊ : ℝ) * c₂ := rfl

/-- All-regime clamped consensus-budget certificate region. -/
def clampedCertRegion (n d : Type*) [Fintype n] [DecidableEq n] [Fintype d]
    (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η ε : ℝ) : Set (Matrix n d ℝ × ℝ) :=
  {z | 0 ≤ z.2 ∧ clampedCertBudgetBound W₁ W₂ c₁ c₂ η ε (disagreementLevel z.1) ≤ z.2}

theorem clampedCertRegion_def (n d : Type*) [Fintype n] [DecidableEq n] [Fintype d]
    (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η ε : ℝ) :
    clampedCertRegion n d W₁ W₂ c₁ c₂ η ε =
      {z | 0 ≤ z.2 ∧ clampedCertBudgetBound W₁ W₂ c₁ c₂ η ε (disagreementLevel z.1) ≤ z.2} := rfl

@[simp, grind =]
theorem mem_clampedCertRegion {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    {W₁ W₂ : Matrix n n ℝ} {c₁ c₂ η ε : ℝ} {z : Matrix n d ℝ × ℝ} :
    z ∈ clampedCertRegion n d W₁ W₂ c₁ c₂ η ε ↔
      0 ≤ z.2 ∧ clampedCertBudgetBound W₁ W₂ c₁ c₂ η ε (disagreementLevel z.1) ≤ z.2 := Iff.rfl

private lemma normThresholdBelief_eq_pow_mul_of_le {n d : Type*} [Fintype n] [DecidableEq n]
    [Fintype d] {W₁ W₂ : Matrix n n ℝ} (hW₁ : W₁ ∈ doublyStochastic ℝ n)
    (hW₂ : W₂ ∈ doublyStochastic ℝ n) {η : ℝ} {X₀ : Matrix n d ℝ}
    (hD₀ : disagreementLevel X₀ ≤ η) (k : ℕ) :
    normThresholdBelief W₁ W₂ η X₀ k = W₂ ^ k * X₀ := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : disagreementLevel (normThresholdBelief W₁ W₂ η X₀ m) ≤ η := by
      have hanti := disagreementLevel_normThresholdBelief_antitone hW₁ hW₂ η X₀ (Nat.zero_le m)
      simpa using hanti.trans (by simpa using hD₀)
    rw [normThresholdBelief_succ_of_le hm, ih, pow_succ', Matrix.mul_assoc]

/-- All-regime clamped certificate guarantee: for every initial state `X₀` (without requiring
`η < D(X₀)`), if `0 < ε < η`, `0 < λ₁, λ₂ < 1`, `c₂ ≤ c₁`, and `(X₀, b₀) ∈ clampedCertRegion`,
there exists a round `K : ℕ` at which `normThresholdState W₁ W₂ c₁ c₂ η X₀ b₀ K` belongs to
`epsConsensusSafeSet n d ε`. -/
theorem exists_mem_epsConsensusSafeSet_of_mem_clampedCertRegion {n d : Type*} [Fintype n]
    [DecidableEq n] [Fintype d] {W₁ W₂ : Matrix n n ℝ} (hW₁ : W₁ ∈ doublyStochastic ℝ n)
    (hW₂ : W₂ ∈ doublyStochastic ℝ n) (hrate₁_pos : 0 < consensusContractionRate W₁)
    (hrate₁_lt : consensusContractionRate W₁ < 1) (hrate₂_pos : 0 < consensusContractionRate W₂)
    (hrate₂_lt : consensusContractionRate W₂ < 1) {ε η : ℝ} (hε : 0 < ε) (hη : ε < η)
    {c₁ c₂ : ℝ} (hc : c₂ ≤ c₁) {X₀ : Matrix n d ℝ} {b₀ : ℝ}
    (hcert : (X₀, b₀) ∈ clampedCertRegion n d W₁ W₂ c₁ c₂ η ε) :
    ∃ K : ℕ, normThresholdState W₁ W₂ c₁ c₂ η X₀ b₀ K ∈ epsConsensusSafeSet n d ε := by
  rcases le_or_gt (disagreementLevel X₀) ε with hDε | hDε
  · refine ⟨0, ?_⟩
    rw [mem_epsConsensusSafeSet, normThresholdState_fst, normThresholdState_snd,
      normThresholdBelief_zero, normThresholdBudget_zero]
    exact ⟨hDε, hcert.1⟩
  · rcases le_or_gt (disagreementLevel X₀) η with hDη | hDη
    · set K := ringRounds W₂ ε X₀
      refine ⟨K, ?_⟩
      rw [mem_epsConsensusSafeSet, normThresholdState_fst, normThresholdState_snd,
        normThresholdBelief_eq_pow_mul_of_le hW₁ hW₂ hDη K]
      refine ⟨disagreementLevel_pow_ringRounds_mul_le hW₂ hrate₂_pos hrate₂_lt hε X₀, ?_⟩
      have hb_eq : normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ K = b₀ - (K : ℝ) * c₂ := by
        rw [normThresholdBudget_eq_sub_sum_ite]; congr 1
        have hsum :
            (∑ j ∈ Finset.range K,
                if η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ j) then c₁ else c₂) =
              ∑ _j ∈ Finset.range K, c₂ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj_le : disagreementLevel (normThresholdBelief W₁ W₂ η X₀ j) ≤ η := by
            simpa using
              (disagreementLevel_normThresholdBelief_antitone hW₁ hW₂ η X₀ (Nat.zero_le j)).trans
                (by simpa using hDη)
          simp [not_lt.mpr hj_le]
        rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hbound : (K : ℝ) * c₂ ≤ b₀ := by
        have hc_mem := hcert.2; rw [clampedCertBudgetBound_def] at hc_mem
        simpa only [not_le_of_gt hDε, ↓reduceIte, hDη, ← ringRounds_def] using hc_mem
      linarith
    · refine ⟨totalConsensusSteps W₁ W₂ η ε X₀, ?_⟩
      rw [mem_epsConsensusSafeSet, normThresholdState_fst, normThresholdState_snd]
      refine ⟨disagreementLevel_normThresholdBelief_totalConsensusSteps_le hW₁ hW₂ hrate₁_pos
        hrate₁_lt hrate₂_pos hrate₂_lt hε hη X₀, ?_⟩
      have hsub := normThresholdBudget_sub_le_adaptiveCostBound hW₁ hW₂ hrate₁_pos hrate₁_lt
        (hε.trans hη) hc ε X₀ b₀
      have hbound : adaptiveCostBound W₁ W₂ c₁ c₂ η ε X₀ ≤ b₀ := by
        have hc_mem := hcert.2; rw [clampedCertBudgetBound_def] at hc_mem
        simp only [not_le_of_gt hDε, not_le_of_gt hDη, ↓reduceIte] at hc_mem
        simpa [adaptiveCostBound_def, highPhaseSteps_def, lowPhaseSteps_def] using hc_mem
      linarith

end Certificates

/-! ### 5. Concrete Counterexamples for Statement Discrepancies in `arXiv:2608.25099v1` -/

section ErrataCounterexamples

private lemma rowCirculant_mem_doublyStochastic_and_isSymm {N : ℕ} [NeZero N] {w : Fin N → ℝ}
    (hnonneg : ∀ j, 0 ≤ w j) (hsum : ∑ j : Fin N, w j = 1) (hsymm : ∀ j : Fin N, w (-j) = w j) :
    rowCirculant w ∈ doublyStochastic ℝ (Fin N) ∧ (rowCirculant w).IsSymm := by
  refine ⟨mem_doublyStochastic_iff_sum.mpr ⟨fun i j ↦ hnonneg (j - i), fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
  · simpa [rowCirculant_apply] using (Equiv.sum_comp (Equiv.subRight i) w).trans hsum
  · simpa [rowCirculant_apply] using (Equiv.sum_comp (Equiv.subLeft j) w).trans hsum
  · ext i j; simp only [transpose_apply, rowCirculant_apply]; rw [← neg_sub i j, hsymm (i - j)]

private lemma rowCirculant_uniform_eq {N : ℕ} [NeZero N] (hN : 1 < N) {μ c : ℝ}
    (hμ : 0 ≤ μ) (hc : 0 ≤ c) (hsum : μ + (N : ℝ) * c = 1)
    {w : Fin N → ℝ} (hw : ∀ j : Fin N, w j = (if j = 0 then μ else 0) + c) :
    rowCirculant w ∈ doublyStochastic ℝ (Fin N) ∧ (rowCirculant w).IsSymm ∧
      consensusContractionRate (rowCirculant w) = μ := by
  have hw_nn : ∀ j : Fin N, 0 ≤ w j := fun j ↦ by rw [hw j]; split_ifs <;> linarith
  have hw_sum : ∑ j : Fin N, w j = 1 := by
    simp_rw [hw]; simp [Finset.sum_add_distrib, Finset.sum_ite_eq', hsum]
  have hw_symm : ∀ j : Fin N, w (-j) = w j := fun j ↦ by rw [hw (-j), hw j]; simp [neg_eq_zero]
  obtain ⟨hds, hsym⟩ := rowCirculant_mem_doublyStochastic_and_isSymm hw_nn hw_sum hw_symm
  have hlin : ∀ v ∈ disagreementSubspace (Fin N),
      Matrix.toEuclideanLin (rowCirculant w) v = μ • v := by
    intro v hv; have hv_sum : ∑ j : Fin N, v j = 0 := mem_disagreementSubspace.mp hv; ext i
    simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, mulVec,
      dotProduct, rowCirculant_apply]
    simp_rw [hw]
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum, mul_zero, add_zero,
      ite_mul, zero_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [sub_eq_zero.not.mpr hji]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  let i₀ : Fin N := 0; let i₁ : Fin N := ⟨1, hN⟩
  have hne_idx : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; change 0 = 1 at this; omega
  let v₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single i₀ 1 - EuclideanSpace.single i₁ 1
  have hv₀_mem : v₀ ∈ disagreementSubspace (Fin N) := by rw [mem_disagreementSubspace]; simp [v₀]
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; have h := congrFun (congrArg WithLp.ofLp h0) i₀; simp [v₀, hne_idx] at h
  exact ⟨hds, hsym, consensusContractionRate_eq_of_bound_and_eigenvector (rowCirculant w) hμ
    (fun v hv ↦ by rw [hlin v hv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ])
    ⟨v₀, hv₀_mem, hv₀_ne, Or.inl (hlin v₀ hv₀_mem)⟩⟩

private lemma disagreementLevel_eq_one_of_col_sum_zero {N d : ℕ} (hN : 0 < N)
    {X : Matrix (Fin N) (Fin d) ℝ} (hcol : ∀ j, ∑ i : Fin N, X i j = 0)
    (hsq : ∑ i : Fin N, ∑ j : Fin d, X i j ^ 2 = (N : ℝ)) :
    disagreementLevel X = 1 := by
  have hPX : consensusProjMatrix (Fin N) * X = X := by
    ext i j
    simpa [Matrix.mul_apply, mulVec, dotProduct, hcol j] using
      consensusProjMatrix_mulVec_apply (fun k : Fin N ↦ X k j) i
  have hcard : (Fintype.card (Fin N) : ℝ) ≠ 0 := by simp [hN.ne']
  have hsq1 : disagreementLevel X ^ 2 = 1 := by
    rw [disagreementLevel_sq, hPX, hsq]; simpa [Fintype.card_fin] using div_self hcard
  exact (sq_eq_sq₀ (disagreementLevel_nonneg X) zero_le_one).mp (by simpa using hsq1)

private lemma ceil_log_div_eq_one {x r : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1) (hrx : r ≤ x)
    (hx1 : x < 1) : ⌈Real.log x / Real.log r⌉₊ = 1 := by
  have hlogr : Real.log r < 0 := Real.log_neg hr_pos hr_lt
  have hpos : 0 < Real.log x / Real.log r :=
    div_pos_of_neg_of_neg (Real.log_neg (hr_pos.trans_le hrx) hx1) hlogr
  have hle1 : Real.log x / Real.log r ≤ 1 := by
    rw [div_le_one_of_neg hlogr]; exact Real.log_le_log hr_pos hrx
  exact le_antisymm (Nat.ceil_le.mpr (by simpa using hle1))
    (Nat.succ_le_of_lt (Nat.ceil_pos.mpr hpos))

private lemma fin4_errata_setup :
    let W₁ : Matrix (Fin 4) (Fin 4) ℝ := rowCirculant ![11 / 20, 1 / 20, 7 / 20, 1 / 20]
    let W₂ : Matrix (Fin 4) (Fin 4) ℝ := rowCirculant ![37 / 40, 1 / 40, 1 / 40, 1 / 40]
    let X₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 1, -1, -1] i
    W₁ ∈ doublyStochastic ℝ (Fin 4) ∧ W₂ ∈ doublyStochastic ℝ (Fin 4) ∧
      W₁.IsSymm ∧ W₂.IsSymm ∧
      consensusContractionRate W₁ = 4 / 5 ∧ consensusContractionRate W₂ = 9 / 10 ∧
      disagreementLevel X₀ = 1 ∧ W₁ * X₀ = (1 / 5 : ℝ) • X₀ ∧
      2 ≤ highPhaseSteps W₁ (1 / 4) X₀ := by
  intro W₁ W₂ X₀
  have hW₁_ds : W₁ ∈ doublyStochastic ℝ (Fin 4) ∧ W₁.IsSymm :=
    rowCirculant_mem_doublyStochastic_and_isSymm (fun j ↦ by fin_cases j <;> norm_num)
      (by simp [Fin.sum_univ_four]; norm_num) (fun j ↦ by fin_cases j <;> norm_num)
  obtain ⟨hW₂, hS₂, hrate₂⟩ := rowCirculant_uniform_eq (N := 4) (by decide) (μ := 9 / 10)
    (c := 1 / 40) (by norm_num) (by norm_num) (by norm_num)
    (w := ![37 / 40, 1 / 40, 1 / 40, 1 / 40]) (fun j ↦ by fin_cases j <;> norm_num)
  have hrate₁ : consensusContractionRate W₁ = 4 / 5 := by
    let u₁ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, -1, 1, -1]
    have hu₁_mem : u₁ ∈ disagreementSubspace (Fin 4) := by
      rw [mem_disagreementSubspace]; simp [u₁, Fin.sum_univ_four]
    have hu₁_ne : u₁ ≠ 0 := by
      intro h0; have h := congrFun (congrArg WithLp.ofLp h0) 0; norm_num [u₁] at h
    have hu₁_eig : Matrix.toEuclideanLin W₁ u₁ = (4 / 5 : ℝ) • u₁ := by
      ext i; fin_cases i <;>
        simp [W₁, u₁, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
    refine consensusContractionRate_eq_of_bound_and_eigenvector W₁ (by norm_num)
      (fun v hv ↦ ?_) ⟨u₁, hu₁_mem, hu₁_ne, Or.inl hu₁_eig⟩
    have hv_sum : v 0 + v 1 + v 2 + v 3 = 0 := by
      simpa [Fin.sum_univ_four] using mem_disagreementSubspace.mp hv
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hmul0 : (Matrix.toEuclideanLin W₁ v) 0 =
        11 / 20 * v 0 + 1 / 20 * v 1 + 7 / 20 * v 2 + 1 / 20 * v 3 := by
      simp [W₁, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four]
    have hmul1 : (Matrix.toEuclideanLin W₁ v) 1 =
        1 / 20 * v 0 + 11 / 20 * v 1 + 1 / 20 * v 2 + 7 / 20 * v 3 := by
      simp [W₁, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four]
    have hmul2 : (Matrix.toEuclideanLin W₁ v) 2 =
        7 / 20 * v 0 + 1 / 20 * v 1 + 11 / 20 * v 2 + 1 / 20 * v 3 := by
      simp [W₁, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four]
    have hmul3 : (Matrix.toEuclideanLin W₁ v) 3 =
        1 / 20 * v 0 + 7 / 20 * v 1 + 1 / 20 * v 2 + 11 / 20 * v 3 := by
      simp [W₁, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, hmul0, hmul1, hmul2, hmul3]
    have hid :
        (4 / 5 : ℝ) ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
          ((11 / 20 * v 0 + 1 / 20 * v 1 + 7 / 20 * v 2 + 1 / 20 * v 3) ^ 2 +
            (1 / 20 * v 0 + 11 / 20 * v 1 + 1 / 20 * v 2 + 7 / 20 * v 3) ^ 2 +
            (7 / 20 * v 0 + 1 / 20 * v 1 + 11 / 20 * v 2 + 1 / 20 * v 3) ^ 2 +
            (1 / 20 * v 0 + 7 / 20 * v 1 + 1 / 20 * v 2 + 11 / 20 * v 3) ^ 2) =
          (3 / 10 : ℝ) * ((v 0 - v 2) ^ 2 + (v 1 - v 3) ^ 2) -
            (9 / 100 : ℝ) * (v 0 + v 1 + v 2 + v 3) ^ 2 := by ring
    have hge : 0 ≤ (3 / 10 : ℝ) * ((v 0 - v 2) ^ 2 + (v 1 - v 3) ^ 2) := by positivity
    rw [hv_sum] at hid; linarith
  have hD₀ : disagreementLevel X₀ = 1 :=
    disagreementLevel_eq_one_of_col_sum_zero (by decide)
      (fun j ↦ by fin_cases j; simp [X₀, Fin.sum_univ_four])
      (by simp [X₀, Fin.sum_univ_four]; norm_num)
  have hmul : W₁ * X₀ = (1 / 5 : ℝ) • X₀ := by
    ext i j; fin_cases j; fin_cases i <;>
      simp [W₁, X₀, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hK₁ : 2 ≤ highPhaseSteps W₁ (1 / 4) X₀ := by
    have hpow := pow_highPhaseSteps_mul_le (W₁ := W₁) (η := 1 / 4) (by norm_num)
      (by rw [hrate₁]; norm_num) (by rw [hrate₁]; norm_num) X₀
    rw [hrate₁, hD₀, mul_one] at hpow
    by_contra hlt; push Not at hlt
    interval_cases highPhaseSteps W₁ (1 / 4) X₀ <;> norm_num at hpow
  exact ⟨hW₁_ds.1, hW₂, hW₁_ds.2, hS₂, hrate₁, hrate₂, hD₀, hmul, hK₁⟩

/-- Concrete symmetric row-circulant doubly stochastic witness on `Fin 4 × Fin 1` (`0 < c₂ < c₁`,
`0 < ε < η < D(X₀)`, `0 < λ₁ < λ₂ < 1`) where `X₀` lies in the fast `1/5`-eigenspace of `W₁`,
causing switching after one round while `K₁ ≥ 2` and yielding `b₀ - b_{K*} < B*`. -/
theorem errata_early_switch_cost_strict_lt (b₀ : ℝ) :
    let W₁ : Matrix (Fin 4) (Fin 4) ℝ := rowCirculant ![11 / 20, 1 / 20, 7 / 20, 1 / 20]
    let W₂ : Matrix (Fin 4) (Fin 4) ℝ := rowCirculant ![37 / 40, 1 / 40, 1 / 40, 1 / 40]
    let X₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 1, -1, -1] i
    W₁ ∈ doublyStochastic ℝ (Fin 4) ∧ W₂ ∈ doublyStochastic ℝ (Fin 4) ∧
      W₁.IsSymm ∧ W₂.IsSymm ∧
      consensusContractionRate W₁ = 4 / 5 ∧ consensusContractionRate W₂ = 9 / 10 ∧
      disagreementLevel X₀ = 1 ∧
      b₀ - normThresholdBudget W₁ W₂ 600 100 (1 / 4) X₀ b₀
          (totalConsensusSteps W₁ W₂ (1 / 4) (1 / 10) X₀) <
        adaptiveCostBound W₁ W₂ 600 100 (1 / 4) (1 / 10) X₀ ∧
      normThresholdBudget W₁ W₂ 600 100 (1 / 4) X₀ b₀
          (totalConsensusSteps W₁ W₂ (1 / 4) (1 / 10) X₀) ≠
        b₀ - adaptiveCostBound W₁ W₂ 600 100 (1 / 4) (1 / 10) X₀ := by
  intro W₁ W₂ X₀
  obtain ⟨hW₁, hW₂, hS₁, hS₂, hrate₁, hrate₂, hD₀, hmul, hK₁⟩ := fin4_errata_setup
  have hgt0 : (1 / 4 : ℝ) < disagreementLevel (normThresholdBelief W₁ W₂ (1 / 4) X₀ 0) := by
    rw [normThresholdBelief_zero, hD₀]; norm_num
  have hD₁ : disagreementLevel (normThresholdBelief W₁ W₂ (1 / 4) X₀ 1) ≤ 1 / 4 := by
    rw [normThresholdBelief_succ_of_gt hgt0, normThresholdBelief_zero, hmul,
      disagreementLevel_smul, hD₀]; norm_num
  have hsub_eq := sub_normThresholdBudget_totalConsensusSteps_eq hW₁ hW₂
    (by rw [hrate₁]; norm_num) (by rw [hrate₁]; norm_num) (by norm_num : (0 : ℝ) < 1 / 4) 600 100
    (1 / 10) X₀ b₀
  set K₁ := highPhaseSteps W₁ (1 / 4) X₀
  have hsum_lt :
      (∑ j ∈ Finset.range K₁,
          if (1 / 4 : ℝ) < disagreementLevel (normThresholdBelief W₁ W₂ (1 / 4) X₀ j)
          then (600 : ℝ) else 100) < (K₁ : ℝ) * 600 := by
    have hsplit : Finset.range K₁ = insert 0 (insert 1 (((Finset.range K₁).erase 0).erase 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_erase]; omega
    have hle_rest :
        (∑ j ∈ ((Finset.range K₁).erase 0).erase 1,
            if (1 / 4 : ℝ) < disagreementLevel (normThresholdBelief W₁ W₂ (1 / 4) X₀ j)
            then (600 : ℝ) else 100) ≤
          ∑ _j ∈ ((Finset.range K₁).erase 0).erase 1, (600 : ℝ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_; split_ifs <;> norm_num
    have hmem1 : 1 ∈ (Finset.range K₁).erase 0 := by simp; omega
    have hcard : (((Finset.range K₁).erase 0).erase 1).card = K₁ - 2 := by
      rw [Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem (by simp; omega),
        Finset.card_range]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [hgt0, ↓reduceIte, not_lt.mpr hD₁]
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hle_rest
    have hK₁_real : (2 : ℝ) ≤ K₁ := mod_cast hK₁
    have hcast : ((K₁ - 2 : ℕ) : ℝ) = (K₁ : ℝ) - 2 := by rw [Nat.cast_sub hK₁]; norm_num
    rw [hcast] at hle_rest; linarith
  have hcost_lt : b₀ - normThresholdBudget W₁ W₂ 600 100 (1 / 4) X₀ b₀
      (totalConsensusSteps W₁ W₂ (1 / 4) (1 / 10) X₀) <
      adaptiveCostBound W₁ W₂ 600 100 (1 / 4) (1 / 10) X₀ := by
    rw [hsub_eq, adaptiveCostBound_def]; linarith
  exact ⟨hW₁, hW₂, hS₁, hS₂, hrate₁, hrate₂, hD₀, hcost_lt, by linarith⟩

/-- Concrete symmetric row-circulant doubly stochastic witness on `Fin 4 × Fin 1` showing that
when `0 < c₁ < c₂` (`c₁ = 100`, `c₂ = 600`), an initial state `(X₀, b₀) ∈ Ω_cert` can incur a
strictly negative remaining budget `b_{K*} < 0` and miss `Ω_ε` at round `K*`. -/
theorem errata_inverted_cost_budget_fail :
    let W₁ : Matrix (Fin 4) (Fin 4) ℝ := rowCirculant ![11 / 20, 1 / 20, 7 / 20, 1 / 20]
    let W₂ : Matrix (Fin 4) (Fin 4) ℝ := rowCirculant ![37 / 40, 1 / 40, 1 / 40, 1 / 40]
    let X₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 1, -1, -1] i
    let b₀ : ℝ := certBudgetBound W₁ W₂ 100 600 (1 / 4) (1 / 10) (disagreementLevel X₀)
    W₁ ∈ doublyStochastic ℝ (Fin 4) ∧ W₂ ∈ doublyStochastic ℝ (Fin 4) ∧
      W₁.IsSymm ∧ W₂.IsSymm ∧
      consensusContractionRate W₁ = 4 / 5 ∧ consensusContractionRate W₂ = 9 / 10 ∧
      disagreementLevel X₀ = 1 ∧
      (X₀, b₀) ∈ consensusBudgetCertRegion (Fin 4) (Fin 1) W₁ W₂ 100 600 (1 / 4) (1 / 10) ∧
      normThresholdBudget W₁ W₂ 100 600 (1 / 4) X₀ b₀
          (totalConsensusSteps W₁ W₂ (1 / 4) (1 / 10) X₀) < 0 ∧
      normThresholdState W₁ W₂ 100 600 (1 / 4) X₀ b₀
          (totalConsensusSteps W₁ W₂ (1 / 4) (1 / 10) X₀) ∉
        epsConsensusSafeSet (Fin 4) (Fin 1) (1 / 10) := by
  intro W₁ W₂ X₀ b₀
  obtain ⟨hW₁, hW₂, hS₁, hS₂, hrate₁, hrate₂, hD₀, hmul, hK₁⟩ := fin4_errata_setup
  have hb₀_eq : b₀ = adaptiveCostBound W₁ W₂ 100 600 (1 / 4) (1 / 10) X₀ :=
    certBudgetBound_eq_adaptiveCostBound (by rw [hrate₁]; norm_num) (by rw [hrate₁]; norm_num)
      (by rw [hrate₂]; norm_num) (by rw [hrate₂]; norm_num) (by norm_num) (by norm_num)
      (by rw [hD₀]; norm_num) 100 600
  have hb₀_nonneg : 0 ≤ b₀ := by rw [hb₀_eq, adaptiveCostBound_def]; positivity
  have hcert :
      (X₀, b₀) ∈ consensusBudgetCertRegion (Fin 4) (Fin 1) W₁ W₂ 100 600 (1 / 4) (1 / 10) :=
    ⟨hb₀_nonneg, le_rfl⟩
  have hgt0 : (1 / 4 : ℝ) < disagreementLevel (normThresholdBelief W₁ W₂ (1 / 4) X₀ 0) := by
    rw [normThresholdBelief_zero, hD₀]; norm_num
  have hD₁ : disagreementLevel (normThresholdBelief W₁ W₂ (1 / 4) X₀ 1) ≤ 1 / 4 := by
    rw [normThresholdBelief_succ_of_gt hgt0, normThresholdBelief_zero, hmul,
      disagreementLevel_smul, hD₀]; norm_num
  have hsub_eq := sub_normThresholdBudget_totalConsensusSteps_eq hW₁ hW₂
    (by rw [hrate₁]; norm_num) (by rw [hrate₁]; norm_num) (by norm_num : (0 : ℝ) < 1 / 4) 100 600
    (1 / 10) X₀ b₀
  set K₁ := highPhaseSteps W₁ (1 / 4) X₀
  have hsum_eq :
      (∑ j ∈ Finset.range K₁,
          if (1 / 4 : ℝ) < disagreementLevel (normThresholdBelief W₁ W₂ (1 / 4) X₀ j)
          then (100 : ℝ) else 600) = 100 + ((K₁ - 1 : ℕ) : ℝ) * 600 := by
    have hsplit : Finset.range K₁ = insert 0 ((Finset.range K₁).erase 0) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_erase]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [hgt0, ↓reduceIte]; congr 1
    have hrest :
        (∑ j ∈ (Finset.range K₁).erase 0,
            if (1 / 4 : ℝ) < disagreementLevel (normThresholdBelief W₁ W₂ (1 / 4) X₀ j)
            then (100 : ℝ) else 600) = ∑ _j ∈ (Finset.range K₁).erase 0, (600 : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := by simp at hj; omega
      have hj_le : disagreementLevel (normThresholdBelief W₁ W₂ (1 / 4) X₀ j) ≤ 1 / 4 :=
        (disagreementLevel_normThresholdBelief_antitone hW₁ hW₂ (1 / 4) X₀ hj1).trans hD₁
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hj_le)
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (by simp; omega), Finset.card_range,
      nsmul_eq_mul]
  have hb_neg :
      normThresholdBudget W₁ W₂ 100 600 (1 / 4) X₀ b₀
        (totalConsensusSteps W₁ W₂ (1 / 4) (1 / 10) X₀) < 0 := by
    have hK₁_1 : 1 ≤ K₁ := by omega
    have hK₁_real : (2 : ℝ) ≤ K₁ := by exact_mod_cast hK₁
    have hcast : ((K₁ - 1 : ℕ) : ℝ) = (K₁ : ℝ) - 1 := by rw [Nat.cast_sub hK₁_1]; norm_num
    rw [hsum_eq, hcast] at hsub_eq
    rw [hb₀_eq, adaptiveCostBound_def] at hsub_eq ⊢; linarith
  have hnot_safe :
      normThresholdState W₁ W₂ 100 600 (1 / 4) X₀ b₀
          (totalConsensusSteps W₁ W₂ (1 / 4) (1 / 10) X₀) ∉
        epsConsensusSafeSet (Fin 4) (Fin 1) (1 / 10) := by
    rw [mem_epsConsensusSafeSet, normThresholdState_snd]
    exact fun h ↦ absurd h.2 (not_le_of_gt hb_neg)
  exact ⟨hW₁, hW₂, hS₁, hS₂, hrate₁, hrate₂, hD₀, hcert, hb_neg, hnot_safe⟩

private lemma fin5_unit_disagreement :
    let U : Matrix (Fin 5) (Fin 6) ℝ := Matrix.of fun i j ↦
      if j = 0 then ![1, 1, -1, -1, 0] i
      else if j = 1 then ![1 / 2, -1 / 2, 1 / 2, -1 / 2, 0] i else 0
    disagreementLevel U = 1 := by
  intro U
  refine disagreementLevel_eq_one_of_col_sum_zero (by decide) (fun j ↦ ?_) ?_
  · fin_cases j <;> simp [U, Fin.sum_univ_five]; norm_num
  · simp [U, Fin.sum_univ_five, Fin.sum_univ_six]; norm_num

private lemma fin5_quarter_half_setup :
    let W₁ : Matrix (Fin 5) (Fin 5) ℝ := rowCirculant ![2 / 5, 3 / 20, 3 / 20, 3 / 20, 3 / 20]
    let W₂ : Matrix (Fin 5) (Fin 5) ℝ := rowCirculant ![3 / 5, 1 / 10, 1 / 10, 1 / 10, 1 / 10]
    W₁ ∈ doublyStochastic ℝ (Fin 5) ∧ W₂ ∈ doublyStochastic ℝ (Fin 5) ∧
      W₁.IsSymm ∧ W₂.IsSymm ∧
      consensusContractionRate W₁ = 1 / 4 ∧ consensusContractionRate W₂ = 1 / 2 := by
  intro W₁ W₂
  obtain ⟨hW₁, hS₁, hrate₁⟩ := rowCirculant_uniform_eq (N := 5) (by decide) (μ := 1 / 4)
    (c := 3 / 20) (by norm_num) (by norm_num) (by norm_num)
    (w := ![2 / 5, 3 / 20, 3 / 20, 3 / 20, 3 / 20]) (fun j ↦ by fin_cases j <;> norm_num)
  obtain ⟨hW₂, hS₂, hrate₂⟩ := rowCirculant_uniform_eq (N := 5) (by decide) (μ := 1 / 2)
    (c := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
    (w := ![3 / 5, 1 / 10, 1 / 10, 1 / 10, 1 / 10]) (fun j ↦ by fin_cases j <;> norm_num)
  exact ⟨hW₁, hW₂, hS₁, hS₂, hrate₁, hrate₂⟩

/-- Concrete symmetric row-circulant doubly stochastic witness on `Fin 5 × Fin 6` (`0 < c₂ < c₁`,
`0 < b₀`, `0 < λ₁ < λ₂ < 1`, `0 < ε < D(X₀) < η`) showing that `(X₀, 50)` belongs to the unclamped
`consensusBudgetCertRegion` (`B*(D(X₀)) < 0 < 50`) while the trajectory never enters `Ω_ε`. -/
theorem errata_subthreshold_cert_vacuous :
    let W₁ : Matrix (Fin 5) (Fin 5) ℝ := rowCirculant ![2 / 5, 3 / 20, 3 / 20, 3 / 20, 3 / 20]
    let W₂ : Matrix (Fin 5) (Fin 5) ℝ := rowCirculant ![3 / 5, 1 / 10, 1 / 10, 1 / 10, 1 / 10]
    let U : Matrix (Fin 5) (Fin 6) ℝ := Matrix.of fun i j ↦
      if j = 0 then ![1, 1, -1, -1, 0] i
      else if j = 1 then ![1 / 2, -1 / 2, 1 / 2, -1 / 2, 0] i else 0
    let X₀ : Matrix (Fin 5) (Fin 6) ℝ := (1 / 9 : ℝ) • U
    W₁ ∈ doublyStochastic ℝ (Fin 5) ∧ W₂ ∈ doublyStochastic ℝ (Fin 5) ∧
      W₁.IsSymm ∧ W₂.IsSymm ∧
      consensusContractionRate W₁ = 1 / 4 ∧ consensusContractionRate W₂ = 1 / 2 ∧
      disagreementLevel X₀ = 1 / 9 ∧
      (X₀, 50) ∈ consensusBudgetCertRegion (Fin 5) (Fin 6) W₁ W₂ 600 100 (1 / 2) (1 / 10) ∧
      ∀ k : ℕ, normThresholdState W₁ W₂ 600 100 (1 / 2) X₀ 50 k ∉
        epsConsensusSafeSet (Fin 5) (Fin 6) (1 / 10) := by
  intro W₁ W₂ U X₀
  obtain ⟨hW₁, hW₂, hS₁, hS₂, hrate₁, hrate₂⟩ := fin5_quarter_half_setup
  have hD₀ : disagreementLevel X₀ = 1 / 9 := by
    rw [show X₀ = (1 / 9 : ℝ) • U from rfl, disagreementLevel_smul, fin5_unit_disagreement]
    norm_num
  have hc1 : ⌈Real.log ((1 / 2 : ℝ) / (1 / 9)) / Real.log (1 / 4)⌉ ≤ (-1 : ℤ) := by
    refine Int.ceil_le.mpr ?_; rw [div_le_iff_of_neg (Real.log_neg (by norm_num) (by norm_num))]
    have hinv : ((-1 : ℤ) : ℝ) * Real.log (1 / 4 : ℝ) = Real.log (4 : ℝ) := by
      have := Real.log_inv (4 : ℝ); norm_num at this ⊢; linarith
    rw [hinv]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hc2 : ⌈Real.log ((1 / 10 : ℝ) / (1 / 2)) / Real.log (1 / 2)⌉ ≤ (3 : ℤ) := by
    refine Int.ceil_le.mpr ?_; rw [div_le_iff_of_neg (Real.log_neg (by norm_num) (by norm_num))]
    have hpow : ((3 : ℤ) : ℝ) * Real.log (1 / 2 : ℝ) = Real.log (1 / 8 : ℝ) := by
      have := Real.log_pow (1 / 2 : ℝ) 3; norm_num at this ⊢; linarith
    rw [hpow]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hcert :
      (X₀, 50) ∈ consensusBudgetCertRegion (Fin 5) (Fin 6) W₁ W₂ 600 100 (1 / 2) (1 / 10) := by
    rw [mem_consensusBudgetCertRegion, certBudgetBound_def, hD₀, hrate₁, hrate₂]
    have hc1_r : (⌈Real.log ((1 / 2 : ℝ) / (1 / 9)) / Real.log (1 / 4)⌉ : ℝ) ≤ -1 := mod_cast hc1
    have hc2_r : (⌈Real.log ((1 / 10 : ℝ) / (1 / 2)) / Real.log (1 / 2)⌉ : ℝ) ≤ 3 := mod_cast hc2
    exact ⟨by norm_num, by linarith⟩
  refine ⟨hW₁, hW₂, hS₁, hS₂, hrate₁, hrate₂, hD₀, hcert, fun k ↦ ?_⟩
  cases k with
  | zero =>
    rw [mem_epsConsensusSafeSet, normThresholdState_fst, normThresholdBelief_zero, hD₀]; norm_num
  | succ m =>
    rw [mem_epsConsensusSafeSet, normThresholdState_snd]
    have hb_neg : normThresholdBudget W₁ W₂ 600 100 (1 / 2) X₀ 50 (m + 1) < 0 := by
      have hanti := (normThresholdBudget_strictAnti W₁ W₂ (c₁ := 600) (c₂ := 100) (by norm_num)
        (by norm_num) (1 / 2) X₀ 50).antitone (Nat.succ_le_succ (Nat.zero_le m))
      have hle0 : disagreementLevel (normThresholdBelief W₁ W₂ (1 / 2) X₀ 0) ≤ 1 / 2 := by
        rw [normThresholdBelief_zero, hD₀]; norm_num
      have hb1 : normThresholdBudget W₁ W₂ 600 100 (1 / 2) X₀ 50 1 < 0 := by
        rw [normThresholdBudget_succ_of_le hle0, normThresholdBudget_zero]; norm_num
      exact hanti.trans_lt hb1
    exact fun h ↦ absurd h.2 (not_le_of_gt hb_neg)

/-- Concrete symmetric row-circulant doubly stochastic witness on `Fin 5 × Fin 6` (`0 < c₂ < c₁`,
`log λ₁ / log λ₂ ≤ c₁ / c₂`, `0 < ε < η < D(X₀)`) refuting both `K* ≤ K_ring` and
`B* ≤ K_cmpl * c₁` due to ceiling rounding of `K₁` and `K₂`. -/
theorem errata_tradeoff_ring_and_cmpl_ceiling :
    let W₁ : Matrix (Fin 5) (Fin 5) ℝ := rowCirculant ![2 / 5, 3 / 20, 3 / 20, 3 / 20, 3 / 20]
    let W₂ : Matrix (Fin 5) (Fin 5) ℝ := rowCirculant ![3 / 5, 1 / 10, 1 / 10, 1 / 10, 1 / 10]
    let X₀ : Matrix (Fin 5) (Fin 6) ℝ := Matrix.of fun i j ↦
      if j = 0 then ![1, 1, -1, -1, 0] i
      else if j = 1 then ![1 / 2, -1 / 2, 1 / 2, -1 / 2, 0] i else 0
    W₁ ∈ doublyStochastic ℝ (Fin 5) ∧ W₂ ∈ doublyStochastic ℝ (Fin 5) ∧
      W₁.IsSymm ∧ W₂.IsSymm ∧
      consensusContractionRate W₁ = 1 / 4 ∧ consensusContractionRate W₂ = 1 / 2 ∧
      Real.log (consensusContractionRate W₁) / Real.log (consensusContractionRate W₂) ≤
        (600 : ℝ) / 100 ∧
      disagreementLevel X₀ = 1 ∧
      ringRounds W₂ (3 / 5) X₀ < totalConsensusSteps W₁ W₂ (9 / 10) (3 / 5) X₀ ∧
      (completeRounds W₁ (3 / 5) X₀ : ℝ) * 600 <
        adaptiveCostBound W₁ W₂ 600 100 (9 / 10) (3 / 5) X₀ := by
  intro W₁ W₂ X₀
  obtain ⟨hW₁, hW₂, hS₁, hS₂, hrate₁, hrate₂⟩ := fin5_quarter_half_setup
  have hD₀ : disagreementLevel X₀ = 1 := fin5_unit_disagreement
  have hratio :
      Real.log (consensusContractionRate W₁) / Real.log (consensusContractionRate W₂) ≤
        (600 : ℝ) / 100 := by
    rw [hrate₁, hrate₂, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    rw [mul_div_cancel_right₀ _ (Real.log_neg (by norm_num) (by norm_num)).ne]; norm_num
  have hK₁ : highPhaseSteps W₁ (9 / 10) X₀ = 1 := by
    rw [highPhaseSteps_def, hD₀, hrate₁, div_one]; norm_num [ceil_log_div_eq_one]
  have hK₂ : lowPhaseSteps W₂ (9 / 10) (3 / 5) = 1 := by
    rw [lowPhaseSteps_def, hrate₂]; norm_num [ceil_log_div_eq_one]
  have hKr : ringRounds W₂ (3 / 5) X₀ = 1 := by
    rw [ringRounds_def, hD₀, hrate₂, div_one]; norm_num [ceil_log_div_eq_one]
  have hKc : completeRounds W₁ (3 / 5) X₀ = 1 := by
    rw [completeRounds_def, hD₀, hrate₁, div_one]; norm_num [ceil_log_div_eq_one]
  refine ⟨hW₁, hW₂, hS₁, hS₂, hrate₁, hrate₂, hratio, hD₀, ?_, ?_⟩
  · rw [totalConsensusSteps_def, hK₁, hK₂, hKr]; norm_num
  · rw [adaptiveCostBound_def, hK₁, hK₂, hKc]; norm_num

/-- Concrete symmetric row-circulant doubly stochastic witness on `Fin 5 × Fin 6` (`0 < c₂ < c₁`,
`log λ₁ / log λ₂ < c₁ / c₂`, `0 < ε < η < D(X₀)`) refuting `K_ring * c₂ ≤ B*` due to ceiling
rounding of `K_ring`. -/
theorem errata_tradeoff_ring_cost_ceiling :
    let W₁ : Matrix (Fin 5) (Fin 5) ℝ := rowCirculant ![3 / 10, 7 / 40, 7 / 40, 7 / 40, 7 / 40]
    let W₂ : Matrix (Fin 5) (Fin 5) ℝ := rowCirculant ![2 / 5, 3 / 20, 3 / 20, 3 / 20, 3 / 20]
    let X₀ : Matrix (Fin 5) (Fin 6) ℝ := Matrix.of fun i j ↦
      if j = 0 then ![1, 1, -1, -1, 0] i
      else if j = 1 then ![1 / 2, -1 / 2, 1 / 2, -1 / 2, 0] i else 0
    W₁ ∈ doublyStochastic ℝ (Fin 5) ∧ W₂ ∈ doublyStochastic ℝ (Fin 5) ∧
      W₁.IsSymm ∧ W₂.IsSymm ∧
      consensusContractionRate W₁ = 1 / 8 ∧ consensusContractionRate W₂ = 1 / 4 ∧
      Real.log (consensusContractionRate W₁) / Real.log (consensusContractionRate W₂) <
        (160 : ℝ) / 100 ∧
      disagreementLevel X₀ = 1 ∧
      adaptiveCostBound W₁ W₂ 160 100 (1 / 8) (1 / 24) X₀ <
        (ringRounds W₂ (1 / 24) X₀ : ℝ) * 100 := by
  intro W₁ W₂ X₀
  obtain ⟨hW₁, hS₁, hrate₁⟩ := rowCirculant_uniform_eq (N := 5) (by decide) (μ := 1 / 8)
    (c := 7 / 40) (by norm_num) (by norm_num) (by norm_num)
    (w := ![3 / 10, 7 / 40, 7 / 40, 7 / 40, 7 / 40]) (fun j ↦ by fin_cases j <;> norm_num)
  obtain ⟨hW₂, hS₂, hrate₂⟩ := rowCirculant_uniform_eq (N := 5) (by decide) (μ := 1 / 4)
    (c := 3 / 20) (by norm_num) (by norm_num) (by norm_num)
    (w := ![2 / 5, 3 / 20, 3 / 20, 3 / 20, 3 / 20]) (fun j ↦ by fin_cases j <;> norm_num)
  have hD₀ : disagreementLevel X₀ = 1 := fin5_unit_disagreement
  have hratio :
      Real.log (consensusContractionRate W₁) / Real.log (consensusContractionRate W₂) <
        (160 : ℝ) / 100 := by
    rw [hrate₁, hrate₂, show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 by norm_num,
      show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.log_pow, Real.log_pow]
    have hne : Real.log (1 / 2 : ℝ) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
    field_simp [hne]; norm_num
  have hK₁ : highPhaseSteps W₁ (1 / 8) X₀ = 1 := by
    rw [highPhaseSteps_def, hD₀, hrate₁, div_one]; norm_num [ceil_log_div_eq_one]
  have hK₂ : lowPhaseSteps W₂ (1 / 8) (1 / 24) = 1 := by
    rw [lowPhaseSteps_def, hrate₂]; norm_num [ceil_log_div_eq_one]
  have hKr : 3 ≤ ringRounds W₂ (1 / 24) X₀ := by
    have hpow := pow_ringRounds_mul_le (W₂ := W₂) (ε := 1 / 24) (by norm_num)
      (by rw [hrate₂]; norm_num) (by rw [hrate₂]; norm_num) X₀
    rw [hrate₂, hD₀, mul_one] at hpow
    by_contra hlt; push Not at hlt
    interval_cases ringRounds W₂ (1 / 24) X₀ <;> norm_num at hpow
  refine ⟨hW₁, hW₂, hS₁, hS₂, hrate₁, hrate₂, hratio, hD₀, ?_⟩
  rw [adaptiveCostBound_def, hK₁, hK₂]
  have hKr_r : (3 : ℝ) ≤ ringRounds W₂ (1 / 24) X₀ := by exact_mod_cast hKr
  linarith

end ErrataCounterexamples

end Papers.arxiv_2608_25099
