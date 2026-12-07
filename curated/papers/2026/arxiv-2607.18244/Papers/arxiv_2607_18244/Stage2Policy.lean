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

public import Papers.arxiv_2607_18244.Stage1Screening
public import Papers.arxiv_2607_18244.Stage2Bandwidth
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Stage 2 Threshold Scheduling Optimality, Lagrangian Sufficiency, and End-to-End PRADA

This module formalizes the threshold scheduling policy theorems, zero-price special-case analysis,
Everett-type Lagrangian sufficiency, joint discrete-action and continuous-bandwidth optimality,
two-stage local screening consistency, and a multi-user end-to-end non-vacuity witness from
Section IV-B and Appendix B of Tianji He, Yulin Shao, and Fen Hou, *Accelerating Heterogeneous
Agent Collaboration in Dynamic Edge Networks* (`arXiv:2607.18244v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2607.18244».thm_stage2_competitive_lagrangian_max`,
  `Papers.«arxiv-2607.18244».thm_stage2_competitive_unique`,
  `Papers.«arxiv-2607.18244».thm_stage2_competitive_total_lagrangian_max`,
  `Papers.«arxiv-2607.18244».IsStage2Feasible.card_lt_of_exists_two`:
  competitive-admission Lagrangian maximization, strict uniqueness, and slot positivity.
* `Papers.«arxiv-2607.18244».thm_stage2_fully_occupied_infeasible_two`,
  `Papers.«arxiv-2607.18244».thm_stage2_fully_occupied_optimal`,
  `Papers.«arxiv-2607.18244».thm_stage2_fully_occupied_primal_optimal`,
  `Papers.«arxiv-2607.18244».fullyOccupiedThresholdAction_zero_price_eq`,
  `Papers.«arxiv-2607.18244».competitiveThresholdAction_eq_fullyOccupied_of_gt`:
  full-occupancy infeasibility of `2`, primal optimality, zero-price rule, and high-price limit.
* `Papers.«arxiv-2607.18244».thm_stage2_abundant_concurrency_nonbinding`,
  `Papers.«arxiv-2607.18244».thm_stage2_abundant_complementary_slackness_eq_zero`,
  `Papers.«arxiv-2607.18244».thm_stage2_abundant_nonqueuing_optimal`,
  `Papers.«arxiv-2607.18244».thm_stage2_abundant_repaired_optimal`,
  `Papers.«arxiv-2607.18244».exists_stage2_abundant_queue_strictly_better`,
  `Papers.«arxiv-2607.18244».thm_stage2_abundant_uncontested_primal_optimal`:
  abundant-capacity non-binding concurrency, `lamS = 0` slackness, repaired optimality, and
  sharpness of `0 ≤ wBar`.
* `Papers.«arxiv-2607.18244».stage2DynamicModifiedQ`,
  `Papers.«arxiv-2607.18244».thm_stage2_lagrangian_sufficiency`,
  `Papers.«arxiv-2607.18244».thm_stage2_joint_threshold_bandwidth_optimal`:
  bandwidth-dependent modified action values, Everett sufficiency, and joint `(α, B)` optimality.
* `Papers.«arxiv-2607.18244».stage2_local_optimal_of_coarse_local`,
  `Papers.«arxiv-2607.18244».exists_end_to_end_prada_schedule`:
  two-stage local screening consistency and four-user dynamic edge network witness.

## Source correspondence

* Theorem 2(1) (`\label{thm:stage2_policy}`, `\label{eq:case1_rule}`, `Main.tex:598-611,
  958-1022`): `stage2RequestLagrangian_two_ge_iff`, `thm_stage2_competitive_lagrangian_max`,
  `thm_stage2_competitive_unique`, `thm_stage2_competitive_total_lagrangian_max`,
  `IsStage2Feasible.card_lt_of_exists_two`.
* Theorem 2(2) and Remark 2 (`\label{thm:stage2_policy}`, `\label{eq:case2_rule}`,
  `Main.tex:613-620, 654-666, 1024-1038`): `thm_stage2_fully_occupied_infeasible_two`,
  `thm_stage2_fully_occupied_optimal`, `thm_stage2_fully_occupied_primal_optimal`,
  `fullyOccupiedThresholdAction_zero_price_eq`, `competitiveThresholdAction_eq_fullyOccupied_of_gt`.
* Theorem 2(3) (`\label{thm:stage2_policy}`, `\label{eq:case3_rule_new}`, `Main.tex:622-630,
  1040-1060`): `thm_stage2_abundant_concurrency_nonbinding`,
  `thm_stage2_abundant_complementary_slackness_eq_zero`, `thm_stage2_abundant_nonqueuing_optimal`,
  `queueGainWBar_zero_price_nonneg`, `thm_stage2_abundant_repaired_optimal`,
  `exists_stage2_abundant_queue_strictly_better`, `thm_stage2_abundant_uncontested_primal_optimal`.
* Lagrangian sufficiency and joint bandwidth-action optimality (`\label{eq:stage2_optimization}`,
  `\label{eq:lagrangian_stage2}`, `\label{eq:optimal_bandwidth_stage2}`, `Main.tex:545-586, 600`):
  `stage2DynamicModifiedQ`, `stage2Lagrangian_eq_primalObj_of_complementary_slackness`,
  `thm_stage2_lagrangian_sufficiency`, `thm_stage2_joint_threshold_bandwidth_optimal`.
* Two-stage synthesis (`\label{thm:1}`, `\label{eq:pre_action_new}`,
  `\label{eq:adv_identity_stage2}`, `Main.tex:415-478, 531-650`):
  `stage2ModifiedQ_zero_tau_eq_stage1TrueQ`, `stage2_local_optimal_of_coarse_local`,
  `exists_end_to_end_prada_schedule`.

## Mathematical remarks

In Theorem 2 (`\label{thm:stage2_policy}`), primal feasibility of immediate admission in Case 1
requires
available server slots `mInService.card < M` (separating Case 1 from Case 2's
`mInService.card = M`), Case 3 over `{0, 1, 2}` at `lamS = 0` requires `0 ≤ wBar` (or restriction
to `{0, 2}`) with strict `oCand.card < M - mInService.card` needed for complementary slackness
alone to force `lamS = 0`, and primal optimality from Lagrangian maximization holds under
Everett's primal-feasibility and complementary-slackness conditions
(`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2607_18244

open scoped ENNReal NNReal

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ α : Fin 3, P α := fun α ↦ by
  fin_cases α
  · exact h0
  · exact h1
  · exact h2

private lemma fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-! ### Case 1: Competitive Admission Threshold Optimality -/

section CompetitiveAdmission

/-- Immediate server admission (`2`) weakly dominates both local execution (`0`) and queue
placement (`1`) in the per-request Lagrangian if and only if `lamS ≤ min wBar w`. -/
theorem stage2RequestLagrangian_two_ge_iff (qCoarse : Fin 2 → ℝ) (β tc tq τ lamS μ bw : ℝ) :
    (stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw 1 ≤
        stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw 2 ∧
      stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw 0 ≤
        stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw 2) ↔
      lamS ≤ min (queueGainWBar β tq μ bw) (offloadGainW qCoarse β tc μ bw) := by
  have h21 := stage2RequestLagrangian_two_sub_one qCoarse β tc tq τ lamS μ bw
  have h20 := stage2RequestLagrangian_two_sub_zero qCoarse β tc tq τ lamS μ bw
  rw [le_min_iff]
  exact ⟨fun ⟨h1, h0⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hb, hw⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Per-request Lagrangian optimality of `competitiveThresholdAction` across all `α : Fin 3`. -/
theorem thm_stage2_competitive_lagrangian_max (qCoarse : Fin 2 → ℝ)
    (β tc tq τ lamS μ bw : ℝ) (α : Fin 3) :
    stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw α ≤
      stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw
        (competitiveThresholdAction (offloadGainW qCoarse β tc μ bw)
          (queueGainWBar β tq μ bw) lamS) := by
  set w := offloadGainW qCoarse β tc μ bw
  set wBar := queueGainWBar β tq μ bw
  have h21 := stage2RequestLagrangian_two_sub_one qCoarse β tc tq τ lamS μ bw
  have h20 := stage2RequestLagrangian_two_sub_zero qCoarse β tc tq τ lamS μ bw
  have h10 := stage2RequestLagrangian_one_sub_zero qCoarse β tc tq τ lamS μ bw
  revert α
  refine fin3_forall (P := fun αStar ↦ competitiveThresholdAction w wBar lamS = αStar →
    ∀ α : Fin 3, stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw α ≤
      stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw αStar)
    (fun h0 ↦ ?_) (fun h1 ↦ ?_) (fun h2 ↦ ?_) (competitiveThresholdAction w wBar lamS) rfl
  · obtain ⟨hl, hb⟩ := competitiveThresholdAction_eq_zero_iff.mp h0
    exact fin3_forall le_rfl (by linarith) (by linarith)
  · obtain ⟨hl, hb⟩ := competitiveThresholdAction_eq_one_iff.mp h1
    exact fin3_forall (by linarith) le_rfl (by linarith)
  · obtain ⟨hb, hw⟩ := le_min_iff.mp (competitiveThresholdAction_eq_two_iff.mp h2)
    exact fin3_forall (by linarith) (by linarith) le_rfl

/-- Strict uniqueness of the competitive threshold maximizer away from threshold ties: `2` strictly
dominates `α ≠ 2` when `lamS < min wBar w`, `1` strictly dominates `α ≠ 1` when `wBar < lamS` and
`wBar < w`, and `0` strictly dominates `α ≠ 0` when `w < lamS` and `w < wBar`. -/
theorem thm_stage2_competitive_unique (qCoarse : Fin 2 → ℝ) (β tc tq τ lamS μ bw : ℝ) :
    (lamS < min (queueGainWBar β tq μ bw) (offloadGainW qCoarse β tc μ bw) →
      competitiveThresholdAction (offloadGainW qCoarse β tc μ bw)
          (queueGainWBar β tq μ bw) lamS = 2 ∧
        ∀ α : Fin 3, α ≠ 2 →
          stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw α <
            stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw 2) ∧
    (queueGainWBar β tq μ bw < lamS →
      queueGainWBar β tq μ bw < offloadGainW qCoarse β tc μ bw →
      competitiveThresholdAction (offloadGainW qCoarse β tc μ bw)
          (queueGainWBar β tq μ bw) lamS = 1 ∧
        ∀ α : Fin 3, α ≠ 1 →
          stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw α <
            stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw 1) ∧
    (offloadGainW qCoarse β tc μ bw < lamS →
      offloadGainW qCoarse β tc μ bw < queueGainWBar β tq μ bw →
      competitiveThresholdAction (offloadGainW qCoarse β tc μ bw)
          (queueGainWBar β tq μ bw) lamS = 0 ∧
        ∀ α : Fin 3, α ≠ 0 →
          stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw α <
            stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw 0) := by
  have h21 := stage2RequestLagrangian_two_sub_one qCoarse β tc tq τ lamS μ bw
  have h20 := stage2RequestLagrangian_two_sub_zero qCoarse β tc tq τ lamS μ bw
  have h10 := stage2RequestLagrangian_one_sub_zero qCoarse β tc tq τ lamS μ bw
  refine ⟨fun hmin ↦ ?_, fun hlam hw ↦ ?_, fun hlam hw ↦ ?_⟩
  · obtain ⟨hb, hw⟩ := lt_min_iff.mp hmin
    exact ⟨competitiveThresholdAction_eq_two_iff.mpr hmin.le,
      fin3_forall (fun _ ↦ by linarith) (fun _ ↦ by linarith) (fun h ↦ (h rfl).elim)⟩
  · exact ⟨competitiveThresholdAction_eq_one_iff.mpr ⟨hlam, hw.le⟩,
      fin3_forall (fun _ ↦ by linarith) (fun h ↦ (h rfl).elim) (fun _ ↦ by linarith)⟩
  · exact ⟨competitiveThresholdAction_eq_zero_iff.mpr ⟨hlam, hw⟩,
      fin3_forall (fun h ↦ (h rfl).elim) (fun _ ↦ by linarith) (fun _ ↦ by linarith)⟩

/-- Aggregate Lagrangian maximization over `oCand` for fixed bandwidth `bw` by pointwise
`competitiveThresholdAction`. -/
theorem thm_stage2_competitive_total_lagrangian_max {ι : Type*}
    (oCand mInService : Finset ι) (M : ℕ) (B : ℝ) (qCoarse : ι → Fin 2 → ℝ) (β : ℝ)
    (tc tq τ : ι → ℝ) (lamS μ : ℝ) (bw : ι → ℝ) (α : ι → Fin 3) :
    stage2Lagrangian oCand mInService M B
        (fun i ↦ stage2ModifiedQ (qCoarse i) β (tc i) (tq i) (τ i)) lamS μ α bw ≤
      stage2Lagrangian oCand mInService M B
        (fun i ↦ stage2ModifiedQ (qCoarse i) β (tc i) (tq i) (τ i)) lamS μ
        (fun i ↦ competitiveThresholdAction (offloadGainW (qCoarse i) β (tc i) μ (bw i))
          (queueGainWBar β (tq i) μ (bw i)) lamS) bw := by
  rw [stage2Lagrangian_eq_sum_requestLagrangian, stage2Lagrangian_eq_sum_requestLagrangian]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ oCand) ↦
    thm_stage2_competitive_lagrangian_max (qCoarse i) β (tc i) (tq i) (τ i) lamS μ (bw i) (α i)
  linarith

/-- Any Stage-2 feasible schedule admitting at least one candidate immediately (`α i = 2`) requires
available server capacity `mInService.card < M`. -/
theorem IsStage2Feasible.card_lt_of_exists_two {ι : Type*} {oCand mInService : Finset ι}
    {M : ℕ} {B : ℝ} {α : ι → Fin 3} {bw : ι → ℝ}
    (hFeas : IsStage2Feasible oCand mInService M B α bw) (hAdm : ∃ i ∈ oCand, α i = 2) :
    mInService.card < M := by
  obtain ⟨i, hi, hαi⟩ := hAdm
  have hpos : 0 < (admittedSet oCand α).card :=
    Finset.card_pos.mpr ⟨i, mem_admittedSet_iff.mpr ⟨hi, hαi⟩⟩
  exact Nat.lt_of_sub_pos (lt_of_lt_of_le hpos (isStage2Feasible_iff.mp hFeas).2.1)

end CompetitiveAdmission

/-! ### Case 2: Fully Occupied Server Optimality and Zero-Price Specialization -/

section FullyOccupiedServer

/-- When all `M` server slots are occupied (`mInService.card = M`), no candidate `i ∈ oCand` can
receive immediate admission (`2`) under any Stage-2 feasible schedule. -/
theorem thm_stage2_fully_occupied_infeasible_two {ι : Type*}
    {oCand mInService : Finset ι} {M : ℕ} {B : ℝ} {α : ι → Fin 3} {bw : ι → ℝ}
    (hFull : mInService.card = M) (hFeas : IsStage2Feasible oCand mInService M B α bw)
    {i : ι} (hi : i ∈ oCand) : α i ≠ 2 := by
  intro hα
  have hle := (isStage2Feasible_iff.mp hFeas).2.1
  rw [hFull, Nat.sub_self] at hle
  have hemp : admittedSet oCand α = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
  have hmem : i ∈ admittedSet oCand α := mem_admittedSet_iff.mpr ⟨hi, hα⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty i hmem

private lemma stage2RequestLagrangian_eq_of_ne_two (qMod : Fin 3 → ℝ) (lamS μ bw : ℝ)
    {α : Fin 3} (hα : α ≠ 2) : stage2RequestLagrangian qMod lamS μ bw α = qMod α :=
  fin3_forall (P := fun a ↦ a ≠ 2 → stage2RequestLagrangian qMod lamS μ bw a = qMod a)
    (fun _ ↦ stage2RequestLagrangian_zero qMod lamS μ bw)
    (fun _ ↦ stage2RequestLagrangian_one qMod lamS μ bw) (fun h ↦ (h rfl).elim) α hα

/-- Among feasible non-immediate actions (`α ≠ 2`), `fullyOccupiedThresholdAction` maximizes both
`stage2ModifiedQ` and `stage2RequestLagrangian`. -/
theorem thm_stage2_fully_occupied_optimal (qCoarse : Fin 2 → ℝ)
    (β tc tq τ lamS μ bw : ℝ) {α : Fin 3} (hα : α ≠ 2) :
    stage2ModifiedQ qCoarse β tc tq τ α ≤
        stage2ModifiedQ qCoarse β tc tq τ
          (fullyOccupiedThresholdAction (offloadGainW qCoarse β tc μ bw)
            (queueGainWBar β tq μ bw)) ∧
      stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw α ≤
        stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw
          (fullyOccupiedThresholdAction (offloadGainW qCoarse β tc μ bw)
            (queueGainWBar β tq μ bw)) := by
  set w := offloadGainW qCoarse β tc μ bw
  set wBar := queueGainWBar β tq μ bw
  have h10 := stage2ModifiedQ_one_sub_zero qCoarse β tc tq τ μ bw
  have hQ : stage2ModifiedQ qCoarse β tc tq τ α ≤
      stage2ModifiedQ qCoarse β tc tq τ (fullyOccupiedThresholdAction w wBar) := by
    by_cases hw : wBar ≤ w
    · rw [fullyOccupiedThresholdAction_eq_one_iff.mpr hw]
      exact fin3_forall (P := fun a ↦ a ≠ 2 →
          stage2ModifiedQ qCoarse β tc tq τ a ≤ stage2ModifiedQ qCoarse β tc tq τ 1)
        (fun _ ↦ by linarith) (fun _ ↦ le_rfl) (fun h ↦ (h rfl).elim) α hα
    · rw [fullyOccupiedThresholdAction_eq_zero_iff.mpr (lt_of_not_ge hw)]
      exact fin3_forall (P := fun a ↦ a ≠ 2 →
          stage2ModifiedQ qCoarse β tc tq τ a ≤ stage2ModifiedQ qCoarse β tc tq τ 0)
        (fun _ ↦ le_rfl) (fun _ ↦ by linarith) (fun h ↦ (h rfl).elim) α hα
  refine ⟨hQ, ?_⟩
  rw [stage2RequestLagrangian_eq_of_ne_two _ lamS μ bw hα,
    stage2RequestLagrangian_eq_of_ne_two _ lamS μ bw (fullyOccupiedThresholdAction_ne_two w wBar)]
  exact hQ

/-- Global constrained primal optimality under `mInService.card = M` and `0 ≤ B`: pointwise
`fullyOccupiedThresholdAction` is Stage-2 feasible and maximizes `stage2PrimalObj` over all
Stage-2 feasible pairs `(α, bw)`. -/
theorem thm_stage2_fully_occupied_primal_optimal {ι : Type*}
    (oCand mInService : Finset ι) {M : ℕ} {B : ℝ} (qCoarse : ι → Fin 2 → ℝ) (β : ℝ)
    (tc tq τ : ι → ℝ) (μ : ℝ) (bwRef : ι → ℝ) (hFull : mInService.card = M) (hB : 0 ≤ B) :
    IsStage2Feasible oCand mInService M B
        (fun i ↦ fullyOccupiedThresholdAction (offloadGainW (qCoarse i) β (tc i) μ (bwRef i))
          (queueGainWBar β (tq i) μ (bwRef i))) bwRef ∧
      ∀ (α : ι → Fin 3) (bw : ι → ℝ), IsStage2Feasible oCand mInService M B α bw →
        stage2PrimalObj oCand (fun i ↦ stage2ModifiedQ (qCoarse i) β (tc i) (tq i) (τ i)) α ≤
          stage2PrimalObj oCand (fun i ↦ stage2ModifiedQ (qCoarse i) β (tc i) (tq i) (τ i))
            (fun i ↦ fullyOccupiedThresholdAction (offloadGainW (qCoarse i) β (tc i) μ (bwRef i))
              (queueGainWBar β (tq i) μ (bwRef i))) := by
  set αStar : ι → Fin 3 := fun i ↦
    fullyOccupiedThresholdAction (offloadGainW (qCoarse i) β (tc i) μ (bwRef i))
      (queueGainWBar β (tq i) μ (bwRef i))
  have hemp : admittedSet oCand αStar = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun _ hi ↦
      fullyOccupiedThresholdAction_ne_two _ _ (mem_admittedSet_iff.mp hi).2
  refine ⟨?_, fun α bw hFeas ↦ ?_⟩
  · rw [isStage2Feasible_iff, hemp]
    exact ⟨hFull.le, Nat.zero_le _, by simp, by simpa using hB⟩
  · rw [stage2PrimalObj_def, stage2PrimalObj_def]
    exact Finset.sum_le_sum fun i hi ↦
      (thm_stage2_fully_occupied_optimal (qCoarse i) β (tc i) (tq i) (τ i) 0 μ (bwRef i)
        (thm_stage2_fully_occupied_infeasible_two hFull hFeas hi)).1

/-- Zero-price characterization under full server occupancy: at `μ = 0` and reference bandwidth
`B`, `fullyOccupiedThresholdAction` compares `β * tq` directly against `zeroPriceGainW0`. -/
theorem fullyOccupiedThresholdAction_zero_price_eq (qCoarse : Fin 2 → ℝ) (β numTokens tq B γ : ℝ) :
    fullyOccupiedThresholdAction (offloadGainW qCoarse β (commDelay numTokens B γ) 0 B)
        (queueGainWBar β tq 0 B) =
      if β * tq ≤ zeroPriceGainW0 qCoarse β numTokens B γ then 1 else 0 := by
  rw [offloadGainW_zero_price_eq_zeroPriceGainW0, queueGainWBar_def, zero_mul, sub_zero,
    fullyOccupiedThresholdAction_def]

/-- When `max wBar w < lamS`, `competitiveThresholdAction` coincides with
`fullyOccupiedThresholdAction`. -/
theorem competitiveThresholdAction_eq_fullyOccupied_of_gt {w wBar lamS : ℝ}
    (hlam : max wBar w < lamS) :
    competitiveThresholdAction w wBar lamS = fullyOccupiedThresholdAction w wBar := by
  obtain ⟨hwBar, hw⟩ := max_lt_iff.mp hlam
  by_cases hle : wBar ≤ w
  · rw [competitiveThresholdAction_eq_one_iff.mpr ⟨hwBar, hle⟩,
      fullyOccupiedThresholdAction_eq_one_iff.mpr hle]
  · have hlt : w < wBar := lt_of_not_ge hle
    rw [competitiveThresholdAction_eq_zero_iff.mpr ⟨hw, hlt⟩,
      fullyOccupiedThresholdAction_eq_zero_iff.mpr hlt]

end FullyOccupiedServer

/-! ### Case 3: Abundant Server Capacity and Repaired Threshold Optimality -/

section AbundantServerCapacity

/-- Under abundant residual server capacity (`mInService.card ≤ M` and `oCand.card ≤ M -
mInService.card`), server concurrency is non-binding for every action profile `α`. -/
theorem thm_stage2_abundant_concurrency_nonbinding {ι : Type*}
    {oCand mInService : Finset ι} {M : ℕ}
    (hM : mInService.card ≤ M) (hAbund : oCand.card ≤ M - mInService.card) (α : ι → Fin 3) :
    (admittedSet oCand α).card ≤ M - mInService.card ∧
      (admittedSet oCand α).card + mInService.card ≤ M := by
  have hRes := (Finset.card_le_card (admittedSet_subset oCand α)).trans hAbund
  exact ⟨hRes, Nat.add_le_of_le_sub hM hRes⟩

/-- When `oCand.card < M - mInService.card`, the server concurrency slack is strictly negative for
every `α`, so complementary slackness forces `lamS = 0`. -/
theorem thm_stage2_abundant_complementary_slackness_eq_zero {ι : Type*}
    {oCand mInService : Finset ι} {M : ℕ} {α : ι → Fin 3} {lamS : ℝ}
    (hStrict : oCand.card < M - mInService.card)
    (hCS : lamS * (((admittedSet oCand α).card : ℝ) - ((M - mInService.card : ℕ) : ℝ)) = 0) :
    lamS = 0 := by
  have hlt : ((admittedSet oCand α).card : ℝ) < ((M - mInService.card : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (lt_of_le_of_lt (Finset.card_le_card (admittedSet_subset oCand α)) hStrict)
  exact (mul_eq_zero.mp hCS).resolve_right (sub_ne_zero.mpr hlt.ne)

/-- At `lamS = 0`, `abundantThresholdAction` maximizes `stage2RequestLagrangian` across all
non-queuing actions `α ≠ 1`. -/
theorem thm_stage2_abundant_nonqueuing_optimal (qCoarse : Fin 2 → ℝ)
    (β tc tq τ μ bw : ℝ) {α : Fin 3} (hα : α ≠ 1) :
    stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) 0 μ bw α ≤
      stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) 0 μ bw
        (abundantThresholdAction (offloadGainW qCoarse β tc μ bw)) := by
  set w := offloadGainW qCoarse β tc μ bw
  have h20 := stage2RequestLagrangian_two_sub_zero qCoarse β tc tq τ 0 μ bw
  by_cases hw : 0 ≤ w
  · rw [abundantThresholdAction_eq_two_iff.mpr hw]
    exact fin3_forall (P := fun a ↦ a ≠ 1 →
        stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) 0 μ bw a ≤
          stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) 0 μ bw 2)
      (fun _ ↦ by linarith) (fun h ↦ (h rfl).elim) (fun _ ↦ le_rfl) α hα
  · rw [abundantThresholdAction_eq_zero_iff.mpr (lt_of_not_ge hw)]
    exact fin3_forall (P := fun a ↦ a ≠ 1 →
        stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) 0 μ bw a ≤
          stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) 0 μ bw 0)
      (fun _ ↦ le_rfl) (fun h ↦ (h rfl).elim) (fun _ ↦ by linarith) α hα

/-- At zero bandwidth price `μ = 0`, `0 ≤ β` and `0 ≤ tq` imply `0 ≤ queueGainWBar β tq 0 bw`. -/
theorem queueGainWBar_zero_price_nonneg {β tq : ℝ} (bw : ℝ) (hβ : 0 ≤ β) (htq : 0 ≤ tq) :
    0 ≤ queueGainWBar β tq 0 bw := by
  rw [queueGainWBar_def, zero_mul, sub_zero]; exact mul_nonneg hβ htq

/-- Repaired full-action optimality under abundant server capacity (`lamS = 0`): when `0 ≤
queueGainWBar β tq μ bw`, `abundantThresholdAction` equals `competitiveThresholdAction` at
`lamS = 0` and maximizes `stage2RequestLagrangian` over all `α : Fin 3`. -/
theorem thm_stage2_abundant_repaired_optimal (qCoarse : Fin 2 → ℝ)
    (β tc tq τ μ bw : ℝ) (hwBar : 0 ≤ queueGainWBar β tq μ bw) :
    abundantThresholdAction (offloadGainW qCoarse β tc μ bw) =
        competitiveThresholdAction (offloadGainW qCoarse β tc μ bw)
          (queueGainWBar β tq μ bw) 0 ∧
      ∀ α : Fin 3,
        stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) 0 μ bw α ≤
          stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) 0 μ bw
            (abundantThresholdAction (offloadGainW qCoarse β tc μ bw)) := by
  set w := offloadGainW qCoarse β tc μ bw
  set wBar := queueGainWBar β tq μ bw
  have hEq : abundantThresholdAction w = competitiveThresholdAction w wBar 0 := by
    by_cases hw : 0 ≤ w
    · rw [abundantThresholdAction_eq_two_iff.mpr hw,
        competitiveThresholdAction_eq_two_iff.mpr (le_min hwBar hw)]
    · have hlt : w < 0 := lt_of_not_ge hw
      rw [abundantThresholdAction_eq_zero_iff.mpr hlt,
        competitiveThresholdAction_eq_zero_iff.mpr ⟨hlt, hlt.trans_le hwBar⟩]
  exact ⟨hEq, fun α ↦ hEq ▸ thm_stage2_competitive_lagrangian_max qCoarse β tc tq τ 0 μ bw α⟩

/-- Sharpness of `0 ≤ queueGainWBar β tq μ bw` at `lamS = 0`: when `queueGainWBar β tq μ bw < 0`,
queue placement (`1`) can strictly beat `abundantThresholdAction`. -/
theorem exists_stage2_abundant_queue_strictly_better :
    ∃ (qCoarse : Fin 2 → ℝ) (β tc tq τ μ bw : ℝ),
      0 < β ∧ 0 < tc ∧ 0 ≤ tq ∧ 0 < μ ∧ 0 < bw ∧ queueGainWBar β tq μ bw < 0 ∧
        stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) 0 μ bw
            (abundantThresholdAction (offloadGainW qCoarse β tc μ bw)) <
          stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) 0 μ bw 1 := by
  refine ⟨fun a ↦ if a = 0 then 0 else 2, 1, 1, 0, 0, 2, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [queueGainWBar_def]; norm_num
  · have hw : offloadGainW (fun a : Fin 2 ↦ if a = 0 then (0 : ℝ) else 2) 1 1 2 1 < 0 := by
      rw [offloadGainW_def]; norm_num
    rw [abundantThresholdAction_eq_zero_iff.mpr hw]; simp

private lemma stage2RequestLagrangian_zero_prices_eq (qMod : Fin 3 → ℝ) (bw : ℝ) (α : Fin 3) :
    stage2RequestLagrangian qMod 0 0 bw α = qMod α := by
  fin_cases α <;> simp

/-- Uncontested primal optimality under abundant server capacity and sufficient bandwidth: when
`mInService.card ≤ M`, `oCand.card ≤ M - mInService.card`, `0 ≤ β`, queuing delays are
non-negative, candidate bandwidths are positive, and total bandwidth over candidates with `0 ≤ w`
at `μ = 0` is at most `B`, `abundantThresholdAction` is Stage-2 feasible and maximizes
`stage2PrimalObj` over all `α : ι → Fin 3`. -/
theorem thm_stage2_abundant_uncontested_primal_optimal {ι : Type*}
    {oCand mInService : Finset ι} {M : ℕ} {B β : ℝ} (qCoarse : ι → Fin 2 → ℝ)
    (tc tq τ bw : ι → ℝ) (hM : mInService.card ≤ M) (hAbund : oCand.card ≤ M - mInService.card)
    (hβ : 0 ≤ β) (htq : ∀ i ∈ oCand, 0 ≤ tq i) (hbwPos : ∀ i ∈ oCand, 0 < bw i)
    (hbwBudget :
      (∑ i ∈ oCand, if 0 ≤ offloadGainW (qCoarse i) β (tc i) 0 (bw i) then bw i else 0) ≤ B) :
    IsStage2Feasible oCand mInService M B
        (fun i ↦ abundantThresholdAction (offloadGainW (qCoarse i) β (tc i) 0 (bw i))) bw ∧
      ∀ α : ι → Fin 3,
        stage2PrimalObj oCand (fun i ↦ stage2ModifiedQ (qCoarse i) β (tc i) (tq i) (τ i)) α ≤
          stage2PrimalObj oCand (fun i ↦ stage2ModifiedQ (qCoarse i) β (tc i) (tq i) (τ i))
            (fun i ↦ abundantThresholdAction (offloadGainW (qCoarse i) β (tc i) 0 (bw i))) := by
  set αStar : ι → Fin 3 := fun i ↦
    abundantThresholdAction (offloadGainW (qCoarse i) β (tc i) 0 (bw i))
  refine ⟨?_, fun α ↦ ?_⟩
  · rw [isStage2Feasible_iff]
    refine ⟨hM, (thm_stage2_abundant_concurrency_nonbinding hM hAbund αStar).1,
      fun i hi ↦ hbwPos i (mem_admittedSet_iff.mp hi).1, ?_⟩
    rw [sum_admittedSet_bw_eq_sum_indicator]
    have hEqSum : (∑ i ∈ oCand, if αStar i = 2 then bw i else 0) =
        ∑ i ∈ oCand, if 0 ≤ offloadGainW (qCoarse i) β (tc i) 0 (bw i) then bw i else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [αStar, abundantThresholdAction_eq_two_iff]
    exact hEqSum ▸ hbwBudget
  · rw [stage2PrimalObj_def, stage2PrimalObj_def]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hwBar := queueGainWBar_zero_price_nonneg (bw i) hβ (htq i hi)
    have hLag :=
      (thm_stage2_abundant_repaired_optimal (qCoarse i) β (tc i) (tq i) (τ i) 0 (bw i) hwBar).2
        (α i)
    simpa [stage2RequestLagrangian_zero_prices_eq, αStar] using hLag

end AbundantServerCapacity

/-! ### Everett's Lagrangian Sufficiency and Joint Action-Bandwidth Optimality -/

section LagrangianSufficiencyAndJointOptimality

/-- Bandwidth-dependent Stage-2 modified action-value function: local execution (`0`) incurs only
accumulated waiting `τ`, queue placement (`1`) uses `tcQueue + tq`, and immediate admission (`2`)
evaluates `commDelay numTokens bw γ` at allocated bandwidth `bw`. -/
noncomputable def stage2DynamicModifiedQ (qCoarse : Fin 2 → ℝ)
    (β numTokens γ tcQueue tq τ bw : ℝ) (α : Fin 3) : ℝ :=
  match α with
  | ⟨0, _⟩ => qCoarse 0 - β * τ
  | ⟨1, _⟩ => qCoarse 1 - β * (tcQueue + tq) - β * τ
  | ⟨2, _⟩ => qCoarse 1 - β * commDelay numTokens bw γ - β * τ

lemma stage2DynamicModifiedQ_def (qCoarse : Fin 2 → ℝ)
    (β numTokens γ tcQueue tq τ bw : ℝ) (α : Fin 3) :
    stage2DynamicModifiedQ qCoarse β numTokens γ tcQueue tq τ bw α =
      match α with
      | ⟨0, _⟩ => qCoarse 0 - β * τ
      | ⟨1, _⟩ => qCoarse 1 - β * (tcQueue + tq) - β * τ
      | ⟨2, _⟩ => qCoarse 1 - β * commDelay numTokens bw γ - β * τ := rfl

@[simp] lemma stage2DynamicModifiedQ_zero (qCoarse : Fin 2 → ℝ)
    (β numTokens γ tcQueue tq τ bw : ℝ) :
    stage2DynamicModifiedQ qCoarse β numTokens γ tcQueue tq τ bw 0 = qCoarse 0 - β * τ := rfl

@[simp] lemma stage2DynamicModifiedQ_one (qCoarse : Fin 2 → ℝ)
    (β numTokens γ tcQueue tq τ bw : ℝ) :
    stage2DynamicModifiedQ qCoarse β numTokens γ tcQueue tq τ bw 1 =
      qCoarse 1 - β * (tcQueue + tq) - β * τ := rfl

@[simp] lemma stage2DynamicModifiedQ_two (qCoarse : Fin 2 → ℝ)
    (β numTokens γ tcQueue tq τ bw : ℝ) :
    stage2DynamicModifiedQ qCoarse β numTokens γ tcQueue tq τ bw 2 =
      qCoarse 1 - β * commDelay numTokens bw γ - β * τ := rfl

/-- At `tcQueue = commDelay numTokens bw γ`, `stage2DynamicModifiedQ` equals `stage2ModifiedQ`. -/
theorem stage2DynamicModifiedQ_eq_stage2ModifiedQ (qCoarse : Fin 2 → ℝ)
    (β numTokens γ tq τ bw : ℝ) (α : Fin 3) :
    stage2DynamicModifiedQ qCoarse β numTokens γ (commDelay numTokens bw γ) tq τ bw α =
      stage2ModifiedQ qCoarse β (commDelay numTokens bw γ) tq τ α := by
  fin_cases α <;> simp

/-- Under server concurrency and bandwidth complementary slackness, `stage2Lagrangian` equals
`stage2PrimalObj`. -/
theorem stage2Lagrangian_eq_primalObj_of_complementary_slackness {ι : Type*}
    {oCand mInService : Finset ι} {M : ℕ} {B : ℝ} (qMod : ι → Fin 3 → ℝ)
    {lamS μ : ℝ} {αStar : ι → Fin 3} {bwStar : ι → ℝ}
    (hCS_s : lamS * (((admittedSet oCand αStar).card : ℝ) - ((M - mInService.card : ℕ) : ℝ)) = 0)
    (hCS_bw : μ * ((∑ i ∈ admittedSet oCand αStar, bwStar i) - B) = 0) :
    stage2Lagrangian oCand mInService M B qMod lamS μ αStar bwStar =
      stage2PrimalObj oCand qMod αStar := by
  rw [stage2Lagrangian_def, ← card_admittedSet_cast_eq_sum_indicator,
    ← sum_admittedSet_bw_eq_sum_indicator, hCS_s, hCS_bw]
  ring

/-- Everett's Lagrangian sufficiency and saddle-point theorem for Stage-2 scheduling: under
`0 ≤ lamS`, `0 ≤ μ`, Stage-2 feasibility of `(αStar, bwStar)`, complementary slackness, and
Lagrangian optimality over Stage-2 feasible pairs, `(αStar, bwStar)` globally maximizes
`stage2PrimalObj` over all Stage-2 feasible pairs and `(αStar, bwStar, lamS, μ)` forms a saddle
point over `lamS', μ' ≥ 0`. -/
theorem thm_stage2_lagrangian_sufficiency {ι : Type*}
    {oCand mInService : Finset ι} {M : ℕ} {B : ℝ} (qMod : ι → ℝ → Fin 3 → ℝ)
    {lamS μ : ℝ} {αStar : ι → Fin 3} {bwStar : ι → ℝ}
    (hlam : 0 ≤ lamS) (hμ : 0 ≤ μ)
    (hFeasStar : IsStage2Feasible oCand mInService M B αStar bwStar)
    (hCS_s : lamS * (((admittedSet oCand αStar).card : ℝ) - ((M - mInService.card : ℕ) : ℝ)) = 0)
    (hCS_bw : μ * ((∑ i ∈ admittedSet oCand αStar, bwStar i) - B) = 0)
    (hMax : ∀ (α : ι → Fin 3) (bw : ι → ℝ), IsStage2Feasible oCand mInService M B α bw →
      stage2Lagrangian oCand mInService M B (fun i ↦ qMod i (bw i)) lamS μ α bw ≤
        stage2Lagrangian oCand mInService M B (fun i ↦ qMod i (bwStar i)) lamS μ αStar bwStar) :
    (∀ (α : ι → Fin 3) (bw : ι → ℝ), IsStage2Feasible oCand mInService M B α bw →
      stage2PrimalObj oCand (fun i ↦ qMod i (bw i)) α ≤
        stage2PrimalObj oCand (fun i ↦ qMod i (bwStar i)) αStar) ∧
      ∀ ⦃lamS' μ' : ℝ⦄, 0 ≤ lamS' → 0 ≤ μ' →
        stage2Lagrangian oCand mInService M B (fun i ↦ qMod i (bwStar i)) lamS μ αStar bwStar ≤
          stage2Lagrangian oCand mInService M B
            (fun i ↦ qMod i (bwStar i)) lamS' μ' αStar bwStar := by
  have hZeroGap := stage2Lagrangian_eq_primalObj_of_complementary_slackness
    (fun i ↦ qMod i (bwStar i)) hCS_s hCS_bw
  refine ⟨fun α bw hFeas ↦
    (stage2PrimalObj_le_stage2Lagrangian (fun i ↦ qMod i (bw i)) hFeas hlam hμ).trans
      ((hMax α bw hFeas).trans_eq hZeroGap),
    fun _ _ hlam' hμ' ↦ hZeroGap.trans_le
      (stage2PrimalObj_le_stage2Lagrangian (fun i ↦ qMod i (bwStar i)) hFeasStar hlam' hμ')⟩

/-- Joint optimality of `competitiveThresholdAction` and `optimalBandwidth`: under `0 < β`,
`0 < μ`, `0 ≤ lamS`, and positive token counts and channel SNRs on `oCand`, pairing
`bwStar i = optimalBandwidth β (numTokens i) μ (γ i)` with `competitiveThresholdAction` at
`tcStar i = commDelay (numTokens i) (bwStar i) (γ i)` jointly maximizes `stage2Lagrangian` over all
`(α, bw)` with positive admitted bandwidth, and certifies global primal and saddle-point optimality
under `IsStage2Feasible` and complementary slackness. -/
theorem thm_stage2_joint_threshold_bandwidth_optimal {ι : Type*}
    (oCand mInService : Finset ι) (M : ℕ) (B : ℝ) (qCoarse : ι → Fin 2 → ℝ) {β lamS μ : ℝ}
    (numTokens γ tcStar tq τ bwStar : ι → ℝ) (αStar : ι → Fin 3)
    (hβ : 0 < β) (hμ : 0 < μ) (hlam : 0 ≤ lamS)
    (hL : ∀ i ∈ oCand, 0 < numTokens i) (hγ : ∀ i ∈ oCand, 0 < γ i)
    (hbwStar : ∀ i ∈ oCand, bwStar i = optimalBandwidth β (numTokens i) μ (γ i))
    (htcStar : ∀ i ∈ oCand, tcStar i = commDelay (numTokens i) (bwStar i) (γ i))
    (hαStar : ∀ i ∈ oCand, αStar i = competitiveThresholdAction
      (offloadGainW (qCoarse i) β (tcStar i) μ (bwStar i))
      (queueGainWBar β (tq i) μ (bwStar i)) lamS) :
    (∀ (α : ι → Fin 3) (bw : ι → ℝ), (∀ i ∈ admittedSet oCand α, 0 < bw i) →
      stage2Lagrangian oCand mInService M B
          (fun i ↦ stage2DynamicModifiedQ (qCoarse i) β (numTokens i) (γ i)
            (tcStar i) (tq i) (τ i) (bw i)) lamS μ α bw ≤
        stage2Lagrangian oCand mInService M B
          (fun i ↦ stage2DynamicModifiedQ (qCoarse i) β (numTokens i) (γ i)
            (tcStar i) (tq i) (τ i) (bwStar i)) lamS μ αStar bwStar) ∧
      (IsStage2Feasible oCand mInService M B αStar bwStar →
        lamS * (((admittedSet oCand αStar).card : ℝ) - ((M - mInService.card : ℕ) : ℝ)) = 0 →
        μ * ((∑ i ∈ admittedSet oCand αStar, bwStar i) - B) = 0 →
        (∀ (α : ι → Fin 3) (bw : ι → ℝ), IsStage2Feasible oCand mInService M B α bw →
          stage2PrimalObj oCand (fun i ↦ stage2DynamicModifiedQ (qCoarse i) β (numTokens i)
              (γ i) (tcStar i) (tq i) (τ i) (bw i)) α ≤
            stage2PrimalObj oCand (fun i ↦ stage2DynamicModifiedQ (qCoarse i) β (numTokens i)
              (γ i) (tcStar i) (tq i) (τ i) (bwStar i)) αStar) ∧
          ∀ ⦃lamS' μ' : ℝ⦄, 0 ≤ lamS' → 0 ≤ μ' →
            stage2Lagrangian oCand mInService M B (fun i ↦ stage2DynamicModifiedQ (qCoarse i) β
                (numTokens i) (γ i) (tcStar i) (tq i) (τ i) (bwStar i)) lamS μ αStar bwStar ≤
              stage2Lagrangian oCand mInService M B (fun i ↦ stage2DynamicModifiedQ (qCoarse i) β
                (numTokens i) (γ i) (tcStar i) (tq i) (τ i) (bwStar i)) lamS' μ' αStar bwStar) := by
  have hJointLag : ∀ (α : ι → Fin 3) (bw : ι → ℝ), (∀ i ∈ admittedSet oCand α, 0 < bw i) →
      stage2Lagrangian oCand mInService M B (fun i ↦ stage2DynamicModifiedQ (qCoarse i) β
          (numTokens i) (γ i) (tcStar i) (tq i) (τ i) (bw i)) lamS μ α bw ≤
        stage2Lagrangian oCand mInService M B (fun i ↦ stage2DynamicModifiedQ (qCoarse i) β
          (numTokens i) (γ i) (tcStar i) (tq i) (τ i) (bwStar i)) lamS μ αStar bwStar := by
    intro α bw hbwPos
    rw [stage2Lagrangian_eq_sum_requestLagrangian, stage2Lagrangian_eq_sum_requestLagrangian]
    have hsum :
        (∑ i ∈ oCand, stage2RequestLagrangian (stage2DynamicModifiedQ (qCoarse i) β (numTokens i)
            (γ i) (tcStar i) (tq i) (τ i) (bw i)) lamS μ (bw i) (α i)) ≤
          ∑ i ∈ oCand, stage2RequestLagrangian (stage2DynamicModifiedQ (qCoarse i) β (numTokens i)
            (γ i) (tcStar i) (tq i) (τ i) (bwStar i)) lamS μ (bwStar i) (αStar i) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hDynStar : stage2DynamicModifiedQ (qCoarse i) β (numTokens i) (γ i)
          (tcStar i) (tq i) (τ i) (bwStar i) =
          stage2ModifiedQ (qCoarse i) β (tcStar i) (tq i) (τ i) := by
        ext a; rw [htcStar i hi]
        exact stage2DynamicModifiedQ_eq_stage2ModifiedQ (qCoarse i) β (numTokens i) (γ i)
          (tq i) (τ i) (bwStar i) a
      rw [hDynStar, hαStar i hi]
      refine le_trans ?_ (thm_stage2_competitive_lagrangian_max (qCoarse i) β (tcStar i) (tq i)
        (τ i) lamS μ (bwStar i) (α i))
      refine fin3_forall (P := fun ai ↦ α i = ai →
        stage2RequestLagrangian (stage2DynamicModifiedQ (qCoarse i) β (numTokens i) (γ i)
            (tcStar i) (tq i) (τ i) (bw i)) lamS μ (bw i) ai ≤
          stage2RequestLagrangian (stage2ModifiedQ (qCoarse i) β (tcStar i) (tq i) (τ i))
            lamS μ (bwStar i) ai)
        (fun _ ↦ by simp) (fun _ ↦ by simp) (fun hαi ↦ ?_) (α i) rfl
      have hpos : 0 < bw i := hbwPos i (mem_admittedSet_iff.mpr ⟨hi, hαi⟩)
      have hMaxBw := isMaxOn_immediateAdmissionObj_optimalBandwidth (qCoarse i 1)
        (τ i) lamS hβ (hL i hi) hμ (hγ i hi) hpos
      rw [← hbwStar i hi] at hMaxBw
      have hRhs : stage2RequestLagrangian
          (stage2ModifiedQ (qCoarse i) β (tcStar i) (tq i) (τ i)) lamS μ (bwStar i) 2 =
          immediateAdmissionObj (qCoarse i 1) β (numTokens i) (γ i) (τ i) lamS μ (bwStar i) := by
        rw [htcStar i hi]
        exact stage2RequestLagrangian_two_eq_immediateAdmissionObj (qCoarse i) β (numTokens i)
          (γ i) (tq i) (τ i) lamS μ (bwStar i)
      rw [hRhs]; simpa [immediateAdmissionObj_def] using hMaxBw
    linarith
  exact ⟨hJointLag, fun hFeasStar hCS_s hCS_bw ↦
    thm_stage2_lagrangian_sufficiency
      (fun i b ↦ stage2DynamicModifiedQ (qCoarse i) β (numTokens i) (γ i)
        (tcStar i) (tq i) (τ i) b)
      hlam hμ.le hFeasStar hCS_s hCS_bw fun α bw hFeas ↦
        hJointLag α bw (isStage2Feasible_iff.mp hFeas).2.2.1⟩

end LagrangianSufficiencyAndJointOptimality

/-! ### Two-Stage Local Screening Compatibility and End-to-End Multi-User Witness -/

section TwoStageCompatibilityAndEndToEndWitness

/-- At `τ = 0`, `stage2ModifiedQ` recovers `stage1TrueQ` on local, queued, and zero-queue immediate
execution. -/
theorem stage2ModifiedQ_zero_tau_eq_stage1TrueQ {Ctx : Type*}
    (qCoarse : Ctx → Fin 2 → ℝ) (x : Ctx) (β tc tq : ℝ) :
    stage2ModifiedQ (qCoarse x) β tc tq 0 0 = stage1TrueQ qCoarse x β tc tq 0 ∧
      stage2ModifiedQ (qCoarse x) β tc tq 0 1 = stage1TrueQ qCoarse x β tc tq 1 ∧
      stage2ModifiedQ (qCoarse x) β tc tq 0 2 = stage1TrueQ qCoarse x β tc 0 1 := by
  simp

/-- Cross-stage local optimality compatibility: when `qCoarse 1 ≤ qCoarse 0` and delays and prices
are non-negative, local execution (`0`) maximizes both `stage2ModifiedQ` and
`stage2RequestLagrangian` over all `α : Fin 3`. -/
theorem stage2_local_optimal_of_coarse_local (qCoarse : Fin 2 → ℝ)
    {β tc tq : ℝ} (τ : ℝ) (hCoarse : qCoarse 1 ≤ qCoarse 0)
    (hβ : 0 ≤ β) (htc : 0 ≤ tc) (htq : 0 ≤ tq) :
    (∀ α : Fin 3, stage2ModifiedQ qCoarse β tc tq τ α ≤ stage2ModifiedQ qCoarse β tc tq τ 0) ∧
      ∀ ⦃lamS μ bw : ℝ⦄, 0 ≤ lamS → 0 ≤ μ → 0 ≤ bw → ∀ α : Fin 3,
        stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw α ≤
          stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw 0 := by
  have hPen1 : 0 ≤ β * (tc + tq) := mul_nonneg hβ (add_nonneg htc htq)
  have hPen2 : 0 ≤ β * tc := mul_nonneg hβ htc
  have hQ : ∀ α : Fin 3,
      stage2ModifiedQ qCoarse β tc tq τ α ≤ stage2ModifiedQ qCoarse β tc tq τ 0 :=
    fin3_forall le_rfl (by simp only [stage2ModifiedQ_one, stage2ModifiedQ_zero]; linarith)
      (by simp only [stage2ModifiedQ_two, stage2ModifiedQ_zero]; linarith)
  refine ⟨hQ, fun lamS μ bw hlam hμ hbw ↦ ?_⟩
  have hBwCost : 0 ≤ μ * bw := mul_nonneg hμ hbw
  refine fin3_forall le_rfl ?_ ?_
  · simp only [stage2RequestLagrangian_one, stage2RequestLagrangian_zero]; exact hQ 1
  · simp only [stage2RequestLagrangian_two, stage2RequestLagrangian_zero, stage2ModifiedQ_two,
      stage2ModifiedQ_zero]
    linarith

/-- End-to-end non-vacuity witness on a four-user (`Fin 4`) dynamic edge network with non-empty
`stepContext` token sequences, stochastic `PMF (Fin 2)` policy satisfying
`q_diff_eq_binaryPolicyAdvantage_div`, Stage-1 local filtering of user `3` via
`prop_stage1_local_optimality`, competitive candidates `oCand = {0, 1, 2}` under `M = 2` and
`mInService = {3}`, closed-form `optimalBandwidth`, positive multipliers `0 < lamS` and `0 < μ`,
simultaneous Stage-2 decisions `(2, 1, 0)`, reconciled `twoStageAction` global feasibility, exact
zero-slack complementary slackness, and certified global Stage-2 primal optimality. -/
theorem exists_end_to_end_prada_schedule :
    ∃ (qInit : Fin 4 → List ℕ) (ySeg : Fin 4 → ℕ → List ℕ)
      (π : List ℕ → PMF (Fin 2)) (q : List ℕ → Fin 2 → ℝ)
      (a : Fin 4 → Fin 2) (mInService : Finset (Fin 4)) (M : ℕ)
      (B β lamS μ : ℝ) (γ tq τ bwStar tcStar : Fin 4 → ℝ) (αStar : Fin 4 → Fin 3),
      let ctx : Fin 4 → List ℕ := fun i ↦ stepContext (qInit i) (ySeg i) 1
      let numTokens : Fin 4 → ℝ := fun i ↦ (contextTokenLen (ctx i) : ℝ)
      let uActive : Finset (Fin 4) := Finset.univ
      let oCand : Finset (Fin 4) := candidateSet uActive a
      (∀ i : Fin 4, ctx i ≠ [] ∧ π (ctx i) 0 ≠ 0 ∧ π (ctx i) 1 ≠ 0 ∧
        q (ctx i) 1 - q (ctx i) 0 =
          binaryPolicyAdvantage π q (ctx i) 1 / (π (ctx i) 0).toReal) ∧
      (stage1TrueQ q (ctx 3) β (tcStar 3) (tq 3) 1 ≤
          stage1TrueQ q (ctx 3) β (tcStar 3) (tq 3) 0 ∧ a 3 = 0) ∧
      (M = 2 ∧ mInService = {3} ∧ oCand = {0, 1, 2} ∧
        0 < M - mInService.card ∧ M - mInService.card < oCand.card) ∧
      (0 < β ∧ 0 < lamS ∧ 0 < μ ∧
        ∀ i ∈ oCand, bwStar i = optimalBandwidth β (numTokens i) μ (γ i) ∧
          tcStar i = commDelay (numTokens i) (bwStar i) (γ i) ∧
          αStar i = competitiveThresholdAction
            (offloadGainW (q (ctx i)) β (tcStar i) μ (bwStar i))
            (queueGainWBar β (tq i) μ (bwStar i)) lamS) ∧
      (αStar 0 = 2 ∧ αStar 1 = 1 ∧ αStar 2 = 0 ∧
        IsStage2Feasible oCand mInService M B αStar bwStar ∧
        IsGlobalActionFeasible uActive mInService M B (twoStageAction a αStar) bwStar ∧
        lamS * (((admittedSet oCand αStar).card : ℝ) - ((M - mInService.card : ℕ) : ℝ)) = 0 ∧
        μ * ((∑ i ∈ admittedSet oCand αStar, bwStar i) - B) = 0 ∧
        ∀ (α : Fin 4 → Fin 3) (bw : Fin 4 → ℝ), IsStage2Feasible oCand mInService M B α bw →
          stage2PrimalObj oCand (fun i ↦ stage2DynamicModifiedQ (q (ctx i)) β (numTokens i)
              (γ i) (tcStar i) (tq i) (τ i) (bw i)) α ≤
            stage2PrimalObj oCand (fun i ↦ stage2DynamicModifiedQ (q (ctx i)) β (numTokens i)
              (γ i) (tcStar i) (tq i) (τ i) (bwStar i)) αStar) := by
  let pUnif : PMF (Fin 2) :=
    PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞)) (by rw [Fin.sum_univ_two, ENNReal.add_halves])
  let qInit : Fin 4 → List ℕ := fun i ↦ [i.val]
  let ySeg : Fin 4 → ℕ → List ℕ := fun i _ ↦ [i.val + 10]
  let π : List ℕ → PMF (Fin 2) := fun _ ↦ pUnif
  let q : List ℕ → Fin 2 → ℝ := fun xs act ↦
    if act = 0 then (if xs.head? = some 3 then 5 else 0)
    else match xs.head? with | some 0 => 26 | some 1 => 21 | some 2 => 18 | _ => 2
  let a : Fin 4 → Fin 2 := fun i ↦ if i = 3 then 0 else 1
  let mInService : Finset (Fin 4) := {3}
  let tq : Fin 4 → ℝ := ![15, 10, 12, 4]
  let bwStar : Fin 4 → ℝ := fun _ ↦ 8
  let tcStar : Fin 4 → ℝ := fun _ ↦ 8
  let αStar : Fin 4 → Fin 3 := ![2, 1, 0, 0]
  refine ⟨qInit, ySeg, π, q, a, mInService, 2, 8, 1, 4, 1, fun _ ↦ 1, tq, fun _ ↦ 0,
    bwStar, tcStar, αStar, ?_⟩
  dsimp only
  set ctx : Fin 4 → List ℕ := fun i ↦ stepContext (qInit i) (ySeg i) 1
  set numTokens : Fin 4 → ℝ := fun i ↦ (contextTokenLen (ctx i) : ℝ)
  set oCand : Finset (Fin 4) := candidateSet Finset.univ a
  have hCtx : ∀ i : Fin 4, ctx i = [i.val, i.val + 10] := fun i ↦ by
    simp only [ctx, stepContext_succ, stepContext_zero, qInit, ySeg, List.singleton_append]
  have hTok : ∀ i : Fin 4, numTokens i = 2 := fun i ↦ by
    simp [numTokens, hCtx i, contextTokenLen_def]
  have hLog2 : Real.logb 2 (1 + (1 : ℝ)) = 1 := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num]; exact Real.logb_self_eq_one (by norm_num)
  have hOptBw : optimalBandwidth 1 2 1 1 = 8 := by
    rw [optimalBandwidth_def, hLog2, show ((32 * 1 * 2) / (1 * 1) : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hComm : commDelay 2 8 1 = 8 := by rw [commDelay_eq_div, hLog2]; norm_num
  have hoCand : oCand = {0, 1, 2} := by ext i; fin_cases i <;> simp [oCand, a]
  have hAdm : admittedSet oCand αStar = {0} := by ext i; fin_cases i <;> simp [hoCand, αStar]
  have hPolicy : ∀ i : Fin 4, ctx i ≠ [] ∧ π (ctx i) 0 ≠ 0 ∧ π (ctx i) 1 ≠ 0 ∧
      q (ctx i) 1 - q (ctx i) 0 =
        binaryPolicyAdvantage π q (ctx i) 1 / (π (ctx i) 0).toReal := fun i ↦ by
    have hne : ctx i ≠ [] := by simp [hCtx i]
    have hp0 : π (ctx i) 0 ≠ 0 := by simp [π, pUnif]
    have hp1 : π (ctx i) 1 ≠ 0 := by simp [π, pUnif]
    exact ⟨hne, hp0, hp1, q_diff_eq_binaryPolicyAdvantage_div π q (ctx i) hp0⟩
  have hCoarse3 : q (ctx 3) 1 ≤ q (ctx 3) 0 := by
    rw [hCtx 3]; norm_num [q]
  have hLocal3 : stage1TrueQ q (ctx 3) 1 (tcStar 3) (tq 3) 1 ≤
      stage1TrueQ q (ctx 3) 1 (tcStar 3) (tq 3) 0 ∧ a 3 = 0 :=
    ⟨(prop_stage1_local_optimality q (ctx 3) hCoarse3
      (by norm_num) (by norm_num [tcStar]) (by norm_num [tq])).1, rfl⟩
  have hSets : 2 = 2 ∧ mInService = {3} ∧ oCand = {0, 1, 2} ∧
      0 < 2 - mInService.card ∧ 2 - mInService.card < oCand.card := by rw [hoCand]; decide
  have hActCand : ∀ i : Fin 4, i ∈ ({0, 1, 2} : Finset (Fin 4)) →
      αStar i = competitiveThresholdAction (offloadGainW (q (ctx i)) 1 (tcStar i) 1 (bwStar i))
        (queueGainWBar 1 (tq i) 1 (bwStar i)) 4 :=
    fin4_forall
      (fun _ ↦ by
        symm; change competitiveThresholdAction _ _ _ = 2
        rw [competitiveThresholdAction_eq_two_iff, queueGainWBar_def, offloadGainW_def, hCtx 0]
        norm_num [tq, bwStar, tcStar, q])
      (fun _ ↦ by
        symm; change competitiveThresholdAction _ _ _ = 1
        rw [competitiveThresholdAction_eq_one_iff, queueGainWBar_def, offloadGainW_def, hCtx 1]
        norm_num [tq, bwStar, tcStar, q])
      (fun _ ↦ by
        symm; change competitiveThresholdAction _ _ _ = 0
        rw [competitiveThresholdAction_eq_zero_iff, queueGainWBar_def, offloadGainW_def, hCtx 2]
        norm_num [tq, bwStar, tcStar, q])
      (fun hi ↦ by simp at hi)
  have hCandRules : ∀ i ∈ oCand, bwStar i = optimalBandwidth 1 (numTokens i) 1 1 ∧
      tcStar i = commDelay (numTokens i) (bwStar i) 1 ∧
      αStar i = competitiveThresholdAction (offloadGainW (q (ctx i)) 1 (tcStar i) 1 (bwStar i))
        (queueGainWBar 1 (tq i) 1 (bwStar i)) 4 := fun i hi ↦ by
    refine ⟨by rw [hTok i]; exact hOptBw.symm, by rw [hTok i]; exact hComm.symm,
      hActCand i (hoCand ▸ hi)⟩
  have hFeas : IsStage2Feasible oCand mInService 2 8 αStar bwStar := by
    rw [isStage2Feasible_iff, hAdm]
    exact ⟨by decide, by decide, fun _ _ ↦ by norm_num [bwStar], by norm_num [bwStar]⟩
  have hGlobFeas :
      IsGlobalActionFeasible Finset.univ mInService 2 8 (twoStageAction a αStar) bwStar :=
    (isGlobalActionFeasible_twoStageAction_iff Finset.univ mInService 2 8 a αStar bwStar).mpr hFeas
  have hCS_s :
      (4 : ℝ) * (((admittedSet oCand αStar).card : ℝ) - ((2 - mInService.card : ℕ) : ℝ)) = 0 := by
    rw [hAdm]; norm_num [mInService]
  have hCS_bw : (1 : ℝ) * ((∑ i ∈ admittedSet oCand αStar, bwStar i) - 8) = 0 := by
    rw [hAdm]; norm_num [bwStar]
  have hJoint := thm_stage2_joint_threshold_bandwidth_optimal oCand mInService 2 8
    (fun i ↦ q (ctx i)) (β := 1) (lamS := 4) (μ := 1) numTokens (fun _ ↦ 1) tcStar tq
    (fun _ ↦ 0) bwStar αStar (by norm_num) (by norm_num) (by norm_num)
    (fun i _ ↦ by rw [hTok i]; norm_num) (fun _ _ ↦ by norm_num)
    (fun i hi ↦ (hCandRules i hi).1) (fun i hi ↦ (hCandRules i hi).2.1)
    (fun i hi ↦ (hCandRules i hi).2.2)
  exact ⟨hPolicy, hLocal3, hSets, ⟨by norm_num, by norm_num, by norm_num, hCandRules⟩,
    rfl, rfl, rfl, hFeas, hGlobFeas, hCS_s, hCS_bw, (hJoint.2 hFeas hCS_s hCS_bw).1⟩

end TwoStageCompatibilityAndEndToEndWitness

end Papers.arxiv_2607_18244
