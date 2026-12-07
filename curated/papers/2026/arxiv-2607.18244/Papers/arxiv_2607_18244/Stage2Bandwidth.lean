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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2607_18244.SystemModel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Stage 2 Centralized Server Scheduling, Lagrangian Separation, and Optimal Bandwidth

This module formalizes centralized server scheduling, separable Lagrangian relaxation,
closed-form optimal bandwidth allocation, effective offloading gains, and threshold scheduling
rules from Section IV-B and Appendix B of Tianji He, Yulin Shao, and Fen Hou, *Accelerating
Heterogeneous Agent Collaboration in Dynamic Edge Networks* (`arXiv:2607.18244v1`), verified
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.18244».stage2ModifiedReward`,
  `Papers.«arxiv-2607.18244».stage2ModifiedQ`,
  `Papers.«arxiv-2607.18244».stage2ModifiedQ_sub_indep_tau`:
  latency-penalized immediate reward and action-value refinements and offset invariance.
* `Papers.«arxiv-2607.18244».IsStage2Feasible`,
  `Papers.«arxiv-2607.18244».stage2PrimalObj`,
  `Papers.«arxiv-2607.18244».stage2RequestLagrangian`,
  `Papers.«arxiv-2607.18244».stage2Lagrangian`,
  `Papers.«arxiv-2607.18244».stage2Lagrangian_eq_sum_requestLagrangian`:
  candidate scheduling constraints and exact per-request separable Lagrangian decomposition.
* `Papers.«arxiv-2607.18244».immediateAdmissionObj`,
  `Papers.«arxiv-2607.18244».optimalBandwidth`,
  `Papers.«arxiv-2607.18244».optimalBandwidth_pos`,
  `Papers.«arxiv-2607.18244».hasDerivAt_immediateAdmissionObj`,
  `Papers.«arxiv-2607.18244».deriv_immediateAdmissionObj_eq_zero_iff`,
  `Papers.«arxiv-2607.18244».isMaxOn_immediateAdmissionObj_optimalBandwidth`,
  `Papers.«arxiv-2607.18244».immediateAdmissionObj_lt_of_ne_optimalBandwidth`,
  `Papers.«arxiv-2607.18244».immediateAdmissionObj_optimalBandwidth_eq`:
  calculus stationarity, unique strict global optimality on `(0, ∞)`, and comparative statics.
* `Papers.«arxiv-2607.18244».offloadGainW`, `Papers.«arxiv-2607.18244».queueGainWBar`,
  `Papers.«arxiv-2607.18244».zeroPriceGainW0`,
  `Papers.«arxiv-2607.18244».stage2RequestLagrangian_two_sub_one`,
  `Papers.«arxiv-2607.18244».stage2RequestLagrangian_two_sub_zero`,
  `Papers.«arxiv-2607.18244».stage2RequestLagrangian_one_sub_zero`,
  `Papers.«arxiv-2607.18244».competitiveThresholdAction`,
  `Papers.«arxiv-2607.18244».fullyOccupiedThresholdAction`,
  `Papers.«arxiv-2607.18244».abundantThresholdAction`:
  effective offloading gains, pairwise Lagrangian differences, and threshold action rules.

## Source correspondence

* `\label{sec:secondary_decision}`, `\label{eq:modified_reward_stage2}`,
  `\label{eq:modified_q_stage2}` (`Main.tex:479-540`): `stage2ModifiedReward`,
  `stage2ModifiedQ`, `stage2ModifiedReward_sub_indep_tau`, `stage2ModifiedQ_sub_indep_tau`.
* `\label{eq:stage2_optimization}`, `\label{eq:lagrangian_stage2}`,
  `\label{eq:lagrangian_separated}` (`Main.tex:542-572, 952-956`): `IsStage2Feasible`,
  `isStage2Feasible_iff_indicator_sums`, `stage2PrimalObj`, `stage2RequestLagrangian`,
  `stage2Lagrangian`, `stage2Lagrangian_eq_sum_requestLagrangian`.
* `\label{eq:optimal_bandwidth_stage2}` (`Main.tex:573-586`): `immediateAdmissionObj`,
  `optimalBandwidth`, `hasDerivAt_immediateAdmissionObj`,
  `deriv_immediateAdmissionObj_eq_zero_iff`, `isMaxOn_immediateAdmissionObj_optimalBandwidth`,
  `immediateAdmissionObj_lt_of_ne_optimalBandwidth`, `optimalBandwidth_mono_tokens`,
  `optimalBandwidth_anti_snr`, `optimalBandwidth_anti_price`.
* `\label{eq:w_new}`, `\label{eq:wbar_new}`, Theorem 2 (`\label{thm:stage2_policy}`),
  Remark 2, and Appendix B (`\label{sec:AppB}`, `Main.tex:587-635, 654-666, 952-985`):
  `offloadGainW`, `queueGainWBar`, `zeroPriceGainW0`, `stage2RequestLagrangian_two_sub_one`,
  `stage2RequestLagrangian_two_sub_zero`, `stage2RequestLagrangian_one_sub_zero`,
  `competitiveThresholdAction`, `fullyOccupiedThresholdAction`, `abundantThresholdAction`.
-/

@[expose] public section

namespace Papers.arxiv_2607_18244

open Real

/-! ### Modified Immediate Reward and Action-Value Refinements -/

section ModifiedValues

/-- Latency-penalized immediate reward `r̃_{i,t}(α)` for a screened candidate request under
scheduling action `α ∈ {0, 1, 2}`, subtracting communication delay `tc`, future queuing delay
`tq` when queued (`α = 1`), and accumulated waiting time `τ` scaled by `β`. -/
def stage2ModifiedReward (rCoarse : Fin 2 → ℝ) (β tc tq τ : ℝ) (α : Fin 3) : ℝ :=
  match α with
  | ⟨0, _⟩ => rCoarse 0 - β * τ
  | ⟨1, _⟩ => rCoarse 1 - β * (tc + tq) - β * τ
  | ⟨2, _⟩ => rCoarse 1 - β * tc - β * τ

@[simp] lemma stage2ModifiedReward_zero (rCoarse : Fin 2 → ℝ) (β tc tq τ : ℝ) :
    stage2ModifiedReward rCoarse β tc tq τ 0 = rCoarse 0 - β * τ := rfl

@[simp] lemma stage2ModifiedReward_one (rCoarse : Fin 2 → ℝ) (β tc tq τ : ℝ) :
    stage2ModifiedReward rCoarse β tc tq τ 1 = rCoarse 1 - β * (tc + tq) - β * τ := rfl

@[simp] lemma stage2ModifiedReward_two (rCoarse : Fin 2 → ℝ) (β tc tq τ : ℝ) :
    stage2ModifiedReward rCoarse β tc tq τ 2 = rCoarse 1 - β * tc - β * τ := rfl

/-- Pairwise differences of `stage2ModifiedReward` across candidate scheduling actions are
independent of the accumulated prior waiting time `τ`. -/
theorem stage2ModifiedReward_sub_indep_tau (rCoarse : Fin 2 → ℝ) (β tc tq τ : ℝ)
    (α₁ α₂ : Fin 3) :
    stage2ModifiedReward rCoarse β tc tq τ α₁ - stage2ModifiedReward rCoarse β tc tq τ α₂ =
      stage2ModifiedReward rCoarse β tc tq 0 α₁ - stage2ModifiedReward rCoarse β tc tq 0 α₂ := by
  fin_cases α₁ <;> fin_cases α₂ <;> simp

/-- Refined per-request action-value function `Q̃_{i,t}(α)` augmenting binary coarse action
values `qCoarse 0` and `qCoarse 1` with uplink communication delay `tc`, future queuing delay
`tq` under queue admission (`α = 1`), and past waiting time `τ`. -/
def stage2ModifiedQ (qCoarse : Fin 2 → ℝ) (β tc tq τ : ℝ) (α : Fin 3) : ℝ :=
  match α with
  | ⟨0, _⟩ => qCoarse 0 - β * τ
  | ⟨1, _⟩ => qCoarse 1 - β * (tc + tq) - β * τ
  | ⟨2, _⟩ => qCoarse 1 - β * tc - β * τ

@[simp] lemma stage2ModifiedQ_zero (qCoarse : Fin 2 → ℝ) (β tc tq τ : ℝ) :
    stage2ModifiedQ qCoarse β tc tq τ 0 = qCoarse 0 - β * τ := rfl

@[simp] lemma stage2ModifiedQ_one (qCoarse : Fin 2 → ℝ) (β tc tq τ : ℝ) :
    stage2ModifiedQ qCoarse β tc tq τ 1 = qCoarse 1 - β * (tc + tq) - β * τ := rfl

@[simp] lemma stage2ModifiedQ_two (qCoarse : Fin 2 → ℝ) (β tc tq τ : ℝ) :
    stage2ModifiedQ qCoarse β tc tq τ 2 = qCoarse 1 - β * tc - β * τ := rfl

/-- Additive separation of the accumulated waiting-time penalty `-β * τ` from
`stage2ModifiedQ`. -/
theorem stage2ModifiedQ_eq_zero_sub_mul_tau (qCoarse : Fin 2 → ℝ) (β tc tq τ : ℝ)
    (α : Fin 3) :
    stage2ModifiedQ qCoarse β tc tq τ α = stage2ModifiedQ qCoarse β tc tq 0 α - β * τ := by
  fin_cases α <;> simp

/-- Pairwise differences of `stage2ModifiedQ` between any two actions `α₁, α₂` are invariant
under the accumulated waiting-time offset `τ`. -/
theorem stage2ModifiedQ_sub_indep_tau (qCoarse : Fin 2 → ℝ) (β tc tq τ : ℝ) (α₁ α₂ : Fin 3) :
    stage2ModifiedQ qCoarse β tc tq τ α₁ - stage2ModifiedQ qCoarse β tc tq τ α₂ =
      stage2ModifiedQ qCoarse β tc tq 0 α₁ - stage2ModifiedQ qCoarse β tc tq 0 α₂ := by
  rw [stage2ModifiedQ_eq_zero_sub_mul_tau qCoarse β tc tq τ α₁,
    stage2ModifiedQ_eq_zero_sub_mul_tau qCoarse β tc tq τ α₂]
  ring

end ModifiedValues

/-! ### Constrained Candidate Optimization and Separable Lagrangian -/

section SeparableLagrangian

/-- Feasibility of a centralized scheduling decision `(α, bw)` on the screened candidate set
`oCand`, enforcing residual server concurrency `M - mInService.card`, positive bandwidth on
immediately admitted candidates, and total uplink bandwidth budget `B`. -/
def IsStage2Feasible {ι : Type*} (oCand mInService : Finset ι) (M : ℕ) (B : ℝ)
    (α : ι → Fin 3) (bw : ι → ℝ) : Prop :=
  IsGlobalActionFeasible oCand mInService M B α bw

lemma isStage2Feasible_def {ι : Type*} (oCand mInService : Finset ι) (M : ℕ) (B : ℝ)
    (α : ι → Fin 3) (bw : ι → ℝ) :
    IsStage2Feasible oCand mInService M B α bw =
      IsGlobalActionFeasible oCand mInService M B α bw := rfl

@[simp] lemma isStage2Feasible_iff {ι : Type*} {oCand mInService : Finset ι} {M : ℕ} {B : ℝ}
    {α : ι → Fin 3} {bw : ι → ℝ} :
    IsStage2Feasible oCand mInService M B α bw ↔
      mInService.card ≤ M ∧
        (admittedSet oCand α).card ≤ M - mInService.card ∧
        (∀ i ∈ admittedSet oCand α, 0 < bw i) ∧
        (∑ i ∈ admittedSet oCand α, bw i) ≤ B := by
  rw [isStage2Feasible_def, isGlobalActionFeasible_def]

/-- Indicator-sum identity expressing total bandwidth allocated to immediately admitted
candidates as `∑_{i ∈ oCand} B_{i,t} 𝕀(α_{i,t} = 2)`. -/
theorem sum_admittedSet_bw_eq_sum_indicator {ι : Type*} (oCand : Finset ι)
    (α : ι → Fin 3) (bw : ι → ℝ) :
    (∑ i ∈ admittedSet oCand α, bw i) = ∑ i ∈ oCand, if α i = 2 then bw i else 0 := by
  rw [admittedSet_def, Finset.sum_filter]

/-- Under `IsStage2Feasible`, the indicator sum of immediately admitted candidates is bounded
by the residual server concurrency `M - mInService.card`. -/
theorem IsStage2Feasible.sum_indicator_card_le {ι : Type*} {oCand mInService : Finset ι}
    {M : ℕ} {B : ℝ} {α : ι → Fin 3} {bw : ι → ℝ}
    (h : IsStage2Feasible oCand mInService M B α bw) :
    (∑ i ∈ oCand, if α i = 2 then (1 : ℝ) else 0) ≤ ((M - mInService.card : ℕ) : ℝ) := by
  rw [← card_admittedSet_cast_eq_sum_indicator]
  exact Nat.cast_le.mpr (isStage2Feasible_iff.mp h).2.1

/-- Under `IsStage2Feasible`, the indicator-weighted bandwidth sum over `oCand` respects the
total bandwidth budget `B`. -/
theorem IsStage2Feasible.sum_indicator_bw_le {ι : Type*} {oCand mInService : Finset ι}
    {M : ℕ} {B : ℝ} {α : ι → Fin 3} {bw : ι → ℝ}
    (h : IsStage2Feasible oCand mInService M B α bw) :
    (∑ i ∈ oCand, if α i = 2 then bw i else 0) ≤ B := by
  rw [← sum_admittedSet_bw_eq_sum_indicator]
  exact (isStage2Feasible_iff.mp h).2.2.2

/-- Equivalence between `IsStage2Feasible` and the indicator-sum concurrency and bandwidth
budget constraints over `oCand`. -/
theorem isStage2Feasible_iff_indicator_sums {ι : Type*} (oCand mInService : Finset ι)
    (M : ℕ) (B : ℝ) (α : ι → Fin 3) (bw : ι → ℝ) :
    IsStage2Feasible oCand mInService M B α bw ↔
      mInService.card ≤ M ∧
        (∑ i ∈ oCand, if α i = 2 then (1 : ℝ) else 0) ≤ ((M - mInService.card : ℕ) : ℝ) ∧
        (∀ i ∈ oCand, α i = 2 → 0 < bw i) ∧
        (∑ i ∈ oCand, if α i = 2 then bw i else 0) ≤ B := by
  rw [isStage2Feasible_iff, ← card_admittedSet_cast_eq_sum_indicator,
    ← sum_admittedSet_bw_eq_sum_indicator, Nat.cast_le]
  simp [mem_admittedSet_iff]

/-- Per-slot primal objective `∑_{i ∈ oCand} Q̃_{i,t}(α_{i,t})` aggregating modified action
values across screened candidates. -/
def stage2PrimalObj {ι : Type*} (oCand : Finset ι) (qMod : ι → Fin 3 → ℝ)
    (α : ι → Fin 3) : ℝ :=
  ∑ i ∈ oCand, qMod i (α i)

lemma stage2PrimalObj_def {ι : Type*} (oCand : Finset ι) (qMod : ι → Fin 3 → ℝ)
    (α : ι → Fin 3) :
    stage2PrimalObj oCand qMod α = ∑ i ∈ oCand, qMod i (α i) := rfl

/-- Per-request Lagrangian contribution `Q̃_{i,t}(α) - λ_s 𝕀(α = 2) - μ B_{i,t} 𝕀(α = 2)` under
server concurrency multiplier `lamS` and bandwidth multiplier `μ`. -/
def stage2RequestLagrangian (qMod : Fin 3 → ℝ) (lamS μ bw : ℝ) (α : Fin 3) : ℝ :=
  qMod α - lamS * (if α = 2 then 1 else 0) - μ * bw * (if α = 2 then 1 else 0)

lemma stage2RequestLagrangian_def (qMod : Fin 3 → ℝ) (lamS μ bw : ℝ) (α : Fin 3) :
    stage2RequestLagrangian qMod lamS μ bw α =
      qMod α - lamS * (if α = 2 then 1 else 0) - μ * bw * (if α = 2 then 1 else 0) := rfl

@[simp] lemma stage2RequestLagrangian_zero (qMod : Fin 3 → ℝ) (lamS μ bw : ℝ) :
    stage2RequestLagrangian qMod lamS μ bw 0 = qMod 0 := by simp [stage2RequestLagrangian]

@[simp] lemma stage2RequestLagrangian_one (qMod : Fin 3 → ℝ) (lamS μ bw : ℝ) :
    stage2RequestLagrangian qMod lamS μ bw 1 = qMod 1 := by simp [stage2RequestLagrangian]

@[simp] lemma stage2RequestLagrangian_two (qMod : Fin 3 → ℝ) (lamS μ bw : ℝ) :
    stage2RequestLagrangian qMod lamS μ bw 2 = qMod 2 - lamS - μ * bw := by
  simp [stage2RequestLagrangian]

/-- Joint Lagrangian relaxing per-slot server concurrency and total bandwidth constraints with
multipliers `lamS` and `μ`. -/
def stage2Lagrangian {ι : Type*} (oCand mInService : Finset ι) (M : ℕ) (B : ℝ)
    (qMod : ι → Fin 3 → ℝ) (lamS μ : ℝ) (α : ι → Fin 3) (bw : ι → ℝ) : ℝ :=
  stage2PrimalObj oCand qMod α -
    lamS * ((∑ i ∈ oCand, if α i = 2 then (1 : ℝ) else 0) - ((M - mInService.card : ℕ) : ℝ)) -
    μ * ((∑ i ∈ oCand, if α i = 2 then bw i else 0) - B)

lemma stage2Lagrangian_def {ι : Type*} (oCand mInService : Finset ι) (M : ℕ) (B : ℝ)
    (qMod : ι → Fin 3 → ℝ) (lamS μ : ℝ) (α : ι → Fin 3) (bw : ι → ℝ) :
    stage2Lagrangian oCand mInService M B qMod lamS μ α bw =
      stage2PrimalObj oCand qMod α -
        lamS * ((∑ i ∈ oCand, if α i = 2 then (1 : ℝ) else 0) -
          ((M - mInService.card : ℕ) : ℝ)) -
        μ * ((∑ i ∈ oCand, if α i = 2 then bw i else 0) - B) := rfl

/-- Exact separable decomposition of `stage2Lagrangian` into decoupled per-request Lagrangian
terms over `oCand` plus decision-independent capacity constants. -/
theorem stage2Lagrangian_eq_sum_requestLagrangian {ι : Type*} (oCand mInService : Finset ι)
    (M : ℕ) (B : ℝ) (qMod : ι → Fin 3 → ℝ) (lamS μ : ℝ) (α : ι → Fin 3) (bw : ι → ℝ) :
    stage2Lagrangian oCand mInService M B qMod lamS μ α bw =
      (∑ i ∈ oCand, stage2RequestLagrangian (qMod i) lamS μ (bw i) (α i)) +
        lamS * ((M - mInService.card : ℕ) : ℝ) + μ * B := by
  rw [stage2Lagrangian_def, stage2PrimalObj_def]
  have hbw : μ * (∑ i ∈ oCand, if α i = 2 then bw i else 0) =
      ∑ i ∈ oCand, μ * bw i * (if α i = 2 then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have hlam : lamS * (∑ i ∈ oCand, if α i = 2 then (1 : ℝ) else 0) =
      ∑ i ∈ oCand, lamS * (if α i = 2 then (1 : ℝ) else 0) := Finset.mul_sum _ _ _
  have hsum : (∑ i ∈ oCand, stage2RequestLagrangian (qMod i) lamS μ (bw i) (α i)) =
      (∑ i ∈ oCand, qMod i (α i)) -
        (∑ i ∈ oCand, lamS * (if α i = 2 then (1 : ℝ) else 0)) -
        (∑ i ∈ oCand, μ * bw i * (if α i = 2 then (1 : ℝ) else 0)) := by
    simp only [stage2RequestLagrangian_def, Finset.sum_sub_distrib]
  linarith

/-- Weak duality upper bound: for any feasible scheduling decision and nonnegative multipliers
`0 ≤ lamS` and `0 ≤ μ`, the primal objective does not exceed `stage2Lagrangian`. -/
theorem stage2PrimalObj_le_stage2Lagrangian {ι : Type*} {oCand mInService : Finset ι}
    {M : ℕ} {B : ℝ} (qMod : ι → Fin 3 → ℝ) {lamS μ : ℝ} {α : ι → Fin 3} {bw : ι → ℝ}
    (hFeas : IsStage2Feasible oCand mInService M B α bw) (hlam : 0 ≤ lamS) (hμ : 0 ≤ μ) :
    stage2PrimalObj oCand qMod α ≤ stage2Lagrangian oCand mInService M B qMod lamS μ α bw := by
  rw [stage2Lagrangian_def]
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hFeas.sum_indicator_card_le)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hμ (sub_nonpos.mpr hFeas.sum_indicator_bw_le)
  linarith

end SeparableLagrangian

/-! ### Conditional Optimal Bandwidth Allocation for Immediate Admission -/

section OptimalBandwidth

/-- Per-request Lagrangian objective as a function of allocated bandwidth `bw` when a candidate
is admitted for immediate server execution (`α = 2`). -/
noncomputable def immediateAdmissionObj (q1 β numTokens γ τ lamS μ bw : ℝ) : ℝ :=
  q1 - β * commDelay numTokens bw γ - β * τ - lamS - μ * bw

lemma immediateAdmissionObj_def (q1 β numTokens γ τ lamS μ bw : ℝ) :
    immediateAdmissionObj q1 β numTokens γ τ lamS μ bw =
      q1 - β * commDelay numTokens bw γ - β * τ - lamS - μ * bw := rfl

/-- Evaluating `stage2RequestLagrangian` at immediate admission (`α = 2`) with communication
delay `commDelay numTokens bw γ` yields `immediateAdmissionObj`. -/
theorem stage2RequestLagrangian_two_eq_immediateAdmissionObj (qCoarse : Fin 2 → ℝ)
    (β numTokens γ tq τ lamS μ bw : ℝ) :
    stage2RequestLagrangian (stage2ModifiedQ qCoarse β (commDelay numTokens bw γ) tq τ)
      lamS μ bw 2 =
      immediateAdmissionObj (qCoarse 1) β numTokens γ τ lamS μ bw := by
  simp [immediateAdmissionObj_def]

/-- Conditional optimal bandwidth `B_{i,t}^* = √((32 β L̄_{i,t}) / (μ log₂(1 + γ_{i,t})))` for
an immediately admitted request under positive bandwidth price `μ`. -/
noncomputable def optimalBandwidth (β numTokens μ γ : ℝ) : ℝ :=
  Real.sqrt ((32 * β * numTokens) / (μ * Real.logb 2 (1 + γ)))

lemma optimalBandwidth_def (β numTokens μ γ : ℝ) :
    optimalBandwidth β numTokens μ γ =
      Real.sqrt ((32 * β * numTokens) / (μ * Real.logb 2 (1 + γ))) := rfl

/-- Strictly positive conditional optimal bandwidth under positive latency weight `β`, token
count `numTokens`, bandwidth shadow price `μ`, and channel SNR `γ`. -/
theorem optimalBandwidth_pos {β numTokens μ γ : ℝ}
    (hβ : 0 < β) (hL : 0 < numTokens) (hμ : 0 < μ) (hγ : 0 < γ) :
    0 < optimalBandwidth β numTokens μ γ := by
  have hlog : 0 < Real.logb 2 (1 + γ) := Real.logb_pos (by norm_num) (by linarith)
  rw [optimalBandwidth_def]
  exact Real.sqrt_pos.mpr (div_pos (by positivity) (mul_pos hμ hlog))

/-- Squared identity `(B_{i,t}^*)^2 = (32 β L̄_{i,t}) / (μ log₂(1 + γ_{i,t}))` under
nonnegative parameters and positive price and SNR. -/
theorem optimalBandwidth_sq {β numTokens μ γ : ℝ}
    (hβ : 0 ≤ β) (hL : 0 ≤ numTokens) (hμ : 0 < μ) (hγ : 0 < γ) :
    optimalBandwidth β numTokens μ γ ^ 2 =
      (32 * β * numTokens) / (μ * Real.logb 2 (1 + γ)) := by
  have hlog : 0 < Real.logb 2 (1 + γ) := Real.logb_pos (by norm_num) (by linarith)
  rw [optimalBandwidth_def]
  exact Real.sq_sqrt (div_nonneg (by positivity) (mul_pos hμ hlog).le)

/-- Exact first derivative of `immediateAdmissionObj` with respect to bandwidth `bw > 0` under
positive channel SNR `γ > 0`. -/
theorem hasDerivAt_immediateAdmissionObj (q1 β numTokens γ τ lamS μ : ℝ) {bw : ℝ}
    (hbw : 0 < bw) (hγ : 0 < γ) :
    HasDerivAt (immediateAdmissionObj q1 β numTokens γ τ lamS μ)
      (β * (32 * numTokens) / (bw ^ 2 * Real.logb 2 (1 + γ)) - μ) bw := by
  set L := Real.logb 2 (1 + γ)
  have hlog : 0 < L := Real.logb_pos (by norm_num) (by linarith)
  have hfun : immediateAdmissionObj q1 β numTokens γ τ lamS μ =
      fun x ↦ (q1 - β * τ - lamS) - (β * (32 * numTokens) / L) * x⁻¹ - μ * x := by
    ext x
    simp only [immediateAdmissionObj_def, commDelay_eq_div, L, div_eq_mul_inv, mul_inv]
    ring
  rw [hfun]
  have hConst : HasDerivAt (fun _ : ℝ ↦ q1 - β * τ - lamS) 0 bw :=
    hasDerivAt_const bw (q1 - β * τ - lamS)
  have hInv : HasDerivAt (fun x : ℝ ↦ (β * (32 * numTokens) / L) * x⁻¹)
      ((β * (32 * numTokens) / L) * (-1 / bw ^ 2)) bw :=
    ((hasDerivAt_id bw).inv hbw.ne').const_mul (β * (32 * numTokens) / L)
  have hLin : HasDerivAt (fun x : ℝ ↦ μ * x) (μ * 1) bw :=
    (hasDerivAt_id bw).const_mul μ
  convert (hConst.sub hInv).sub hLin using 1
  have hbw_ne : bw ≠ 0 := hbw.ne'
  have hlog_ne : L ≠ 0 := hlog.ne'
  field_simp
  ring

/-- Closed-form `deriv` evaluation of `immediateAdmissionObj` at positive bandwidth `bw > 0`. -/
theorem deriv_immediateAdmissionObj (q1 β numTokens γ τ lamS μ : ℝ) {bw : ℝ}
    (hbw : 0 < bw) (hγ : 0 < γ) :
    deriv (immediateAdmissionObj q1 β numTokens γ τ lamS μ) bw =
      β * (32 * numTokens) / (bw ^ 2 * Real.logb 2 (1 + γ)) - μ :=
  (hasDerivAt_immediateAdmissionObj q1 β numTokens γ τ lamS μ hbw hγ).deriv

/-- First-order stationarity characterization: on `bw > 0`, the derivative of
`immediateAdmissionObj` vanishes if and only if `bw = optimalBandwidth β numTokens μ γ`. -/
theorem deriv_immediateAdmissionObj_eq_zero_iff (q1 : ℝ) {β numTokens γ : ℝ} (τ lamS : ℝ)
    {μ bw : ℝ} (hβ : 0 < β) (hL : 0 < numTokens) (hμ : 0 < μ) (hγ : 0 < γ) (hbw : 0 < bw) :
    deriv (immediateAdmissionObj q1 β numTokens γ τ lamS μ) bw = 0 ↔
      bw = optimalBandwidth β numTokens μ γ := by
  rw [deriv_immediateAdmissionObj q1 β numTokens γ τ lamS μ hbw hγ, sub_eq_zero]
  have hlog : 0 < Real.logb 2 (1 + γ) := Real.logb_pos (by norm_num) (by linarith)
  have hopt : 0 < optimalBandwidth β numTokens μ γ := optimalBandwidth_pos hβ hL hμ hγ
  rw [div_eq_iff (mul_pos (sq_pos_of_pos hbw) hlog).ne', ← sq_eq_sq₀ hbw.le hopt.le,
    optimalBandwidth_sq hβ.le hL.le hμ hγ, eq_div_iff (mul_pos hμ hlog).ne']
  constructor <;> intro h <;> linarith

private lemma beta_mul_commDelay_optimalBandwidth {β numTokens μ γ : ℝ}
    (hβ : 0 < β) (hL : 0 < numTokens) (hμ : 0 < μ) (hγ : 0 < γ) :
    β * commDelay numTokens (optimalBandwidth β numTokens μ γ) γ =
      μ * optimalBandwidth β numTokens μ γ := by
  have hlog : 0 < Real.logb 2 (1 + γ) := Real.logb_pos (by norm_num) (by linarith)
  have hbOpt : 0 < optimalBandwidth β numTokens μ γ := optimalBandwidth_pos hβ hL hμ hγ
  have hmul : 32 * β * numTokens =
      optimalBandwidth β numTokens μ γ ^ 2 * (μ * Real.logb 2 (1 + γ)) :=
    (div_eq_iff (mul_pos hμ hlog).ne').mp (optimalBandwidth_sq hβ.le hL.le hμ hγ).symm
  rw [commDelay_eq_div, mul_div_assoc', div_eq_iff (mul_pos hbOpt hlog).ne']
  linarith

/-- Optimal per-request immediate-admission objective value achieved at `optimalBandwidth`,
where communication penalty and bandwidth expenditure each equal `μ * B_{i,t}^*`. -/
theorem immediateAdmissionObj_optimalBandwidth_eq (q1 : ℝ) {β numTokens γ : ℝ} (τ lamS : ℝ)
    {μ : ℝ} (hβ : 0 < β) (hL : 0 < numTokens) (hμ : 0 < μ) (hγ : 0 < γ) :
    immediateAdmissionObj q1 β numTokens γ τ lamS μ (optimalBandwidth β numTokens μ γ) =
      q1 - β * τ - lamS - 2 * μ * optimalBandwidth β numTokens μ γ := by
  rw [immediateAdmissionObj_def, beta_mul_commDelay_optimalBandwidth hβ hL hμ hγ]
  ring

private lemma immediateAdmissionObj_opt_sub_eq_sq (q1 : ℝ) {β numTokens γ : ℝ} (τ lamS : ℝ)
    {μ bw : ℝ} (hβ : 0 < β) (hL : 0 < numTokens) (hμ : 0 < μ) (hγ : 0 < γ) (hbw : 0 < bw) :
    immediateAdmissionObj q1 β numTokens γ τ lamS μ (optimalBandwidth β numTokens μ γ) -
      immediateAdmissionObj q1 β numTokens γ τ lamS μ bw =
      (Real.sqrt ((32 * β * numTokens) / (bw * Real.logb 2 (1 + γ))) -
        Real.sqrt (μ * bw)) ^ 2 := by
  have hlog : 0 < Real.logb 2 (1 + γ) := Real.logb_pos (by norm_num) (by linarith)
  have hbOpt : 0 < optimalBandwidth β numTokens μ γ := optimalBandwidth_pos hβ hL hμ hγ
  have hu_nonneg : 0 ≤ (32 * β * numTokens) / (bw * Real.logb 2 (1 + γ)) :=
    div_nonneg (by positivity) (mul_pos hbw hlog).le
  have hu_sq :
      Real.sqrt ((32 * β * numTokens) / (bw * Real.logb 2 (1 + γ))) ^ 2 =
        β * commDelay numTokens bw γ := by
    rw [Real.sq_sqrt hu_nonneg, commDelay_eq_div]
    ring
  have hv_sq : Real.sqrt (μ * bw) ^ 2 = μ * bw := Real.sq_sqrt (mul_pos hμ hbw).le
  have huv : Real.sqrt ((32 * β * numTokens) / (bw * Real.logb 2 (1 + γ))) *
      Real.sqrt (μ * bw) = μ * optimalBandwidth β numTokens μ γ := by
    rw [← Real.sqrt_mul hu_nonneg]
    have hprod : ((32 * β * numTokens) / (bw * Real.logb 2 (1 + γ))) * (μ * bw) =
        (μ * optimalBandwidth β numTokens μ γ) ^ 2 := by
      rw [mul_pow, optimalBandwidth_sq hβ.le hL.le hμ hγ]
      have hbw_ne : bw ≠ 0 := hbw.ne'
      have hlog_ne : Real.logb 2 (1 + γ) ≠ 0 := hlog.ne'
      have hμ_ne : μ ≠ 0 := hμ.ne'
      field_simp
    rw [hprod, Real.sqrt_sq (mul_pos hμ hbOpt).le]
  rw [immediateAdmissionObj_optimalBandwidth_eq q1 τ lamS hβ hL hμ hγ, immediateAdmissionObj_def,
    sub_sq, hu_sq, hv_sq]
  linarith

/-- Global maximization of `immediateAdmissionObj` over `Set.Ioi 0` at `optimalBandwidth`. -/
theorem isMaxOn_immediateAdmissionObj_optimalBandwidth (q1 : ℝ) {β numTokens γ : ℝ}
    (τ lamS : ℝ) {μ : ℝ} (hβ : 0 < β) (hL : 0 < numTokens) (hμ : 0 < μ) (hγ : 0 < γ) :
    IsMaxOn (immediateAdmissionObj q1 β numTokens γ τ lamS μ) (Set.Ioi 0)
      (optimalBandwidth β numTokens μ γ) := by
  rw [isMaxOn_iff]
  intro bw hbw
  have hsq := immediateAdmissionObj_opt_sub_eq_sq q1 τ lamS hβ hL hμ hγ hbw
  have hnn := sq_nonneg (Real.sqrt ((32 * β * numTokens) / (bw * Real.logb 2 (1 + γ))) -
    Real.sqrt (μ * bw))
  linarith

/-- Strict global optimality of `optimalBandwidth` on `(0, ∞)`: any positive bandwidth `bw`
distinct from `optimalBandwidth` achieves a strictly smaller immediate-admission objective. -/
theorem immediateAdmissionObj_lt_of_ne_optimalBandwidth (q1 : ℝ) {β numTokens γ : ℝ}
    (τ lamS : ℝ) {μ bw : ℝ} (hβ : 0 < β) (hL : 0 < numTokens) (hμ : 0 < μ) (hγ : 0 < γ)
    (hbw : 0 < bw) (hne : bw ≠ optimalBandwidth β numTokens μ γ) :
    immediateAdmissionObj q1 β numTokens γ τ lamS μ bw <
      immediateAdmissionObj q1 β numTokens γ τ lamS μ (optimalBandwidth β numTokens μ γ) := by
  have hsq := immediateAdmissionObj_opt_sub_eq_sq q1 τ lamS hβ hL hμ hγ hbw
  have hlog : 0 < Real.logb 2 (1 + γ) := Real.logb_pos (by norm_num) (by linarith)
  have hdiff_ne :
      Real.sqrt ((32 * β * numTokens) / (bw * Real.logb 2 (1 + γ))) -
        Real.sqrt (μ * bw) ≠ 0 := by
    intro hzero
    have hsq_eq :
        Real.sqrt ((32 * β * numTokens) / (bw * Real.logb 2 (1 + γ))) ^ 2 =
          Real.sqrt (μ * bw) ^ 2 :=
      congrArg (· ^ 2) (sub_eq_zero.mp hzero)
    rw [Real.sq_sqrt (div_nonneg (by positivity) (mul_pos hbw hlog).le),
      Real.sq_sqrt (mul_pos hμ hbw).le] at hsq_eq
    have hmul := (div_eq_iff (mul_pos hbw hlog).ne').mp hsq_eq
    have hbw_sq : bw ^ 2 = optimalBandwidth β numTokens μ γ ^ 2 := by
      rw [optimalBandwidth_sq hβ.le hL.le hμ hγ, eq_div_iff (mul_pos hμ hlog).ne']
      linarith
    exact hne ((sq_eq_sq₀ hbw.le (optimalBandwidth_pos hβ hL hμ hγ).le).mp hbw_sq)
  have hpos := sq_pos_of_ne_zero hdiff_ne
  linarith

/-- Conditional optimal bandwidth increases monotonically with context token length. -/
theorem optimalBandwidth_mono_tokens {β L₁ L₂ μ γ : ℝ}
    (hβ : 0 ≤ β) (hL : L₁ ≤ L₂) (hμ : 0 < μ) (hγ : 0 < γ) :
    optimalBandwidth β L₁ μ γ ≤ optimalBandwidth β L₂ μ γ := by
  have hlog : 0 < Real.logb 2 (1 + γ) := Real.logb_pos (by norm_num) (by linarith)
  rw [optimalBandwidth_def, optimalBandwidth_def]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by nlinarith) (mul_pos hμ hlog).le)

/-- Conditional optimal bandwidth decreases monotonically as uplink channel SNR `γ` improves. -/
theorem optimalBandwidth_anti_snr {β numTokens μ γ₁ γ₂ : ℝ}
    (hβ : 0 ≤ β) (hL : 0 ≤ numTokens) (hμ : 0 < μ) (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) :
    optimalBandwidth β numTokens μ γ₂ ≤ optimalBandwidth β numTokens μ γ₁ := by
  have hlog₁ : 0 < Real.logb 2 (1 + γ₁) := Real.logb_pos (by norm_num) (by linarith)
  have hlog_le : Real.logb 2 (1 + γ₁) ≤ Real.logb 2 (1 + γ₂) := by
    simpa [shannonRate_def] using shannonRate_mono_snr zero_le_one hγ₁.le hγ
  rw [optimalBandwidth_def, optimalBandwidth_def]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (mul_pos hμ hlog₁)
    (mul_le_mul_of_nonneg_left hlog_le hμ.le))

/-- Conditional optimal bandwidth decreases monotonically with bandwidth shadow price `μ`. -/
theorem optimalBandwidth_anti_price {β numTokens μ₁ μ₂ γ : ℝ}
    (hβ : 0 ≤ β) (hL : 0 ≤ numTokens) (hμ₁ : 0 < μ₁) (hμ : μ₁ ≤ μ₂) (hγ : 0 < γ) :
    optimalBandwidth β numTokens μ₂ γ ≤ optimalBandwidth β numTokens μ₁ γ := by
  have hlog : 0 < Real.logb 2 (1 + γ) := Real.logb_pos (by norm_num) (by linarith)
  rw [optimalBandwidth_def, optimalBandwidth_def]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (mul_pos hμ₁ hlog)
    (mul_le_mul_of_nonneg_right hμ hlog.le))

end OptimalBandwidth

/-! ### Effective Offloading Gains and Threshold Scheduling Actions -/

section GainsAndThresholds

/-- Effective immediate-offloading gain `w_{i,t} = (Q(x, 1) - Q(x, 0)) - β TC_{i,t} - μ B_{i,t}`
measuring the net advantage of immediate server execution over local execution. -/
def offloadGainW (qCoarse : Fin 2 → ℝ) (β tc μ bw : ℝ) : ℝ :=
  (qCoarse 1 - qCoarse 0) - β * tc - μ * bw

lemma offloadGainW_def (qCoarse : Fin 2 → ℝ) (β tc μ bw : ℝ) :
    offloadGainW qCoarse β tc μ bw = (qCoarse 1 - qCoarse 0) - β * tc - μ * bw := rfl

/-- Queuing-versus-bandwidth price differential `w̄_{i,t} = β TQ_{i,t} - μ B_{i,t}` comparing
the queuing latency penalty avoided by immediate admission against bandwidth cost. -/
def queueGainWBar (β tq μ bw : ℝ) : ℝ :=
  β * tq - μ * bw

lemma queueGainWBar_def (β tq μ bw : ℝ) :
    queueGainWBar β tq μ bw = β * tq - μ * bw := rfl

/-- Zero-price nominal offloading gain `w_{i,t}^0 = (Q(x, 1) - Q(x, 0)) - β TC_{i,t}|_{B}`
evaluated at full reference bandwidth `B` when bandwidth is inactive. -/
noncomputable def zeroPriceGainW0 (qCoarse : Fin 2 → ℝ) (β numTokens B γ : ℝ) : ℝ :=
  (qCoarse 1 - qCoarse 0) - β * commDelay numTokens B γ

lemma zeroPriceGainW0_def (qCoarse : Fin 2 → ℝ) (β numTokens B γ : ℝ) :
    zeroPriceGainW0 qCoarse β numTokens B γ =
      (qCoarse 1 - qCoarse 0) - β * commDelay numTokens B γ := rfl

/-- Evaluating `offloadGainW` at zero bandwidth price `μ = 0` and reference bandwidth `B`
recovers `zeroPriceGainW0`. -/
theorem offloadGainW_zero_price_eq_zeroPriceGainW0 (qCoarse : Fin 2 → ℝ)
    (β numTokens B γ : ℝ) :
    offloadGainW qCoarse β (commDelay numTokens B γ) 0 B =
      zeroPriceGainW0 qCoarse β numTokens B γ := by
  simp [offloadGainW_def, zeroPriceGainW0_def]

/-- Pairwise per-request Lagrangian difference between immediate admission (`α = 2`) and queue
placement (`α = 1`), equal to `w̄_{i,t} - λ_s`. -/
theorem stage2RequestLagrangian_two_sub_one (qCoarse : Fin 2 → ℝ)
    (β tc tq τ lamS μ bw : ℝ) :
    stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw 2 -
      stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw 1 =
      queueGainWBar β tq μ bw - lamS := by
  simp [queueGainWBar_def]; ring

/-- Pairwise per-request Lagrangian difference between immediate admission (`α = 2`) and local
execution (`α = 0`), equal to `w_{i,t} - λ_s`. -/
theorem stage2RequestLagrangian_two_sub_zero (qCoarse : Fin 2 → ℝ)
    (β tc tq τ lamS μ bw : ℝ) :
    stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw 2 -
      stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw 0 =
      offloadGainW qCoarse β tc μ bw - lamS := by
  simp [offloadGainW_def]; ring

/-- Pairwise per-request Lagrangian difference between queue placement (`α = 1`) and local
execution (`α = 0`), equal to `w_{i,t} - w̄_{i,t}`. -/
theorem stage2RequestLagrangian_one_sub_zero (qCoarse : Fin 2 → ℝ)
    (β tc tq τ lamS μ bw : ℝ) :
    stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw 1 -
      stage2RequestLagrangian (stage2ModifiedQ qCoarse β tc tq τ) lamS μ bw 0 =
      offloadGainW qCoarse β tc μ bw - queueGainWBar β tq μ bw := by
  simp [offloadGainW_def, queueGainWBar_def]; ring

/-- Difference `Q̃_{i,t}(1) - Q̃_{i,t}(0)` between queued and local modified action values equals
`w_{i,t} - w̄_{i,t}` and coincides with the `(1, 0)` per-request Lagrangian difference. -/
theorem stage2ModifiedQ_one_sub_zero (qCoarse : Fin 2 → ℝ) (β tc tq τ μ bw : ℝ) :
    stage2ModifiedQ qCoarse β tc tq τ 1 - stage2ModifiedQ qCoarse β tc tq τ 0 =
      offloadGainW qCoarse β tc μ bw - queueGainWBar β tq μ bw := by
  simp [offloadGainW_def, queueGainWBar_def]; ring

/-- Threshold scheduling rule under competitive server admission, selecting immediate execution
(`2`) when `lamS ≤ min wBar w`, queue placement (`1`) when `wBar < lamS` and `wBar ≤ w`, and
local execution (`0`) otherwise. -/
noncomputable def competitiveThresholdAction (w wBar lamS : ℝ) : Fin 3 :=
  if lamS ≤ min wBar w then 2 else if wBar < lamS ∧ wBar ≤ w then 1 else 0

lemma competitiveThresholdAction_def (w wBar lamS : ℝ) :
    competitiveThresholdAction w wBar lamS =
      if lamS ≤ min wBar w then 2 else if wBar < lamS ∧ wBar ≤ w then 1 else 0 := rfl

/-- Competitive threshold action selects immediate admission (`2`) if and only if
`lamS ≤ min wBar w`. -/
theorem competitiveThresholdAction_eq_two_iff {w wBar lamS : ℝ} :
    competitiveThresholdAction w wBar lamS = 2 ↔ lamS ≤ min wBar w := by
  rw [competitiveThresholdAction_def]
  split_ifs with h₁ <;> simp [h₁]

/-- Competitive threshold action selects queue placement (`1`) if and only if
`wBar < lamS ∧ wBar ≤ w`. -/
theorem competitiveThresholdAction_eq_one_iff {w wBar lamS : ℝ} :
    competitiveThresholdAction w wBar lamS = 1 ↔ wBar < lamS ∧ wBar ≤ w := by
  rw [competitiveThresholdAction_def]
  split_ifs with h₁ h₂
  · exact iff_of_false (by decide) fun h ↦ not_lt_of_ge (le_trans h₁ (min_le_left _ _)) h.1
  · simp [h₂]
  · simp [h₂]

/-- Competitive threshold action selects local fallback (`0`) if and only if `w < lamS` and
`w < wBar`. -/
theorem competitiveThresholdAction_eq_zero_iff {w wBar lamS : ℝ} :
    competitiveThresholdAction w wBar lamS = 0 ↔ w < lamS ∧ w < wBar := by
  rw [competitiveThresholdAction_def]
  split_ifs with h₁ h₂
  · exact iff_of_false (by decide) fun h ↦ not_lt_of_ge (le_trans h₁ (min_le_right _ _)) h.1
  · exact iff_of_false (by decide) fun h ↦ not_lt_of_ge h₂.2 h.2
  · refine iff_of_true rfl ⟨?_, ?_⟩
    · by_contra! hw
      exact h₁ (le_min (by by_contra! hb; exact h₂ ⟨hb, hb.le.trans hw⟩) hw)
    · by_contra! hb
      have hl : wBar < lamS := by by_contra! hl; exact h₁ (le_min hl (hl.trans hb))
      exact h₂ ⟨hl, hb⟩

/-- Threshold scheduling rule when the server is fully occupied (`|M_t| = M`), choosing queue
placement (`1`) when `wBar ≤ w` and local execution (`0`) otherwise. -/
noncomputable def fullyOccupiedThresholdAction (w wBar : ℝ) : Fin 3 :=
  if wBar ≤ w then 1 else 0

lemma fullyOccupiedThresholdAction_def (w wBar : ℝ) :
    fullyOccupiedThresholdAction w wBar = if wBar ≤ w then 1 else 0 := rfl

/-- Fully occupied threshold action selects queue placement (`1`) if and only if `wBar ≤ w`. -/
theorem fullyOccupiedThresholdAction_eq_one_iff {w wBar : ℝ} :
    fullyOccupiedThresholdAction w wBar = 1 ↔ wBar ≤ w := by
  rw [fullyOccupiedThresholdAction_def]; split_ifs with h <;> simp [h]

/-- Fully occupied threshold action selects local fallback (`0`) if and only if `w < wBar`. -/
theorem fullyOccupiedThresholdAction_eq_zero_iff {w wBar : ℝ} :
    fullyOccupiedThresholdAction w wBar = 0 ↔ w < wBar := by
  rw [fullyOccupiedThresholdAction_def]
  split_ifs with h
  · exact iff_of_false (by decide) (not_lt_of_ge h)
  · exact iff_of_true rfl (lt_of_not_ge h)

/-- Under a fully occupied server, `fullyOccupiedThresholdAction` never assigns immediate
execution (`2`). -/
theorem fullyOccupiedThresholdAction_ne_two (w wBar : ℝ) :
    fullyOccupiedThresholdAction w wBar ≠ 2 := by
  rw [fullyOccupiedThresholdAction_def]; split_ifs <;> decide

/-- Threshold scheduling rule under abundant server capacity (`|O_t| ≤ M - |M_t|`), choosing
immediate execution (`2`) when `0 ≤ w` and local execution (`0`) otherwise. -/
noncomputable def abundantThresholdAction (w : ℝ) : Fin 3 :=
  if 0 ≤ w then 2 else 0

lemma abundantThresholdAction_def (w : ℝ) :
    abundantThresholdAction w = if 0 ≤ w then 2 else 0 := rfl

/-- Abundant-capacity threshold action selects immediate admission (`2`) if and only if
`0 ≤ w`. -/
theorem abundantThresholdAction_eq_two_iff {w : ℝ} :
    abundantThresholdAction w = 2 ↔ 0 ≤ w := by
  rw [abundantThresholdAction_def]; split_ifs with h <;> simp [h]

/-- Abundant-capacity threshold action selects local fallback (`0`) if and only if `w < 0`. -/
theorem abundantThresholdAction_eq_zero_iff {w : ℝ} :
    abundantThresholdAction w = 0 ↔ w < 0 := by
  rw [abundantThresholdAction_def]
  split_ifs with h
  · exact iff_of_false (by decide) (not_lt_of_ge h)
  · exact iff_of_true rfl (lt_of_not_ge h)

/-- Under abundant server capacity, `abundantThresholdAction` never assigns queue placement
(`1`). -/
theorem abundantThresholdAction_ne_one (w : ℝ) :
    abundantThresholdAction w ≠ 1 := by
  rw [abundantThresholdAction_def]; split_ifs <;> decide

end GainsAndThresholds

end Papers.arxiv_2607_18244
