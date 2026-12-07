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

public import Papers.arxiv_2607_18244.SystemModel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Decentralized Edge Screening, Offline PRM Return, and Local Decision Optimality

This module formalizes Section IV-A, the binary policy advantage identity of Section IV-B, and
Appendix A of Tianji He, Yulin Shao, and Fen Hou, *Accelerating Heterogeneous Agent Collaboration
in Dynamic Edge Networks* (`arXiv:2607.18244v1`), proved under standard Lean axioms. It covers
Stage-1 binary screening and two-stage action reconciliation, offline PRM trajectory and step
rewards with telescoping, PPO three-step TD targets and advantages, deterministic and expected
optimality of local execution, and the `PMF (Fin 2)` policy advantage identity.

## Main declarations

* `Papers.«arxiv-2607.18244».twoStageAction`,
  `Papers.«arxiv-2607.18244».mem_sdiff_candidateSet_iff`,
  `Papers.«arxiv-2607.18244».admittedSet_twoStageAction_eq_candidateSet`,
  `Papers.«arxiv-2607.18244».isGlobalActionFeasible_twoStageAction_iff`: reconciled two-stage
  action and reduction of admitted requests and global constraints from `\mathcal{U}_t` to
  `\mathcal{O}_t`.
* `Papers.«arxiv-2607.18244».stage1CompCost`, `Papers.«arxiv-2607.18244».coarseTrajectoryReturn`,
  `Papers.«arxiv-2607.18244».coarseStepReward`,
  `Papers.«arxiv-2607.18244».coarseTrajectoryReturn_eq_sum_coarseStepReward`: Stage-1 compute cost,
  coarse PRM trajectory return, stepwise PRM reward, and telescoping decomposition.
* `Papers.«arxiv-2607.18244».threeStepTDTarget`, `Papers.«arxiv-2607.18244».threeStepAdvantage`,
  `Papers.«arxiv-2607.18244».threeStepAdvantage_eq_sum_tdError`,
  `Papers.«arxiv-2607.18244».threeStepAdvantage_coarseStepReward_eq`,
  `Papers.«arxiv-2607.18244».threeStepAdvantage_prm_eq`: three-step PPO TD target and advantage,
  one-step TD-residual sum, and PRM potential cancellation.
* `Papers.«arxiv-2607.18244».stage1TrueQ`, `Papers.«arxiv-2607.18244».stage1TrueQ_one_le_coarse`,
  `Papers.«arxiv-2607.18244».prop_stage1_local_optimality`,
  `Papers.«arxiv-2607.18244».prop_stage1_expected_local_optimality`,
  `Papers.«arxiv-2607.18244».exists_stage1_offload_reversal`: true global Stage-1 action-value
  function, deterministic and expected local optimality, and candidate-reversal sharpness.
* `Papers.«arxiv-2607.18244».binaryPolicyValue`, `Papers.«arxiv-2607.18244».binaryPolicyAdvantage`,
  `Papers.«arxiv-2607.18244».binaryPolicyAdvantage_one_eq`,
  `Papers.«arxiv-2607.18244».binaryPolicyAdvantage_zero_eq`,
  `Papers.«arxiv-2607.18244».q_diff_eq_binaryPolicyAdvantage_div`: value and advantage of
  randomized `PMF (Fin 2)` policies and `Q(x, 1) - Q(x, 0) = A(x, 1) / π(0 | x)`.

## Source correspondence

* `\label{eq:pre_action_new}` (`Main.tex:415-426, 462`): `twoStageAction`,
  `mem_sdiff_candidateSet_iff`, `twoStageAction_eq_zero_of_mem_sdiff_candidateSet`,
  `admittedSet_twoStageAction_eq_candidateSet`, `isGlobalActionFeasible_twoStageAction_iff`.
* `\label{eq:pre_return_new}`, `\label{eq:pre_reward_new}`, `\label{eq:pre_return_sum_new}`
  (`Main.tex:427-447`): `stage1CompCost`, `coarseTrajectoryReturn`, `coarseStepReward`,
  `coarseTrajectoryReturn_eq_systemUtility`, `coarseTrajectoryReturn_eq_sum_coarseStepReward`.
* `\label{eq:pre_td_target_new}`, `\label{eq:pre_advantage_new}` (`Main.tex:449-459`):
  `threeStepTDTarget`, `threeStepAdvantage`, `threeStepAdvantage_eq_sum_tdError`,
  `threeStepAdvantage_coarseStepReward_eq`, `threeStepAdvantage_prm_eq`.
* Proposition 1 (`\label{thm:1}`, `Main.tex:464-478`) and Appendix A (`\label{sec:AppA}`,
  `Main.tex:925-948`): `stage1TrueQ`, `stage1TrueQ_zero`, `stage1TrueQ_one`,
  `stage1TrueQ_one_le_coarse`, `prop_stage1_local_optimality`, `expected_stage1TrueQ_zero`,
  `expected_stage1TrueQ_one`, `prop_stage1_expected_local_optimality`,
  `exists_stage1_offload_reversal`.
* `\label{eq:adv_identity_stage2}` (`Main.tex:643-650`): `binaryPolicyValue`,
  `binaryPolicyAdvantage`, `binaryPolicyAdvantage_one_eq`, `binaryPolicyAdvantage_zero_eq`,
  `q_diff_eq_binaryPolicyAdvantage_div`, `exists_stochastic_binaryPolicy_advantage_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2607_18244

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Stage-1 Local Screening and Two-Stage Action Reconciliation -/

section Stage1Reconciliation

/-- Reconciled task-level action in `Fin 3` resulting from Stage-1 binary screening `a : ι → Fin 2`
followed by Stage-2 server scheduling `αStage2 : ι → Fin 3`: tasks choosing `a i = 0` bind
immediately to local execution (`0 : Fin 3`), while candidates with `a i = 1` adopt `αStage2 i`. -/
def twoStageAction {ι : Type*} (a : ι → Fin 2) (αStage2 : ι → Fin 3) (i : ι) : Fin 3 :=
  if a i = 0 then 0 else αStage2 i

lemma twoStageAction_def {ι : Type*} (a : ι → Fin 2) (αStage2 : ι → Fin 3) (i : ι) :
    twoStageAction a αStage2 i = if a i = 0 then 0 else αStage2 i := rfl

@[simp]
theorem twoStageAction_apply_of_zero {ι : Type*} {a : ι → Fin 2} (αStage2 : ι → Fin 3) {i : ι}
    (ha : a i = 0) : twoStageAction a αStage2 i = 0 := by simp [twoStageAction_def, ha]

@[simp]
theorem twoStageAction_apply_of_one {ι : Type*} {a : ι → Fin 2} (αStage2 : ι → Fin 3) {i : ι}
    (ha : a i = 1) : twoStageAction a αStage2 i = αStage2 i := by simp [twoStageAction_def, ha]

/-- Active requests excluded from `candidateSet uActive a` are precisely the active requests whose
Stage-1 screening decision selects local execution `a i = 0`. -/
theorem mem_sdiff_candidateSet_iff {ι : Type*} [DecidableEq ι] {uActive : Finset ι}
    {a : ι → Fin 2} {i : ι} :
    i ∈ uActive \ candidateSet uActive a ↔ i ∈ uActive ∧ a i = 0 := by
  rw [Finset.mem_sdiff, mem_candidateSet_iff]
  generalize h : a i = ai
  fin_cases ai <;> simp

/-- Every active request outside the Stage-1 candidate pool is assigned local SLM execution `0`
under `twoStageAction`. -/
theorem twoStageAction_eq_zero_of_mem_sdiff_candidateSet {ι : Type*} [DecidableEq ι]
    {uActive : Finset ι} {a : ι → Fin 2} (αStage2 : ι → Fin 3) {i : ι}
    (hi : i ∈ uActive \ candidateSet uActive a) : twoStageAction a αStage2 i = 0 :=
  twoStageAction_apply_of_zero αStage2 (mem_sdiff_candidateSet_iff.mp hi).2

/-- Every request in the Stage-1 candidate pool receives the Stage-2 scheduler assignment
`αStage2 i` under `twoStageAction`. -/
theorem twoStageAction_eq_of_mem_candidateSet {ι : Type*} {uActive : Finset ι} {a : ι → Fin 2}
    (αStage2 : ι → Fin 3) {i : ι} (hi : i ∈ candidateSet uActive a) :
    twoStageAction a αStage2 i = αStage2 i :=
  twoStageAction_apply_of_one αStage2 (mem_candidateSet_iff.mp hi).2

/-- Stepwise latency of `twoStageAction` collapses to the local SLM delay `ts` whenever Stage-1
screening selects `a i = 0`, independent of communication and queuing delays. -/
theorem stepLatency_twoStageAction_of_zero {ι : Type*} (ts tl tc tq : ℝ) {a : ι → Fin 2}
    (αStage2 : ι → Fin 3) {i : ι} (ha : a i = 0) :
    stepLatency ts tl tc tq (twoStageAction a αStage2 i) = ts := by
  rw [twoStageAction_apply_of_zero αStage2 ha, stepLatency_zero]

/-- Immediate server admissions from the full active set `uActive` under `twoStageAction a αStage2`
coincide with immediate admissions selected by `αStage2` from `candidateSet uActive a`. -/
theorem admittedSet_twoStageAction_eq_candidateSet {ι : Type*} (uActive : Finset ι)
    (a : ι → Fin 2) (αStage2 : ι → Fin 3) :
    admittedSet uActive (twoStageAction a αStage2) =
      admittedSet (candidateSet uActive a) αStage2 := by
  ext i
  simp only [mem_admittedSet_iff, mem_candidateSet_iff, twoStageAction_def]
  generalize h : a i = ai
  fin_cases ai <;> simp

/-- Global server concurrency and uplink bandwidth feasibility on `uActive` under the reconciled
action `twoStageAction a αStage2` is equivalent to Stage-2 feasibility restricted to
`candidateSet uActive a`. -/
theorem isGlobalActionFeasible_twoStageAction_iff {ι : Type*} (uActive mInService : Finset ι)
    (M : ℕ) (B : ℝ) (a : ι → Fin 2) (αStage2 : ι → Fin 3) (bw : ι → ℝ) :
    IsGlobalActionFeasible uActive mInService M B (twoStageAction a αStage2) bw ↔
      IsGlobalActionFeasible (candidateSet uActive a) mInService M B αStage2 bw := by
  rw [isGlobalActionFeasible_def, isGlobalActionFeasible_def,
    admittedSet_twoStageAction_eq_candidateSet]

end Stage1Reconciliation

/-! ### Offline PRM Supervision and Telescoping Coarse Return -/

section CoarseReturn

/-- Computational latency cost `D(x, a)` incurred by a Stage-1 binary action `a ∈ {0, 1}`: local
SLM execution delay `ts` for `a = 0` and server LLM execution delay `tl` for `a = 1`. -/
def stage1CompCost (ts tl : ℝ) (a : Fin 2) : ℝ :=
  if a = 0 then ts else tl

lemma stage1CompCost_def (ts tl : ℝ) (a : Fin 2) :
    stage1CompCost ts tl a = if a = 0 then ts else tl := rfl

@[simp] lemma stage1CompCost_zero (ts tl : ℝ) : stage1CompCost ts tl 0 = ts := rfl
@[simp] lemma stage1CompCost_one (ts tl : ℝ) : stage1CompCost ts tl 1 = tl := rfl

/-- Non-negativity of the Stage-1 computational cost when local and server execution delays are
non-negative. -/
theorem stage1CompCost_nonneg {ts tl : ℝ} (hts : 0 ≤ ts) (htl : 0 ≤ tl) (a : Fin 2) :
    0 ≤ stage1CompCost ts tl a := by fin_cases a <;> simp [hts, htl]

/-- Stage-1 computational cost agrees with `stepLatency` when communication and queuing delays are
zero. -/
theorem stage1CompCost_eq_stepLatency_zero_delays (ts tl : ℝ) (a : Fin 2) :
    stage1CompCost ts tl a = stepLatency ts tl 0 0 (if a = 0 then 0 else 2) := by
  fin_cases a <;> simp

/-- Coarse trajectory-level return `G_{\mathrm{pre}}(\tau_i)` across `K` active decision epochs,
measuring net PRM score improvement minus `β`-weighted cumulative computational cost. -/
def coarseTrajectoryReturn {Ctx : Type*} (prm : Ctx → ℝ) (β : ℝ) (K : ℕ) (x : ℕ → Ctx)
    (cost : ℕ → Fin 2 → ℝ) (a : ℕ → Fin 2) : ℝ :=
  prm (x K) - prm (x 0) - β * ∑ k ∈ Finset.range K, cost k (a k)

lemma coarseTrajectoryReturn_def {Ctx : Type*} (prm : Ctx → ℝ) (β : ℝ) (K : ℕ) (x : ℕ → Ctx)
    (cost : ℕ → Fin 2 → ℝ) (a : ℕ → Fin 2) :
    coarseTrajectoryReturn prm β K x cost a =
      prm (x K) - prm (x 0) - β * ∑ k ∈ Finset.range K, cost k (a k) := rfl

@[simp]
lemma coarseTrajectoryReturn_zero {Ctx : Type*} (prm : Ctx → ℝ) (β : ℝ) (x : ℕ → Ctx)
    (cost : ℕ → Fin 2 → ℝ) (a : ℕ → Fin 2) : coarseTrajectoryReturn prm β 0 x cost a = 0 := by
  simp [coarseTrajectoryReturn_def]

/-- Coarse trajectory return expressed via `systemUtility` and `trajectoryLatency` on the net PRM
quality gain `prm (x K) - prm (x 0)`. -/
theorem coarseTrajectoryReturn_eq_systemUtility {Ctx : Type*} (prm : Ctx → ℝ) (β : ℝ) (K : ℕ)
    (x : ℕ → Ctx) (cost : ℕ → Fin 2 → ℝ) (a : ℕ → Fin 2) :
    coarseTrajectoryReturn prm β K x cost a =
      systemUtility (prm (x K) - prm (x 0)) β (trajectoryLatency K (fun k ↦ cost k (a k))) := by
  rw [coarseTrajectoryReturn_def, systemUtility_def, trajectoryLatency_def]

/-- Immediate per-step coarse reward `r_{i,t}` associated with transitioning from context `xCurr`
to `xNext` under Stage-1 action `a` and computational cost `cost a`. -/
def coarseStepReward {Ctx : Type*} (prm : Ctx → ℝ) (β : ℝ) (xCurr xNext : Ctx)
    (cost : Fin 2 → ℝ) (a : Fin 2) : ℝ :=
  prm xNext - prm xCurr - β * cost a

lemma coarseStepReward_def {Ctx : Type*} (prm : Ctx → ℝ) (β : ℝ) (xCurr xNext : Ctx)
    (cost : Fin 2 → ℝ) (a : Fin 2) :
    coarseStepReward prm β xCurr xNext cost a = prm xNext - prm xCurr - β * cost a := rfl

/-- Single-step recursion extending `coarseTrajectoryReturn` from `K` to `K + 1` reasoning steps by
adding `coarseStepReward` at step `K`. -/
theorem coarseTrajectoryReturn_succ {Ctx : Type*} (prm : Ctx → ℝ) (β : ℝ) (K : ℕ) (x : ℕ → Ctx)
    (cost : ℕ → Fin 2 → ℝ) (a : ℕ → Fin 2) :
    coarseTrajectoryReturn prm β (K + 1) x cost a =
      coarseTrajectoryReturn prm β K x cost a +
        coarseStepReward prm β (x K) (x (K + 1)) (cost K) (a K) := by
  rw [coarseTrajectoryReturn_def, coarseTrajectoryReturn_def, coarseStepReward_def,
    Finset.sum_range_succ]
  ring

/-- Exact telescoping decomposition equating the trajectory-level coarse return across `K` steps
with the sum of immediate per-step PRM rewards. -/
theorem coarseTrajectoryReturn_eq_sum_coarseStepReward {Ctx : Type*} (prm : Ctx → ℝ) (β : ℝ)
    (K : ℕ) (x : ℕ → Ctx) (cost : ℕ → Fin 2 → ℝ) (a : ℕ → Fin 2) :
    coarseTrajectoryReturn prm β K x cost a =
      ∑ k ∈ Finset.range K, coarseStepReward prm β (x k) (x (k + 1)) (cost k) (a k) := by
  induction K with
  | zero => simp
  | succ k ih => rw [coarseTrajectoryReturn_succ, ih, Finset.sum_range_succ]

end CoarseReturn

/-! ### Three-Step PPO Temporal-Difference Target and Advantage -/

section ThreeStepTD

/-- Undiscounted three-step TD return target summing three consecutive step rewards with the
bootstrapped value estimate `vNext3` after the third transition. -/
def threeStepTDTarget (r0 r1 r2 vNext3 : ℝ) : ℝ := r0 + r1 + r2 + vNext3

lemma threeStepTDTarget_def (r0 r1 r2 vNext3 : ℝ) :
    threeStepTDTarget r0 r1 r2 vNext3 = r0 + r1 + r2 + vNext3 := rfl

/-- Three-step TD advantage estimator obtained by subtracting `vCurr` from `threeStepTDTarget`. -/
def threeStepAdvantage (r0 r1 r2 vCurr vNext3 : ℝ) : ℝ := threeStepTDTarget r0 r1 r2 vNext3 - vCurr

lemma threeStepAdvantage_def (r0 r1 r2 vCurr vNext3 : ℝ) :
    threeStepAdvantage r0 r1 r2 vCurr vNext3 = threeStepTDTarget r0 r1 r2 vNext3 - vCurr := rfl

/-- Decomposition of the three-step advantage estimator into the sum of three consecutive one-step
temporal-difference residuals `(r_k + v_{k+1} - v_k)`. -/
theorem threeStepAdvantage_eq_sum_tdError (r0 r1 r2 v0 v1 v2 v3 : ℝ) :
    threeStepAdvantage r0 r1 r2 v0 v3 = (r0 + v1 - v0) + (r1 + v2 - v1) + (r2 + v3 - v2) := by
  rw [threeStepAdvantage_def, threeStepTDTarget_def]; ring

/-- Intermediate PRM evaluations `prm x1` and `prm x2` cancel identically inside the three-step
advantage evaluated on `coarseStepReward`. -/
theorem threeStepAdvantage_coarseStepReward_eq {Ctx : Type*} (prm : Ctx → ℝ) (β : ℝ)
    (x0 x1 x2 x3 : Ctx) (c0 c1 c2 : Fin 2 → ℝ) (a0 a1 a2 : Fin 2) (vCurr vNext3 : ℝ) :
    threeStepAdvantage (coarseStepReward prm β x0 x1 c0 a0) (coarseStepReward prm β x1 x2 c1 a1)
        (coarseStepReward prm β x2 x3 c2 a2) vCurr vNext3 =
      (prm x3 - prm x0) + (vNext3 - vCurr) - β * (c0 a0 + c1 a1 + c2 a2) := by
  rw [threeStepAdvantage_def, threeStepTDTarget_def, coarseStepReward_def, coarseStepReward_def,
    coarseStepReward_def]; ring

/-- Closed-form telescoping expression for `threeStepAdvantage` on `coarseStepReward` when the
bootstrap value function equals `prm`. -/
theorem threeStepAdvantage_prm_eq {Ctx : Type*} (prm : Ctx → ℝ) (β : ℝ)
    (x0 x1 x2 x3 : Ctx) (c0 c1 c2 : Fin 2 → ℝ) (a0 a1 a2 : Fin 2) :
    threeStepAdvantage (coarseStepReward prm β x0 x1 c0 a0) (coarseStepReward prm β x1 x2 c1 a1)
        (coarseStepReward prm β x2 x3 c2 a2) (prm x0) (prm x3) =
      2 * (prm x3 - prm x0) - β * (c0 a0 + c1 a1 + c2 a2) := by
  rw [threeStepAdvantage_coarseStepReward_eq]; ring

end ThreeStepTD

/-! ### Optimality of the Stage-1 Local Screening Decision -/

section Stage1Optimality

/-- True global Stage-1 action-value function `\widetilde{Q}_{i,t}(a)` incorporating uplink
communication delay `tc` and server queuing delay `tq` on the offloading branch `a = 1` while
leaving the local branch `a = 0` unchanged. -/
def stage1TrueQ {Ctx : Type*} (qCoarse : Ctx → Fin 2 → ℝ) (x : Ctx) (β tc tq : ℝ)
    (a : Fin 2) : ℝ :=
  if a = 0 then qCoarse x 0 else qCoarse x 1 - β * (tc + tq)

lemma stage1TrueQ_def {Ctx : Type*} (qCoarse : Ctx → Fin 2 → ℝ) (x : Ctx) (β tc tq : ℝ)
    (a : Fin 2) :
    stage1TrueQ qCoarse x β tc tq a =
      if a = 0 then qCoarse x 0 else qCoarse x 1 - β * (tc + tq) := rfl

/-- For the local execution action `0`, the true global action-value function coincides with the
coarse action-value function because neither communication nor queuing delay is incurred. -/
@[simp] theorem stage1TrueQ_zero {Ctx : Type*} (qCoarse : Ctx → Fin 2 → ℝ) (x : Ctx)
    (β tc tq : ℝ) : stage1TrueQ qCoarse x β tc tq 0 = qCoarse x 0 := rfl

/-- For the offloading candidate action `1`, the true global action-value function subtracts the
`β`-weighted sum of communication and queuing delays from `qCoarse x 1`. -/
@[simp] theorem stage1TrueQ_one {Ctx : Type*} (qCoarse : Ctx → Fin 2 → ℝ) (x : Ctx)
    (β tc tq : ℝ) : stage1TrueQ qCoarse x β tc tq 1 = qCoarse x 1 - β * (tc + tq) := rfl

/-- Under non-negative latency weight `β` and non-negative communication and queuing delays, the
true offloading value never exceeds the coarse offloading value. -/
theorem stage1TrueQ_one_le_coarse {Ctx : Type*} (qCoarse : Ctx → Fin 2 → ℝ) (x : Ctx)
    {β tc tq : ℝ} (hβ : 0 ≤ β) (htc : 0 ≤ tc) (htq : 0 ≤ tq) :
    stage1TrueQ qCoarse x β tc tq 1 ≤ qCoarse x 1 := by
  rw [stage1TrueQ_one]; have hpen := mul_nonneg hβ (add_nonneg htc htq); linarith

/-- Deterministic optimality of the Stage-1 local decision: whenever `qCoarse x 1 ≤ qCoarse x 0`
and `β, tc, tq ≥ 0`, staying local (`a = 0`) dominates offloading (`a = 1`) and maximizes
`stage1TrueQ` over all binary actions `a : Fin 2`. -/
theorem prop_stage1_local_optimality {Ctx : Type*} (qCoarse : Ctx → Fin 2 → ℝ) (x : Ctx)
    {β tc tq : ℝ} (hCoarse : qCoarse x 1 ≤ qCoarse x 0)
    (hβ : 0 ≤ β) (htc : 0 ≤ tc) (htq : 0 ≤ tq) :
    stage1TrueQ qCoarse x β tc tq 1 ≤ stage1TrueQ qCoarse x β tc tq 0 ∧
      ∀ a : Fin 2, stage1TrueQ qCoarse x β tc tq a ≤ stage1TrueQ qCoarse x β tc tq 0 := by
  have h10 : stage1TrueQ qCoarse x β tc tq 1 ≤ stage1TrueQ qCoarse x β tc tq 0 := calc
    stage1TrueQ qCoarse x β tc tq 1 ≤ qCoarse x 1 :=
      stage1TrueQ_one_le_coarse qCoarse x hβ htc htq
    _ ≤ qCoarse x 0 := hCoarse
    _ = stage1TrueQ qCoarse x β tc tq 0 := (stage1TrueQ_zero qCoarse x β tc tq).symm
  refine ⟨h10, fun a ↦ ?_⟩
  fin_cases a <;> [exact le_rfl; exact h10]

/-- Expected true local value over random channel and queue states equals the deterministic coarse
local value `qCoarse x 0` on any probability space. -/
theorem expected_stage1TrueQ_zero {Ω Ctx : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (qCoarse : Ctx → Fin 2 → ℝ) (x : Ctx) (β : ℝ) (tc tq : Ω → ℝ) :
    (∫ ω, stage1TrueQ qCoarse x β (tc ω) (tq ω) 0 ∂P) = qCoarse x 0 := by simp [integral_const]

/-- Expected true offloading value over integrable random communication and queuing delays equals
`qCoarse x 1` minus `β` times the sum of expected delays. -/
theorem expected_stage1TrueQ_one {Ω Ctx : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (qCoarse : Ctx → Fin 2 → ℝ) (x : Ctx) (β : ℝ) {tc tq : Ω → ℝ}
    (htcInt : Integrable tc P) (htqInt : Integrable tq P) :
    (∫ ω, stage1TrueQ qCoarse x β (tc ω) (tq ω) 1 ∂P) =
      qCoarse x 1 - β * ((∫ ω, tc ω ∂P) + ∫ ω, tq ω ∂P) := by
  have hPenInt : Integrable (fun ω ↦ β * (tc ω + tq ω)) P := (htcInt.add htqInt).const_mul β
  simp only [stage1TrueQ_one]
  rw [integral_sub (integrable_const (qCoarse x 1)) hPenInt, integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_add htcInt htqInt]

/-- Stochastic optimality of the Stage-1 local decision under expectation over random channel and
queue states: if `qCoarse x 1 ≤ qCoarse x 0`, `0 ≤ β`, and `tc, tq` are integrable and almost
everywhere non-negative under a probability measure `P`, then the expected true offloading value is
at most the expected true local value. -/
theorem prop_stage1_expected_local_optimality {Ω Ctx : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (qCoarse : Ctx → Fin 2 → ℝ) (x : Ctx) {β : ℝ} {tc tq : Ω → ℝ}
    (hCoarse : qCoarse x 1 ≤ qCoarse x 0) (hβ : 0 ≤ β)
    (htcInt : Integrable tc P) (htqInt : Integrable tq P)
    (htcNonneg : 0 ≤ᵐ[P] tc) (htqNonneg : 0 ≤ᵐ[P] tq) :
    (∫ ω, stage1TrueQ qCoarse x β (tc ω) (tq ω) 1 ∂P) ≤
      ∫ ω, stage1TrueQ qCoarse x β (tc ω) (tq ω) 0 ∂P := by
  have hInt1 : Integrable (fun ω ↦ stage1TrueQ qCoarse x β (tc ω) (tq ω) 1) P :=
    (integrable_const (qCoarse x 1)).sub ((htcInt.add htqInt).const_mul β)
  refine integral_mono_ae hInt1 (integrable_const (qCoarse x 0)) ?_
  filter_upwards [htcNonneg, htqNonneg] with ω htc htq
  exact (prop_stage1_local_optimality qCoarse x hCoarse hβ htc htq).1

/-- Exact threshold characterization of when communication and queuing delays reverse a coarse
offloading preference back to local execution. -/
theorem stage1TrueQ_one_lt_zero_iff {Ctx : Type*} (qCoarse : Ctx → Fin 2 → ℝ) (x : Ctx)
    (β tc tq : ℝ) :
    stage1TrueQ qCoarse x β tc tq 1 < stage1TrueQ qCoarse x β tc tq 0 ↔
      qCoarse x 1 - qCoarse x 0 < β * (tc + tq) := by
  rw [stage1TrueQ_one, stage1TrueQ_zero]
  constructor <;> intro h <;> linarith

/-- Sharpness witness for non-binding Stage-1 candidacy: on every context `x`, there exist coarse
action values strictly favoring offloading (`qCoarse x 0 < qCoarse x 1`) together with strictly
positive `β, tc, tq` for which `stage1TrueQ` strictly favors local execution. -/
theorem exists_stage1_offload_reversal {Ctx : Type*} (x : Ctx) :
    ∃ (qCoarse : Ctx → Fin 2 → ℝ) (β tc tq : ℝ),
      qCoarse x 0 < qCoarse x 1 ∧ 0 < β ∧ 0 < tc ∧ 0 < tq ∧
        stage1TrueQ qCoarse x β tc tq 1 < stage1TrueQ qCoarse x β tc tq 0 := by
  refine ⟨fun _ a ↦ if a = 0 then 0 else 1, 1, 1, 1, ?_⟩
  norm_num [stage1TrueQ_def]

end Stage1Optimality

/-! ### Binary Policy Value and Advantage Identity for Stage-2 Value-Difference Estimation -/

section BinaryPolicyAdvantage

private lemma pmf_apply_toReal_ne_zero_iff {α : Type*} (p : PMF α) (a : α) :
    (p a).toReal ≠ 0 ↔ p a ≠ 0 := by
  rw [ne_eq, ENNReal.toReal_eq_zero_iff, not_or]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, p.apply_ne_top a⟩⟩

private lemma pmf_fin2_toReal_add_eq_one {Ctx : Type*} (π : Ctx → PMF (Fin 2)) (x : Ctx) :
    (π x 0).toReal + (π x 1).toReal = 1 := by
  have hsum : (∑ a : Fin 2, π x a) = 1 := (hasSum_fintype (π x)).unique (π x).hasSum_coe_one
  rw [Fin.sum_univ_two] at hsum
  have hreal := congrArg ENNReal.toReal hsum
  rwa [ENNReal.toReal_add ((π x).apply_ne_top 0) ((π x).apply_ne_top 1), ENNReal.toReal_one]
    at hreal

/-- State-value function `V_π(x) = π(0 | x) Q(x, 0) + π(1 | x) Q(x, 1)` induced by a randomized
binary policy `π : Ctx → PMF (Fin 2)` and action-value function `q`. -/
noncomputable def binaryPolicyValue {Ctx : Type*} (π : Ctx → PMF (Fin 2))
    (q : Ctx → Fin 2 → ℝ) (x : Ctx) : ℝ :=
  (π x 0).toReal * q x 0 + (π x 1).toReal * q x 1

lemma binaryPolicyValue_def {Ctx : Type*} (π : Ctx → PMF (Fin 2)) (q : Ctx → Fin 2 → ℝ)
    (x : Ctx) : binaryPolicyValue π q x = (π x 0).toReal * q x 0 + (π x 1).toReal * q x 1 := rfl

/-- Summation representation of `binaryPolicyValue` over `a : Fin 2`. -/
theorem binaryPolicyValue_eq_sum {Ctx : Type*} (π : Ctx → PMF (Fin 2))
    (q : Ctx → Fin 2 → ℝ) (x : Ctx) :
    binaryPolicyValue π q x = ∑ a : Fin 2, (π x a).toReal * q x a := by
  rw [binaryPolicyValue_def, Fin.sum_univ_two]

/-- Action-advantage function `A_π(x, a) = Q(x, a) - V_π(x)` of a randomized binary policy `π`. -/
noncomputable def binaryPolicyAdvantage {Ctx : Type*} (π : Ctx → PMF (Fin 2))
    (q : Ctx → Fin 2 → ℝ) (x : Ctx) (a : Fin 2) : ℝ :=
  q x a - binaryPolicyValue π q x

lemma binaryPolicyAdvantage_def {Ctx : Type*} (π : Ctx → PMF (Fin 2)) (q : Ctx → Fin 2 → ℝ)
    (x : Ctx) (a : Fin 2) :
    binaryPolicyAdvantage π q x a = q x a - binaryPolicyValue π q x := rfl

/-- Closed-form expression for the offloading advantage `A_π(x, 1)` as
`π(0 | x) (Q(x, 1) - Q(x, 0))`. -/
theorem binaryPolicyAdvantage_one_eq {Ctx : Type*} (π : Ctx → PMF (Fin 2))
    (q : Ctx → Fin 2 → ℝ) (x : Ctx) :
    binaryPolicyAdvantage π q x 1 = (π x 0).toReal * (q x 1 - q x 0) := by
  have hprob := pmf_fin2_toReal_add_eq_one π x
  rw [binaryPolicyAdvantage_def, binaryPolicyValue_def]
  linear_combination -q x 1 * hprob

/-- Closed-form expression for the local advantage `A_π(x, 0)` as
`-π(1 | x) (Q(x, 1) - Q(x, 0))`. -/
theorem binaryPolicyAdvantage_zero_eq {Ctx : Type*} (π : Ctx → PMF (Fin 2))
    (q : Ctx → Fin 2 → ℝ) (x : Ctx) :
    binaryPolicyAdvantage π q x 0 = -(π x 1).toReal * (q x 1 - q x 0) := by
  have hprob := pmf_fin2_toReal_add_eq_one π x
  rw [binaryPolicyAdvantage_def, binaryPolicyValue_def]
  linear_combination -q x 0 * hprob

/-- Zero-mean property of `binaryPolicyAdvantage` under the policy distribution `π x`. -/
theorem expected_binaryPolicyAdvantage_eq_zero {Ctx : Type*} (π : Ctx → PMF (Fin 2))
    (q : Ctx → Fin 2 → ℝ) (x : Ctx) :
    (π x 0).toReal * binaryPolicyAdvantage π q x 0 +
      (π x 1).toReal * binaryPolicyAdvantage π q x 1 = 0 := by
  rw [binaryPolicyAdvantage_zero_eq, binaryPolicyAdvantage_one_eq]; ring

/-- Binary policy advantage-to-value-difference identity: whenever the local screening probability
`π x 0` is non-zero, `Q(x, 1) - Q(x, 0)` equals `A_π(x, 1) / (π x 0).toReal`. -/
theorem q_diff_eq_binaryPolicyAdvantage_div {Ctx : Type*} (π : Ctx → PMF (Fin 2))
    (q : Ctx → Fin 2 → ℝ) (x : Ctx) (hπ0 : π x 0 ≠ 0) :
    q x 1 - q x 0 = binaryPolicyAdvantage π q x 1 / (π x 0).toReal := by
  have hreal : (π x 0).toReal ≠ 0 := (pmf_apply_toReal_ne_zero_iff (π x) 0).mpr hπ0
  rw [binaryPolicyAdvantage_one_eq, mul_div_cancel_left₀ _ hreal]

/-- Real-denominator variant of `q_diff_eq_binaryPolicyAdvantage_div` assuming
`(π x 0).toReal ≠ 0` directly. -/
theorem q_diff_eq_binaryPolicyAdvantage_div_of_toReal_ne_zero {Ctx : Type*}
    (π : Ctx → PMF (Fin 2)) (q : Ctx → Fin 2 → ℝ) (x : Ctx) (hπ0 : (π x 0).toReal ≠ 0) :
    q x 1 - q x 0 = binaryPolicyAdvantage π q x 1 / (π x 0).toReal :=
  q_diff_eq_binaryPolicyAdvantage_div π q x ((pmf_apply_toReal_ne_zero_iff (π x) 0).mp hπ0)

/-- Non-vacuity witness exhibiting a genuinely stochastic binary policy `π : Ctx → PMF (Fin 2)`
assigning positive mass to both actions and an action-value function `q` satisfying the Stage-2
advantage-division identity with strictly positive offloading advantage. -/
theorem exists_stochastic_binaryPolicy_advantage_witness {Ctx : Type*} (x : Ctx) :
    ∃ (π : Ctx → PMF (Fin 2)) (q : Ctx → Fin 2 → ℝ),
      π x 0 ≠ 0 ∧ π x 1 ≠ 0 ∧ 0 < binaryPolicyAdvantage π q x 1 ∧
        q x 1 - q x 0 = binaryPolicyAdvantage π q x 1 / (π x 0).toReal := by
  let pUnif : PMF (Fin 2) :=
    PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞)) (by rw [Fin.sum_univ_two, ENNReal.add_halves])
  let π : Ctx → PMF (Fin 2) := fun _ ↦ pUnif
  let q : Ctx → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 1 else 3
  have hp0 : π x 0 ≠ 0 := by simp [π, pUnif]
  have hp1 : π x 1 ≠ 0 := by simp [π, pUnif]
  refine ⟨π, q, hp0, hp1, ?_, q_diff_eq_binaryPolicyAdvantage_div π q x hp0⟩
  have hreal0 : (π x 0).toReal = 1 / 2 := by
    change ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2
    norm_num
  rw [binaryPolicyAdvantage_one_eq, hreal0]
  norm_num [q]

end BinaryPolicyAdvantage

end Papers.arxiv_2607_18244
