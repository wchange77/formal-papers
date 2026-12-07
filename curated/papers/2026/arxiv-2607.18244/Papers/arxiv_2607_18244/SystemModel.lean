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

public import PaperLib.InformationTheory.GaussianChannel
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Dynamic Edge Network System Model, Latency Decomposition, and Global MDP

This module formalizes Sections II and III of Tianji He, Yulin Shao, and Fen Hou,
*Accelerating Heterogeneous Agent Collaboration in Dynamic Edge Networks* (`arXiv:2607.18244v1`),
covering discrete-slot Poisson task arrivals, progressive chain-of-thought context growth,
active-user and candidate-set accounting, Shannon uplink transmission delay, FLOPs-level
Transformer prefill/decode computational latency, stepwise and trajectory latency accumulation,
and the Lagrangian quality-latency system utility.

## Main declarations

* `Papers.«arxiv-2607.18244».IsPoissonSlotArrival`,
  `Papers.«arxiv-2607.18244».IsPoissonSlotArrival.prob_eq`,
  `Papers.«arxiv-2607.18244».IsPoissonSlotArrival.prob_pos`,
  `Papers.«arxiv-2607.18244».IsPoissonSlotArrival.add`:
  discrete-slot Poisson user arrival process on `ProbabilityTheory.poissonMeasure` with exact
  probability mass formula and superposition under independence.
* `Papers.«arxiv-2607.18244».stepContext`, `Papers.«arxiv-2607.18244».contextTokenLen`,
  `Papers.«arxiv-2607.18244».contextBits`,
  `Papers.«arxiv-2607.18244».stepContext_eq_append_flatten`,
  `Papers.«arxiv-2607.18244».contextTokenLen_stepContext_eq`,
  `Papers.«arxiv-2607.18244».contextBits_stepContext_mono`:
  autoregressive reasoning-step context concatenation and monotone 32-bit-per-token payload growth.
* `Papers.«arxiv-2607.18244».activeUsers`, `Papers.«arxiv-2607.18244».candidateSet`,
  `Papers.«arxiv-2607.18244».admittedSet`,
  `Papers.«arxiv-2607.18244».card_admittedSet_cast_eq_sum_indicator`:
  per-slot active, Stage-1 screened candidate, and immediately admitted task sets.
* `Papers.«arxiv-2607.18244».IsFeasibleSNR`, `Papers.«arxiv-2607.18244».shannonRate`,
  `Papers.«arxiv-2607.18244».shannonRate_eq_mul_complexAWGNCapacityBits`,
  `Papers.«arxiv-2607.18244».commDelay`:
  uplink Shannon data rate bridged to `InformationTheory.complexAWGNCapacityBits` and resulting
  context transmission delay with positivity and monotonicity properties.
* `Papers.«arxiv-2607.18244».prefillFlops`, `Papers.«arxiv-2607.18244».decodeTokenFlops`,
  `Papers.«arxiv-2607.18244».stepFlops`, `Papers.«arxiv-2607.18244».layeredStepFlops`,
  `Papers.«arxiv-2607.18244».sum_decodeTokenFlops_eq_layeredStepFlops`,
  `Papers.«arxiv-2607.18244».compDelay`:
  Transformer prefill, per-token decode, and multi-token incremental step FLOPs and hardware
  execution latency.
* `Papers.«arxiv-2607.18244».IsGlobalActionFeasible`, `Papers.«arxiv-2607.18244».stepLatency`,
  `Papers.«arxiv-2607.18244».trajectoryLatency`, `Papers.«arxiv-2607.18244».systemUtility`:
  global MDP joint-action resource constraints, three-branch stepwise latency, trajectory latency
  sum, and scalar quality-latency trade-off objective.

## Source correspondence

* `\label{sec:system_model}`, `\label{eq:poisson_arrival}`, `\label{eq:context_def}`,
  `\label{eq:active_users}` (`Main.tex:120-201`):
  `IsPoissonSlotArrival`, `stepContext`, `contextTokenLen`, `contextBits`, `activeUsers`.
* `\label{eq:shannon}`, `\label{eq:comm_delay}`, `\label{eq:tc_bandwidth_function}`
  (`Main.tex:202-234, 512-516`):
  `IsFeasibleSNR`, `shannonRate`, `commDelay`.
* `\label{sec:globle_formulation}`, `\label{eq:system_objective}`,
  `\label{eq:task_level_action_cases}`, `\label{eq:joint_action}`,
  `\label{eq:joint_action_constraints}`, `\label{eq:trajectory_latency_new}`,
  `\label{eq:step_latency_under_h}` (`Main.tex:235-312`):
  `admittedSet`, `IsGlobalActionFeasible`, `stepLatency`, `trajectoryLatency`, `systemUtility`.
* `\label{eq:prefill_cost}`, `\label{eq:decode_cost}`, `\label{eq:step_cost}`,
  `\label{eq:TL_delay}`, `\label{eq:TS_delay}` (`Main.tex:353-405`):
  `prefillFlops`, `decodeTokenFlops`, `stepFlops`, `layeredStepFlops`,
  `sum_decodeTokenFlops_eq_layeredStepFlops`, `compDelay`.

## Mathematical remarks

Note that `stepFlops` formalizes the per-layer right-hand side written in
`\label{eq:step_cost}` while `layeredStepFlops` and `sum_decodeTokenFlops_eq_layeredStepFlops`
supply the `v`-layer sum of `\label{eq:decode_cost}`.
-/

@[expose] public section

namespace Papers.arxiv_2607_18244

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-! ### Discrete System Slots and Poisson User Arrivals -/

section PoissonArrivals

/-- Discrete-slot Poisson arrival condition (`\label{eq:poisson_arrival}`): at every system slot
`t : ℕ`, the count `n t` of newly arriving user tasks has law `Po(lam)` under `P`. -/
def IsPoissonSlotArrival {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (lam : ℝ≥0) (n : ℕ → Ω → ℕ) : Prop :=
  ∀ t : ℕ, HasLaw (n t) (poissonMeasure lam) P

lemma isPoissonSlotArrival_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (lam : ℝ≥0) (n : ℕ → Ω → ℕ) :
    IsPoissonSlotArrival P lam n = ∀ t : ℕ, HasLaw (n t) (poissonMeasure lam) P := rfl

@[simp]
lemma isPoissonSlotArrival_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam : ℝ≥0} {n : ℕ → Ω → ℕ} :
    IsPoissonSlotArrival P lam n ↔ ∀ t : ℕ, HasLaw (n t) (poissonMeasure lam) P := Iff.rfl

/-- Exact slot-arrival probability mass `e^{-λ} λ^k / k!` under a Poisson arrival process. -/
theorem IsPoissonSlotArrival.prob_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam : ℝ≥0} {n : ℕ → Ω → ℕ}
    (hArr : IsPoissonSlotArrival P lam n) (t k : ℕ) :
    P.real (n t ⁻¹' {k}) = Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k.factorial : ℝ) := by
  have hLaw := hArr t
  have hMap : P (n t ⁻¹' {k}) = (P.map (n t)) {k} :=
    (Measure.map_apply_of_aemeasurable hLaw.aemeasurable (MeasurableSet.singleton k)).symm
  rw [measureReal_def, hMap, hLaw.map_eq, ← measureReal_def, poissonMeasure_real_singleton]

/-- Strictly positive probability of observing any arrival count `k` when the arrival rate `lam`
is strictly positive. -/
theorem IsPoissonSlotArrival.prob_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam : ℝ≥0} {n : ℕ → Ω → ℕ}
    (hArr : IsPoissonSlotArrival P lam n) (hlam : 0 < lam) (t k : ℕ) :
    0 < P.real (n t ⁻¹' {k}) := by
  have hLaw := hArr t
  have hMap : P (n t ⁻¹' {k}) = (P.map (n t)) {k} :=
    (Measure.map_apply_of_aemeasurable hLaw.aemeasurable (MeasurableSet.singleton k)).symm
  rw [measureReal_def, hMap, hLaw.map_eq, ← measureReal_def]
  exact poissonMeasure_real_singleton_pos k hlam

/-- Independent superposition of two discrete-slot Poisson arrival streams yields a Poisson slot
arrival stream with summed intensity `lam₁ + lam₂`. -/
theorem IsPoissonSlotArrival.add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam₁ lam₂ : ℝ≥0} {n₁ n₂ : ℕ → Ω → ℕ}
    (h₁ : IsPoissonSlotArrival P lam₁ n₁) (h₂ : IsPoissonSlotArrival P lam₂ n₂)
    (hIndep : ∀ t : ℕ, IndepFun (n₁ t) (n₂ t) P) :
    IsPoissonSlotArrival P (lam₁ + lam₂) (fun t ω ↦ n₁ t ω + n₂ t ω) := fun t ↦
  (hIndep t).hasLaw_add_poissonMeasure (h₁ t) (h₂ t)

end PoissonArrivals

/-! ### Autoregressive Reasoning Steps and Growing Token Contexts -/

section StepContexts

/-- Context `x_i^{(k)}` available at the beginning of reasoning step `k` (`\label{eq:context_def}`),
obtained by concatenating the initial query `q` with generated segments `y 0, ..., y (k - 1)`. -/
def stepContext {Tok : Type*} (q : List Tok) (y : ℕ → List Tok) : ℕ → List Tok
  | 0 => q
  | k + 1 => stepContext q y k ++ y k

@[simp]
lemma stepContext_zero {Tok : Type*} (q : List Tok) (y : ℕ → List Tok) :
    stepContext q y 0 = q := rfl

@[simp]
lemma stepContext_succ {Tok : Type*} (q : List Tok) (y : ℕ → List Tok) (k : ℕ) :
    stepContext q y (k + 1) = stepContext q y k ++ y k := rfl

/-- Explicit flattened-prefix representation of `stepContext` matching `\label{eq:context_def}`:
`x_i^{(k)} = q_i ⊕ y_i^{(0)} ⊕ ⋯ ⊕ y_i^{(k-1)}`. -/
theorem stepContext_eq_append_flatten {Tok : Type*} (q : List Tok) (y : ℕ → List Tok) (k : ℕ) :
    stepContext q y k = q ++ ((List.range k).map y).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stepContext_succ, ih, List.range_succ, List.map_append, List.map_singleton,
      List.flatten_append, List.flatten_singleton, List.append_assoc]

/-- Number of tokens `\overline{L}_{i,t}` in a context sequence `ctx`. -/
def contextTokenLen {Tok : Type*} (ctx : List Tok) : ℕ := ctx.length

lemma contextTokenLen_def {Tok : Type*} (ctx : List Tok) :
    contextTokenLen ctx = ctx.length := rfl

@[simp]
lemma contextTokenLen_nil {Tok : Type*} : contextTokenLen ([] : List Tok) = 0 := rfl

@[simp]
lemma contextTokenLen_append {Tok : Type*} (u v : List Tok) :
    contextTokenLen (u ++ v) = contextTokenLen u + contextTokenLen v :=
  List.length_append

/-- Exact token-length formula for `stepContext q y k` as the query length plus the sum of
generated step lengths up to step `k - 1`. -/
theorem contextTokenLen_stepContext_eq {Tok : Type*} (q : List Tok) (y : ℕ → List Tok) (k : ℕ) :
    contextTokenLen (stepContext q y k) =
      contextTokenLen q + ∑ j ∈ Finset.range k, contextTokenLen (y j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stepContext_succ, contextTokenLen_append, ih, Finset.sum_range_succ, add_assoc]

/-- Context token length grows monotonically with the reasoning step index `k`. -/
theorem contextTokenLen_stepContext_mono {Tok : Type*} (q : List Tok) (y : ℕ → List Tok) :
    Monotone (fun k ↦ contextTokenLen (stepContext q y k)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [stepContext_succ, contextTokenLen_append]
  exact Nat.le_add_right _ _

/-- Serialized context payload `L_{i,t} = 32 \overline{L}_{i,t}` in bits under 32-bit token
encoding (`Main.tex:218`). -/
def contextBits {Tok : Type*} (ctx : List Tok) : ℝ :=
  32 * (contextTokenLen ctx : ℝ)

lemma contextBits_def {Tok : Type*} (ctx : List Tok) :
    contextBits ctx = 32 * (contextTokenLen ctx : ℝ) := rfl

theorem contextBits_nonneg {Tok : Type*} (ctx : List Tok) :
    0 ≤ contextBits ctx := by
  rw [contextBits_def]
  positivity

/-- Context payload size in bits grows monotonically across reasoning steps. -/
theorem contextBits_stepContext_mono {Tok : Type*} (q : List Tok) (y : ℕ → List Tok) :
    Monotone (fun k ↦ contextBits (stepContext q y k)) := by
  intro j k hjk
  dsimp only
  rw [contextBits_def, contextBits_def]
  gcongr
  exact contextTokenLen_stepContext_mono q y hjk

end StepContexts

/-! ### Active Users, Stage-1 Candidates, and Admitted Requests -/

section ActiveAndAdmittedSets

/-- Set of active tasks `\mathcal{U}_t = \mathcal{U}_t^{\mathrm{new}} ∪
\mathcal{U}_t^{\mathrm{comp}}` competing for resources at slot `t` (`\label{eq:active_users}`). -/
def activeUsers {ι : Type*} [DecidableEq ι] (uNew uComp : Finset ι) : Finset ι :=
  uNew ∪ uComp

lemma activeUsers_def {ι : Type*} [DecidableEq ι] (uNew uComp : Finset ι) :
    activeUsers uNew uComp = uNew ∪ uComp := rfl

@[simp]
lemma mem_activeUsers_iff {ι : Type*} [DecidableEq ι] {uNew uComp : Finset ι} {i : ι} :
    i ∈ activeUsers uNew uComp ↔ i ∈ uNew ∨ i ∈ uComp := Finset.mem_union

theorem card_activeUsers_eq_of_disjoint {ι : Type*} [DecidableEq ι] {uNew uComp : Finset ι}
    (hDisj : Disjoint uNew uComp) :
    (activeUsers uNew uComp).card = uNew.card + uComp.card :=
  Finset.card_union_of_disjoint hDisj

/-- Candidate set `\mathcal{O}_t = {i ∈ \mathcal{U}_t | a_{i,t} = 1}` of active tasks advancing
from Stage-1 local screening to Stage-2 server scheduling (`Main.tex:425`). -/
def candidateSet {ι : Type*} (uActive : Finset ι) (a : ι → Fin 2) : Finset ι :=
  uActive.filter fun i ↦ a i = 1

lemma candidateSet_def {ι : Type*} (uActive : Finset ι) (a : ι → Fin 2) :
    candidateSet uActive a = uActive.filter (fun i ↦ a i = 1) := rfl

@[simp]
lemma mem_candidateSet_iff {ι : Type*} {uActive : Finset ι} {a : ι → Fin 2} {i : ι} :
    i ∈ candidateSet uActive a ↔ i ∈ uActive ∧ a i = 1 := Finset.mem_filter

theorem candidateSet_subset {ι : Type*} (uActive : Finset ι) (a : ι → Fin 2) :
    candidateSet uActive a ⊆ uActive := Finset.filter_subset _ _

theorem card_candidateSet_le {ι : Type*} (uActive : Finset ι) (a : ι → Fin 2) :
    (candidateSet uActive a).card ≤ uActive.card := Finset.card_filter_le _ _

/-- Subset `\mathcal{A}_t = {i ∈ S | α_{i,t} = 2}` of requests admitted for immediate server LLM
execution (`\label{eq:joint_action}`). Here `0 : Fin 3` is local SLM execution, `1 : Fin 3` is
server queue placement, and `2 : Fin 3` is immediate LLM execution. -/
def admittedSet {ι : Type*} (s : Finset ι) (α : ι → Fin 3) : Finset ι :=
  s.filter fun i ↦ α i = 2

lemma admittedSet_def {ι : Type*} (s : Finset ι) (α : ι → Fin 3) :
    admittedSet s α = s.filter (fun i ↦ α i = 2) := rfl

@[simp]
lemma mem_admittedSet_iff {ι : Type*} {s : Finset ι} {α : ι → Fin 3} {i : ι} :
    i ∈ admittedSet s α ↔ i ∈ s ∧ α i = 2 := Finset.mem_filter

theorem admittedSet_subset {ι : Type*} (s : Finset ι) (α : ι → Fin 3) :
    admittedSet s α ⊆ s := Finset.filter_subset _ _

/-- Indicator-sum identity equating `|\mathcal{A}_t|` with `∑_{i ∈ s} 𝕀(α_{i,t} = 2)`. -/
theorem card_admittedSet_cast_eq_sum_indicator {ι : Type*} (s : Finset ι) (α : ι → Fin 3) :
    ((admittedSet s α).card : ℝ) = ∑ i ∈ s, if α i = 2 then (1 : ℝ) else 0 := by
  rw [admittedSet_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : α i = 2 <;> simp [h]

end ActiveAndAdmittedSets

/-! ### Wireless Uplink Shannon Rate and Communication Latency -/

section CommunicationLatency

/-- Reliable uplink transmission condition `γ_{i,t} ≥ γ_{\mathrm{th}} > 0` (`Main.tex:206`). -/
def IsFeasibleSNR (γTh γ : ℝ) : Prop :=
  0 < γTh ∧ γTh ≤ γ

lemma isFeasibleSNR_def (γTh γ : ℝ) :
    IsFeasibleSNR γTh γ = (0 < γTh ∧ γTh ≤ γ) := rfl

@[simp]
lemma isFeasibleSNR_iff {γTh γ : ℝ} :
    IsFeasibleSNR γTh γ ↔ 0 < γTh ∧ γTh ≤ γ := Iff.rfl

theorem IsFeasibleSNR.snr_pos {γTh γ : ℝ} (h : IsFeasibleSNR γTh γ) : 0 < γ :=
  lt_of_lt_of_le h.1 h.2

/-- Uplink Shannon data rate `R_{i,t} = B_{i,t} \log_2(1 + γ_{i,t})` in bits per second
(`\label{eq:shannon}`). -/
noncomputable def shannonRate (bw γ : ℝ) : ℝ :=
  bw * Real.logb 2 (1 + γ)

lemma shannonRate_def (bw γ : ℝ) :
    shannonRate bw γ = bw * Real.logb 2 (1 + γ) := rfl

/-- Bridge expressing `shannonRate` as bandwidth times the canonical unit-gain AWGN capacity
`InformationTheory.complexAWGNCapacityBits 1 γ 1`. -/
theorem shannonRate_eq_mul_complexAWGNCapacityBits (bw γ : ℝ) :
    shannonRate bw γ = bw * InformationTheory.complexAWGNCapacityBits 1 γ 1 := by
  rw [shannonRate_def, InformationTheory.complexAWGNCapacityBits_def]
  simp

theorem shannonRate_pos {bw γ : ℝ} (hbw : 0 < bw) (hγ : 0 < γ) :
    0 < shannonRate bw γ := by
  rw [shannonRate_def]
  have hlog : 0 < Real.logb 2 (1 + γ) := Real.logb_pos (by norm_num) (by linarith)
  exact mul_pos hbw hlog

theorem shannonRate_nonneg {bw γ : ℝ} (hbw : 0 ≤ bw) (hγ : 0 ≤ γ) :
    0 ≤ shannonRate bw γ := by
  rw [shannonRate_def]
  have hlog : 0 ≤ Real.logb 2 (1 + γ) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  exact mul_nonneg hbw hlog

theorem shannonRate_mono_bw {bw₁ bw₂ γ : ℝ} (hbw : bw₁ ≤ bw₂) (hγ : 0 ≤ γ) :
    shannonRate bw₁ γ ≤ shannonRate bw₂ γ := by
  rw [shannonRate_def, shannonRate_def]
  have hlog : 0 ≤ Real.logb 2 (1 + γ) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  exact mul_le_mul_of_nonneg_right hbw hlog

theorem shannonRate_mono_snr {bw γ₁ γ₂ : ℝ} (hbw : 0 ≤ bw) (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) :
    shannonRate bw γ₁ ≤ shannonRate bw γ₂ := by
  rw [shannonRate_eq_mul_complexAWGNCapacityBits, shannonRate_eq_mul_complexAWGNCapacityBits]
  exact mul_le_mul_of_nonneg_left
    (InformationTheory.complexAWGNCapacityBits_mono_power hγ₁ hγ zero_le_one) hbw

/-- Uplink communication delay `\mathrm{TC}_{i,t} = (32 \overline{L}_{i,t}) / R_{i,t}`
(`\label{eq:comm_delay}`, `\label{eq:tc_bandwidth_function}`). -/
noncomputable def commDelay (numTokens bw γ : ℝ) : ℝ :=
  (32 * numTokens) / shannonRate bw γ

lemma commDelay_def (numTokens bw γ : ℝ) :
    commDelay numTokens bw γ = (32 * numTokens) / shannonRate bw γ := rfl

theorem commDelay_eq_div (numTokens bw γ : ℝ) :
    commDelay numTokens bw γ = (32 * numTokens) / (bw * Real.logb 2 (1 + γ)) := rfl

theorem commDelay_nonneg {numTokens bw γ : ℝ}
    (hL : 0 ≤ numTokens) (hbw : 0 < bw) (hγ : 0 < γ) :
    0 ≤ commDelay numTokens bw γ := by
  rw [commDelay_def]
  exact div_nonneg (by positivity) (shannonRate_pos hbw hγ).le

theorem commDelay_pos {numTokens bw γ : ℝ}
    (hL : 0 < numTokens) (hbw : 0 < bw) (hγ : 0 < γ) :
    0 < commDelay numTokens bw γ := by
  rw [commDelay_def]
  exact div_pos (by positivity) (shannonRate_pos hbw hγ)

theorem commDelay_mono_tokens {L₁ L₂ bw γ : ℝ}
    (hL : L₁ ≤ L₂) (hbw : 0 < bw) (hγ : 0 < γ) :
    commDelay L₁ bw γ ≤ commDelay L₂ bw γ := by
  rw [commDelay_def, commDelay_def]
  exact div_le_div_of_nonneg_right (by linarith) (shannonRate_pos hbw hγ).le

theorem commDelay_anti_bw {numTokens bw₁ bw₂ γ : ℝ}
    (hL : 0 ≤ numTokens) (hbw₁ : 0 < bw₁) (hbw : bw₁ ≤ bw₂) (hγ : 0 < γ) :
    commDelay numTokens bw₂ γ ≤ commDelay numTokens bw₁ γ := by
  rw [commDelay_def, commDelay_def]
  exact div_le_div_of_nonneg_left (by positivity) (shannonRate_pos hbw₁ hγ)
    (shannonRate_mono_bw hbw hγ.le)

theorem commDelay_anti_snr {numTokens bw γ₁ γ₂ : ℝ}
    (hL : 0 ≤ numTokens) (hbw : 0 < bw) (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) :
    commDelay numTokens bw γ₂ ≤ commDelay numTokens bw γ₁ := by
  rw [commDelay_def, commDelay_def]
  exact div_le_div_of_nonneg_left (by positivity) (shannonRate_pos hbw hγ₁)
    (shannonRate_mono_snr hbw.le hγ₁.le hγ)

end CommunicationLatency

/-! ### Transformer Prefill, Decode, and Stepwise Computation Delay -/

section TransformerLatency

/-- Total FLOPs for the Transformer prefill phase (`\label{eq:prefill_cost}`):
`f_{\mathrm{pre}}(m, o, v) = v (2 m^2 o + 2 m o + 4 m o^2)`. -/
def prefillFlops (m o v : ℝ) : ℝ :=
  v * (2 * m ^ 2 * o + 2 * m * o + 4 * m * o ^ 2)

lemma prefillFlops_def (m o v : ℝ) :
    prefillFlops m o v = v * (2 * m ^ 2 * o + 2 * m * o + 4 * m * o ^ 2) := rfl

/-- Single-token decode FLOPs (`\label{eq:decode_cost}`):
`f_{\mathrm{dec}}(m, o, v) = v (o^2 + m o)`. -/
def decodeTokenFlops (m o v : ℝ) : ℝ :=
  v * (o ^ 2 + m * o)

lemma decodeTokenFlops_def (m o v : ℝ) :
    decodeTokenFlops m o v = v * (o ^ 2 + m * o) := rfl

/-- Incremental step FLOPs formula written in `\label{eq:step_cost}`:
`m_{\mathrm{new}} o^2 + o m_{\mathrm{new}} (2 m + m_{\mathrm{new}} - 1) / 2`. -/
noncomputable def stepFlops (m o mNew : ℝ) : ℝ :=
  mNew * o ^ 2 + o * mNew * (2 * m + mNew - 1) / 2

lemma stepFlops_def (m o mNew : ℝ) :
    stepFlops m o mNew = mNew * o ^ 2 + o * mNew * (2 * m + mNew - 1) / 2 := rfl

/-- Multi-layer incremental decode FLOPs `v * stepFlops m o mNew` across `v` decoder layers. -/
noncomputable def layeredStepFlops (m o v mNew : ℝ) : ℝ :=
  v * stepFlops m o mNew

lemma layeredStepFlops_def (m o v mNew : ℝ) :
    layeredStepFlops m o v mNew = v * stepFlops m o mNew := rfl

/-- Exact summation identity connecting single-token decode costs (`\label{eq:decode_cost}`) across
`mNew` autoregressively generated tokens (growing context lengths `m, m + 1, ..., m + mNew - 1`) to
`layeredStepFlops` and `\label{eq:step_cost}`. -/
theorem sum_decodeTokenFlops_eq_layeredStepFlops (m o v : ℝ) (mNew : ℕ) :
    (∑ j ∈ Finset.range mNew, decodeTokenFlops (m + (j : ℝ)) o v) =
      layeredStepFlops m o v (mNew : ℝ) := by
  induction mNew with
  | zero =>
    simp [layeredStepFlops_def, stepFlops_def]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, decodeTokenFlops_def, layeredStepFlops_def,
      layeredStepFlops_def, stepFlops_def, stepFlops_def, Nat.cast_add, Nat.cast_one]
    ring

theorem stepFlops_nonneg {m o : ℝ} (hm : 0 ≤ m) (ho : 0 ≤ o) (mNew : ℕ) :
    0 ≤ stepFlops m o (mNew : ℝ) := by
  have hEq := sum_decodeTokenFlops_eq_layeredStepFlops m o 1 mNew
  rw [layeredStepFlops_def, one_mul] at hEq
  rw [← hEq]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [decodeTokenFlops_def, one_mul]
  positivity

theorem stepFlops_mono_context {m₁ m₂ o mNew : ℝ}
    (hm : m₁ ≤ m₂) (ho : 0 ≤ o) (hmNew : 0 ≤ mNew) :
    stepFlops m₁ o mNew ≤ stepFlops m₂ o mNew := by
  rw [stepFlops_def, stepFlops_def]
  have hmul : 0 ≤ o * mNew := mul_nonneg ho hmNew
  nlinarith

/-- Hardware execution delay `\mathrm{TL}_{i,t}` or `\mathrm{TS}_{i,t}` obtained by dividing FLOPs
by peak hardware throughput (`\label{eq:TL_delay}`, `\label{eq:TS_delay}`). -/
noncomputable def compDelay (flops peakFlops : ℝ) : ℝ :=
  flops / peakFlops

lemma compDelay_def (flops peakFlops : ℝ) :
    compDelay flops peakFlops = flops / peakFlops := rfl

theorem compDelay_nonneg {flops peakFlops : ℝ} (hf : 0 ≤ flops) (hp : 0 < peakFlops) :
    0 ≤ compDelay flops peakFlops :=
  div_nonneg hf hp.le

end TransformerLatency

/-! ### Global MDP Action Constraints, Stepwise/Trajectory Latency, and System Utility -/

section GlobalMDPAndLatency

/-- Joint action feasibility in slot `t` (`\label{eq:joint_action_constraints}`): in-service count
respects `|\mathcal{M}_t| ≤ M`, newly admitted immediate requests satisfy
`|\mathcal{A}_t| ≤ M - |\mathcal{M}_t|`, positive bandwidth is allocated to admitted requests, and
total allocated bandwidth satisfies `∑_{i ∈ \mathcal{A}_t} B_{i,t} ≤ B`. -/
def IsGlobalActionFeasible {ι : Type*} (uActive mInService : Finset ι) (M : ℕ) (B : ℝ)
    (α : ι → Fin 3) (bw : ι → ℝ) : Prop :=
  mInService.card ≤ M ∧
    (admittedSet uActive α).card ≤ M - mInService.card ∧
    (∀ i ∈ admittedSet uActive α, 0 < bw i) ∧
    (∑ i ∈ admittedSet uActive α, bw i) ≤ B

lemma isGlobalActionFeasible_def {ι : Type*} (uActive mInService : Finset ι) (M : ℕ) (B : ℝ)
    (α : ι → Fin 3) (bw : ι → ℝ) :
    IsGlobalActionFeasible uActive mInService M B α bw =
      (mInService.card ≤ M ∧
        (admittedSet uActive α).card ≤ M - mInService.card ∧
        (∀ i ∈ admittedSet uActive α, 0 < bw i) ∧
        (∑ i ∈ admittedSet uActive α, bw i) ≤ B) := rfl

/-- Step latency `δ_{i,t_k}` under task-level action `α ∈ {0, 1, 2}`
(`\label{eq:step_latency_under_h}`). -/
def stepLatency (ts tl tc tq : ℝ) (α : Fin 3) : ℝ :=
  match α with
  | ⟨0, _⟩ => ts
  | ⟨1, _⟩ => tl + tc + tq
  | ⟨2, _⟩ => tl + tc

@[simp]
lemma stepLatency_zero (ts tl tc tq : ℝ) :
    stepLatency ts tl tc tq 0 = ts := rfl

@[simp]
lemma stepLatency_one (ts tl tc tq : ℝ) :
    stepLatency ts tl tc tq 1 = tl + tc + tq := rfl

@[simp]
lemma stepLatency_two (ts tl tc tq : ℝ) :
    stepLatency ts tl tc tq 2 = tl + tc := rfl

theorem stepLatency_nonneg {ts tl tc tq : ℝ}
    (hts : 0 ≤ ts) (htl : 0 ≤ tl) (htc : 0 ≤ tc) (htq : 0 ≤ tq) (α : Fin 3) :
    0 ≤ stepLatency ts tl tc tq α := by
  fin_cases α <;> simp <;> linarith

/-- Cumulative trajectory latency `Δ(τ_i) = ∑_{k=0}^{K_i - 1} δ_{i,t_k}` across `K` reasoning steps
(`\label{eq:trajectory_latency_new}`). -/
def trajectoryLatency (K : ℕ) (δ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, δ k

lemma trajectoryLatency_def (K : ℕ) (δ : ℕ → ℝ) :
    trajectoryLatency K δ = ∑ k ∈ Finset.range K, δ k := rfl

@[simp]
lemma trajectoryLatency_zero (δ : ℕ → ℝ) :
    trajectoryLatency 0 δ = 0 := by
  simp [trajectoryLatency_def]

@[simp]
lemma trajectoryLatency_succ (K : ℕ) (δ : ℕ → ℝ) :
    trajectoryLatency (K + 1) δ = trajectoryLatency K δ + δ K :=
  Finset.sum_range_succ δ K

theorem trajectoryLatency_nonneg {K : ℕ} {δ : ℕ → ℝ} (hδ : ∀ k < K, 0 ≤ δ k) :
    0 ≤ trajectoryLatency K δ :=
  Finset.sum_nonneg fun k hk ↦ hδ k (Finset.mem_range.mp hk)

/-- Scalar quality-latency Lagrangian utility `U - β Δ` (`\label{eq:system_objective}`). -/
def systemUtility (quality β avgLatency : ℝ) : ℝ :=
  quality - β * avgLatency

lemma systemUtility_def (quality β avgLatency : ℝ) :
    systemUtility quality β avgLatency = quality - β * avgLatency := rfl

theorem systemUtility_anti_beta {quality β₁ β₂ avgLatency : ℝ}
    (hβ : β₁ ≤ β₂) (hΔ : 0 ≤ avgLatency) :
    systemUtility quality β₂ avgLatency ≤ systemUtility quality β₁ avgLatency := by
  rw [systemUtility_def, systemUtility_def]
  nlinarith

theorem systemUtility_anti_latency {quality β Δ₁ Δ₂ : ℝ}
    (hβ : 0 ≤ β) (hΔ : Δ₁ ≤ Δ₂) :
    systemUtility quality β Δ₂ ≤ systemUtility quality β Δ₁ := by
  rw [systemUtility_def, systemUtility_def]
  nlinarith

end GlobalMDPAndLatency

end Papers.arxiv_2607_18244
