module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Kamiar Asgari, Michael
   J. Neely, "Bandit-Based Rate Adaptation for a Single-Server Queue", arXiv:2512.12016 (v2),
   https://arxiv.org/abs/2512.12016. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12016.Defs
import Mathlib.Tactic

/-!
# Discrete-Armed Queueing Bandit and UCB1 Policy for Known Capacity Slack

This module defines the `d`-armed stochastic queueing bandit model, the discretized uniform-grid
service process `gridArmService`, the UCB1 rate-selection policy, the coupled auxiliary queue
`auxQueue`, and measurability/congruence APIs for Section IV of Mevan Wijewardena, Kamiar Asgari,
and Michael J. Neely, *Bandit-Based Rate Adaptation for a Single-Server Queue*
(`arXiv:2512.12016v2`).

## Main declarations

* `Papers.«arxiv-2512.12016».IsIIDDiscreteBanditQueue`: `d`-armed i.i.d. queueing bandit model.
* `Papers.«arxiv-2512.12016».gridArmService`: Uniform-grid channel service `S_k(t)`.
* `Papers.«arxiv-2512.12016».armMean`: Mean arm service `μ_k = 𝔼[S_k(1)]`.
* `Papers.«arxiv-2512.12016».optArmMean`: Maximal arm mean `μ* = max_{k ∈ [1:d]} μ_k`.
* `Papers.«arxiv-2512.12016».armGap`: Sub-optimality gap `Δ_k = μ* - μ_k`.
* `Papers.«arxiv-2512.12016».auxGap`: Auxiliary threshold gap `Δ̃ = μ* - μ̃`.
* `Papers.«arxiv-2512.12016».discreteSlack`: Discrete capacity slack `ω = μ* - λ`.
* `Papers.«arxiv-2512.12016».ucb1PullCount`: Arm pull count `N_k(t)` under UCB1.
* `Papers.«arxiv-2512.12016».ucb1EmpMean`: Empirical mean `μ̄_k(t)` under UCB1.
* `Papers.«arxiv-2512.12016».ucb1Index`: Upper confidence index `U_k(t - 1)` under UCB1.
* `Papers.«arxiv-2512.12016».ucb1Arm`: Chosen arm `K(t)` under UCB1.
* `Papers.«arxiv-2512.12016».ucb1Queue`: Queue backlog `Q(t)` under UCB1.
* `Papers.«arxiv-2512.12016».auxQueue`: Auxiliary coupled queue `Q̃(t)` in Stage I.

## Source correspondence

* Section IV and Equation `\label{eqn:defs__}` (`main.tex:682-746`) -> `IsIIDDiscreteBanditQueue`,
  `gridArmService`, `armMean`, `optArmMean`, `discreteSlack`
* Definition 1 (`main.tex:1568-1577`) -> `armGap`, `auxGap`
* Algorithm `\label{alg:ucb-queue}` (`main.tex:1777-1791`) -> `ucb1Arm`, `ucb1PullCount`,
  `ucb1EmpMean`, `ucb1Index`, `ucb1Queue`
* Stage I & Stage II auxiliary objects (`main.tex:1556-1566`, `1955-1958`) -> `auxService`,
  `auxQueue`, `ucb1GoodEvent`
-/

public section

namespace Papers.arxiv_2512_12016

open MeasureTheory ProbabilityTheory Finset

/-- Standing i.i.d. model for a discrete `d`-armed queueing bandit: at each slot `t ≥ 1`, the
arrival `A(t) ∈ [0, 1]` and arm service vector `(S_1(t), ..., S_d(t)) ∈ [0, 1]^d` are i.i.d.
across time slots (allowing arbitrary correlation across arms within the same slot). -/
structure IsIIDDiscreteBanditQueue {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d : ℕ) (A : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) : Prop where
  /-- Number of arms is positive (`d ≥ 1`). -/
  arms_pos : 1 ≤ d
  /-- Measurability of arrivals at every positive slot. -/
  measurable_arrival : ∀ t, 1 ≤ t → Measurable (A t)
  /-- Measurability of each arm's realized service at every positive slot. -/
  measurable_service : ∀ k ∈ Icc 1 d, ∀ t, 1 ≤ t → Measurable (S k t)
  /-- Arrivals take values in `[0, 1]`. -/
  arrival_mem_Icc : ∀ t, 1 ≤ t → ∀ ω, A t ω ∈ Set.Icc (0 : ℝ) 1
  /-- Arm services take values in `[0, 1]`. -/
  service_mem_Icc : ∀ k ∈ Icc 1 d, ∀ t, 1 ≤ t → ∀ ω, S k t ω ∈ Set.Icc (0 : ℝ) 1
  /-- Across slots `t ≥ 1`, the joint tuples `(A(t), (S_k(t))_{k ∈ [1:d]})` are independent. -/
  iIndepFun_slots :
    iIndepFun (fun t : {n : ℕ // 1 ≤ n} ↦ fun ω ↦ (A t.1 ω, fun k : Icc 1 d ↦ S k.1 t.1 ω)) P
  /-- Arrivals are identically distributed across slots `t ≥ 1`. -/
  identDistrib_arrival : ∀ t, 1 ≤ t → IdentDistrib (A t) (A 1) P P
  /-- Each arm's service is identically distributed across slots `t ≥ 1`. -/
  identDistrib_service : ∀ k ∈ Icc 1 d, ∀ t, 1 ≤ t → IdentDistrib (S k t) (S k 1) P P

/-- Uniform-grid arm service `S_k(t) = (k / d) 1{k / d ≤ C(t)}` induced by channel capacity `C`. -/
noncomputable def gridArmService {Ω : Type*} (d : ℕ) (C : ℕ → Ω → ℝ) (k t : ℕ) (ω : Ω) : ℝ :=
  channelService ((k : ℝ) / (d : ℝ)) (C t ω)

lemma gridArmService_def {Ω : Type*} (d : ℕ) (C : ℕ → Ω → ℝ) (k t : ℕ) (ω : Ω) :
    gridArmService d C k t ω = channelService ((k : ℝ) / (d : ℝ)) (C t ω) := by rfl

lemma isIIDDiscreteBanditQueue_gridArmService {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C) {d : ℕ} (hd : 1 ≤ d) :
    IsIIDDiscreteBanditQueue P d A (gridArmService d C) where
  arms_pos := hd
  measurable_arrival := hch.measurable_arrival
  measurable_service _ _ t ht :=
    measurable_channelService measurable_const (hch.measurable_capacity t ht)
  arrival_mem_Icc := hch.arrival_mem_Icc
  service_mem_Icc k hk t ht ω := by
    have hk_mem : ((k : ℝ) / (d : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      exact ⟨by positivity, (div_le_one hd_pos).mpr (by exact_mod_cast hk2)⟩
    exact channelService_mem_Icc hk_mem (C t ω)
  iIndepFun_slots := by
    let φ : ℝ × ℝ → ℝ × (Icc 1 d → ℝ) :=
      fun p ↦ (p.1, fun k ↦ channelService ((k.1 : ℝ) / (d : ℝ)) p.2)
    have hφ : Measurable φ := by
      refine measurable_fst.prodMk (measurable_pi_iff.mpr fun k ↦ ?_)
      exact measurable_channelService measurable_const measurable_snd
    exact hch.iIndepFun_slots.comp (fun _ ↦ φ) (fun _ ↦ hφ)
  identDistrib_arrival := hch.identDistrib_arrival
  identDistrib_service k _ t ht := by
    have hm : Measurable (fun c : ℝ ↦ channelService ((k : ℝ) / (d : ℝ)) c) :=
      measurable_channelService measurable_const measurable_id
    exact (hch.identDistrib_capacity t ht).comp hm

/-- Mean service rate `μ_k = 𝔼[S_k(1)]` of arm `k`. -/
noncomputable def armMean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : ℕ → ℕ → Ω → ℝ) (k : ℕ) : ℝ :=
  ∫ ω, S k 1 ω ∂P

lemma armMean_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : ℕ → ℕ → Ω → ℝ) (k : ℕ) :
    armMean P S k = ∫ ω, S k 1 ω ∂P := by rfl

lemma armMean_gridArmService {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C) (d k : ℕ) :
    armMean P (gridArmService d C) k = meanService P C ((k : ℝ) / (d : ℝ)) :=
  integral_channelService_eq_meanService hch le_rfl

lemma armMean_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {A : ℕ → Ω → ℝ} {S : ℕ → ℕ → Ω → ℝ}
    (hb : IsIIDDiscreteBanditQueue P d A S) {k : ℕ} (hk : k ∈ Icc 1 d) :
    armMean P S k ∈ Set.Icc (0 : ℝ) 1 := by
  have hint : Integrable (S k 1) P := by
    refine Integrable.of_mem_Icc 0 1 (hb.measurable_service k hk 1 le_rfl).aemeasurable ?_
    exact Filter.Eventually.of_forall (hb.service_mem_Icc k hk 1 le_rfl)
  constructor
  · exact integral_nonneg fun ω ↦ (hb.service_mem_Icc k hk 1 le_rfl ω).1
  · calc ∫ ω, S k 1 ω ∂P ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
          integral_mono hint (integrable_const 1) fun ω ↦ (hb.service_mem_Icc k hk 1 le_rfl ω).2
      _ = 1 := by simp

/-- Optimal mean service rate `μ* = max_{k ∈ [1:d]} μ_k` across the `d` arms. -/
noncomputable def optArmMean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d : ℕ) (S : ℕ → ℕ → Ω → ℝ) : ℝ :=
  if hd : 1 ≤ d then (Icc 1 d).sup' (nonempty_Icc.mpr hd) (armMean P S) else 0

lemma le_optArmMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ} (hd : 1 ≤ d)
    (S : ℕ → ℕ → Ω → ℝ) {k : ℕ} (hk : k ∈ Icc 1 d) :
    armMean P S k ≤ optArmMean P d S := by
  simp only [optArmMean, hd, ↓reduceDIte]
  exact le_sup' (armMean P S) hk

lemma exists_eq_optArmMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ} (hd : 1 ≤ d)
    (S : ℕ → ℕ → Ω → ℝ) :
    ∃ kStar ∈ Icc 1 d, armMean P S kStar = optArmMean P d S := by
  simp only [optArmMean, hd, ↓reduceDIte]
  obtain ⟨k, hk, heq⟩ := exists_mem_eq_sup' (nonempty_Icc.mpr hd) (armMean P S)
  exact ⟨k, hk, heq.symm⟩

/-- Sub-optimality gap `Δ_k = μ* - μ_k` of arm `k`. -/
noncomputable def armGap {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d : ℕ) (S : ℕ → ℕ → Ω → ℝ) (k : ℕ) : ℝ :=
  optArmMean P d S - armMean P S k

lemma armGap_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d : ℕ) (S : ℕ → ℕ → Ω → ℝ) (k : ℕ) :
    armGap P d S k = optArmMean P d S - armMean P S k := by rfl

/-- Auxiliary threshold gap `Δ̃ = μ* - μ̃`. -/
noncomputable def auxGap {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d : ℕ) (S : ℕ → ℕ → Ω → ℝ) (μTilde : ℝ) : ℝ :=
  optArmMean P d S - μTilde

lemma auxGap_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d : ℕ) (S : ℕ → ℕ → Ω → ℝ) (μTilde : ℝ) :
    auxGap P d S μTilde = optArmMean P d S - μTilde := by rfl

/-- Discrete capacity slack `ω = μ* - λ`. -/
noncomputable def discreteSlack {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d : ℕ) (A : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) : ℝ :=
  optArmMean P d S - arrivalRate P A

lemma discreteSlack_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (d : ℕ) (A : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) :
    discreteSlack P d A S = optArmMean P d S - arrivalRate P A := by rfl

/-- State `(N_·(t), R_·(t))` of the UCB1 algorithm after `t` time slots: pulls arm `t` for
`1 ≤ t ≤ d`, and selects `arg max_{k ∈ [1:d]} (μ̄_k(t-1) + √(2 log t / N_k(t-1)))` for `t > d`. -/
noncomputable def ucb1State {Ω : Type*} (d : ℕ) (S : ℕ → ℕ → Ω → ℝ) :
    ℕ → Ω → (ℕ → ℕ) × (ℕ → ℝ)
  | 0, _ => (fun _ ↦ 0, fun _ ↦ 0)
  | t + 1, ω =>
      let prev := ucb1State d S t ω
      let chosen :=
        if t + 1 ≤ d then t + 1
        else
          selectMaxArm d fun k ↦
            (if prev.1 k = 0 then 0 else prev.2 k / (prev.1 k : ℝ)) +
              Real.sqrt (2 * Real.log ((t + 1 : ℕ) : ℝ) / (prev.1 k : ℝ))
      let rew := S chosen (t + 1) ω
      (fun k ↦ prev.1 k + if chosen = k then 1 else 0,
       fun k ↦ prev.2 k + if chosen = k then rew else 0)

/-- Pull count `N_k(t)` of arm `k` up to and including slot `t` under UCB1. -/
noncomputable def ucb1PullCount {Ω : Type*} (d : ℕ) (S : ℕ → ℕ → Ω → ℝ)
    (k t : ℕ) (ω : Ω) : ℕ :=
  (ucb1State d S t ω).1 k

/-- Empirical mean reward `μ̄_k(t)` of arm `k` up to and including slot `t` under UCB1. -/
noncomputable def ucb1EmpMean {Ω : Type*} (d : ℕ) (S : ℕ → ℕ → Ω → ℝ)
    (k t : ℕ) (ω : Ω) : ℝ :=
  let st := ucb1State d S t ω
  if st.1 k = 0 then 0 else st.2 k / (st.1 k : ℝ)

/-- Upper confidence index `U_k(t - 1) = μ̄_k(t - 1) + √(2 log t / N_k(t - 1))` evaluated prior
to slot `t`. -/
noncomputable def ucb1Index {Ω : Type*} (d : ℕ) (S : ℕ → ℕ → Ω → ℝ)
    (k t : ℕ) (ω : Ω) : ℝ :=
  ucb1EmpMean d S k (t - 1) ω +
    Real.sqrt (2 * Real.log (t : ℝ) / (ucb1PullCount d S k (t - 1) ω : ℝ))

/-- Arm `K(t) ∈ {1, ..., d}` chosen by UCB1 at time slot `t ≥ 1`. -/
noncomputable def ucb1Arm {Ω : Type*} (d : ℕ) (S : ℕ → ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℕ :=
  if t = 0 then 0
  else if t ≤ d then t
  else selectMaxArm d fun k ↦ ucb1Index d S k t ω

@[simp]
lemma ucb1PullCount_zero {Ω : Type*} (d : ℕ) (S : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ucb1PullCount d S k 0 ω = 0 := by rfl

@[simp]
lemma ucb1EmpMean_zero {Ω : Type*} (d : ℕ) (S : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ucb1EmpMean d S k 0 ω = 0 := by rfl

lemma ucb1Index_def {Ω : Type*} (d : ℕ) (S : ℕ → ℕ → Ω → ℝ) (k t : ℕ) (ω : Ω) :
    ucb1Index d S k t ω =
      ucb1EmpMean d S k (t - 1) ω +
        Real.sqrt (2 * Real.log (t : ℝ) / (ucb1PullCount d S k (t - 1) ω : ℝ)) := by rfl

lemma ucb1Arm_of_le {Ω : Type*} {d : ℕ} (S : ℕ → ℕ → Ω → ℝ) {t : ℕ}
    (ht1 : 1 ≤ t) (htd : t ≤ d) (ω : Ω) :
    ucb1Arm d S t ω = t := by
  have ht0 : t ≠ 0 := by omega
  simp [ucb1Arm, ht0, htd]

lemma ucb1Arm_of_gt {Ω : Type*} {d : ℕ} (S : ℕ → ℕ → Ω → ℝ) {t : ℕ}
    (ht : d + 1 ≤ t) (ω : Ω) :
    ucb1Arm d S t ω = selectMaxArm d fun k ↦ ucb1Index d S k t ω := by
  have ht0 : t ≠ 0 := by omega
  have hnot : ¬ t ≤ d := by omega
  simp [ucb1Arm, ht0, hnot]

lemma ucb1Arm_mem_Icc {Ω : Type*} {d : ℕ} (hd : 1 ≤ d) (S : ℕ → ℕ → Ω → ℝ)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ucb1Arm d S t ω ∈ Icc 1 d := by
  by_cases htd : t ≤ d
  · rw [ucb1Arm_of_le S ht htd]
    exact mem_Icc.mpr ⟨ht, htd⟩
  · rw [ucb1Arm_of_gt S (by omega)]
    exact selectMaxArm_mem_Icc hd _

lemma le_ucb1Index_ucb1Arm {Ω : Type*} {d : ℕ} (hd : 1 ≤ d) (S : ℕ → ℕ → Ω → ℝ)
    {t k : ℕ} (ht : d + 1 ≤ t) (hk : k ∈ Icc 1 d) (ω : Ω) :
    ucb1Index d S k t ω ≤ ucb1Index d S (ucb1Arm d S t ω) t ω := by
  rw [ucb1Arm_of_gt S ht]
  exact le_score_selectMaxArm hd (fun j ↦ ucb1Index d S j t ω) hk

lemma ucb1PullCount_succ {Ω : Type*} (d : ℕ) (S : ℕ → ℕ → Ω → ℝ) (k t : ℕ) (ω : Ω) :
    ucb1PullCount d S k (t + 1) ω =
      ucb1PullCount d S k t ω + if ucb1Arm d S (t + 1) ω = k then 1 else 0 := by
  change (ucb1State d S (t + 1) ω).1 k = _
  simp only [ucb1State, ucb1Arm, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  rfl

lemma ucb1PullCount_eq_sum {Ω : Type*} (d : ℕ) (S : ℕ → ℕ → Ω → ℝ) (k t : ℕ) (ω : Ω) :
    ucb1PullCount d S k t ω =
      ∑ τ ∈ Icc 1 t, if ucb1Arm d S τ ω = k then 1 else 0 := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [ucb1PullCount_succ, ih, Finset.sum_Icc_succ_top (by omega)]

lemma ucb1EmpMean_mul_pullCount {Ω : Type*} (d : ℕ) (S : ℕ → ℕ → Ω → ℝ)
    (k t : ℕ) (ω : Ω) :
    ucb1EmpMean d S k t ω * (ucb1PullCount d S k t ω : ℝ) =
      ∑ τ ∈ Icc 1 t, if ucb1Arm d S τ ω = k then S k τ ω else 0 := by
  have hrew :
      (ucb1State d S t ω).2 k =
        ∑ τ ∈ Icc 1 t, if ucb1Arm d S τ ω = k then S k τ ω else 0 := by
    induction t with
    | zero => simp [ucb1State]
    | succ n ih =>
      have htop :
          ∑ τ ∈ Icc 1 (n + 1), (if ucb1Arm d S τ ω = k then S k τ ω else 0) =
            (∑ τ ∈ Icc 1 n, if ucb1Arm d S τ ω = k then S k τ ω else 0) +
              (if ucb1Arm d S (n + 1) ω = k then S k (n + 1) ω else 0) :=
        Finset.sum_Icc_succ_top (by omega) _
      rw [htop, ← ih]
      change (ucb1State d S n ω).2 k +
        (if ucb1Arm d S (n + 1) ω = k then S (ucb1Arm d S (n + 1) ω) (n + 1) ω else 0) = _
      congr 1
      split_ifs with heq
      · rw [heq]
      · rfl
  unfold ucb1EmpMean ucb1PullCount
  dsimp only
  by_cases h0 : (ucb1State d S t ω).1 k = 0
  · simp only [h0, ↓reduceIte, Nat.cast_zero, mul_zero]
    have hcnt : ∑ τ ∈ Icc 1 t, (if ucb1Arm d S τ ω = k then 1 else 0) = 0 := by
      rw [← ucb1PullCount_eq_sum]
      exact h0
    rw [Finset.sum_eq_zero]
    intro τ hτ
    have hτ0 : (if ucb1Arm d S τ ω = k then 1 else 0) = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hτ).trans hcnt.le)
    split_ifs with heq
    · simp [heq] at hτ0
    · rfl
  · simp only [h0, ↓reduceIte]
    have hpos : ((ucb1State d S t ω).1 k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    rw [div_mul_cancel₀ _ hpos, hrew]

lemma ucb1PullCount_pos_of_ge {Ω : Type*} {d : ℕ} (S : ℕ → ℕ → Ω → ℝ)
    {k t : ℕ} (hk : k ∈ Icc 1 d) (ht : d ≤ t) (ω : Ω) :
    1 ≤ ucb1PullCount d S k t ω := by
  rw [ucb1PullCount_eq_sum]
  have hk_Icc : k ∈ Icc 1 t := mem_Icc.mpr ⟨(mem_Icc.mp hk).1, (mem_Icc.mp hk).2.trans ht⟩
  let f : ℕ → ℕ := fun τ ↦ if ucb1Arm d S τ ω = k then 1 else 0
  have hval : f k = 1 := by
    dsimp [f]
    rw [ucb1Arm_of_le S (mem_Icc.mp hk).1 (mem_Icc.mp hk).2]
    simp
  calc 1 = f k := hval.symm
    _ ≤ ∑ τ ∈ Icc 1 t, f τ := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk_Icc

lemma ucb1State_congr {Ω₁ Ω₂ : Type*} {d : ℕ} (hd : 1 ≤ d)
    {S₁ : ℕ → ℕ → Ω₁ → ℝ} {S₂ : ℕ → ℕ → Ω₂ → ℝ} (t : ℕ) {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hS : ∀ k ∈ Icc 1 d, ∀ τ ∈ Icc 1 t, S₁ k τ ω₁ = S₂ k τ ω₂) :
    ucb1State d S₁ t ω₁ = ucb1State d S₂ t ω₂ := by
  induction t with
  | zero => rfl
  | succ n ih =>
    have hprev := ih fun k hk τ hτ ↦ by
      obtain ⟨hτ1, hτ2⟩ := mem_Icc.mp hτ
      exact hS k hk τ (mem_Icc.mpr ⟨hτ1, by omega⟩)
    simp only [ucb1State, hprev]
    have hchosen_mem :
        (if n + 1 ≤ d then n + 1
         else selectMaxArm d fun k ↦
          (if (ucb1State d S₂ n ω₂).1 k = 0 then 0
           else (ucb1State d S₂ n ω₂).2 k / ((ucb1State d S₂ n ω₂).1 k : ℝ)) +
            Real.sqrt (2 * Real.log ((n + 1 : ℕ) : ℝ) / ((ucb1State d S₂ n ω₂).1 k : ℝ))) ∈
          Icc 1 d := by
      split_ifs with hle
      · exact mem_Icc.mpr ⟨by omega, hle⟩
      · exact selectMaxArm_mem_Icc hd _
    have hrew_eq := hS _ hchosen_mem (n + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [hrew_eq]

lemma measurable_ucb1PullCount_and_empMean {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 1 ≤ d) {S : ℕ → ℕ → Ω → ℝ} (t : ℕ)
    (hS : ∀ k ∈ Icc 1 d, ∀ τ ∈ Icc 1 t, Measurable (S k τ)) :
    (∀ k, Measurable (ucb1PullCount d S k t)) ∧
      (∀ k, Measurable (ucb1EmpMean d S k t)) := by
  induction t with
  | zero => exact ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const⟩
  | succ n ih =>
    obtain ⟨hN, hM⟩ := ih fun k hk τ hτ ↦ by
      obtain ⟨hτ1, hτ2⟩ := mem_Icc.mp hτ
      exact hS k hk τ (mem_Icc.mpr ⟨hτ1, by omega⟩)
    have hIdx : ∀ k, Measurable (ucb1Index d S k (n + 1)) := fun k ↦ by
      have heq : ucb1Index d S k (n + 1) =
          fun ω ↦ ucb1EmpMean d S k n ω +
            Real.sqrt (2 * Real.log ((n + 1 : ℕ) : ℝ) / (ucb1PullCount d S k n ω : ℝ)) := by
        ext ω
        simp [ucb1Index_def]
      rw [heq]
      exact (hM k).add ((measurable_from_nat (f := fun a : ℕ ↦
        Real.sqrt (2 * Real.log ((n + 1 : ℕ) : ℝ) / (a : ℝ)))).comp (hN k))
    have hArm : Measurable (ucb1Arm d S (n + 1)) := by
      by_cases hle : n + 1 ≤ d
      · have heq : ucb1Arm d S (n + 1) = fun _ ↦ n + 1 := by
          ext ω
          exact ucb1Arm_of_le S (by omega) hle ω
        rw [heq]
        exact measurable_const
      · have heq : ucb1Arm d S (n + 1) =
            fun ω ↦ selectMaxArm d fun k ↦ ucb1Index d S k (n + 1) ω := by
          ext ω
          exact ucb1Arm_of_gt S (by omega) ω
        rw [heq]
        exact measurable_selectMaxArm d fun k _ ↦ hIdx k
    have hN_succ : ∀ k, Measurable (ucb1PullCount d S k (n + 1)) := fun k ↦ by
      have heq : ucb1PullCount d S k (n + 1) =
          fun ω ↦ ucb1PullCount d S k n ω +
            if ucb1Arm d S (n + 1) ω = k then 1 else 0 := by
        ext ω
        exact ucb1PullCount_succ d S k n ω
      rw [heq]
      exact (hN k).add (Measurable.ite (hArm (measurableSet_singleton k))
        measurable_const measurable_const)
    refine ⟨hN_succ, fun k ↦ ?_⟩
    by_cases hk : k ∈ Icc 1 d
    · have hSn1 := hS k hk (n + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hsum_meas : Measurable (fun ω ↦ ∑ τ ∈ Icc 1 (n + 1),
          if ucb1Arm d S τ ω = k then S k τ ω else 0) := by
        have heq : (fun ω ↦ ∑ τ ∈ Icc 1 (n + 1),
            if ucb1Arm d S τ ω = k then S k τ ω else 0) =
            fun ω ↦ ucb1EmpMean d S k n ω * (ucb1PullCount d S k n ω : ℝ) +
              if ucb1Arm d S (n + 1) ω = k then S k (n + 1) ω else 0 := by
          ext ω
          rw [Finset.sum_Icc_succ_top (by omega), ← ucb1EmpMean_mul_pullCount]
        rw [heq]
        exact ((hM k).mul ((measurable_of_countable _).comp (hN k))).add
          (Measurable.ite (hArm (measurableSet_singleton k)) hSn1 measurable_const)
      have heq_mean : ucb1EmpMean d S k (n + 1) =
          fun ω ↦ if ucb1PullCount d S k (n + 1) ω = 0 then 0
            else (∑ τ ∈ Icc 1 (n + 1), if ucb1Arm d S τ ω = k then S k τ ω else 0) /
              (ucb1PullCount d S k (n + 1) ω : ℝ) := by
        ext ω
        by_cases h0 : ucb1PullCount d S k (n + 1) ω = 0
        · simp only [h0, ↓reduceIte]
          unfold ucb1EmpMean ucb1PullCount at *
          simp [h0]
        · simp only [h0, ↓reduceIte, ← ucb1EmpMean_mul_pullCount]
          have hne : (ucb1PullCount d S k (n + 1) ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
          exact (mul_div_cancel_right₀ _ hne).symm
      rw [heq_mean]
      exact Measurable.ite (hN_succ k (measurableSet_singleton 0)) measurable_const
        (hsum_meas.div ((measurable_of_countable _).comp (hN_succ k)))
    · have h0_all : ∀ ω, ucb1PullCount d S k (n + 1) ω = 0 := fun ω ↦ by
        rw [ucb1PullCount_eq_sum, Finset.sum_eq_zero]
        intro τ hτ
        have hmem := ucb1Arm_mem_Icc hd S (mem_Icc.mp hτ).1 ω
        have hne : ucb1Arm d S τ ω ≠ k := fun heq ↦ hk (heq ▸ hmem)
        simp [hne]
      have heq0 : ucb1EmpMean d S k (n + 1) = fun _ ↦ 0 := by
        ext ω
        have h0 := h0_all ω
        unfold ucb1EmpMean ucb1PullCount at *
        simp [h0]
      rw [heq0]
      exact measurable_const

/-- Queue backlog `Q(t)` evolving under an arm-selection sequence `K : ℕ → Ω → ℕ`. -/
def armPolicyQueue {Ω : Type*} (A : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (K : ℕ → Ω → ℕ) :
    ℕ → Ω → ℝ :=
  discreteQueueBacklog A (fun t ω ↦ S (K t ω) t ω)

lemma armPolicyQueue_def {Ω : Type*} (A : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (K : ℕ → Ω → ℕ) :
    armPolicyQueue A S K = discreteQueueBacklog A (fun t ω ↦ S (K t ω) t ω) := by rfl

@[simp]
lemma armPolicyQueue_one {Ω : Type*} (A : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ)
    (K : ℕ → Ω → ℕ) (ω : Ω) :
    armPolicyQueue A S K 1 ω = 0 :=
  discreteQueueBacklog_one A _ ω

@[simp]
lemma armPolicyQueue_succ {Ω : Type*} (A : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ)
    (K : ℕ → Ω → ℕ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    armPolicyQueue A S K (t + 1) ω =
      posPart (armPolicyQueue A S K t ω + A t ω - S (K t ω) t ω) :=
  discreteQueueBacklog_succ A _ ht ω

/-- Queue backlog `Q(t)` under the UCB1 algorithm on `d` discrete arms. -/
noncomputable def ucb1Queue {Ω : Type*} (d : ℕ) (A : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) :
    ℕ → Ω → ℝ :=
  armPolicyQueue A S (ucb1Arm d S)

lemma ucb1Queue_def {Ω : Type*} (d : ℕ) (A : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) :
    ucb1Queue d A S = armPolicyQueue A S (ucb1Arm d S) := by rfl

@[simp]
lemma ucb1Queue_one {Ω : Type*} (d : ℕ) (A : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    ucb1Queue d A S 1 ω = 0 :=
  armPolicyQueue_one A S _ ω

/-- Auxiliary shifted service `S̃_k(t) = S_k(t) - μ_k + μ̃` with common mean `μ̃` across arms. -/
noncomputable def auxService {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : ℕ → ℕ → Ω → ℝ) (μTilde : ℝ) (k t : ℕ) (ω : Ω) : ℝ :=
  S k t ω - armMean P S k + μTilde

lemma auxService_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : ℕ → ℕ → Ω → ℝ) (μTilde : ℝ) (k t : ℕ) (ω : Ω) :
    auxService P S μTilde k t ω = S k t ω - armMean P S k + μTilde := by rfl

/-- Auxiliary coupled queue `Q̃(t)` driven by `S̃_{K(t)}(t)` under arm-selection sequence `K`. -/
noncomputable def auxQueue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (K : ℕ → Ω → ℕ) (μTilde : ℝ) : ℕ → Ω → ℝ :=
  discreteQueueBacklog A (fun t ω ↦ auxService P S μTilde (K t ω) t ω)

lemma auxQueue_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (K : ℕ → Ω → ℕ) (μTilde : ℝ) :
    auxQueue P A S K μTilde =
      discreteQueueBacklog A (fun t ω ↦ auxService P S μTilde (K t ω) t ω) := by rfl

@[simp]
lemma auxQueue_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (K : ℕ → Ω → ℕ) (μTilde : ℝ) (ω : Ω) :
    auxQueue P A S K μTilde 1 ω = 0 :=
  discreteQueueBacklog_one A _ ω

@[simp]
lemma auxQueue_succ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → Ω → ℝ) (S : ℕ → ℕ → Ω → ℝ) (K : ℕ → Ω → ℕ) (μTilde : ℝ)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    auxQueue P A S K μTilde (t + 1) ω =
      posPart (auxQueue P A S K μTilde t ω + A t ω - auxService P S μTilde (K t ω) t ω) :=
  discreteQueueBacklog_succ A _ ht ω

/-- Good concentration event `𝒢(t - 1)` prior to slot `t` in Stage II of UCB1. -/
def ucb1GoodEvent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (d : ℕ) (S : ℕ → ℕ → Ω → ℝ) (t : ℕ) : Set Ω :=
  {ω | ∀ k ∈ Icc 1 d,
    ucb1Index d S k t ω -
      2 * Real.sqrt (2 * Real.log (t : ℝ) / (ucb1PullCount d S k (t - 1) ω : ℝ)) ≤
        armMean P S k ∧
      armMean P S k ≤ ucb1Index d S k t ω}

lemma mem_ucb1GoodEvent_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (d : ℕ) (S : ℕ → ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ω ∈ ucb1GoodEvent P d S t ↔
      ∀ k ∈ Icc 1 d,
        ucb1Index d S k t ω -
          2 * Real.sqrt (2 * Real.log (t : ℝ) / (ucb1PullCount d S k (t - 1) ω : ℝ)) ≤
            armMean P S k ∧
          armMean P S k ≤ ucb1Index d S k t ω := by rfl

lemma measurableSet_ucb1GoodEvent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (hd : 1 ≤ d) {S : ℕ → ℕ → Ω → ℝ} (t : ℕ)
    (hS : ∀ k ∈ Icc 1 d, ∀ τ ∈ Icc 1 (t - 1), Measurable (S k τ)) :
    MeasurableSet (ucb1GoodEvent P d S t) := by
  obtain ⟨hN, hM⟩ := measurable_ucb1PullCount_and_empMean hd (t - 1) hS
  have hBon : ∀ k, Measurable (fun ω ↦
      Real.sqrt (2 * Real.log (t : ℝ) / (ucb1PullCount d S k (t - 1) ω : ℝ))) := fun k ↦
    (measurable_from_nat (f := fun a : ℕ ↦
      Real.sqrt (2 * Real.log (t : ℝ) / (a : ℝ)))).comp (hN k)
  have hIdx : ∀ k, Measurable (ucb1Index d S k t) := fun k ↦ (hM k).add (hBon k)
  have heq : ucb1GoodEvent P d S t =
      ⋂ k ∈ Icc 1 d,
        {ω | ucb1Index d S k t ω -
          2 * Real.sqrt (2 * Real.log (t : ℝ) / (ucb1PullCount d S k (t - 1) ω : ℝ)) ≤
            armMean P S k} ∩
        {ω | armMean P S k ≤ ucb1Index d S k t ω} := by
    ext ω
    simp [ucb1GoodEvent]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun k _ ↦ MeasurableSet.inter ?_ ?_
  · exact measurableSet_le ((hIdx k).sub (measurable_const.mul (hBon k))) measurable_const
  · exact measurableSet_le measurable_const (hIdx k)

end Papers.arxiv_2512_12016
