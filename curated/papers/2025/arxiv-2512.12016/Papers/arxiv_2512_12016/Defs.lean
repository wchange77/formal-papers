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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-!
# Slotted Single-Server Queue Model and Grid Discretization Lemmas

This module formalizes the slotted single-server queueing model with binary capacity feedback
and proves the structural discretization lemmas of Section I from Mevan Wijewardena, Kamiar
Asgari, and Michael J. Neely, *Bandit-Based Rate Adaptation for a Single-Server Queue*
(`arXiv:2512.12016v2`).

## Main declarations

* `Papers.«arxiv-2512.12016».posPart`: Nonnegative projection `[x]_+ = max x 0`.
* `Papers.«arxiv-2512.12016».selectMaxArm`: Canonical smallest-index `arg max` on `{1, ..., d}`.
* `Papers.«arxiv-2512.12016».discreteQueueBacklog`: Slotted queue evolution under realized service.
* `Papers.«arxiv-2512.12016».queueBacklog`: Slotted queue evolution with binary ACK/NACK service.
* `Papers.«arxiv-2512.12016».arrivalRate`: Expected per-slot arrival rate `λ = 𝔼[A(1)]`.
* `Papers.«arxiv-2512.12016».meanService`: Mean service rate `g(r) = r ℙ(C(1) ≥ r)`.
* `Papers.«arxiv-2512.12016».IsIIDQueueChannel`: Assumption A1 (i.i.d. arrivals and capacities).
* `Papers.«arxiv-2512.12016».HasCapacitySlack`: Assumption A2 (maximizer `r*` with slack `ε > 0`).
* `Papers.«arxiv-2512.12016».queueBacklog_le_sub_one`: Deterministic linear bound `Q(t) ≤ t - 1`.
* `Papers.«arxiv-2512.12016».meanService_sub_le`: One-sided 1-Lipschitz property of `g`.
* `Papers.«arxiv-2512.12016».exists_grid_rate_slack`: Grid discretization slack bound `ε - 1/d`.
* `Papers.«arxiv-2512.12016».exists_grid_rate_pos_slack`: Strictly positive grid slack `(γ-1)ε/γ`.

## Source correspondence

* Equation `\label{eqn:basic_queeing equation}` (`main.tex:110-112`) -> `queueBacklog`
* Equation `\label{eqn:g_def}` (`main.tex:125-127`) -> `meanService`
* Assumptions A1 and A2 (`main.tex:121-133`) -> `IsIIDQueueChannel`, `HasCapacitySlack`
* Lemma `\label{eqn:det_queue_bound}` (`main.tex:135-144`) -> `queueBacklog_le_sub_one`
* Lemma `\label{lem:lip}` (`main.tex:145-153`) -> `meanService_sub_le`
* Lemma `\label{eqn:key_lemma_1}` (`main.tex:154-188`) -> `exists_grid_rate_slack`
* Corollary `\label{corr:main_corr}` (`main.tex:191-197`) -> `exists_grid_rate_pos_slack`
-/

public section

namespace Papers.arxiv_2512_12016

open MeasureTheory ProbabilityTheory Finset

/-! ### Positive part and argmax selection on `[1:d]` -/

/-- Projection `[x]_+ = max x 0` onto the nonnegative half-line. -/
def posPart (x : ℝ) : ℝ := max x 0

lemma posPart_def (x : ℝ) : posPart x = max x 0 := by rfl

@[simp]
lemma posPart_apply (x : ℝ) : posPart x = max x 0 := by rfl

lemma posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0

lemma le_posPart (x : ℝ) : x ≤ posPart x := le_max_left x 0

lemma posPart_eq_self {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_left hx

lemma posPart_eq_zero {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_right hx

lemma sq_posPart_le_sq {x : ℝ} : (posPart x) ^ 2 ≤ x ^ 2 := by
  rw [posPart_apply]
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx]
    simpa using sq_nonneg x
  · rw [max_eq_left hx]

/-- Canonical deterministic tie-breaking `arg max` over `{1, ..., d}`, scanning `1, ..., d` in
order and retaining the smallest maximizing index (`0` when `d = 0`). -/
noncomputable def selectMaxArm : ℕ → (ℕ → ℝ) → ℕ
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, score => by
      classical
      let prev := selectMaxArm (n + 1) score
      exact if score prev < score (n + 2) then n + 2 else prev

lemma selectMaxArm_mem_Icc {d : ℕ} (hd : 1 ≤ d) (score : ℕ → ℝ) :
    selectMaxArm d score ∈ Icc 1 d := by
  induction d with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [selectMaxArm]
    | succ m =>
      classical
      simp only [selectMaxArm]
      have hprev := mem_Icc.mp (ih (by omega))
      split_ifs
      · exact mem_Icc.mpr ⟨by omega, le_rfl⟩
      · exact mem_Icc.mpr ⟨hprev.1, by omega⟩

lemma le_score_selectMaxArm {d : ℕ} (hd : 1 ≤ d) (score : ℕ → ℝ) {k : ℕ} (hk : k ∈ Icc 1 d) :
    score k ≤ score (selectMaxArm d score) := by
  induction d with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hk1 : k = 1 := by
        have := mem_Icc.mp hk
        omega
      subst hk1
      simp [selectMaxArm]
    | succ m =>
      classical
      simp only [selectMaxArm]
      rcases eq_or_lt_of_le (mem_Icc.mp hk).2 with rfl | hlt
      · split_ifs with h
        · exact le_rfl
        · linarith
      · have hk' : k ∈ Icc 1 (m + 1) := mem_Icc.mpr ⟨(mem_Icc.mp hk).1, by omega⟩
        have hprev := ih (by omega) hk'
        split_ifs with h
        · exact hprev.trans h.le
        · exact hprev

lemma measurable_selectMaxArm {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    {score : ℕ → Ω → ℝ} (hscore : ∀ k ∈ Icc 1 d, Measurable (score k)) :
    Measurable (fun ω ↦ selectMaxArm d (fun k ↦ score k ω)) := by
  induction d with
  | zero =>
    change Measurable (fun _ : Ω ↦ (0 : ℕ))
    exact measurable_const
  | succ n ih =>
    cases n with
    | zero =>
      change Measurable (fun _ : Ω ↦ (1 : ℕ))
      exact measurable_const
    | succ m =>
      classical
      have hprev : Measurable (fun ω ↦ selectMaxArm (m + 1) (fun k ↦ score k ω)) :=
        ih fun k hk ↦ by
          obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
          exact hscore k (mem_Icc.mpr ⟨hk1, by omega⟩)
      have hscore_prev :
          Measurable (fun ω ↦ score (selectMaxArm (m + 1) (fun k ↦ score k ω)) ω) := by
        have hmeas_eval :
            ∀ j ∈ Icc 1 (m + 1), Measurable (score j) := fun j hj ↦ by
          obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
          exact hscore j (mem_Icc.mpr ⟨hj1, by omega⟩)
        have hrewrite :
            (fun ω ↦ score (selectMaxArm (m + 1) (fun k ↦ score k ω)) ω) =
              fun ω ↦ ∑ j ∈ Icc 1 (m + 1),
                if selectMaxArm (m + 1) (fun k ↦ score k ω) = j then score j ω else 0 := by
          ext ω
          have hmem := selectMaxArm_mem_Icc (by omega : 1 ≤ m + 1) (fun k ↦ score k ω)
          rw [Finset.sum_ite_eq (Icc 1 (m + 1))
            (selectMaxArm (m + 1) (fun k ↦ score k ω)) (fun j ↦ score j ω)]
          simp [hmem]
        rw [hrewrite]
        refine Finset.measurable_sum _ fun j hj ↦ ?_
        exact Measurable.ite (hprev (measurableSet_singleton j)) (hmeas_eval j hj) measurable_const
      have hscore_top : Measurable (score (m + 2)) :=
        hscore (m + 2) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
      simp only [selectMaxArm]
      exact Measurable.ite (measurableSet_lt hscore_prev hscore_top) measurable_const hprev

/-! ### Section I: Slotted single-server queue model and discretization -/

/-- Realized service at a slot when rate `v` is attempted over instantaneous capacity `c`:
transmission succeeds with rate `v` iff `v ≤ c`. -/
noncomputable def channelService (v c : ℝ) : ℝ := by
  classical
  exact if v ≤ c then v else 0

lemma channelService_def (v c : ℝ) :
    channelService v c = (by classical exact if v ≤ c then v else 0) := by rfl

lemma channelService_of_le {v c : ℝ} (h : v ≤ c) : channelService v c = v := by
  classical
  simp [channelService, h]

lemma channelService_of_gt {v c : ℝ} (h : c < v) : channelService v c = 0 := by
  classical
  simp [channelService, not_le.mpr h]

lemma channelService_nonneg {v : ℝ} (hv : 0 ≤ v) (c : ℝ) : 0 ≤ channelService v c := by
  classical
  unfold channelService
  split_ifs <;> linarith

lemma channelService_le_self {v : ℝ} (hv : 0 ≤ v) (c : ℝ) : channelService v c ≤ v := by
  classical
  unfold channelService
  split_ifs <;> linarith

lemma channelService_mem_Icc {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) :
    channelService v c ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨channelService_nonneg hv.1 c, (channelService_le_self hv.1 c).trans hv.2⟩

lemma measurable_channelService {Ω : Type*} [MeasurableSpace Ω] {V C : Ω → ℝ}
    (hV : Measurable V) (hC : Measurable C) :
    Measurable (fun ω ↦ channelService (V ω) (C ω)) := by
  classical
  exact Measurable.ite (measurableSet_le hV hC) hV measurable_const

/-- General 1-indexed slotted queue evolution `Q(1) = 0` and
`Q(t + 1) = [Q(t) + A(t) - S(t)]_+` for `t ≥ 1` under realized arrivals `A` and service `S`. -/
def discreteQueueBacklog {Ω : Type*} (A S : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | t + 2, ω => posPart (discreteQueueBacklog A S (t + 1) ω + A (t + 1) ω - S (t + 1) ω)

@[simp]
lemma discreteQueueBacklog_zero {Ω : Type*} (A S : ℕ → Ω → ℝ) (ω : Ω) :
    discreteQueueBacklog A S 0 ω = 0 := by rfl

@[simp]
lemma discreteQueueBacklog_one {Ω : Type*} (A S : ℕ → Ω → ℝ) (ω : Ω) :
    discreteQueueBacklog A S 1 ω = 0 := by rfl

@[simp]
lemma discreteQueueBacklog_succ {Ω : Type*} (A S : ℕ → Ω → ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    discreteQueueBacklog A S (t + 1) ω =
      posPart (discreteQueueBacklog A S t ω + A t ω - S t ω) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

lemma discreteQueueBacklog_nonneg {Ω : Type*} (A S : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ discreteQueueBacklog A S t ω := by
  match t with
  | 0 => exact le_rfl
  | 1 => exact le_rfl
  | t + 2 => exact posPart_nonneg _

lemma discreteQueueBacklog_congr {Ω : Type*} {A₁ A₂ S₁ S₂ : ℕ → Ω → ℝ} {t : ℕ} {ω : Ω}
    (hA : ∀ s, 1 ≤ s → s < t → A₁ s ω = A₂ s ω)
    (hS : ∀ s, 1 ≤ s → s < t → S₁ s ω = S₂ s ω) :
    discreteQueueBacklog A₁ S₁ t ω = discreteQueueBacklog A₂ S₂ t ω := by
  induction t with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      rw [discreteQueueBacklog_succ A₁ S₁ (by omega), discreteQueueBacklog_succ A₂ S₂ (by omega)]
      have hprev := ih (fun s hs hlt ↦ hA s hs (by omega)) (fun s hs hlt ↦ hS s hs (by omega))
      rw [hprev, hA (m + 1) (by omega) (by omega), hS (m + 1) (by omega) (by omega)]

lemma measurable_discreteQueueBacklog {Ω : Type*} [MeasurableSpace Ω] {A S : ℕ → Ω → ℝ}
    (t : ℕ)
    (hA : ∀ s, 1 ≤ s → s < t → Measurable (A s))
    (hS : ∀ s, 1 ≤ s → s < t → Measurable (S s)) :
    Measurable (discreteQueueBacklog A S t) := by
  induction t with
  | zero => exact measurable_const
  | succ n ih =>
    cases n with
    | zero => exact measurable_const
    | succ m =>
      have hprev := ih (fun s hs hlt ↦ hA s hs (by omega)) (fun s hs hlt ↦ hS s hs (by omega))
      have hAm := hA (m + 1) (by omega) (by omega)
      have hSm := hS (m + 1) (by omega) (by omega)
      have heq : discreteQueueBacklog A S (m + 2) =
          fun ω ↦ max (discreteQueueBacklog A S (m + 1) ω + A (m + 1) ω - S (m + 1) ω) 0 := by
        ext ω
        simp
      rw [heq]
      exact ((hprev.add hAm).sub hSm).max measurable_const

lemma sq_discreteQueueBacklog_succ_le {Ω : Type*} (A S : ℕ → Ω → ℝ)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    (discreteQueueBacklog A S (t + 1) ω) ^ 2 ≤
      (discreteQueueBacklog A S t ω) ^ 2 + (A t ω - S t ω) ^ 2 +
        2 * discreteQueueBacklog A S t ω * (A t ω - S t ω) := by
  rw [discreteQueueBacklog_succ A S ht ω]
  refine sq_posPart_le_sq.trans ?_
  linarith [sq_nonneg (discreteQueueBacklog A S t ω + (A t ω - S t ω))]

/-- Slotted single-server queue backlog `Q(t)` evolving by `Q(1) = 0` and
`Q(t + 1) = [Q(t) + A(t) - V(t) 1{V(t) ≤ C(t)}]_+` for `t ≥ 1`. -/
noncomputable def queueBacklog {Ω : Type*} (A V C : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  discreteQueueBacklog A (fun t ω ↦ channelService (V t ω) (C t ω))

lemma queueBacklog_def {Ω : Type*} (A V C : ℕ → Ω → ℝ) :
    queueBacklog A V C =
      discreteQueueBacklog A (fun t ω ↦ channelService (V t ω) (C t ω)) := by rfl

@[simp]
lemma queueBacklog_zero {Ω : Type*} (A V C : ℕ → Ω → ℝ) (ω : Ω) :
    queueBacklog A V C 0 ω = 0 := by rfl

@[simp]
lemma queueBacklog_one {Ω : Type*} (A V C : ℕ → Ω → ℝ) (ω : Ω) :
    queueBacklog A V C 1 ω = 0 := by rfl

@[simp]
lemma queueBacklog_succ {Ω : Type*} (A V C : ℕ → Ω → ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    queueBacklog A V C (t + 1) ω =
      posPart (queueBacklog A V C t ω + A t ω - channelService (V t ω) (C t ω)) :=
  discreteQueueBacklog_succ A _ ht ω

lemma queueBacklog_nonneg {Ω : Type*} (A V C : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ queueBacklog A V C t ω :=
  discreteQueueBacklog_nonneg A _ t ω

/-- Average arrival rate `λ = 𝔼[A(1)]`. -/
noncomputable def arrivalRate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : ℕ → Ω → ℝ) : ℝ :=
  ∫ ω, A 1 ω ∂P

lemma arrivalRate_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → Ω → ℝ) :
    arrivalRate P A = ∫ ω, A 1 ω ∂P := by rfl

/-- Mean service rate function `g(r) = r ℙ(C(1) ≥ r)` for attempted rate `r`. -/
noncomputable def meanService {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : ℕ → Ω → ℝ) (r : ℝ) : ℝ :=
  r * P.real {ω | r ≤ C 1 ω}

lemma meanService_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : ℕ → Ω → ℝ) (r : ℝ) :
    meanService P C r = r * P.real {ω | r ≤ C 1 ω} := by rfl

@[simp]
lemma meanService_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (C : ℕ → Ω → ℝ) :
    meanService P C 0 = 0 := by
  simp [meanService]

/-- Standing stochastic channel assumption: across time slots `t ≥ 1`, arrivals `A(t) ∈ [0, 1]`
and capacities `C(t) ∈ [0, 1]` form an i.i.d. sequence with `A(t)` independent of `C(t)` in
every slot. -/
structure IsIIDQueueChannel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A C : ℕ → Ω → ℝ) : Prop where
  /-- Measurability of the arrival process at every positive slot. -/
  measurable_arrival : ∀ t, 1 ≤ t → Measurable (A t)
  /-- Measurability of the channel capacity process at every positive slot. -/
  measurable_capacity : ∀ t, 1 ≤ t → Measurable (C t)
  /-- Arrivals take values in `[0, 1]` at every positive slot. -/
  arrival_mem_Icc : ∀ t, 1 ≤ t → ∀ ω, A t ω ∈ Set.Icc (0 : ℝ) 1
  /-- Channel capacities take values in `[0, 1]` at every positive slot. -/
  capacity_mem_Icc : ∀ t, 1 ≤ t → ∀ ω, C t ω ∈ Set.Icc (0 : ℝ) 1
  /-- Within each slot `t ≥ 1`, the arrival `A(t)` and capacity `C(t)` are independent. -/
  indep_arrival_capacity : ∀ t, 1 ≤ t → IndepFun (A t) (C t) P
  /-- Across slots `t ≥ 1`, the pairs `(A(t), C(t))` are mutually independent. -/
  iIndepFun_slots :
    iIndepFun (fun t : {n : ℕ // 1 ≤ n} ↦ fun ω ↦ (A t.1 ω, C t.1 ω)) P
  /-- Arrivals are identically distributed across all slots `t ≥ 1`. -/
  identDistrib_arrival : ∀ t, 1 ≤ t → IdentDistrib (A t) (A 1) P P
  /-- Capacities are identically distributed across all slots `t ≥ 1`. -/
  identDistrib_capacity : ∀ t, 1 ≤ t → IdentDistrib (C t) (C 1) P P

/-- Capacity-slack assumption: `ε > 0` and `g` attains a maximum on `[0, 1]` at some `r* ∈ [0, 1]`
satisfying `g(r*) - ε ≥ λ`. -/
def HasCapacitySlack {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A C : ℕ → Ω → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ ∃ rStar ∈ Set.Icc (0 : ℝ) 1,
    (∀ r ∈ Set.Icc (0 : ℝ) 1, meanService P C r ≤ meanService P C rStar) ∧
    arrivalRate P A ≤ meanService P C rStar - ε

@[simp]
lemma hasCapacitySlack_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A C : ℕ → Ω → ℝ) (ε : ℝ) :
    HasCapacitySlack P A C ε ↔
      0 < ε ∧ ∃ rStar ∈ Set.Icc (0 : ℝ) 1,
        (∀ r ∈ Set.Icc (0 : ℝ) 1, meanService P C r ≤ meanService P C rStar) ∧
        arrivalRate P A ≤ meanService P C rStar - ε := by rfl

lemma integral_arrival_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, A t ω ∂P = arrivalRate P A :=
  (hch.identDistrib_arrival t ht).integral_eq

lemma integral_channelService_eq_meanService {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C)
    {t : ℕ} (ht : 1 ≤ t) {r : ℝ} :
    ∫ ω, channelService r (C t ω) ∂P = meanService P C r := by
  classical
  have hid : IdentDistrib (fun ω ↦ channelService r (C t ω))
      (fun ω ↦ channelService r (C 1 ω)) P P := by
    have hm : Measurable (fun c : ℝ ↦ channelService r c) :=
      measurable_channelService measurable_const measurable_id
    exact (hch.identDistrib_capacity t ht).comp hm
  rw [hid.integral_eq]
  have hset : MeasurableSet {ω | r ≤ C 1 ω} :=
    measurableSet_le measurable_const (hch.measurable_capacity 1 le_rfl)
  have heq : (fun ω ↦ channelService r (C 1 ω)) = Set.indicator {ω | r ≤ C 1 ω} (fun _ ↦ r) := by
    ext ω
    simp [channelService, Set.indicator]
  rw [heq, integral_indicator_const r hset, smul_eq_mul, mul_comm, meanService_def]

lemma arrivalRate_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} (hch : IsIIDQueueChannel P A C) :
    arrivalRate P A ∈ Set.Icc (0 : ℝ) 1 := by
  have hint : Integrable (A 1) P := by
    refine Integrable.of_mem_Icc 0 1 (hch.measurable_arrival 1 le_rfl).aemeasurable ?_
    exact Filter.Eventually.of_forall (hch.arrival_mem_Icc 1 le_rfl)
  constructor
  · exact integral_nonneg fun ω ↦ (hch.arrival_mem_Icc 1 le_rfl ω).1
  · calc ∫ ω, A 1 ω ∂P ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
          integral_mono hint (integrable_const 1) fun ω ↦ (hch.arrival_mem_Icc 1 le_rfl ω).2
      _ = 1 := by simp

lemma meanService_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : ℕ → Ω → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ meanService P C r :=
  mul_nonneg hr ENNReal.toReal_nonneg

lemma meanService_le_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (C : ℕ → Ω → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    meanService P C r ≤ r := by
  unfold meanService
  exact mul_le_of_le_one_right hr measureReal_le_one

lemma meanService_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (C : ℕ → Ω → ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    meanService P C r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨meanService_nonneg P C hr.1, (meanService_le_self P C hr.1).trans hr.2⟩

lemma slack_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A C : ℕ → Ω → ℝ} {ε : ℝ} (hch : IsIIDQueueChannel P A C) (hsl : HasCapacitySlack P A C ε) :
    ε ≤ 1 := by
  obtain ⟨_, rStar, hrStar, _, hslack⟩ := hsl
  have hlam : 0 ≤ arrivalRate P A := (arrivalRate_mem_Icc hch).1
  have hg : meanService P C rStar ≤ 1 := (meanService_mem_Icc P C hrStar).2
  linarith

lemma discreteQueueBacklog_step_diff_le_one {Ω : Type*} {A S : ℕ → Ω → ℝ}
    (hA : ∀ t, 1 ≤ t → ∀ ω, A t ω ∈ Set.Icc (0 : ℝ) 1)
    (hS : ∀ t, 1 ≤ t → ∀ ω, S t ω ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    |discreteQueueBacklog A S (t + 1) ω - discreteQueueBacklog A S t ω| ≤ 1 := by
  rw [discreteQueueBacklog_succ A S ht ω, posPart_apply]
  have hQ : 0 ≤ discreteQueueBacklog A S t ω := discreteQueueBacklog_nonneg A S t ω
  have hAt := hA t ht ω
  have hSt := hS t ht ω
  rw [abs_le]
  constructor
  · have h1 : discreteQueueBacklog A S t ω - 1 ≤
        discreteQueueBacklog A S t ω + A t ω - S t ω := by linarith [hAt.1, hSt.2]
    linarith [le_max_left (discreteQueueBacklog A S t ω + A t ω - S t ω) 0]
  · have h2 : max (discreteQueueBacklog A S t ω + A t ω - S t ω) 0 ≤
        discreteQueueBacklog A S t ω + 1 := by
      apply max_le
      · linarith [hAt.2, hSt.1]
      · linarith
    linarith

lemma discreteQueueBacklog_le_sub_one {Ω : Type*} {A S : ℕ → Ω → ℝ}
    (hA : ∀ t, 1 ≤ t → ∀ ω, A t ω ≤ 1)
    (hS : ∀ t, 1 ≤ t → ∀ ω, 0 ≤ S t ω)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    discreteQueueBacklog A S t ω ≤ (t : ℝ) - 1 := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [discreteQueueBacklog_succ A S hk ω, posPart_apply]
    have hAk := hA k hk ω
    have hSk := hS k hk ω
    push_cast
    apply max_le <;> linarith

/-- Deterministic linear growth bound on the queue backlog: for every slot `t ≥ 1`, whenever
arrivals satisfy `A(s) ≤ 1` and chosen rates satisfy `V(s) ≥ 0`, we have `Q(t) ≤ t - 1`. -/
theorem queueBacklog_le_sub_one {Ω : Type*} {A V C : ℕ → Ω → ℝ}
    (hA : ∀ s, 1 ≤ s → ∀ ω, A s ω ≤ 1)
    (hV : ∀ s, 1 ≤ s → ∀ ω, 0 ≤ V s ω)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    queueBacklog A V C t ω ≤ (t : ℝ) - 1 :=
  discreteQueueBacklog_le_sub_one hA (fun s hs ω ↦ channelService_nonneg (hV s hs ω) (C s ω)) ht ω

/-- One-sided 1-Lipschitz continuity of the mean service function `g(r) = r ℙ(C(1) ≥ r)`:
for all `0 ≤ r₂ ≤ r₁ ≤ 1`, we have `g(r₁) - g(r₂) ≤ r₁ - r₂`. -/
theorem meanService_sub_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (C : ℕ → Ω → ℝ) {r₁ r₂ : ℝ}
    (hr₂ : 0 ≤ r₂) (h₂₁ : r₂ ≤ r₁) (_hr₁ : r₁ ≤ 1) :
    meanService P C r₁ - meanService P C r₂ ≤ r₁ - r₂ := by
  unfold meanService
  have hsub : {ω | r₁ ≤ C 1 ω} ⊆ {ω | r₂ ≤ C 1 ω} := fun ω hω ↦ h₂₁.trans hω
  have hprob_le : P.real {ω | r₁ ≤ C 1 ω} ≤ P.real {ω | r₂ ≤ C 1 ω} :=
    measureReal_mono hsub
  have hprob_nn : 0 ≤ P.real {ω | r₂ ≤ C 1 ω} := ENNReal.toReal_nonneg
  have hprob_one : P.real {ω | r₂ ≤ C 1 ω} ≤ 1 := measureReal_le_one
  have hr₁_nn : 0 ≤ r₁ := hr₂.trans h₂₁
  calc r₁ * P.real {ω | r₁ ≤ C 1 ω} - r₂ * P.real {ω | r₂ ≤ C 1 ω}
      ≤ r₁ * P.real {ω | r₂ ≤ C 1 ω} - r₂ * P.real {ω | r₂ ≤ C 1 ω} := by
        nlinarith
    _ = (r₁ - r₂) * P.real {ω | r₂ ≤ C 1 ω} := by ring
    _ ≤ r₁ - r₂ := mul_le_of_le_one_right (sub_nonneg.mpr h₂₁) hprob_one

/-- Uniform-grid discretization lemma: for any integer mesh size `d ≥ 1` with `1 / ε ≤ d`,
there exists a grid index `k* ∈ {1, ..., d}` whose mean service satisfies
`g(k* / d) - λ ≥ ε - 1 / d`. -/
theorem exists_grid_rate_slack {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} {ε : ℝ}
    (hch : IsIIDQueueChannel P A C) (hsl : HasCapacitySlack P A C ε)
    {d : ℕ} (hd : 1 ≤ d) (hdε : 1 / ε ≤ (d : ℝ)) :
    ∃ kStar ∈ Icc 1 d,
      ε - 1 / (d : ℝ) ≤ meanService P C ((kStar : ℝ) / (d : ℝ)) - arrivalRate P A := by
  classical
  obtain ⟨hε, rStar, hrStar, _, hslack⟩ := hsl
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlam_nn : 0 ≤ arrivalRate P A := (arrivalRate_mem_Icc hch).1
  have hrStar_ge_eps : ε ≤ rStar := by
    have hg_le : meanService P C rStar ≤ rStar := meanService_le_self P C hrStar.1
    linarith
  have hinv_le_eps : 1 / (d : ℝ) ≤ ε := by
    rw [div_le_iff₀ hd_pos]
    have := (div_le_iff₀ hε).mp hdε
    linarith
  have h1_mem : (1 : ℝ) / (d : ℝ) ≤ rStar := hinv_le_eps.trans hrStar_ge_eps
  let S := (Icc 1 d).filter (fun k : ℕ ↦ (k : ℝ) / (d : ℝ) ≤ rStar)
  have hSne : S.Nonempty := ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hd⟩, by simpa using h1_mem⟩⟩
  let kLow := S.max' hSne
  have hkLow_mem : kLow ∈ S := max'_mem S hSne
  have hkLow_Icc : kLow ∈ Icc 1 d := (mem_filter.mp hkLow_mem).1
  have hkLow_le : (kLow : ℝ) / (d : ℝ) ≤ rStar := (mem_filter.mp hkLow_mem).2
  have hint_res : meanService P C rStar - meanService P C ((kLow : ℝ) / (d : ℝ)) ≤ 1 / (d : ℝ) := by
    by_cases hkd : kLow = d
    · have hr1 : rStar = 1 := by
        have : (1 : ℝ) ≤ rStar := by simpa [hkd, div_self hd_pos.ne'] using hkLow_le
        linarith [hrStar.2]
      have hk1 : ((kLow : ℝ) / (d : ℝ)) = 1 := by simp [hkd, div_self hd_pos.ne']
      rw [hr1, hk1, sub_self]
      positivity
    · have hkLow_lt_d : kLow < d := lt_of_le_of_ne (mem_Icc.mp hkLow_Icc).2 hkd
      have hk_succ_Icc : kLow + 1 ∈ Icc 1 d := mem_Icc.mpr ⟨by omega, by omega⟩
      have hk_succ_not : ¬ (((kLow + 1 : ℕ) : ℝ) / (d : ℝ) ≤ rStar) := by
        intro hle
        have hle_max : kLow + 1 ≤ kLow := le_max' S (kLow + 1) (mem_filter.mpr ⟨hk_succ_Icc, hle⟩)
        omega
      push Not at hk_succ_not
      have hlip :
          meanService P C rStar - meanService P C ((kLow : ℝ) / (d : ℝ)) ≤
            rStar - (kLow : ℝ) / (d : ℝ) :=
        meanService_sub_le P C (by positivity) hkLow_le hrStar.2
      have hgap : rStar - (kLow : ℝ) / (d : ℝ) < 1 / (d : ℝ) := by
        have : rStar < ((kLow : ℝ) + 1) / (d : ℝ) := by exact_mod_cast hk_succ_not
        linarith [add_div (kLow : ℝ) 1 (d : ℝ)]
      exact hlip.trans hgap.le
  refine ⟨kLow, hkLow_Icc, ?_⟩
  linarith

/-- Positive capacity slack on a fine grid: for any `γ > 1` and integer `d ≥ γ / ε`, there exists
`k* ∈ {1, ..., d}` with `g(k* / d) - λ ≥ ((γ - 1) / γ) ε > 0`. -/
theorem exists_grid_rate_pos_slack {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A C : ℕ → Ω → ℝ} {ε γ : ℝ}
    (hch : IsIIDQueueChannel P A C) (hsl : HasCapacitySlack P A C ε)
    (hγ : 1 < γ) {d : ℕ} (hd : γ / ε ≤ (d : ℝ)) :
    ∃ kStar ∈ Icc 1 d,
      0 < (γ - 1) / γ * ε ∧
        (γ - 1) / γ * ε ≤ meanService P C ((kStar : ℝ) / (d : ℝ)) - arrivalRate P A := by
  have hε : 0 < ε := hsl.1
  have hd_ge_one : 1 ≤ d := by
    by_contra hd0
    have hd_zero : d = 0 := by omega
    have hpos : 0 < γ / ε := div_pos (by linarith) hε
    simp only [hd_zero, Nat.cast_zero] at hd
    linarith
  have hdε : 1 / ε ≤ (d : ℝ) := by
    have : 1 / ε ≤ γ / ε := div_le_div_of_nonneg_right hγ.le hε.le
    exact this.trans hd
  obtain ⟨kStar, hkStar, hbound⟩ := exists_grid_rate_slack hch hsl hd_ge_one hdε
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hinv : 1 / (d : ℝ) ≤ ε / γ := by
    rw [div_le_div_iff₀ hd_pos (by linarith)]
    have := (div_le_iff₀ hε).mp hd
    linarith
  have hpos : 0 < (γ - 1) / γ * ε := mul_pos (div_pos (by linarith) (by linarith)) hε
  refine ⟨kStar, hkStar, hpos, ?_⟩
  have heq : ε - ε / γ = (γ - 1) / γ * ε := by
    field_simp
  linarith

end Papers.arxiv_2512_12016
