module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyi Nie, Nian Si, Zijie Zhou, "A
   Queueing-Theoretic Framework for Stability Analysis of LLM Inference with KV Cache Memory
   Constraints", arXiv:2605.04595 (v1), https://arxiv.org/abs/2605.04595v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04595.Defs
public import PaperLib.Probability.ProbabilityMassFunction.Subdistribution
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.StrongLaw

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Kernel.PMF

/-!
# Overload Instability Under Arbitrary Feasible Scheduling Policies

Sample-path memory conservation for arbitrary feasible scheduling and continuous batching
policies, compound i.i.d. slot arrival strong law of large numbers, and almost-sure queue
divergence in the overloaded regime $\lambda > \mu$ for `arXiv:2605.04595v1` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2605_04595.SameProgress`, `Papers.arxiv_2605_04595.batchStepDemand`,
  `Papers.arxiv_2605_04595.advanceSelected`, `Papers.arxiv_2605_04595.FeasibleSlotStep`,
  `Papers.arxiv_2605_04595.IsFeasibleTrajectory`: general feasible single-slot transitions and
  multi-slot trajectories permitting arbitrary batch selection, GPU/CPU KV cache swap-in/swap-out,
  and queue reordering subject to the per-slot KV cache limit $M$.
- `Papers.arxiv_2605_04595.totalRemDemand_trajectory_lower_bound`: sample-path lower bound
  $V(T) \ge V(0) + \sum_{t < T} A_t - T M$ on total remaining KV cache memory demand.
- `Papers.arxiv_2605_04595.SlotArrivalBatch`, `Papers.arxiv_2605_04595.slotArrivalPMF`,
  `Papers.arxiv_2605_04595.slotBatchDemand`,
  `Papers.arxiv_2605_04595.tendsto_slotBatchDemand_rate_ae`: compound slot arrival distribution,
  slot cumulative demand, and strong law of large numbers converging almost surely to
  $\lambda \mathbb{E}[g(s, o)]$.
- `Papers.arxiv_2605_04595.overload_unbounded_queue`,
  `Papers.arxiv_2605_04595.overload_unbounded_queue_infinitePi`,
  `Papers.arxiv_2605_04595.overload_unbounded_queue_poisson`,
  `Papers.arxiv_2605_04595.overload_nonvacuous_witness`: almost-sure divergence to $+\infty$ of
  total remaining demand, total unprocessed tokens, and total request count when $\lambda > \mu$
  under any feasible scheduling policy, together with a joint non-vacuity witness.

## Source correspondence

Source files: `model.tex`,
`theory.tex`, and
`proof.tex`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2605_04595

/-! ### 1. Arbitrary Feasible Scheduling Policies and Sample-Path Memory Conservation -/

/-- Two active requests have the same processing progress (`promptLen`, `decodeLen`, `prefillDone`,
and `decodeDone`), differing at most in their GPU residency flag `inGPU`. -/
def SameProgress {sHat : ℕ} (r₁ r₂ : ActiveRequest sHat) : Prop :=
  r₁.promptLen = r₂.promptLen ∧ r₁.decodeLen = r₂.decodeLen ∧
    r₁.prefillDone = r₂.prefillDone ∧ r₁.decodeDone = r₂.decodeDone

/-- Definitional expansion of `SameProgress`. -/
theorem sameProgress_def {sHat : ℕ} (r₁ r₂ : ActiveRequest sHat) :
    SameProgress r₁ r₂ =
      (r₁.promptLen = r₂.promptLen ∧ r₁.decodeLen = r₂.decodeLen ∧
        r₁.prefillDone = r₂.prefillDone ∧ r₁.decodeDone = r₂.decodeDone) := by
  rw [SameProgress]

/-- Equivalence characterization of `SameProgress`. -/
@[simp]
theorem sameProgress_iff {sHat : ℕ} (r₁ r₂ : ActiveRequest sHat) :
    SameProgress r₁ r₂ ↔
      r₁.promptLen = r₂.promptLen ∧ r₁.decodeLen = r₂.decodeLen ∧
        r₁.prefillDone = r₂.prefillDone ∧ r₁.decodeDone = r₂.decodeDone := by
  rw [sameProgress_def]

/-- `SameProgress` is reflexive. -/
theorem SameProgress.refl {sHat : ℕ} (r : ActiveRequest sHat) : SameProgress r r :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `SameProgress` is symmetric. -/
theorem SameProgress.symm {sHat : ℕ} {r₁ r₂ : ActiveRequest sHat} (h : SameProgress r₁ r₂) :
    SameProgress r₂ r₁ := by
  rw [sameProgress_iff] at h ⊢
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

/-- `SameProgress` is transitive. -/
theorem SameProgress.trans {sHat : ℕ} {r₁ r₂ r₃ : ActiveRequest sHat}
    (h₁ : SameProgress r₁ r₂) (h₂ : SameProgress r₂ r₃) : SameProgress r₁ r₃ := by
  rw [sameProgress_iff] at h₁ h₂ ⊢
  exact ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1, h₁.2.2.2.trans h₂.2.2.2⟩

/-- Requests with the same processing progress have identical remaining memory demand. -/
theorem SameProgress.remDemand_eq {sHat : ℕ} {r₁ r₂ : ActiveRequest sHat}
    (h : SameProgress r₁ r₂) : remDemand sHat r₁ = remDemand sHat r₂ := by
  rw [sameProgress_iff] at h
  rcases h with ⟨hs, ho, hc, hd⟩
  by_cases hpre : r₁.prefillDone < r₁.promptLen / sHat
  · have hpre₂ : r₂.prefillDone < r₂.promptLen / sHat := by simpa [hs, hc] using hpre
    rw [remDemand_lt_eq_closedForm r₁ hpre, remDemand_lt_eq_closedForm r₂ hpre₂, hs, ho, hc]
  · have hge₁ : r₁.promptLen / sHat ≤ r₁.prefillDone := not_lt.mp hpre
    have hge₂ : r₂.promptLen / sHat ≤ r₂.prefillDone := by simpa [hs, hc] using hge₁
    rw [remDemand_ge_eq_closedForm r₁ hge₁, remDemand_ge_eq_closedForm r₂ hge₂, hs, ho, hd]

/-- Requests with the same processing progress have identical unprocessed token count. -/
theorem SameProgress.unprocessedTokens_eq {sHat : ℕ} {r₁ r₂ : ActiveRequest sHat}
    (h : SameProgress r₁ r₂) : unprocessedTokens sHat r₁ = unprocessedTokens sHat r₂ := by
  rw [sameProgress_iff] at h
  rcases h with ⟨hs, ho, hc, hd⟩
  rw [unprocessedTokens_apply, unprocessedTokens_apply, hs, ho, hc, hd]

/-- Swapping a request out of GPU KV cache preserves its processing progress. -/
theorem sameProgress_swapOutRequest (sHat : ℕ) (r : ActiveRequest sHat) :
    SameProgress (swapOutRequest sHat r) r := by
  rw [sameProgress_iff]
  exact ⟨swapOutRequest_promptLen sHat r, swapOutRequest_decodeLen sHat r,
    swapOutRequest_prefillDone sHat r, swapOutRequest_decodeDone sHat r⟩

/-- Total single-slot KV cache memory occupied by the requests selected by boolean mask `sel`
from `pool`. -/
def batchStepDemand (sHat : ℕ) : List Bool → List (ActiveRequest sHat) → ℝ
  | [], _ => 0
  | b :: bs, pool =>
    match pool with
    | [] => 0
    | r :: rs => (if b then stepDemand sHat r else 0) + batchStepDemand sHat bs rs

@[simp]
theorem batchStepDemand_nil_left (sHat : ℕ) (pool : List (ActiveRequest sHat)) :
    batchStepDemand sHat [] pool = 0 := by
  rw [batchStepDemand]

@[simp]
theorem batchStepDemand_nil_right (sHat : ℕ) (sel : List Bool) :
    batchStepDemand sHat sel [] = 0 := by
  cases sel <;> rw [batchStepDemand]

@[simp]
theorem batchStepDemand_cons (sHat : ℕ) (b : Bool) (bs : List Bool)
    (r : ActiveRequest sHat) (rs : List (ActiveRequest sHat)) :
    batchStepDemand sHat (b :: bs) (r :: rs) =
      (if b then stepDemand sHat r else 0) + batchStepDemand sHat bs rs := by
  rw [batchStepDemand]

/-- `batchStepDemand` is always nonnegative. -/
theorem batchStepDemand_nonneg (sHat : ℕ) (sel : List Bool) (pool : List (ActiveRequest sHat)) :
    0 ≤ batchStepDemand sHat sel pool := by
  induction sel generalizing pool with
  | nil => simp
  | cons b bs ih =>
    cases pool with
    | nil => simp
    | cons r rs =>
      rw [batchStepDemand_cons]
      have h1 : 0 ≤ if b then stepDemand sHat r else 0 := by
        split_ifs
        · exact stepDemand_nonneg sHat r
        · exact le_rfl
      linarith [ih rs]

/-- Advances each request in `pool` marked `true` in `sel` by one step via `advanceRequest`
(releasing completed requests) while leaving requests marked `false` unchanged. -/
def advanceSelected (sHat : ℕ) :
    List Bool → List (ActiveRequest sHat) → List (ActiveRequest sHat)
  | [], pool => pool
  | b :: bs, pool =>
    match pool with
    | [] => []
    | r :: rs => (if b then (advanceRequest sHat r).toList else [r]) ++ advanceSelected sHat bs rs

@[simp]
theorem advanceSelected_nil_left (sHat : ℕ) (pool : List (ActiveRequest sHat)) :
    advanceSelected sHat [] pool = pool := by
  rw [advanceSelected]

@[simp]
theorem advanceSelected_nil_right (sHat : ℕ) (sel : List Bool) :
    advanceSelected sHat sel [] = [] := by
  cases sel <;> rw [advanceSelected]

@[simp]
theorem advanceSelected_cons (sHat : ℕ) (b : Bool) (bs : List Bool)
    (r : ActiveRequest sHat) (rs : List (ActiveRequest sHat)) :
    advanceSelected sHat (b :: bs) (r :: rs) =
      (if b then (advanceRequest sHat r).toList else [r]) ++ advanceSelected sHat bs rs := by
  rw [advanceSelected]

/-- Exact single-slot memory demand conservation across `advanceSelected`: the sum of remaining
demands before the slot equals the scheduled batch KV cache usage plus the sum of remaining demands
after the slot. -/
theorem sum_remDemand_eq_batchStepDemand_add_advanceSelected
    (sHat : ℕ) (sel : List Bool) (pool : List (ActiveRequest sHat)) :
    (pool.map (remDemand sHat)).sum =
      batchStepDemand sHat sel pool +
        ((advanceSelected sHat sel pool).map (remDemand sHat)).sum := by
  induction sel generalizing pool with
  | nil => simp
  | cons b bs ih =>
    cases pool with
    | nil => simp
    | cons r rs =>
      rw [List.map_cons, List.sum_cons, batchStepDemand_cons, advanceSelected_cons,
        List.map_append, List.sum_append, ih rs]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, zero_add]
        ring
      | true =>
        simp only [↓reduceIte]
        have htele := remDemand_eq_stepDemand_add_advance sHat r
        cases hopt : advanceRequest sHat r with
        | none =>
          rw [hopt, Option.elim_none, add_zero] at htele
          simp only [Option.toList_none, List.map_nil, List.sum_nil, zero_add]
          linarith
        | some r' =>
          rw [hopt, Option.elim_some] at htele
          simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          linarith

/-- Every request remaining in `advanceSelected sHat sel pool` inherits its `(promptLen, decodeLen)`
pair from some request in `pool`. -/
theorem mem_advanceSelected_promptLen_decodeLen {sHat : ℕ} {sel : List Bool}
    {pool : List (ActiveRequest sHat)} {r' : ActiveRequest sHat}
    (hr' : r' ∈ advanceSelected sHat sel pool) :
    ∃ r ∈ pool, r'.promptLen = r.promptLen ∧ r'.decodeLen = r.decodeLen := by
  induction sel generalizing pool with
  | nil =>
    rw [advanceSelected_nil_left] at hr'
    exact ⟨r', hr', rfl, rfl⟩
  | cons b bs ih =>
    cases pool with
    | nil => simp at hr'
    | cons r rs =>
      rw [advanceSelected_cons, List.mem_append] at hr'
      rcases hr' with hhead | htail
      · cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hhead
          subst hhead
          exact ⟨r', List.mem_cons_self, rfl, rfl⟩
        | true =>
          simp only [↓reduceIte, Option.mem_toList] at hhead
          exact ⟨r, List.mem_cons_self, advanceRequest_promptLen_decodeLen hhead⟩
      · obtain ⟨r₀, hr₀, hlen⟩ := ih htail
        exact ⟨r₀, List.mem_cons_of_mem r hr₀, hlen⟩

private lemma forall₂_sameProgress_sum_remDemand {sHat : ℕ}
    {ys zs : List (ActiveRequest sHat)} (h : List.Forall₂ SameProgress ys zs) :
    (ys.map (remDemand sHat)).sum = (zs.map (remDemand sHat)).sum := by
  induction h with
  | nil => simp
  | cons hxy _ ih =>
    simp only [List.map_cons, List.sum_cons, hxy.remDemand_eq, ih]

private lemma exists_mem_of_forall₂_left {α β : Type*} {R : α → β → Prop}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) :
    ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => cases ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hrel⟩ := ih ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, hrel⟩

/-- General feasible single-slot transition from queue state `x` with newly arrived requests
`newReqs` to next queue state `y`: there exists a batch selection `sel` on `x.requests ++ newReqs`
whose single-slot KV cache usage does not exceed `M`, such that `y.requests` is obtained from
`advanceSelected sHat sel (x.requests ++ newReqs)` by arbitrary GPU/CPU swap-in/swap-out decisions
(`SameProgress`) and arbitrary queue ordering (`List.Perm`). -/
def FeasibleSlotStep (sHat : ℕ) (M : ℝ) (x : QueueState sHat M)
    (newReqs : List (ActiveRequest sHat)) (y : QueueState sHat M) : Prop :=
  ∃ (sel : List Bool) (ys : List (ActiveRequest sHat)),
    sel.length = (x.requests ++ newReqs).length ∧
    batchStepDemand sHat sel (x.requests ++ newReqs) ≤ M ∧
    List.Forall₂ SameProgress ys (advanceSelected sHat sel (x.requests ++ newReqs)) ∧
    y.requests.Perm ys

/-- Definitional expansion of `FeasibleSlotStep`. -/
theorem feasibleSlotStep_def (sHat : ℕ) (M : ℝ) (x : QueueState sHat M)
    (newReqs : List (ActiveRequest sHat)) (y : QueueState sHat M) :
    FeasibleSlotStep sHat M x newReqs y =
      ∃ (sel : List Bool) (ys : List (ActiveRequest sHat)),
        sel.length = (x.requests ++ newReqs).length ∧
        batchStepDemand sHat sel (x.requests ++ newReqs) ≤ M ∧
        List.Forall₂ SameProgress ys (advanceSelected sHat sel (x.requests ++ newReqs)) ∧
        y.requests.Perm ys := by
  rw [FeasibleSlotStep]

/-- Single-slot remaining demand lower bound: in any feasible slot transition `x → y` with
arrivals `newReqs`, `totalRemDemand sHat y ≥ totalRemDemand sHat x + ∑ r ∈ newReqs, v_r - M`. -/
theorem FeasibleSlotStep.totalRemDemand_le {sHat : ℕ} {M : ℝ} {x y : QueueState sHat M}
    {newReqs : List (ActiveRequest sHat)} (hstep : FeasibleSlotStep sHat M x newReqs y) :
    totalRemDemand sHat x + (newReqs.map (remDemand sHat)).sum - M ≤ totalRemDemand sHat y := by
  rw [feasibleSlotStep_def] at hstep
  rcases hstep with ⟨sel, ys, _, hcap, hprog, hperm⟩
  have hcons :=
    sum_remDemand_eq_batchStepDemand_add_advanceSelected sHat sel (x.requests ++ newReqs)
  have hsum_y : totalRemDemand sHat y =
      ((advanceSelected sHat sel (x.requests ++ newReqs)).map (remDemand sHat)).sum := by
    rw [totalRemDemand_def, (hperm.map (remDemand sHat)).sum_eq,
      forall₂_sameProgress_sum_remDemand hprog]
  rw [List.map_append, List.sum_append, ← totalRemDemand_def, ← hsum_y] at hcons
  linarith

/-- Any feasible slot transition preserves support membership of `(promptLen, decodeLen)` pairs. -/
theorem FeasibleSlotStep.mem_support {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    {x y : QueueState sHat M} {newReqs : List (ActiveRequest sHat)}
    (hstep : FeasibleSlotStep sHat M x newReqs y)
    (hx : ∀ r ∈ x.requests, (r.promptLen, r.decodeLen) ∈ reqPMF.support)
    (hnew : ∀ r ∈ newReqs, (r.promptLen, r.decodeLen) ∈ reqPMF.support) :
    ∀ r' ∈ y.requests, (r'.promptLen, r'.decodeLen) ∈ reqPMF.support := by
  rw [feasibleSlotStep_def] at hstep
  rcases hstep with ⟨sel, ys, _, _, hprog, hperm⟩
  intro r' hr'
  have hr'_ys : r' ∈ ys := hperm.mem_iff.mp hr'
  obtain ⟨r'', hr'', hsp⟩ := exists_mem_of_forall₂_left hprog hr'_ys
  obtain ⟨r, hr_pool, hlen⟩ := mem_advanceSelected_promptLen_decodeLen hr''
  rw [sameProgress_iff] at hsp
  have heq : (r'.promptLen, r'.decodeLen) = (r.promptLen, r.decodeLen) := by
    ext <;> simp [hsp.1, hsp.2.1, hlen.1, hlen.2]
  rw [heq]
  rcases List.mem_append.mp hr_pool with hr_x | hr_new
  · exact hx r hr_x
  · exact hnew r hr_new

private lemma batchStepDemand_replicate_false (sHat : ℕ) (pool : List (ActiveRequest sHat)) :
    batchStepDemand sHat (List.replicate pool.length false) pool = 0 := by
  induction pool with
  | nil => simp
  | cons r rs ih => simp [List.replicate_succ, ih]

private lemma advanceSelected_replicate_false (sHat : ℕ) (pool : List (ActiveRequest sHat)) :
    advanceSelected sHat (List.replicate pool.length false) pool = pool := by
  induction pool with
  | nil => simp
  | cons r rs ih => simp [List.replicate_succ, ih]

private lemma forall₂_sameProgress_map_swapOut (sHat : ℕ) (pool : List (ActiveRequest sHat)) :
    List.Forall₂ SameProgress (pool.map (swapOutRequest sHat)) pool := by
  induction pool with
  | nil => exact List.Forall₂.nil
  | cons r rs ih => exact List.Forall₂.cons (sameProgress_swapOutRequest sHat r) ih

/-- Swapping out all requests in `x.requests ++ newReqs` without processing any batch yields a
valid next queue state `y` satisfying `FeasibleSlotStep sHat M x newReqs y` whenever `0 ≤ M`. -/
theorem exists_feasibleSlotStep_swapOutAll {sHat : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (x : QueueState sHat M) (newReqs : List (ActiveRequest sHat)) :
    ∃ y : QueueState sHat M, FeasibleSlotStep sHat M x newReqs y := by
  let pool := x.requests ++ newReqs
  let ys := pool.map (swapOutRequest sHat)
  have hmem : (ys.map (gpuMemory sHat)).sum ≤ M := by
    have hzero : (ys.map (gpuMemory sHat)).sum = 0 := by
      simp [ys, Function.comp_def]
    linarith
  refine ⟨⟨ys, hmem⟩, List.replicate pool.length false, ys, List.length_replicate, ?_, ?_,
    List.Perm.refl _⟩
  · rw [batchStepDemand_replicate_false]
    exact hM
  · rw [advanceSelected_replicate_false]
    exact forall₂_sameProgress_map_swapOut sHat pool

/-- A discrete-time trajectory `X : ℕ → QueueState sHat M` is feasible for the arrival sequence
`arrivals : ℕ → List (ActiveRequest sHat)` if every slot `t → t + 1` satisfies
`FeasibleSlotStep`. -/
def IsFeasibleTrajectory (sHat : ℕ) (M : ℝ)
    (arrivals : ℕ → List (ActiveRequest sHat)) (X : ℕ → QueueState sHat M) : Prop :=
  ∀ t : ℕ, FeasibleSlotStep sHat M (X t) (arrivals t) (X (t + 1))

/-- Definitional expansion of `IsFeasibleTrajectory`. -/
theorem isFeasibleTrajectory_def (sHat : ℕ) (M : ℝ)
    (arrivals : ℕ → List (ActiveRequest sHat)) (X : ℕ → QueueState sHat M) :
    IsFeasibleTrajectory sHat M arrivals X =
      ∀ t : ℕ, FeasibleSlotStep sHat M (X t) (arrivals t) (X (t + 1)) := by
  rw [IsFeasibleTrajectory]

/-- Equivalence characterization of `IsFeasibleTrajectory`. -/
@[simp]
theorem isFeasibleTrajectory_iff (sHat : ℕ) (M : ℝ)
    (arrivals : ℕ → List (ActiveRequest sHat)) (X : ℕ → QueueState sHat M) :
    IsFeasibleTrajectory sHat M arrivals X ↔
      ∀ t : ℕ, FeasibleSlotStep sHat M (X t) (arrivals t) (X (t + 1)) := by
  rw [isFeasibleTrajectory_def]

/-- Sample-path memory conservation across `T` time slots under any feasible scheduling policy:
`V(0) + ∑_{t < T} A_t - T * M ≤ V(T)`. -/
theorem totalRemDemand_trajectory_lower_bound {sHat : ℕ} {M : ℝ}
    {arrivals : ℕ → List (ActiveRequest sHat)} {X : ℕ → QueueState sHat M}
    (htraj : IsFeasibleTrajectory sHat M arrivals X) (T : ℕ) :
    totalRemDemand sHat (X 0) +
      (∑ t ∈ Finset.range T, ((arrivals t).map (remDemand sHat)).sum) - (T : ℝ) * M ≤
        totalRemDemand sHat (X T) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hstep := (htraj T).totalRemDemand_le
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

/-- If the initial queue state and all arrivals have `(promptLen, decodeLen)` in `reqPMF.support`,
then every request at every slot `T` of a feasible trajectory also lies in `reqPMF.support`. -/
theorem trajectory_mem_support {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    {arrivals : ℕ → List (ActiveRequest sHat)} {X : ℕ → QueueState sHat M}
    (htraj : IsFeasibleTrajectory sHat M arrivals X)
    (hinit : ∀ r ∈ (X 0).requests, (r.promptLen, r.decodeLen) ∈ reqPMF.support)
    (harr : ∀ t : ℕ, ∀ r ∈ arrivals t, (r.promptLen, r.decodeLen) ∈ reqPMF.support) (T : ℕ) :
    ∀ r ∈ (X T).requests, (r.promptLen, r.decodeLen) ∈ reqPMF.support := by
  induction T with
  | zero => exact hinit
  | succ T ih => exact (htraj T).mem_support ih (harr T)

private lemma sum_remDemand_le_sq_mul_length {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (rs : List (ActiveRequest sHat))
    (hrs : ∀ r ∈ rs, (r.promptLen, r.decodeLen) ∈ reqPMF.support) :
    (rs.map (remDemand sHat)).sum ≤ maxRequestTokensReal reqPMF ^ 2 * (rs.length : ℝ) := by
  set B : ℝ := maxRequestTokensReal reqPMF
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hr_supp : (r.promptLen, r.decodeLen) ∈ reqPMF.support := hrs r List.mem_cons_self
    have hrs_supp : ∀ r' ∈ rs, (r'.promptLen, r'.decodeLen) ∈ reqPMF.support :=
      fun r' hr' ↦ hrs r' (List.mem_cons_of_mem r hr')
    have hadd : ((r.promptLen + r.decodeLen : ℕ) : ℝ) ≤ B :=
      add_le_maxRequestTokensReal_of_mem_support hv.essSup_ne_top hr_supp
    have hrem_le : remDemand sHat r ≤ B ^ 2 :=
      (remDemand_le_lifetimeMemory sHat r).trans
        ((lifetimeMemory_le_sq sHat r.promptLen r.decodeLen).trans
          (sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (r.promptLen + r.decodeLen)]) hadd))
    have hih := ih hrs_supp
    linarith

/-- Under `ValidRequestDist sHat reqPMF`, if every request in queue state `x` has
`(promptLen, decodeLen) ∈ reqPMF.support`, then total remaining demand is bounded above by
`maxRequestTokensReal reqPMF ^ 2 * requestCount x`. -/
theorem totalRemDemand_le_sq_mul_requestCount {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) {x : QueueState sHat M}
    (hx : ∀ r ∈ x.requests, (r.promptLen, r.decodeLen) ∈ reqPMF.support) :
    totalRemDemand sHat x ≤ maxRequestTokensReal reqPMF ^ 2 * (requestCount x : ℝ) := by
  rw [totalRemDemand_def, requestCount_apply]
  exact sum_remDemand_le_sq_mul_length hv x.requests hx

/-- Under `ValidRequestDist sHat reqPMF`, if every request in queue state `x` has
`(promptLen, decodeLen) ∈ reqPMF.support`, then total remaining demand is bounded above by
`maxRequestTokensReal reqPMF ^ 2 * totalUnprocessedTokens sHat x`. -/
theorem totalRemDemand_le_sq_mul_totalUnprocessedTokens {sHat : ℕ} {M : ℝ}
    {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF) {x : QueueState sHat M}
    (hx : ∀ r ∈ x.requests, (r.promptLen, r.decodeLen) ∈ reqPMF.support) :
    totalRemDemand sHat x ≤
      maxRequestTokensReal reqPMF ^ 2 * (totalUnprocessedTokens sHat x : ℝ) := by
  have h1 := totalRemDemand_le_sq_mul_requestCount hv hx
  have h2 : (requestCount x : ℝ) ≤ (totalUnprocessedTokens sHat x : ℝ) := by
    exact_mod_cast requestCount_le_totalUnprocessedTokens hv.sHat_pos x
  have hsq : 0 ≤ maxRequestTokensReal reqPMF ^ 2 := sq_nonneg _
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hsq)

/-! ### 2. Compound Slot Arrivals and Strong Law of Large Numbers -/

/-- Single-slot compound arrival batch: an arrival count `count : ℕ` together with the `(s, o)`
token length pairs `sizes` of the `count` arriving requests. -/
structure SlotArrivalBatch where
  /-- Number of requests arriving in the slot. -/
  count : ℕ
  /-- Prompt and decode token lengths `(s_i, o_i)` of each arriving request. -/
  sizes : Fin count → ℕ × ℕ

namespace SlotArrivalBatch

/-- Extensionality for `SlotArrivalBatch` via `count` and `sizes`. -/
@[ext]
theorem ext {z₁ z₂ : SlotArrivalBatch} (hcount : z₁.count = z₂.count)
    (hsizes : HEq z₁.sizes z₂.sizes) : z₁ = z₂ := by
  cases z₁; cases z₂; cases hcount; cases hsizes; rfl

/-- Equivalent dependent-pair representation of `SlotArrivalBatch`. -/
def toSigmaEquiv : SlotArrivalBatch ≃ Σ n : ℕ, Fin n → ℕ × ℕ where
  toFun z := ⟨z.count, z.sizes⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv z := by cases z; rfl
  right_inv p := by cases p; rfl

/-- `SlotArrivalBatch` is countable. -/
instance instCountable : Countable SlotArrivalBatch :=
  Function.Injective.countable toSigmaEquiv.injective

/-- Decidable equality on `SlotArrivalBatch`. -/
instance instDecidableEq : DecidableEq SlotArrivalBatch :=
  toSigmaEquiv.decidableEq

/-- Discrete measurable space on `SlotArrivalBatch`. -/
instance instMeasurableSpace : MeasurableSpace SlotArrivalBatch := ⊤

/-- Singletons in `SlotArrivalBatch` are measurable. -/
instance instMeasurableSingletonClass : MeasurableSingletonClass SlotArrivalBatch :=
  ⟨fun _ ↦ trivial⟩

end SlotArrivalBatch

/-- Compound single-slot arrival probability mass function: draws an arrival count `n` from
`countPMF` and `n` independent request size pairs `(s, o)` from `reqPMF`. -/
noncomputable def slotArrivalPMF (countPMF : PMF ℕ) (reqPMF : PMF (ℕ × ℕ)) :
    PMF SlotArrivalBatch :=
  countPMF.bind fun n ↦ (PMF.iidPMF n reqPMF).map fun f ↦ ⟨n, f⟩

/-- Definitional expansion of `slotArrivalPMF`. -/
theorem slotArrivalPMF_def (countPMF : PMF ℕ) (reqPMF : PMF (ℕ × ℕ)) :
    slotArrivalPMF countPMF reqPMF =
      countPMF.bind fun n ↦ (PMF.iidPMF n reqPMF).map fun f ↦ ⟨n, f⟩ := by
  rw [slotArrivalPMF]

/-- Pointwise evaluation of `slotArrivalPMF` at `⟨n, f⟩`. -/
@[simp]
theorem slotArrivalPMF_apply (countPMF : PMF ℕ) (reqPMF : PMF (ℕ × ℕ))
    (n : ℕ) (f : Fin n → ℕ × ℕ) :
    slotArrivalPMF countPMF reqPMF ⟨n, f⟩ = countPMF n * PMF.iidPMF n reqPMF f := by
  classical
  rw [slotArrivalPMF_def, PMF.bind_apply]
  have hterm : ∀ m : ℕ,
      countPMF m *
        ((PMF.iidPMF m reqPMF).map fun g : Fin m → ℕ × ℕ ↦ (⟨m, g⟩ : SlotArrivalBatch))
          ⟨n, f⟩ = if m = n then countPMF n * PMF.iidPMF n reqPMF f else 0 := by
    intro m
    rw [PMF.map_apply]
    by_cases hm : m = n
    · subst hm
      simp only [↓reduceIte]
      rw [tsum_eq_single f]
      · simp
      · intro g hg
        have hne : (⟨m, f⟩ : SlotArrivalBatch) ≠ ⟨m, g⟩ :=
          fun h ↦ hg (eq_of_heq (SlotArrivalBatch.mk.inj h).2).symm
        simp [hne]
    · simp only [hm, ↓reduceIte]
      have h0 : (∑' g : Fin m → ℕ × ℕ,
          @ite ℝ≥0∞ ((⟨n, f⟩ : SlotArrivalBatch) = ⟨m, g⟩) (Classical.propDecidable _)
            (PMF.iidPMF m reqPMF g) 0) = 0 := by
        refine tsum_eq_zero_iff.mpr fun g ↦ ?_
        have hne : (⟨n, f⟩ : SlotArrivalBatch) ≠ ⟨m, g⟩ :=
          fun h ↦ hm (SlotArrivalBatch.mk.inj h).1.symm
        exact (@ite_eq_right_iff ℝ≥0∞ ((⟨n, f⟩ : SlotArrivalBatch) = ⟨m, g⟩)
          (Classical.propDecidable _) (PMF.iidPMF m reqPMF g) 0).mpr fun h ↦ absurd h hne
      exact mul_eq_zero_of_right _ h0
  simp_rw [hterm]
  rw [tsum_eq_single n]
  · simp
  · intro m hm
    simp [hm]

/-- Support characterization for `slotArrivalPMF`. -/
theorem mem_support_slotArrivalPMF_iff {countPMF : PMF ℕ} {reqPMF : PMF (ℕ × ℕ)}
    {z : SlotArrivalBatch} :
    z ∈ (slotArrivalPMF countPMF reqPMF).support ↔
      z.count ∈ countPMF.support ∧ ∀ i : Fin z.count, z.sizes i ∈ reqPMF.support := by
  rcases z with ⟨n, f⟩
  simp only [PMF.mem_support_iff, slotArrivalPMF_apply, ne_eq, mul_eq_zero, not_or,
    PMF.iidPMF_apply, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, not_exists]

/-- Converts a supported compound arrival batch `z` into a list of newly arrived waiting
requests. -/
def batchToRequests {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF)
    (z : SlotArrivalBatch) (hz : ∀ i : Fin z.count, z.sizes i ∈ reqPMF.support) :
    List (ActiveRequest sHat) :=
  List.ofFn fun i : Fin z.count ↦
    waitingRequest sHat (z.sizes i).1 (z.sizes i).2
      (hv.prompt_pos _ (hz i)) (hv.decode_pos _ (hz i)) (hv.chunk_dvd _ (hz i))

/-- Definitional expansion of `batchToRequests`. -/
theorem batchToRequests_def {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF)
    (z : SlotArrivalBatch) (hz : ∀ i : Fin z.count, z.sizes i ∈ reqPMF.support) :
    batchToRequests hv z hz =
      List.ofFn fun i : Fin z.count ↦
        waitingRequest sHat (z.sizes i).1 (z.sizes i).2
          (hv.prompt_pos _ (hz i)) (hv.decode_pos _ (hz i)) (hv.chunk_dvd _ (hz i)) := by
  rw [batchToRequests]

/-- Every request produced by `batchToRequests` has `(promptLen, decodeLen) ∈ reqPMF.support`. -/
theorem mem_batchToRequests_mem_support {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (z : SlotArrivalBatch)
    (hz : ∀ i : Fin z.count, z.sizes i ∈ reqPMF.support) {r : ActiveRequest sHat}
    (hr : r ∈ batchToRequests hv z hz) :
    (r.promptLen, r.decodeLen) ∈ reqPMF.support := by
  rw [batchToRequests_def, List.mem_ofFn] at hr
  rcases hr with ⟨i, rfl⟩
  simp only [waitingRequest_promptLen, waitingRequest_decodeLen]
  exact hz i

/-- Total lifetime KV cache memory demand $\sum_{i=1}^{N} g(s_i, o_i)$ of all requests arriving
in a single-slot batch `z`. -/
def slotBatchDemand (sHat : ℕ) (z : SlotArrivalBatch) : ℝ :=
  ∑ i : Fin z.count, lifetimeMemory sHat (z.sizes i).1 (z.sizes i).2

/-- Definitional expansion of `slotBatchDemand`. -/
theorem slotBatchDemand_def (sHat : ℕ) :
    slotBatchDemand sHat =
      fun z ↦ ∑ i : Fin z.count, lifetimeMemory sHat (z.sizes i).1 (z.sizes i).2 := by
  funext z; rw [slotBatchDemand]

/-- Pointwise evaluation of `slotBatchDemand`. -/
theorem slotBatchDemand_apply (sHat : ℕ) (z : SlotArrivalBatch) :
    slotBatchDemand sHat z =
      ∑ i : Fin z.count, lifetimeMemory sHat (z.sizes i).1 (z.sizes i).2 := by
  rw [slotBatchDemand]

/-- `slotBatchDemand` is always nonnegative. -/
theorem slotBatchDemand_nonneg (sHat : ℕ) (z : SlotArrivalBatch) :
    0 ≤ slotBatchDemand sHat z := by
  rw [slotBatchDemand_apply]
  exact Finset.sum_nonneg fun i _ ↦ lifetimeMemory_nonneg sHat (z.sizes i).1 (z.sizes i).2

/-- For a supported batch `z`, the sum of remaining demands of `batchToRequests hv z hz` equals
`slotBatchDemand sHat z`. -/
theorem sum_remDemand_batchToRequests {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (z : SlotArrivalBatch)
    (hz : ∀ i : Fin z.count, z.sizes i ∈ reqPMF.support) :
    ((batchToRequests hv z hz).map (remDemand sHat)).sum = slotBatchDemand sHat z := by
  rw [batchToRequests_def, List.map_ofFn, List.sum_ofFn, slotBatchDemand_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact remDemand_waitingRequest hv.sHat_pos (hv.prompt_pos _ (hz i)) (hv.decode_pos _ (hz i))
    (hv.chunk_dvd _ (hz i))

private lemma summable_toReal_mul_of_integrable {α : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] (μ : PMF α) {f : α → ℝ} (hf0 : ∀ a, 0 ≤ f a)
    (hf : Integrable f μ.toMeasure) :
    Summable (fun a ↦ (μ a).toReal * f a) := by
  have hfin : (∑' a : α, ENNReal.ofReal ((μ a).toReal * f a)) < ⊤ := by
    have h2 := (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0)).mp hf.2
    rw [lintegral_countable'] at h2
    have heq : (fun a : α ↦ ENNReal.ofReal (f a) * μ.toMeasure {a}) =
        fun a : α ↦ ENNReal.ofReal ((μ a).toReal * f a) := by
      funext a
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), mul_comm,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.apply_ne_top a)]
    rwa [← heq]
  have hsumm := ENNReal.summable_toReal hfin.ne
  refine hsumm.congr fun a ↦ ?_
  exact ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (hf0 a))

private lemma integrable_and_integral_finset_sum_real {ι α : Type*}
    {m : MeasurableSpace α} {μ : Measure α} (s : Finset ι) (g : ι → α → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, g i a) μ ∧
      (∫ a, ∑ i ∈ s, g i a ∂μ) = ∑ i ∈ s, ∫ a, g i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hgi : Integrable (g i) μ := hg i (Finset.mem_insert_self i s)
    obtain ⟨hint_s, hint_eq_s⟩ := ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    refine ⟨?_, ?_⟩
    · have hadd : (fun a ↦ ∑ j ∈ insert i s, g j a) = fun a ↦ g i a + ∑ j ∈ s, g j a := by
        funext a; exact Finset.sum_insert hi
      rw [hadd]
      exact hgi.add hint_s
    · have hadd : (fun a ↦ ∑ j ∈ insert i s, g j a) = fun a ↦ g i a + ∑ j ∈ s, g j a := by
        funext a; exact Finset.sum_insert hi
      rw [hadd, integral_add hgi hint_s, Finset.sum_insert hi, hint_eq_s]

private lemma summable_and_tsum_iidPMF_slotBatchDemand {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (n : ℕ) :
    Summable (fun f : Fin n → ℕ × ℕ ↦
        (PMF.iidPMF n reqPMF f).toReal * slotBatchDemand sHat ⟨n, f⟩) ∧
      (∑' f : Fin n → ℕ × ℕ,
        (PMF.iidPMF n reqPMF f).toReal * slotBatchDemand sHat ⟨n, f⟩) =
          (n : ℝ) * expectedLifetimeMemory sHat reqPMF := by
  obtain ⟨hint_req, hval_req⟩ := integrable_and_integral_lifetimeMemory hv
  have hint_coord : ∀ i : Fin n,
      Integrable (fun f : Fin n → ℕ × ℕ ↦ lifetimeMemory sHat (f i).1 (f i).2)
        (PMF.iidPMF n reqPMF).toMeasure := by
    intro i
    have hmap : ((PMF.iidPMF n reqPMF).toMeasure).map (fun f : Fin n → ℕ × ℕ ↦ f i) =
        reqPMF.toMeasure := by
      rw [PMF.toMeasure_map (fun f : Fin n → ℕ × ℕ ↦ f i) (PMF.iidPMF n reqPMF)
        (measurable_of_countable _), PMF.map_eval_iidPMF]
    exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aemeasurable).mp (hmap ▸ hint_req)
  obtain ⟨hint_sum, hint_sum_eq⟩ := integrable_and_integral_finset_sum_real Finset.univ
    (fun (i : Fin n) (f : Fin n → ℕ × ℕ) ↦ lifetimeMemory sHat (f i).1 (f i).2)
    fun i _ ↦ hint_coord i
  have htsum_eq : (∑' f : Fin n → ℕ × ℕ,
      (PMF.iidPMF n reqPMF f).toReal * slotBatchDemand sHat ⟨n, f⟩) =
        (n : ℝ) * expectedLifetimeMemory sHat reqPMF := by
    have hint_eq := PMF.integral_eq_tsum (PMF.iidPMF n reqPMF)
      (fun f : Fin n → ℕ × ℕ ↦ slotBatchDemand sHat ⟨n, f⟩) hint_sum
    simp only [smul_eq_mul, slotBatchDemand_apply] at hint_eq ⊢
    rw [← hint_eq, hint_sum_eq]
    have hcoord_eq : ∀ i : Fin n,
        (∫ f : Fin n → ℕ × ℕ, lifetimeMemory sHat (f i).1 (f i).2
          ∂(PMF.iidPMF n reqPMF).toMeasure) = expectedLifetimeMemory sHat reqPMF := by
      intro i
      have hmap : ((PMF.iidPMF n reqPMF).toMeasure).map (fun f : Fin n → ℕ × ℕ ↦ f i) =
          reqPMF.toMeasure := by
        rw [PMF.toMeasure_map (fun f : Fin n → ℕ × ℕ ↦ f i) (PMF.iidPMF n reqPMF)
          (measurable_of_countable _), PMF.map_eval_iidPMF]
      rw [← hval_req, ← hmap, integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
    simp_rw [hcoord_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsumm : Summable (fun f : Fin n → ℕ × ℕ ↦
      (PMF.iidPMF n reqPMF f).toReal * slotBatchDemand sHat ⟨n, f⟩) :=
    summable_toReal_mul_of_integrable (PMF.iidPMF n reqPMF)
      (fun f ↦ slotBatchDemand_nonneg sHat ⟨n, f⟩) hint_sum
  exact ⟨hsumm, htsum_eq⟩

private def fiberEquiv (n : ℕ) :
    (Fin n → ℕ × ℕ) ≃ ((fun z : SlotArrivalBatch ↦ z.count) ⁻¹' {n}) where
  toFun g := ⟨⟨n, g⟩, rfl⟩
  invFun z := z.2 ▸ z.1.sizes
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨m, g⟩, rfl⟩
    rfl

private lemma lintegral_slotBatchDemand_slotArrivalPMF {sHat : ℕ}
    {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF) {countPMF : PMF ℕ}
    {lam bBar : ℝ} (hCount : Integrable (fun n : ℕ ↦ (n : ℝ)) countPMF.toMeasure)
    (hMean : (∫ n : ℕ, (n : ℝ) ∂countPMF.toMeasure) = lam * bBar) :
    (∑' z : SlotArrivalBatch,
        slotArrivalPMF countPMF reqPMF z * ENNReal.ofReal (slotBatchDemand sHat z)) =
      ENNReal.ofReal (lam * bBar * expectedLifetimeMemory sHat reqPMF) := by
  let f : SlotArrivalBatch → ℝ≥0∞ :=
    fun z ↦ slotArrivalPMF countPMF reqPMF z * ENNReal.ofReal (slotBatchDemand sHat z)
  have hfib : ∀ n : ℕ,
      (∑' z : ((fun z : SlotArrivalBatch ↦ z.count) ⁻¹' {n}), f z.1) =
        countPMF n * ENNReal.ofReal ((n : ℝ) * expectedLifetimeMemory sHat reqPMF) := by
    intro n
    rw [← (fiberEquiv n).tsum_eq
      (fun z : ((fun z : SlotArrivalBatch ↦ z.count) ⁻¹' {n}) ↦ f z.1)]
    have hterm : ∀ g : Fin n → ℕ × ℕ,
        f ((fiberEquiv n g).1) = countPMF n *
          ENNReal.ofReal ((PMF.iidPMF n reqPMF g).toReal * slotBatchDemand sHat ⟨n, g⟩) := by
      intro g
      change slotArrivalPMF countPMF reqPMF ⟨n, g⟩ *
          ENNReal.ofReal (slotBatchDemand sHat ⟨n, g⟩) = _
      rw [slotArrivalPMF_apply, mul_assoc]
      congr 1
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ((PMF.iidPMF n reqPMF).apply_ne_top g)]
    simp_rw [hterm, ENNReal.tsum_mul_left]
    congr 1
    obtain ⟨hs_iid, ht_iid⟩ := summable_and_tsum_iidPMF_slotBatchDemand hv n
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun g ↦ mul_nonneg ENNReal.toReal_nonneg (slotBatchDemand_nonneg sHat ⟨n, g⟩)) hs_iid,
      ht_iid]
  have hcount_tsum : (∑' n : ℕ, (countPMF n).toReal * (n : ℝ)) = lam * bBar := by
    have h := PMF.integral_eq_tsum countPMF (fun n : ℕ ↦ (n : ℝ)) hCount
    simpa only [smul_eq_mul] using h.symm.trans hMean
  have hcount_summ : Summable (fun n : ℕ ↦ (countPMF n).toReal * (n : ℝ)) :=
    summable_toReal_mul_of_integrable countPMF (fun _ ↦ Nat.cast_nonneg _) hCount
  have hexp_nn : 0 ≤ expectedLifetimeMemory sHat reqPMF :=
    (summable_and_pos_expectedLifetimeMemory hv).2.le
  rw [← tsum_fiberwise f (fun z : SlotArrivalBatch ↦ z.count)]
  simp_rw [hfib]
  have houter : ∀ n : ℕ,
      countPMF n * ENNReal.ofReal ((n : ℝ) * expectedLifetimeMemory sHat reqPMF) =
        ENNReal.ofReal (((countPMF n).toReal * (n : ℝ)) * expectedLifetimeMemory sHat reqPMF) := by
    intro n
    conv_lhs => rw [← ENNReal.ofReal_toReal (countPMF.apply_ne_top n)]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_assoc]
  simp_rw [houter]
  have hnonneg_outer : ∀ n : ℕ,
      0 ≤ ((countPMF n).toReal * (n : ℝ)) * expectedLifetimeMemory sHat reqPMF :=
    fun n ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) hexp_nn
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg_outer (hcount_summ.mul_right _),
    tsum_mul_right, hcount_tsum]

/-- Under `ValidRequestDist sHat reqPMF` and integrable slot arrival count `countPMF` with mean
`lam * bBar`, `slotBatchDemand sHat` is integrable under
`(slotArrivalPMF countPMF reqPMF).toMeasure` with expectation
`lam * bBar * expectedLifetimeMemory sHat reqPMF`. -/
theorem integrable_and_integral_slotBatchDemand {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) {countPMF : PMF ℕ} {lam bBar : ℝ}
    (hCount : Integrable (fun n : ℕ ↦ (n : ℝ)) countPMF.toMeasure)
    (hMean : (∫ n : ℕ, (n : ℝ) ∂countPMF.toMeasure) = lam * bBar) :
    Integrable (slotBatchDemand sHat) (slotArrivalPMF countPMF reqPMF).toMeasure ∧
      (∫ z, slotBatchDemand sHat z ∂(slotArrivalPMF countPMF reqPMF).toMeasure) =
        lam * bBar * expectedLifetimeMemory sHat reqPMF := by
  set Q := slotArrivalPMF countPMF reqPMF
  have hlint := lintegral_slotBatchDemand_slotArrivalPMF hv hCount hMean
  have heq_enn : (fun z : SlotArrivalBatch ↦
      ENNReal.ofReal (slotBatchDemand sHat z) * Q.toMeasure {z}) =
      fun z : SlotArrivalBatch ↦ Q z * ENNReal.ofReal (slotBatchDemand sHat z) := by
    funext z
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z), mul_comm]
  have hint_Q : Integrable (slotBatchDemand sHat) Q.toMeasure := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (slotBatchDemand_nonneg sHat)),
      lintegral_countable', heq_enn, hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_Q, ?_⟩
  have hnn : 0 ≤ lam * bBar * expectedLifetimeMemory sHat reqPMF := by
    have hmean_nn : 0 ≤ lam * bBar := by
      rw [← hMean]
      exact integral_nonneg fun _ ↦ Nat.cast_nonneg _
    exact mul_nonneg hmean_nn (summable_and_pos_expectedLifetimeMemory hv).2.le
  have hlint_eq : (∫⁻ z, ENNReal.ofReal (slotBatchDemand sHat z) ∂Q.toMeasure) =
      ENNReal.ofReal (lam * bBar * expectedLifetimeMemory sHat reqPMF) := by
    rw [lintegral_countable', heq_enn, hlint]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (slotBatchDemand_nonneg sHat))
    (measurable_of_countable _).aestronglyMeasurable, hlint_eq, ENNReal.toReal_ofReal hnn]

/-- Strong law of large numbers for per-slot cumulative memory demand of i.i.d. compound slot
arrivals: `t⁻¹ * ∑_{k < t} slotBatchDemand sHat (Z k ω) → lam * bBar * E[g(s, o)]` almost
surely. -/
theorem tendsto_slotBatchDemand_average_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF)
    {countPMF : PMF ℕ} {lam bBar : ℝ}
    (hCount : Integrable (fun n : ℕ ↦ (n : ℝ)) countPMF.toMeasure)
    (hMean : (∫ n : ℕ, (n : ℝ) ∂countPMF.toMeasure) = lam * bBar)
    {Z : ℕ → Ω → SlotArrivalBatch}
    (hindep : Pairwise fun t₁ t₂ ↦ IndepFun (Z t₁) (Z t₂) P)
    (hident : ∀ t : ℕ, IdentDistrib (Z t) (Z 0) P P)
    (hlaw : HasLaw (Z 0) (slotArrivalPMF countPMF reqPMF).toMeasure P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun t : ℕ ↦ (∑ k ∈ Finset.range t, slotBatchDemand sHat (Z k ω)) / (t : ℝ))
        atTop
        (𝓝 (lam * bBar * expectedLifetimeMemory sHat reqPMF)) := by
  obtain ⟨hint_Q, hval_Q⟩ := integrable_and_integral_slotBatchDemand hv hCount hMean
  let X : ℕ → Ω → ℝ := fun t ω ↦ slotBatchDemand sHat (Z t ω)
  have hmeas : Measurable (slotBatchDemand sHat) := measurable_of_countable _
  have hint_X0 : Integrable (X 0) P := hlaw.integrable_comp hint_Q
  have hindep_X : Pairwise fun t₁ t₂ ↦ IndepFun (X t₁) (X t₂) P :=
    fun _ _ hne ↦ (hindep hne).comp hmeas hmeas
  have hident_X : ∀ t : ℕ, IdentDistrib (X t) (X 0) P P :=
    fun t ↦ (hident t).comp hmeas
  have hmean_X0 : (∫ ω, X 0 ω ∂P) = lam * bBar * expectedLifetimeMemory sHat reqPMF := by
    dsimp only [X]
    rw [← integral_map hlaw.aemeasurable hmeas.aestronglyMeasurable, hlaw.map_eq, hval_Q]
  simpa only [X, hmean_X0] using strong_law_ae_real X hint_X0 hindep_X hident_X

/-- Continuous-time normalized strong law of large numbers (`proof.tex` Equation `\label{LLN}`):
at horizon `T = t * bBar` (`bBar > 0`), `(t * bBar)⁻¹ * ∑_{k < t} slotBatchDemand sHat (Z k ω)`
converges almost surely to `lam * expectedLifetimeMemory sHat reqPMF`. -/
theorem tendsto_slotBatchDemand_rate_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF)
    {countPMF : PMF ℕ} {lam bBar : ℝ} (hb : 0 < bBar)
    (hCount : Integrable (fun n : ℕ ↦ (n : ℝ)) countPMF.toMeasure)
    (hMean : (∫ n : ℕ, (n : ℝ) ∂countPMF.toMeasure) = lam * bBar)
    {Z : ℕ → Ω → SlotArrivalBatch}
    (hindep : Pairwise fun t₁ t₂ ↦ IndepFun (Z t₁) (Z t₂) P)
    (hident : ∀ t : ℕ, IdentDistrib (Z t) (Z 0) P P)
    (hlaw : HasLaw (Z 0) (slotArrivalPMF countPMF reqPMF).toMeasure P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun t : ℕ ↦
          (∑ k ∈ Finset.range t, slotBatchDemand sHat (Z k ω)) / ((t : ℝ) * bBar))
        atTop
        (𝓝 (lam * expectedLifetimeMemory sHat reqPMF)) := by
  filter_upwards [tendsto_slotBatchDemand_average_ae hv hCount hMean hindep hident hlaw] with ω hω
  have hdiv := hω.div_const bBar
  have hlim : (lam * bBar * expectedLifetimeMemory sHat reqPMF) / bBar =
      lam * expectedLifetimeMemory sHat reqPMF := by
    rw [mul_assoc, mul_comm bBar, ← mul_assoc]
    exact mul_div_cancel_right₀ _ hb.ne'
  rw [hlim] at hdiv
  refine hdiv.congr fun t ↦ ?_
  rw [div_div]

/-! ### 3. Theorem 1: Overload Instability Under Arbitrary Feasible Policies -/

/-- Deterministic sample-path divergence: if the time-average arrival demand converges to a limit
`L > M`, then along any feasible scheduling trajectory on supported arrivals, total remaining
demand, total unprocessed tokens, and total request count all diverge to `+∞`. -/
theorem overload_trajectory_tendsto_atTop {sHat : ℕ} {M L : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hML : M < L)
    {z : ℕ → SlotArrivalBatch}
    (hz_supp : ∀ t : ℕ, ∀ i : Fin (z t).count, (z t).sizes i ∈ reqPMF.support)
    {X : ℕ → QueueState sHat M}
    (htraj : IsFeasibleTrajectory sHat M (fun t ↦ batchToRequests hv (z t) (hz_supp t)) X)
    (hinit : ∀ r ∈ (X 0).requests, (r.promptLen, r.decodeLen) ∈ reqPMF.support)
    (havg : Tendsto
      (fun t : ℕ ↦ (∑ k ∈ Finset.range t, slotBatchDemand sHat (z k)) / (t : ℝ))
      atTop (𝓝 L)) :
    Tendsto (fun t : ℕ ↦ totalRemDemand sHat (X t)) atTop atTop ∧
      Tendsto (fun t : ℕ ↦ totalUnprocessedTokens sHat (X t)) atTop atTop ∧
      Tendsto (fun t : ℕ ↦ requestCount (X t)) atTop atTop := by
  set eps : ℝ := (L - M) / 2
  have heps : 0 < eps := by simp only [eps]; linarith
  have hlt_L : L - eps < L := by linarith
  have hev_avg : ∀ᶠ t : ℕ in atTop, L - eps <
      (∑ k ∈ Finset.range t, slotBatchDemand sHat (z k)) / (t : ℝ) :=
    (tendsto_order.mp havg).1 (L - eps) hlt_L
  have hev_lb : ∀ᶠ t : ℕ in atTop, (t : ℝ) * eps ≤ totalRemDemand sHat (X t) := by
    filter_upwards [hev_avg, eventually_ge_atTop 1] with t ht_avg ht1
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hsum_gt : (L - eps) * (t : ℝ) < ∑ k ∈ Finset.range t, slotBatchDemand sHat (z k) :=
      (lt_div_iff₀ ht_pos).mp ht_avg
    have hcons := totalRemDemand_trajectory_lower_bound htraj t
    have h0 : 0 ≤ totalRemDemand sHat (X 0) := totalRemDemand_nonneg sHat (X 0)
    have harr_eq : (∑ k ∈ Finset.range t,
        ((batchToRequests hv (z k) (hz_supp k)).map (remDemand sHat)).sum) =
        ∑ k ∈ Finset.range t, slotBatchDemand sHat (z k) :=
      Finset.sum_congr rfl fun k _ ↦ sum_remDemand_batchToRequests hv (z k) (hz_supp k)
    rw [harr_eq] at hcons
    have heps_eq : L - eps - M = eps := by simp only [eps]; ring
    nlinarith
  have hrem_top : Tendsto (fun t : ℕ ↦ totalRemDemand sHat (X t)) atTop atTop :=
    tendsto_atTop_mono' atTop hev_lb
      (Tendsto.atTop_mul_const heps tendsto_natCast_atTop_atTop)
  set B : ℝ := maxRequestTokensReal reqPMF
  have hB2 : 2 ≤ B :=
    two_le_maxRequestTokensReal (fun p hp ↦ ⟨hv.prompt_pos p hp, hv.decode_pos p hp⟩)
      hv.essSup_ne_top
  have hBsq_pos : 0 < B ^ 2 := by positivity
  have hsupp_X : ∀ t : ℕ, ∀ r ∈ (X t).requests, (r.promptLen, r.decodeLen) ∈ reqPMF.support :=
    trajectory_mem_support htraj hinit
      (fun t _ hr ↦ mem_batchToRequests_mem_support hv (z t) (hz_supp t) hr)
  have hcnt_real_top : Tendsto (fun t : ℕ ↦ (requestCount (X t) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun t ↦ ?_) (hrem_top.atTop_div_const hBsq_pos)
    rw [div_le_iff₀ hBsq_pos, mul_comm]
    exact totalRemDemand_le_sq_mul_requestCount hv (hsupp_X t)
  have htok_real_top :
      Tendsto (fun t : ℕ ↦ (totalUnprocessedTokens sHat (X t) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun t ↦ ?_) (hrem_top.atTop_div_const hBsq_pos)
    rw [div_le_iff₀ hBsq_pos, mul_comm]
    exact totalRemDemand_le_sq_mul_totalUnprocessedTokens hv (hsupp_X t)
  exact ⟨hrem_top, tendsto_natCast_atTop_iff.mp htok_real_top,
    tendsto_natCast_atTop_iff.mp hcnt_real_top⟩

/-- **Theorem 1 (`\label{thm:overload}`, Overload Instability)**: If $\lambda > \mu$, then under
any feasible scheduling policy, total remaining memory demand, total unprocessed tokens, and the
total number of requests in the system all diverge almost surely to $+\infty$. -/
theorem overload_unbounded_queue {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF)
    {countPMF : PMF ℕ} {M bBar lam : ℝ} (hb : 0 < bBar)
    (hCount : Integrable (fun n : ℕ ↦ (n : ℝ)) countPMF.toMeasure)
    (hMean : (∫ n : ℕ, (n : ℝ) ∂countPMF.toMeasure) = lam * bBar)
    (hover : processingRate M bBar sHat reqPMF < lam)
    {Z : ℕ → Ω → SlotArrivalBatch}
    (hindep : Pairwise fun t₁ t₂ ↦ IndepFun (Z t₁) (Z t₂) P)
    (hident : ∀ t : ℕ, IdentDistrib (Z t) (Z 0) P P)
    (hlaw : HasLaw (Z 0) (slotArrivalPMF countPMF reqPMF).toMeasure P)
    {X : ℕ → Ω → QueueState sHat M}
    (hinit : ∀ᵐ ω ∂P, ∀ r ∈ (X 0 ω).requests, (r.promptLen, r.decodeLen) ∈ reqPMF.support)
    (htraj : ∀ᵐ ω ∂P, ∃ hsupp : ∀ t : ℕ, ∀ i : Fin (Z t ω).count, (Z t ω).sizes i ∈ reqPMF.support,
      IsFeasibleTrajectory sHat M
        (fun t ↦ batchToRequests hv (Z t ω) (hsupp t)) (fun t ↦ X t ω)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℕ ↦ totalRemDemand sHat (X t ω)) atTop atTop ∧
      Tendsto (fun t : ℕ ↦ totalUnprocessedTokens sHat (X t ω)) atTop atTop ∧
      Tendsto (fun t : ℕ ↦ requestCount (X t ω)) atTop atTop := by
  have hML : M < lam * bBar * expectedLifetimeMemory sHat reqPMF := by
    have h1 := (processingRate_lt_iff hv hb).mp hover
    have h2 := (div_lt_iff₀ hb).mp h1
    linarith
  filter_upwards [tendsto_slotBatchDemand_average_ae hv hCount hMean hindep hident hlaw,
    hinit, htraj] with ω havg hinit_ω ⟨hsupp_ω, htraj_ω⟩
  exact overload_trajectory_tendsto_atTop hv hML hsupp_ω htraj_ω hinit_ω havg

/-- Specialization of **Theorem 1** to the canonical i.i.d. product
probability space `Measure.infinitePi fun _ : ℕ ↦ (slotArrivalPMF countPMF reqPMF).toMeasure`. -/
theorem overload_unbounded_queue_infinitePi
    {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF)
    {countPMF : PMF ℕ} {M bBar lam : ℝ} (hb : 0 < bBar)
    (hCount : Integrable (fun n : ℕ ↦ (n : ℝ)) countPMF.toMeasure)
    (hMean : (∫ n : ℕ, (n : ℝ) ∂countPMF.toMeasure) = lam * bBar)
    (hover : processingRate M bBar sHat reqPMF < lam)
    {X : ℕ → (ℕ → SlotArrivalBatch) → QueueState sHat M}
    (hinit : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (slotArrivalPMF countPMF reqPMF).toMeasure),
      ∀ r ∈ (X 0 ω).requests, (r.promptLen, r.decodeLen) ∈ reqPMF.support)
    (htraj : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (slotArrivalPMF countPMF reqPMF).toMeasure),
      ∃ hsupp : ∀ t : ℕ, ∀ i : Fin (ω t).count, (ω t).sizes i ∈ reqPMF.support,
        IsFeasibleTrajectory sHat M
          (fun t ↦ batchToRequests hv (ω t) (hsupp t)) (fun t ↦ X t ω)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (slotArrivalPMF countPMF reqPMF).toMeasure),
      Tendsto (fun t : ℕ ↦ totalRemDemand sHat (X t ω)) atTop atTop ∧
      Tendsto (fun t : ℕ ↦ totalUnprocessedTokens sHat (X t ω)) atTop atTop ∧
      Tendsto (fun t : ℕ ↦ requestCount (X t ω)) atTop atTop := by
  set Q := (slotArrivalPMF countPMF reqPMF).toMeasure
  have hindep : Pairwise fun t₁ t₂ ↦
      IndepFun (fun ω : ℕ → SlotArrivalBatch ↦ ω t₁) (fun ω : ℕ → SlotArrivalBatch ↦ ω t₂)
        (Measure.infinitePi fun _ : ℕ ↦ Q) :=
    fun _ _ hne ↦ (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)).indepFun hne
  have hident : ∀ t : ℕ,
      IdentDistrib (fun ω : ℕ → SlotArrivalBatch ↦ ω t) (fun ω : ℕ → SlotArrivalBatch ↦ ω 0)
        (Measure.infinitePi fun _ : ℕ ↦ Q) (Measure.infinitePi fun _ : ℕ ↦ Q) :=
    fun t ↦ Q.identDistrib_eval_infinitePi t 0
  have hlaw : HasLaw (fun ω : ℕ → SlotArrivalBatch ↦ ω 0) Q
      (Measure.infinitePi fun _ : ℕ ↦ Q) :=
    ⟨(measurable_pi_apply 0).aemeasurable,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) 0).map_eq⟩
  exact overload_unbounded_queue hv hb hCount hMean hover hindep hident hlaw hinit htraj

/-- Specialization of **Theorem 1** to Poisson slot arrivals
`Po(r)` of rate `r = lam * bBar`. -/
theorem overload_unbounded_queue_poisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF)
    {M bBar lam : ℝ} (hb : 0 < bBar) {r : ℝ≥0} (hr : (r : ℝ) = lam * bBar)
    (hover : processingRate M bBar sHat reqPMF < lam)
    {Z : ℕ → Ω → SlotArrivalBatch}
    (hindep : Pairwise fun t₁ t₂ ↦ IndepFun (Z t₁) (Z t₂) P)
    (hident : ∀ t : ℕ, IdentDistrib (Z t) (Z 0) P P)
    (hlaw : HasLaw (Z 0) (slotArrivalPMF (poissonMeasure r).toPMF reqPMF).toMeasure P)
    {X : ℕ → Ω → QueueState sHat M}
    (hinit : ∀ᵐ ω ∂P, ∀ r ∈ (X 0 ω).requests, (r.promptLen, r.decodeLen) ∈ reqPMF.support)
    (htraj : ∀ᵐ ω ∂P, ∃ hsupp : ∀ t : ℕ, ∀ i : Fin (Z t ω).count, (Z t ω).sizes i ∈ reqPMF.support,
      IsFeasibleTrajectory sHat M
        (fun t ↦ batchToRequests hv (Z t ω) (hsupp t)) (fun t ↦ X t ω)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℕ ↦ totalRemDemand sHat (X t ω)) atTop atTop ∧
      Tendsto (fun t : ℕ ↦ totalUnprocessedTokens sHat (X t ω)) atTop atTop ∧
      Tendsto (fun t : ℕ ↦ requestCount (X t ω)) atTop atTop := by
  have hmeas : (poissonMeasure r).toPMF.toMeasure = poissonMeasure r :=
    Measure.toPMF_toMeasure _
  have hCount : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r).toPMF.toMeasure := by
    rw [hmeas]
    simpa only [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
  have hMean : (∫ n : ℕ, (n : ℝ) ∂(poissonMeasure r).toPMF.toMeasure) = lam * bBar := by
    rw [hmeas, TauCeti.Probability.integral_natCast_poissonMeasure, hr]
  exact overload_unbounded_queue hv hb hCount hMean hover hindep hident hlaw hinit htraj

/-- Joint non-vacuity witness for **Theorem 1**: constructs concrete
overloaded parameters (`sHat = 1`, `M = 1`, `bBar = 1`, `lam = 2`) with `processingRate < lam` and
an explicit feasible trajectory starting from `emptyQueue` whose total remaining demand, total
unprocessed tokens, and total request count all diverge to `+∞`. -/
theorem overload_nonvacuous_witness :
    ∃ (sHat : ℕ) (M bBar lam : ℝ) (reqPMF : PMF (ℕ × ℕ)) (countPMF : PMF ℕ)
      (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M),
      0 < bBar ∧
      Integrable (fun n : ℕ ↦ (n : ℝ)) countPMF.toMeasure ∧
      (∫ n : ℕ, (n : ℝ) ∂countPMF.toMeasure) = lam * bBar ∧
      processingRate M bBar sHat reqPMF < lam ∧
      ∃ (z : ℕ → SlotArrivalBatch)
        (hz_supp : ∀ t : ℕ, ∀ i : Fin (z t).count, (z t).sizes i ∈ reqPMF.support)
        (X : ℕ → QueueState sHat M),
        X 0 = emptyQueue sHat hM.le ∧
        IsFeasibleTrajectory sHat M (fun t ↦ batchToRequests hv (z t) (hz_supp t)) X ∧
        Tendsto (fun t : ℕ ↦ totalRemDemand sHat (X t)) atTop atTop ∧
        Tendsto (fun t : ℕ ↦ totalUnprocessedTokens sHat (X t)) atTop atTop ∧
        Tendsto (fun t : ℕ ↦ requestCount (X t)) atTop atTop := by
  let reqPMF : PMF (ℕ × ℕ) := PMF.pure (1, 1)
  let countPMF : PMF ℕ := PMF.pure 2
  have hsupp_req : reqPMF.support = {(1, 1)} := PMF.support_pure (1, 1)
  have hmax_le : maxRequestTokens reqPMF ≤ (2 : ℝ≥0∞) := by
    rw [maxRequestTokens_def, PMF.toMeasure_pure, essSup_dirac]
    norm_num
  have hv : ValidRequestDist 1 reqPMF :=
    { sHat_pos := by decide
      prompt_pos := fun p hp ↦ by rw [hsupp_req, Set.mem_singleton_iff] at hp; subst hp; decide
      decode_pos := fun p hp ↦ by rw [hsupp_req, Set.mem_singleton_iff] at hp; subst hp; decide
      chunk_dvd := fun p _ ↦ one_dvd p.1
      essSup_ne_top := ne_top_of_le_ne_top (by norm_num) hmax_le }
  have hlife11 : lifetimeMemory 1 1 1 = 3 := by
    rw [lifetimeMemory_eq_sum]
    simp only [Nat.div_self zero_lt_one, Finset.Icc_self, Finset.sum_singleton]
    norm_num
  have hexp : expectedLifetimeMemory 1 reqPMF = 3 := by
    rw [expectedLifetimeMemory_def, tsum_eq_single (1, 1)]
    · simp only [reqPMF, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, hlife11]
    · intro p hp
      simp [reqPMF, PMF.pure_apply, hp]
  have hrate : processingRate 1 1 1 reqPMF < 2 := by
    rw [processingRate_def, hexp]
    norm_num
  have hCount : Integrable (fun n : ℕ ↦ (n : ℝ)) countPMF.toMeasure := by
    rw [show countPMF.toMeasure = Measure.dirac 2 from PMF.toMeasure_pure 2]
    exact integrable_dirac (by simp)
  have hMean : (∫ n : ℕ, (n : ℝ) ∂countPMF.toMeasure) = 2 * 1 := by
    rw [show countPMF.toMeasure = Measure.dirac 2 from PMF.toMeasure_pure 2,
      integral_dirac' _ 2 (measurable_of_countable _).stronglyMeasurable]
    norm_num
  let z : ℕ → SlotArrivalBatch := fun _ ↦ ⟨2, fun _ ↦ (1, 1)⟩
  have hz_supp : ∀ t : ℕ, ∀ i : Fin (z t).count, (z t).sizes i ∈ reqPMF.support :=
    fun _ _ ↦ by rw [hsupp_req]; exact Set.mem_singleton _
  let stepFn : ∀ t : ℕ, QueueState 1 1 → QueueState 1 1 := fun t x ↦
    (exists_feasibleSlotStep_swapOutAll zero_le_one x (batchToRequests hv (z t) (hz_supp t))).choose
  let X : ℕ → QueueState 1 1 := Nat.rec (emptyQueue 1 zero_le_one) stepFn
  have htraj : IsFeasibleTrajectory 1 1 (fun t ↦ batchToRequests hv (z t) (hz_supp t)) X :=
    fun t ↦ (exists_feasibleSlotStep_swapOutAll zero_le_one (X t)
      (batchToRequests hv (z t) (hz_supp t))).choose_spec
  have havg : Tendsto
      (fun t : ℕ ↦ (∑ k ∈ Finset.range t, slotBatchDemand 1 (z k)) / (t : ℝ))
      atTop (𝓝 6) := by
    have hterm : ∀ k : ℕ, slotBatchDemand 1 (z k) = 6 := by
      intro k
      simp only [z, slotBatchDemand_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hlife11]
      norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with t ht1
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_div_cancel_left₀ 6 ht_ne).symm
  obtain ⟨hrem, htok, hcnt⟩ := overload_trajectory_tendsto_atTop hv (by norm_num : (1 : ℝ) < 6)
    hz_supp htraj (fun _ h ↦ by simp [X] at h) havg
  refine ⟨1, 1, 1, 2, reqPMF, countPMF, hv, zero_lt_one, zero_lt_one, hCount, hMean, hrate,
    z, hz_supp, X, rfl, htraj, hrem, htok, hcnt⟩

end Papers.arxiv_2605_04595
