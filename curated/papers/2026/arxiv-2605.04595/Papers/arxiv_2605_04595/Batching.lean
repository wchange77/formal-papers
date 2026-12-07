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
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Batching, Work-Conserving Saturation, and Inference Markov Kernel

Feasible and work-conserving continuous-batching policies (including FCFS and active-first
prioritization), single-slot request transitions with the exact remaining-demand recursion, valid
system states, the Lyapunov threshold $K = (\sup_{s,o} g(s,o)) M$, work-conserving memory
saturation above $K$, and the discrete-time LLM inference Markov transition kernel with its
communicating class on `arXiv:2605.04595v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_04595.batchMemory`, `Papers.arxiv_2605_04595.IsFeasibleBatch`,
  `Papers.arxiv_2605_04595.IsWorkConservingBatch`, `Papers.arxiv_2605_04595.BatchingPolicy`,
  `Papers.arxiv_2605_04595.fcfsPolicy`, `Papers.arxiv_2605_04595.priorityPolicy`,
  `Papers.arxiv_2605_04595.activeFirstPolicy`: continuous batching feasibility, maximality
  (work conservation), and concrete scheduling policies.
- `Papers.arxiv_2605_04595.stepRequests`, `Papers.arxiv_2605_04595.remDemand_sum_stepRequests`:
  single-slot queue transition and exact remaining-demand recursion.
- `Papers.arxiv_2605_04595.ValidSystemState`, `Papers.arxiv_2605_04595.maxLifetimeMemory`,
  `Papers.arxiv_2605_04595.lyapunovThreshold`,
  `Papers.arxiv_2605_04595.workConserving_saturation_of_gt_threshold`: supported state space,
  Lyapunov threshold $K$, and saturation bound $M(1 - \delta)$ when $V(x) > K$.
- `Papers.arxiv_2605_04595.slotArrivalsPMF`, `Papers.arxiv_2605_04595.llmQueuePMF`,
  `Papers.arxiv_2605_04595.llmQueueKernel`, `Papers.arxiv_2605_04595.ReachableSystemState`,
  `Papers.arxiv_2605_04595.reachableQueueKernel`,
  `Papers.arxiv_2605_04595.isIrreducible_reachableQueueKernel`: compound-slot Markov kernel,
  reachability of the empty state, and irreducibility on the reachable communicating class.

## Source correspondence

Source files: `model.tex` and
`proof.tex`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2605_04595

/-! ### 1. Feasible and Work-Conserving Continuous Batching -/

/-- Total single-step KV cache memory allocated to scheduled requests (`sel = true`) in `reqs`. -/
def batchMemory (sHat : ℕ) : List (ActiveRequest sHat) → List Bool → ℝ
  | [], _ => 0
  | _, [] => 0
  | r :: rs, b :: bs => (if b then stepDemand sHat r else 0) + batchMemory sHat rs bs

@[simp]
theorem batchMemory_nil_left (sHat : ℕ) (bs : List Bool) :
    batchMemory sHat [] bs = 0 := by
  simp only [batchMemory]

@[simp]
theorem batchMemory_nil_right (sHat : ℕ) (rs : List (ActiveRequest sHat)) :
    batchMemory sHat rs [] = 0 := by
  cases rs <;> simp only [batchMemory]

@[simp]
theorem batchMemory_cons_true (sHat : ℕ) (r : ActiveRequest sHat)
    (rs : List (ActiveRequest sHat)) (bs : List Bool) :
    batchMemory sHat (r :: rs) (true :: bs) = stepDemand sHat r + batchMemory sHat rs bs := by
  simp only [batchMemory, ↓reduceIte]

@[simp]
theorem batchMemory_cons_false (sHat : ℕ) (r : ActiveRequest sHat)
    (rs : List (ActiveRequest sHat)) (bs : List Bool) :
    batchMemory sHat (r :: rs) (false :: bs) = batchMemory sHat rs bs := by
  simp only [batchMemory, Bool.false_eq_true, ↓reduceIte, zero_add]

/-- `batchMemory` is always nonnegative. -/
theorem batchMemory_nonneg (sHat : ℕ) (reqs : List (ActiveRequest sHat)) (sel : List Bool) :
    0 ≤ batchMemory sHat reqs sel := by
  induction reqs generalizing sel with
  | nil => simp
  | cons r rs ih =>
    cases sel with
    | nil => simp
    | cons b bs =>
      simp only [batchMemory]
      split_ifs <;> linarith [stepDemand_nonneg sHat r, ih bs]

/-- If every request in `reqs` is scheduled (`sel` is all `true`), then `batchMemory` is at least
`reqs.length` when `0 < sHat`. -/
theorem length_le_batchMemory_of_forall_true {sHat : ℕ} (hsHat : 0 < sHat) :
    ∀ (reqs : List (ActiveRequest sHat)) (sel : List Bool),
      sel.length = reqs.length → (∀ b ∈ sel, b = true) →
        (reqs.length : ℝ) ≤ batchMemory sHat reqs sel
  | [], _, _, _ => by simp
  | r :: rs, [], hlen, _ => by simp at hlen
  | r :: rs, b :: bs, hlen, hall => by
    have hb : b = true := hall b List.mem_cons_self
    subst hb
    have hlen' : bs.length = rs.length := by simpa using hlen
    have hall' : ∀ b' ∈ bs, b' = true := fun b' hb' ↦ hall b' (List.mem_cons_of_mem true hb')
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, batchMemory_cons_true]
    linarith [one_le_stepDemand hsHat r,
      length_le_batchMemory_of_forall_true hsHat rs bs hlen' hall']

/-- If `sel` has the same length as `reqs` and is not identically `true`, then some request in
`reqs` is paired with `false` in `List.zip sel reqs`. -/
theorem exists_false_mem_zip_of_not_forall_true {sHat : ℕ} :
    ∀ (reqs : List (ActiveRequest sHat)) (sel : List Bool),
      sel.length = reqs.length → (¬ ∀ b ∈ sel, b = true) →
        ∃ r : ActiveRequest sHat, (false, r) ∈ List.zip sel reqs
  | [], [], _, hnot => False.elim (hnot (by simp))
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | r :: rs, b :: bs, hlen, hnot => by
    cases b with
    | false => exact ⟨r, by simp⟩
    | true =>
      have hlen' : bs.length = rs.length := by simpa using hlen
      have hnot' : ¬ ∀ b' ∈ bs, b' = true := by
        intro hall
        apply hnot
        intro b' hb'
        rcases List.mem_cons.mp hb' with rfl | hb''
        · rfl
        · exact hall b' hb''
      obtain ⟨r', hr'⟩ := exists_false_mem_zip_of_not_forall_true rs bs hlen' hnot'
      exact ⟨r', List.mem_cons_of_mem (true, r) hr'⟩

/-- A selection mask `sel` is feasible for `reqs` under KV cache limit `M` if it aligns with `reqs`
and its total scheduled single-step KV cache demand is at most `M`. -/
def IsFeasibleBatch (sHat : ℕ) (M : ℝ) (reqs : List (ActiveRequest sHat)) (sel : List Bool) :
    Prop :=
  sel.length = reqs.length ∧ batchMemory sHat reqs sel ≤ M

/-- Definitional expansion of `IsFeasibleBatch`. -/
theorem isFeasibleBatch_def (sHat : ℕ) (M : ℝ) (reqs : List (ActiveRequest sHat))
    (sel : List Bool) :
    IsFeasibleBatch sHat M reqs sel ↔
      sel.length = reqs.length ∧ batchMemory sHat reqs sel ≤ M := by
  rw [IsFeasibleBatch]

/-- A selection mask `sel` is work-conserving for `reqs` under KV cache limit `M` if it is
feasible and maximal: adding any unscheduled request (`b = false`) would exceed `M`. -/
def IsWorkConservingBatch (sHat : ℕ) (M : ℝ) (reqs : List (ActiveRequest sHat))
    (sel : List Bool) : Prop :=
  IsFeasibleBatch sHat M reqs sel ∧
    ∀ (b : Bool) (r : ActiveRequest sHat),
      (b, r) ∈ List.zip sel reqs → b = false → M < batchMemory sHat reqs sel + stepDemand sHat r

/-- Definitional expansion of `IsWorkConservingBatch`. -/
theorem isWorkConservingBatch_def (sHat : ℕ) (M : ℝ) (reqs : List (ActiveRequest sHat))
    (sel : List Bool) :
    IsWorkConservingBatch sHat M reqs sel ↔
      IsFeasibleBatch sHat M reqs sel ∧
        ∀ (b : Bool) (r : ActiveRequest sHat),
          (b, r) ∈ List.zip sel reqs → b = false →
            M < batchMemory sHat reqs sel + stepDemand sHat r := by
  rw [IsWorkConservingBatch]

/-- Greedy residual-capacity mask scanning `reqs` in FCFS order. -/
noncomputable def fcfsGreedyMask (sHat : ℕ) : ℝ → List (ActiveRequest sHat) → List Bool
  | _, [] => []
  | remCap, r :: rs =>
    if stepDemand sHat r ≤ remCap then
      true :: fcfsGreedyMask sHat (remCap - stepDemand sHat r) rs
    else
      false :: fcfsGreedyMask sHat remCap rs

/-- First-Come-First-Served (FCFS) greedy continuous-batching selection mask under capacity `M`. -/
noncomputable def fcfsBatch (sHat : ℕ) (M : ℝ) (reqs : List (ActiveRequest sHat)) : List Bool :=
  fcfsGreedyMask sHat M reqs

private lemma fcfsGreedyMask_length (sHat : ℕ) :
    ∀ (remCap : ℝ) (reqs : List (ActiveRequest sHat)),
      (fcfsGreedyMask sHat remCap reqs).length = reqs.length
  | _, [] => by simp only [fcfsGreedyMask, List.length_nil]
  | remCap, r :: rs => by
    simp only [fcfsGreedyMask]
    split_ifs <;> simp [fcfsGreedyMask_length sHat _ rs]

private lemma batchMemory_fcfsGreedyMask_le (sHat : ℕ) :
    ∀ {remCap : ℝ}, 0 ≤ remCap → ∀ (reqs : List (ActiveRequest sHat)),
      batchMemory sHat reqs (fcfsGreedyMask sHat remCap reqs) ≤ remCap
  | _, hcap, [] => by
    simp only [fcfsGreedyMask, batchMemory_nil_left]
    exact hcap
  | remCap, hcap, r :: rs => by
    simp only [fcfsGreedyMask]
    split_ifs with hle
    · rw [batchMemory_cons_true]
      linarith [batchMemory_fcfsGreedyMask_le sHat (sub_nonneg.mpr hle) rs]
    · rw [batchMemory_cons_false]
      exact batchMemory_fcfsGreedyMask_le sHat hcap rs

private lemma fcfsGreedyMask_maximal (sHat : ℕ) :
    ∀ {remCap : ℝ} (reqs : List (ActiveRequest sHat)) (b : Bool) (r : ActiveRequest sHat),
      (b, r) ∈ List.zip (fcfsGreedyMask sHat remCap reqs) reqs → b = false →
        remCap < batchMemory sHat reqs (fcfsGreedyMask sHat remCap reqs) + stepDemand sHat r
  | _, [], _, _, hmem, _ => by simp at hmem
  | remCap, r₀ :: rs, b, r, hmem, hb => by
    simp only [fcfsGreedyMask] at hmem ⊢
    split_ifs at hmem ⊢ with hle
    · rw [batchMemory_cons_true]
      simp only [List.zip, List.zipWith_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hmem'
      · simp at hb
      · linarith [fcfsGreedyMask_maximal sHat rs b r hmem' hb]
    · rw [batchMemory_cons_false]
      simp only [List.zip, List.zipWith_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hmem'
      · have hgt : remCap < stepDemand sHat r := lt_of_not_ge hle
        linarith [batchMemory_nonneg sHat rs (fcfsGreedyMask sHat remCap rs)]
      · exact fcfsGreedyMask_maximal sHat rs b r hmem' hb

/-- FCFS greedy batching is work-conserving whenever `0 ≤ M`. -/
theorem isWorkConservingBatch_fcfsBatch {sHat : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (reqs : List (ActiveRequest sHat)) :
    IsWorkConservingBatch sHat M reqs (fcfsBatch sHat M reqs) := by
  rw [fcfsBatch, isWorkConservingBatch_def, isFeasibleBatch_def]
  exact ⟨⟨fcfsGreedyMask_length sHat M reqs, batchMemory_fcfsGreedyMask_le sHat hM reqs⟩,
    fun b r hmem hb ↦ fcfsGreedyMask_maximal sHat reqs b r hmem hb⟩

private noncomputable def priorityFilterMask (sHat : ℕ) (pred : ActiveRequest sHat → Prop) :
    ℝ → List (ActiveRequest sHat) → List Bool × ℝ
  | remCap, [] => ([], remCap)
  | remCap, r :: rs => by
    classical
    exact if pred r ∧ stepDemand sHat r ≤ remCap then
      let p := priorityFilterMask sHat pred (remCap - stepDemand sHat r) rs
      (true :: p.1, p.2)
    else
      let p := priorityFilterMask sHat pred remCap rs
      (false :: p.1, p.2)

private lemma priorityFilterMask_spec (sHat : ℕ) (pred : ActiveRequest sHat → Prop) :
    ∀ {remCap : ℝ}, 0 ≤ remCap → ∀ (reqs : List (ActiveRequest sHat)),
      let p := priorityFilterMask sHat pred remCap reqs
      p.1.length = reqs.length ∧ 0 ≤ p.2 ∧ batchMemory sHat reqs p.1 + p.2 = remCap
  | _, hcap, [] => by
    simp [priorityFilterMask, hcap]
  | remCap, hcap, r :: rs => by
    dsimp only
    simp only [priorityFilterMask]
    split_ifs with h
    · have ih := priorityFilterMask_spec sHat pred (sub_nonneg.mpr h.2) rs
      dsimp only at ih ⊢
      refine ⟨by simp [ih.1], ih.2.1, ?_⟩
      rw [batchMemory_cons_true]
      linarith [ih.2.2]
    · have ih := priorityFilterMask_spec sHat pred hcap rs
      dsimp only at ih ⊢
      refine ⟨by simp [ih.1], ih.2.1, ?_⟩
      rw [batchMemory_cons_false]
      exact ih.2.2

private noncomputable def fillRemainingMask (sHat : ℕ) :
    ℝ → List (ActiveRequest sHat) → List Bool → List Bool
  | _, [], _ => []
  | _, _, [] => []
  | remCap, _ :: rs, true :: bs => true :: fillRemainingMask sHat remCap rs bs
  | remCap, r :: rs, false :: bs =>
    if stepDemand sHat r ≤ remCap then
      true :: fillRemainingMask sHat (remCap - stepDemand sHat r) rs bs
    else
      false :: fillRemainingMask sHat remCap rs bs

private lemma fillRemainingMask_length (sHat : ℕ) :
    ∀ (remCap : ℝ) (reqs : List (ActiveRequest sHat)) (mask : List Bool),
      mask.length = reqs.length → (fillRemainingMask sHat remCap reqs mask).length = reqs.length
  | _, [], [], _ => by simp only [fillRemainingMask, List.length_nil]
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen
  | remCap, r :: rs, true :: bs, hlen => by
    have hlen' : bs.length = rs.length := by simpa using hlen
    simp only [fillRemainingMask, List.length_cons]
    rw [fillRemainingMask_length sHat remCap rs bs hlen']
  | remCap, r :: rs, false :: bs, hlen => by
    have hlen' : bs.length = rs.length := by simpa using hlen
    simp only [fillRemainingMask]
    split_ifs <;> simp [fillRemainingMask_length sHat _ rs bs hlen']

private lemma batchMemory_le_fillRemainingMask (sHat : ℕ) :
    ∀ (remCap : ℝ) (reqs : List (ActiveRequest sHat)) (mask : List Bool),
      mask.length = reqs.length →
        batchMemory sHat reqs mask ≤ batchMemory sHat reqs (fillRemainingMask sHat remCap reqs mask)
  | _, [], [], _ => by simp only [fillRemainingMask, le_refl]
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen
  | remCap, r :: rs, true :: bs, hlen => by
    have hlen' : bs.length = rs.length := by simpa using hlen
    simp only [fillRemainingMask, batchMemory_cons_true]
    linarith [batchMemory_le_fillRemainingMask sHat remCap rs bs hlen']
  | remCap, r :: rs, false :: bs, hlen => by
    have hlen' : bs.length = rs.length := by simpa using hlen
    simp only [fillRemainingMask, batchMemory_cons_false]
    split_ifs with hle
    · rw [batchMemory_cons_true]
      linarith [stepDemand_nonneg sHat r,
        batchMemory_le_fillRemainingMask sHat (remCap - stepDemand sHat r) rs bs hlen']
    · rw [batchMemory_cons_false]
      exact batchMemory_le_fillRemainingMask sHat remCap rs bs hlen'

private lemma batchMemory_fillRemainingMask_le (sHat : ℕ) :
    ∀ {remCap : ℝ}, 0 ≤ remCap → ∀ (reqs : List (ActiveRequest sHat)) (mask : List Bool),
      mask.length = reqs.length →
        batchMemory sHat reqs (fillRemainingMask sHat remCap reqs mask) ≤
          batchMemory sHat reqs mask + remCap
  | _, hcap, [], [], _ => by
    simp only [fillRemainingMask, batchMemory_nil_left, zero_add]
    exact hcap
  | _, _, [], _ :: _, hlen => by simp at hlen
  | _, _, _ :: _, [], hlen => by simp at hlen
  | remCap, hcap, r :: rs, true :: bs, hlen => by
    have hlen' : bs.length = rs.length := by simpa using hlen
    simp only [fillRemainingMask, batchMemory_cons_true]
    linarith [batchMemory_fillRemainingMask_le sHat hcap rs bs hlen']
  | remCap, hcap, r :: rs, false :: bs, hlen => by
    have hlen' : bs.length = rs.length := by simpa using hlen
    simp only [fillRemainingMask, batchMemory_cons_false]
    split_ifs with hle
    · rw [batchMemory_cons_true]
      linarith [batchMemory_fillRemainingMask_le sHat (sub_nonneg.mpr hle) rs bs hlen']
    · rw [batchMemory_cons_false]
      exact batchMemory_fillRemainingMask_le sHat hcap rs bs hlen'

private lemma fillRemainingMask_maximal (sHat : ℕ) :
    ∀ (remCap : ℝ) (reqs : List (ActiveRequest sHat)) (mask : List Bool),
      mask.length = reqs.length →
        ∀ (b : Bool) (r : ActiveRequest sHat),
          (b, r) ∈ List.zip (fillRemainingMask sHat remCap reqs mask) reqs → b = false →
            batchMemory sHat reqs mask + remCap <
              batchMemory sHat reqs (fillRemainingMask sHat remCap reqs mask) + stepDemand sHat r
  | _, [], [], _, _, _, hmem, _ => by simp at hmem
  | _, [], _ :: _, hlen, _, _, _, _ => by simp at hlen
  | _, _ :: _, [], hlen, _, _, _, _ => by simp at hlen
  | remCap, r₀ :: rs, true :: bs, hlen, b, r, hmem, hb => by
    have hlen' : bs.length = rs.length := by simpa using hlen
    simp only [fillRemainingMask, batchMemory_cons_true, List.zip, List.zipWith_cons_cons,
      List.mem_cons, Prod.mk.injEq] at hmem ⊢
    rcases hmem with ⟨rfl, rfl⟩ | hmem'
    · simp at hb
    · linarith [fillRemainingMask_maximal sHat remCap rs bs hlen' b r hmem' hb]
  | remCap, r₀ :: rs, false :: bs, hlen, b, r, hmem, hb => by
    have hlen' : bs.length = rs.length := by simpa using hlen
    simp only [fillRemainingMask, batchMemory_cons_false] at hmem ⊢
    split_ifs at hmem ⊢ with hle
    · rw [batchMemory_cons_true]
      simp only [List.zip, List.zipWith_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hmem'
      · simp at hb
      · linarith [fillRemainingMask_maximal sHat (remCap - stepDemand sHat r₀) rs bs hlen'
          b r hmem' hb]
    · rw [batchMemory_cons_false]
      simp only [List.zip, List.zipWith_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hmem'
      · have hgt : remCap < stepDemand sHat r := lt_of_not_ge hle
        linarith [batchMemory_le_fillRemainingMask sHat remCap rs bs hlen']
      · exact fillRemainingMask_maximal sHat remCap rs bs hlen' b r hmem' hb

/-- Two-pass priority continuous-batching selection mask: first admits feasible requests
satisfying `pred`, then fills remaining KV cache capacity `M` greedily with remaining requests. -/
noncomputable def priorityBatch (sHat : ℕ) (pred : ActiveRequest sHat → Prop) (M : ℝ)
    (reqs : List (ActiveRequest sHat)) : List Bool :=
  let p := priorityFilterMask sHat pred M reqs
  fillRemainingMask sHat p.2 reqs p.1

/-- Active-first continuous-batching selection mask (`model.tex:48`), prioritizing ongoing
requests (`0 < r.prefillDone`) before admitting waiting prompts. -/
noncomputable def activeFirstBatch (sHat : ℕ) (M : ℝ) (reqs : List (ActiveRequest sHat)) :
    List Bool :=
  priorityBatch sHat (fun r ↦ 0 < r.prefillDone) M reqs

/-- Two-pass priority batching is work-conserving whenever `0 ≤ M`. -/
theorem isWorkConservingBatch_priorityBatch {sHat : ℕ} (pred : ActiveRequest sHat → Prop)
    {M : ℝ} (hM : 0 ≤ M) (reqs : List (ActiveRequest sHat)) :
    IsWorkConservingBatch sHat M reqs (priorityBatch sHat pred M reqs) := by
  rw [priorityBatch, isWorkConservingBatch_def, isFeasibleBatch_def]
  have hspec := priorityFilterMask_spec sHat pred hM reqs
  dsimp only at hspec ⊢
  refine ⟨⟨fillRemainingMask_length sHat _ reqs _ hspec.1, ?_⟩, ?_⟩
  · linarith [batchMemory_fillRemainingMask_le sHat hspec.2.1 reqs _ hspec.1, hspec.2.2]
  · intro b r hmem hb
    linarith [fillRemainingMask_maximal sHat _ reqs _ hspec.1 b r hmem hb, hspec.2.2]

/-- Active-first batching is work-conserving whenever `0 ≤ M`. -/
theorem isWorkConservingBatch_activeFirstBatch {sHat : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (reqs : List (ActiveRequest sHat)) :
    IsWorkConservingBatch sHat M reqs (activeFirstBatch sHat M reqs) :=
  isWorkConservingBatch_priorityBatch (fun r ↦ 0 < r.prefillDone) hM reqs

/-- A work-conserving continuous-batching scheduling policy under chunk size `sHat` and KV cache
capacity `M`. -/
structure BatchingPolicy (sHat : ℕ) (M : ℝ) where
  /-- Selection mask determining which requests in `reqs` are scheduled in the current slot. -/
  select : List (ActiveRequest sHat) → List Bool
  /-- Every selected batch is feasible and maximal (work-conserving). -/
  workConserving : ∀ reqs, IsWorkConservingBatch sHat M reqs (select reqs)

/-- First-Come-First-Served (FCFS) work-conserving continuous-batching policy. -/
noncomputable def fcfsPolicy (sHat : ℕ) {M : ℝ} (hM : 0 ≤ M) : BatchingPolicy sHat M where
  select := fcfsBatch sHat M
  workConserving := isWorkConservingBatch_fcfsBatch hM

/-- Priority-first work-conserving continuous-batching policy admitting requests satisfying `pred`
first and filling remaining capacity greedily. -/
noncomputable def priorityPolicy (sHat : ℕ) (pred : ActiveRequest sHat → Prop) {M : ℝ}
    (hM : 0 ≤ M) : BatchingPolicy sHat M where
  select := priorityBatch sHat pred M
  workConserving := isWorkConservingBatch_priorityBatch pred hM

/-- Active-first work-conserving continuous-batching policy prioritizing ongoing requests
(`0 < r.prefillDone`) before admitting waiting prompts. -/
noncomputable def activeFirstPolicy (sHat : ℕ) {M : ℝ} (hM : 0 ≤ M) : BatchingPolicy sHat M where
  select := activeFirstBatch sHat M
  workConserving := isWorkConservingBatch_activeFirstBatch hM

/-! ### 2. Single-Slot Queue Transition and Remaining-Demand Recursion -/

/-- Transitions the existing request list across one batch slot under selection mask `sel`:
scheduled requests (`true`) advance by one chunk or decode token (exiting if completed), while
unscheduled requests (`false`) are swapped out to CPU memory. -/
def stepRequests (sHat : ℕ) : List (ActiveRequest sHat) → List Bool → List (ActiveRequest sHat)
  | [], _ => []
  | r :: rs, [] => swapOutRequest sHat r :: stepRequests sHat rs []
  | r :: rs, true :: bs =>
    match advanceRequest sHat r with
    | some r' => r' :: stepRequests sHat rs bs
    | none => stepRequests sHat rs bs
  | r :: rs, false :: bs => swapOutRequest sHat r :: stepRequests sHat rs bs

@[simp]
theorem stepRequests_nil_left (sHat : ℕ) (bs : List Bool) :
    stepRequests sHat [] bs = [] := by
  simp only [stepRequests]

@[simp]
theorem stepRequests_cons_true (sHat : ℕ) (r : ActiveRequest sHat)
    (rs : List (ActiveRequest sHat)) (bs : List Bool) :
    stepRequests sHat (r :: rs) (true :: bs) =
      match advanceRequest sHat r with
      | some r' => r' :: stepRequests sHat rs bs
      | none => stepRequests sHat rs bs := by
  simp only [stepRequests]
  rfl

@[simp]
theorem stepRequests_cons_false (sHat : ℕ) (r : ActiveRequest sHat)
    (rs : List (ActiveRequest sHat)) (bs : List Bool) :
    stepRequests sHat (r :: rs) (false :: bs) =
      swapOutRequest sHat r :: stepRequests sHat rs bs := by
  simp only [stepRequests]

/-- End-of-slot GPU KV cache memory of `stepRequests sHat reqs sel` never exceeds
`batchMemory sHat reqs sel`. -/
theorem gpuMemory_sum_stepRequests_le (sHat : ℕ) :
    ∀ (reqs : List (ActiveRequest sHat)) (sel : List Bool),
      ((stepRequests sHat reqs sel).map (gpuMemory sHat)).sum ≤ batchMemory sHat reqs sel
  | [], _ => by simp
  | r :: rs, [] => by
    simp only [stepRequests, List.map_cons, List.sum_cons, gpuMemory_swapOutRequest, zero_add,
      batchMemory_nil_right]
    exact (gpuMemory_sum_stepRequests_le sHat rs []).trans (by simp)
  | r :: rs, false :: bs => by
    simp only [stepRequests_cons_false, List.map_cons, List.sum_cons, gpuMemory_swapOutRequest,
      zero_add, batchMemory_cons_false]
    exact gpuMemory_sum_stepRequests_le sHat rs bs
  | r :: rs, true :: bs => by
    simp only [stepRequests_cons_true, batchMemory_cons_true]
    cases h : advanceRequest sHat r with
    | none =>
      simp only
      linarith [stepDemand_nonneg sHat r, gpuMemory_sum_stepRequests_le sHat rs bs]
    | some r' =>
      simp only [List.map_cons, List.sum_cons, gpuMemory_of_advanceRequest_eq_some h]
      linarith [gpuMemory_sum_stepRequests_le sHat rs bs]

/-- Exact single-slot remaining-demand recursion (`proof.tex`, Eq. `\label{eq:recursion}`): when
`sel.length = reqs.length`, the total remaining demand of surviving requests equals the prior
remaining demand minus the memory `batchMemory sHat reqs sel` fulfilled in the slot. -/
theorem remDemand_sum_stepRequests (sHat : ℕ) :
    ∀ (reqs : List (ActiveRequest sHat)) (sel : List Bool),
      sel.length = reqs.length →
        ((stepRequests sHat reqs sel).map (remDemand sHat)).sum =
          (reqs.map (remDemand sHat)).sum - batchMemory sHat reqs sel
  | [], _, _ => by simp
  | _ :: _, [], hlen => by simp at hlen
  | r :: rs, false :: bs, hlen => by
    have hlen' : bs.length = rs.length := by simpa using hlen
    simp only [stepRequests_cons_false, List.map_cons, List.sum_cons, remDemand_swapOutRequest,
      batchMemory_cons_false]
    rw [remDemand_sum_stepRequests sHat rs bs hlen']
    ring
  | r :: rs, true :: bs, hlen => by
    have hlen' : bs.length = rs.length := by simpa using hlen
    simp only [stepRequests_cons_true, List.map_cons, List.sum_cons, batchMemory_cons_true]
    have htele := remDemand_eq_stepDemand_add_advance sHat r
    cases h : advanceRequest sHat r with
    | none =>
      rw [h, Option.elim_none, add_zero] at htele
      simp only
      rw [remDemand_sum_stepRequests sHat rs bs hlen', htele]
      ring
    | some r' =>
      rw [h, Option.elim_some] at htele
      simp only [List.map_cons, List.sum_cons]
      rw [remDemand_sum_stepRequests sHat rs bs hlen', htele]
      ring

/-- Every surviving request in `stepRequests sHat reqs sel` inherits `(promptLen, decodeLen)` from
some request in `reqs`. -/
theorem mem_stepRequests_promptLen_decodeLen (sHat : ℕ) :
    ∀ (reqs : List (ActiveRequest sHat)) (sel : List Bool) {r' : ActiveRequest sHat},
      r' ∈ stepRequests sHat reqs sel →
        ∃ r ∈ reqs, r'.promptLen = r.promptLen ∧ r'.decodeLen = r.decodeLen
  | [], _, _, hr' => by simp at hr'
  | r :: rs, [], r', hr' => by
    simp only [stepRequests, List.mem_cons] at hr'
    rcases hr' with rfl | hr''
    · exact ⟨r, List.mem_cons_self, by simp⟩
    · obtain ⟨r₀, hr₀, hp, hd⟩ := mem_stepRequests_promptLen_decodeLen sHat rs [] hr''
      exact ⟨r₀, List.mem_cons_of_mem r hr₀, hp, hd⟩
  | r :: rs, false :: bs, r', hr' => by
    rw [stepRequests_cons_false] at hr'
    rcases List.mem_cons.mp hr' with rfl | hr''
    · exact ⟨r, List.mem_cons_self, by simp⟩
    · obtain ⟨r₀, hr₀, hp, hd⟩ := mem_stepRequests_promptLen_decodeLen sHat rs bs hr''
      exact ⟨r₀, List.mem_cons_of_mem r hr₀, hp, hd⟩
  | r :: rs, true :: bs, r', hr' => by
    rw [stepRequests_cons_true] at hr'
    cases h : advanceRequest sHat r with
    | none =>
      rw [h] at hr'
      obtain ⟨r₀, hr₀, hp, hd⟩ := mem_stepRequests_promptLen_decodeLen sHat rs bs hr'
      exact ⟨r₀, List.mem_cons_of_mem r hr₀, hp, hd⟩
    | some rAdv =>
      rw [h] at hr'
      rcases List.mem_cons.mp hr' with rfl | hr''
      · obtain ⟨hp, hd⟩ := advanceRequest_promptLen_decodeLen h
        exact ⟨r, List.mem_cons_self, hp, hd⟩
      · obtain ⟨r₀, hr₀, hp, hd⟩ := mem_stepRequests_promptLen_decodeLen sHat rs bs hr''
        exact ⟨r₀, List.mem_cons_of_mem r hr₀, hp, hd⟩

private lemma remDemandNat_swapOutRequest (sHat : ℕ) (r : ActiveRequest sHat) :
    remDemandNat sHat (swapOutRequest sHat r) = remDemandNat sHat r := by
  have h : (remDemandNat sHat (swapOutRequest sHat r) : ℝ) = (remDemandNat sHat r : ℝ) := by
    rw [← remDemand_apply, ← remDemand_apply, remDemand_swapOutRequest]
  exact_mod_cast h

private lemma batchMemory_eq_zero_of_forall_false {sHat : ℕ} :
    ∀ (reqs : List (ActiveRequest sHat)) (sel : List Bool),
      (∀ b ∈ sel, b = false) → batchMemory sHat reqs sel = 0
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | r :: rs, b :: bs, hall => by
    have hb : b = false := hall b List.mem_cons_self
    subst hb
    rw [batchMemory_cons_false]
    exact batchMemory_eq_zero_of_forall_false rs bs fun b' hb' ↦
      hall b' (List.mem_cons_of_mem false hb')

private lemma remDemandNat_sum_stepRequests_le (sHat : ℕ) :
    ∀ (reqs : List (ActiveRequest sHat)) (sel : List Bool),
      ((stepRequests sHat reqs sel).map (remDemandNat sHat)).sum ≤
        (reqs.map (remDemandNat sHat)).sum
  | [], _ => by simp
  | r :: rs, [] => by
    simp only [stepRequests, List.map_cons, List.sum_cons, remDemandNat_swapOutRequest]
    exact Nat.add_le_add_left (remDemandNat_sum_stepRequests_le sHat rs []) _
  | r :: rs, false :: bs => by
    simp only [stepRequests_cons_false, List.map_cons, List.sum_cons, remDemandNat_swapOutRequest]
    exact Nat.add_le_add_left (remDemandNat_sum_stepRequests_le sHat rs bs) _
  | r :: rs, true :: bs => by
    simp only [stepRequests_cons_true, List.map_cons, List.sum_cons]
    have htele := remDemandNat_eq_stepDemandNat_add_advance sHat r
    cases h : advanceRequest sHat r with
    | none =>
      rw [h, Option.elim_none, add_zero] at htele
      simp only
      have ih := remDemandNat_sum_stepRequests_le sHat rs bs
      omega
    | some r' =>
      rw [h, Option.elim_some] at htele
      simp only [List.map_cons, List.sum_cons]
      have ih := remDemandNat_sum_stepRequests_le sHat rs bs
      omega

private lemma remDemandNat_sum_stepRequests_lt_of_exists_true {sHat : ℕ} (hsHat : 0 < sHat) :
    ∀ (reqs : List (ActiveRequest sHat)) (sel : List Bool),
      sel.length = reqs.length → (∃ b ∈ sel, b = true) →
        ((stepRequests sHat reqs sel).map (remDemandNat sHat)).sum <
          (reqs.map (remDemandNat sHat)).sum
  | [], sel, hlen, ⟨_, hb, _⟩ => by
    cases sel <;> simp at hb hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | r :: rs, false :: bs, hlen, ⟨b, hb, hbeq⟩ => by
    have hlen' : bs.length = rs.length := by simpa using hlen
    rcases List.mem_cons.mp hb with rfl | hb'
    · simp at hbeq
    · simp only [stepRequests_cons_false, List.map_cons, List.sum_cons, remDemandNat_swapOutRequest]
      exact Nat.add_lt_add_left
        (remDemandNat_sum_stepRequests_lt_of_exists_true hsHat rs bs hlen' ⟨b, hb', hbeq⟩) _
  | r :: rs, true :: bs, _, _ => by
    simp only [stepRequests_cons_true, List.map_cons, List.sum_cons]
    have htele := remDemandNat_eq_stepDemandNat_add_advance sHat r
    have h1 : (1 : ℝ) ≤ (stepDemandNat sHat r : ℝ) := by
      rw [← stepDemand_apply]
      exact one_le_stepDemand hsHat r
    have hstep_pos : 0 < stepDemandNat sHat r := by exact_mod_cast h1
    have ih := remDemandNat_sum_stepRequests_le sHat rs bs
    cases h : advanceRequest sHat r with
    | none =>
      rw [h, Option.elim_none, add_zero] at htele
      simp only
      omega
    | some r' =>
      rw [h, Option.elim_some] at htele
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Under a work-conserving batching rule with `0 < sHat`, any nonempty request list whose
single-step demands each fit in `M` strictly decreases its total integer remaining demand in a
slot with zero arrivals. -/
theorem remDemandNat_sum_stepRequests_lt {sHat : ℕ} (hsHat : 0 < sHat) {M : ℝ}
    {reqs : List (ActiveRequest sHat)} (hne : reqs ≠ []) {sel : List Bool}
    (hwc : IsWorkConservingBatch sHat M reqs sel)
    (hleM : ∀ r ∈ reqs, stepDemand sHat r ≤ M) :
    ((stepRequests sHat reqs sel).map (remDemandNat sHat)).sum <
      (reqs.map (remDemandNat sHat)).sum := by
  obtain ⟨r₀, rs, rfl⟩ := List.exists_cons_of_ne_nil hne
  cases sel with
  | nil =>
    have hlen := hwc.1.1
    simp at hlen
  | cons b₀ bs =>
    refine remDemandNat_sum_stepRequests_lt_of_exists_true hsHat (r₀ :: rs) (b₀ :: bs)
      hwc.1.1 ?_
    by_contra hnot
    push Not at hnot
    have hall_false : ∀ b ∈ b₀ :: bs, b = false := fun b hb ↦ Bool.eq_false_iff.mpr (hnot b hb)
    have hb0 : b₀ = false := hall_false b₀ List.mem_cons_self
    have hmem0 : (b₀, r₀) ∈ List.zip (b₀ :: bs) (r₀ :: rs) := by simp
    have hmax := hwc.2 b₀ r₀ hmem0 hb0
    rw [batchMemory_eq_zero_of_forall_false (r₀ :: rs) (b₀ :: bs) hall_false, zero_add] at hmax
    linarith [hleM r₀ List.mem_cons_self]

/-! ### 3. Valid System State Space, Lyapunov Threshold, and Saturation -/

/-- Discrete-time queue state restricted to requests whose `(promptLen, decodeLen)` sizes belong
to the support of `reqPMF`. -/
structure ValidSystemState (sHat : ℕ) (M : ℝ) (reqPMF : PMF (ℕ × ℕ)) where
  /-- Underlying queue state with GPU KV cache memory bound `M`. -/
  state : QueueState sHat M
  /-- Every uncompleted request in the system has `(promptLen, decodeLen) ∈ reqPMF.support`. -/
  valid : ∀ r ∈ state.requests, (r.promptLen, r.decodeLen) ∈ reqPMF.support

namespace ValidSystemState

/-- Extensionality for `ValidSystemState` via its underlying `QueueState`. -/
@[ext]
theorem ext {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    {x y : ValidSystemState sHat M reqPMF} (h : x.state = y.state) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact h

/-- Injectivity of `ValidSystemState.state`. -/
theorem state_injective (sHat : ℕ) (M : ℝ) (reqPMF : PMF (ℕ × ℕ)) :
    Function.Injective (ValidSystemState.state (sHat := sHat) (M := M) (reqPMF := reqPMF)) :=
  fun _ _ h ↦ ext h

/-- `ValidSystemState sHat M reqPMF` is countable. -/
instance instCountable (sHat : ℕ) (M : ℝ) (reqPMF : PMF (ℕ × ℕ)) :
    Countable (ValidSystemState sHat M reqPMF) :=
  Function.Injective.countable (state_injective sHat M reqPMF)

/-- Decidable equality on `ValidSystemState sHat M reqPMF`. -/
instance instDecidableEq (sHat : ℕ) (M : ℝ) (reqPMF : PMF (ℕ × ℕ)) :
    DecidableEq (ValidSystemState sHat M reqPMF) :=
  Function.Injective.decidableEq (state_injective sHat M reqPMF)

/-- Discrete measurable space on `ValidSystemState sHat M reqPMF`. -/
instance instMeasurableSpace (sHat : ℕ) (M : ℝ) (reqPMF : PMF (ℕ × ℕ)) :
    MeasurableSpace (ValidSystemState sHat M reqPMF) := ⊤

/-- Singletons in `ValidSystemState sHat M reqPMF` are measurable. -/
instance instMeasurableSingletonClass (sHat : ℕ) (M : ℝ) (reqPMF : PMF (ℕ × ℕ)) :
    MeasurableSingletonClass (ValidSystemState sHat M reqPMF) :=
  ⟨fun _ ↦ trivial⟩

end ValidSystemState

/-- The empty valid system state with zero requests. -/
def emptySystemState (sHat : ℕ) {M : ℝ} (hM : 0 ≤ M) (reqPMF : PMF (ℕ × ℕ)) :
    ValidSystemState sHat M reqPMF where
  state := emptyQueue sHat hM
  valid := by simp

@[simp]
theorem emptySystemState_state (sHat : ℕ) {M : ℝ} (hM : 0 ≤ M) (reqPMF : PMF (ℕ × ℕ)) :
    (emptySystemState sHat hM reqPMF).state = emptyQueue sHat hM := by
  rw [emptySystemState]

/-- Total remaining KV cache memory demand $V(x)$ of a valid system state `x`. -/
def sysRemDemand (sHat : ℕ) {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (x : ValidSystemState sHat M reqPMF) : ℝ :=
  totalRemDemand sHat x.state

/-- Definitional expansion of `sysRemDemand`. -/
theorem sysRemDemand_def (sHat : ℕ) {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (x : ValidSystemState sHat M reqPMF) :
    sysRemDemand sHat x = totalRemDemand sHat x.state := by
  rw [sysRemDemand]

@[simp]
theorem sysRemDemand_emptySystemState (sHat : ℕ) {M : ℝ} (hM : 0 ≤ M) (reqPMF : PMF (ℕ × ℕ)) :
    sysRemDemand sHat (emptySystemState sHat hM reqPMF) = 0 := by
  simp [sysRemDemand_def]

/-- `sysRemDemand` is always nonnegative. -/
theorem sysRemDemand_nonneg (sHat : ℕ) {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (x : ValidSystemState sHat M reqPMF) : 0 ≤ sysRemDemand sHat x := by
  rw [sysRemDemand_def]
  exact totalRemDemand_nonneg sHat x.state

/-- Extended-real essential supremum $\sup_{(s,o) \sim p} g(s, o)$ of lifetime memory usage. -/
noncomputable def maxLifetimeMemoryENN (sHat : ℕ) (reqPMF : PMF (ℕ × ℕ)) : ℝ≥0∞ :=
  essSup (fun p : ℕ × ℕ ↦ ENNReal.ofReal (lifetimeMemory sHat p.1 p.2)) reqPMF.toMeasure

/-- Definitional expansion of `maxLifetimeMemoryENN`. -/
theorem maxLifetimeMemoryENN_def (sHat : ℕ) (reqPMF : PMF (ℕ × ℕ)) :
    maxLifetimeMemoryENN sHat reqPMF =
      essSup (fun p : ℕ × ℕ ↦ ENNReal.ofReal (lifetimeMemory sHat p.1 p.2)) reqPMF.toMeasure := by
  rw [maxLifetimeMemoryENN]

/-- Real-valued essential supremum $\sup_{(s,o) \sim p} g(s, o)$ of lifetime memory usage. -/
noncomputable def maxLifetimeMemory (sHat : ℕ) (reqPMF : PMF (ℕ × ℕ)) : ℝ :=
  (maxLifetimeMemoryENN sHat reqPMF).toReal

/-- Definitional expansion of `maxLifetimeMemory`. -/
theorem maxLifetimeMemory_def (sHat : ℕ) (reqPMF : PMF (ℕ × ℕ)) :
    maxLifetimeMemory sHat reqPMF = (maxLifetimeMemoryENN sHat reqPMF).toReal := by
  rw [maxLifetimeMemory]

/-- Lyapunov sublevel threshold $K = \bigl(\sup_{(s,o) \sim p} g(s, o)\bigr) M$
(`proof.tex:129`). -/
noncomputable def lyapunovThreshold (sHat : ℕ) (M : ℝ) (reqPMF : PMF (ℕ × ℕ)) : ℝ :=
  maxLifetimeMemory sHat reqPMF * M

/-- Definitional expansion of `lyapunovThreshold`. -/
theorem lyapunovThreshold_def (sHat : ℕ) (M : ℝ) (reqPMF : PMF (ℕ × ℕ)) :
    lyapunovThreshold sHat M reqPMF = maxLifetimeMemory sHat reqPMF * M := by
  rw [lyapunovThreshold]

/-- Under `ValidRequestDist sHat reqPMF`, the extended-real essential supremum of `lifetimeMemory`
is finite. -/
theorem maxLifetimeMemoryENN_ne_top {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) :
    maxLifetimeMemoryENN sHat reqPMF ≠ ⊤ := by
  set B : ℝ := maxRequestTokensReal reqPMF
  have hae : ∀ᵐ p ∂reqPMF.toMeasure,
      ENNReal.ofReal (lifetimeMemory sHat p.1 p.2) ≤ ENNReal.ofReal (B ^ 2) := by
    rw [ae_iff]
    have hdisj : Disjoint reqPMF.support
        {p : ℕ × ℕ |
          ¬ ENNReal.ofReal (lifetimeMemory sHat p.1 p.2) ≤ ENNReal.ofReal (B ^ 2)} := by
      refine Set.disjoint_left.mpr fun p hp hnot ↦ hnot ?_
      have hadd := add_le_maxRequestTokensReal_of_mem_support hv.essSup_ne_top hp
      have hgm : lifetimeMemory sHat p.1 p.2 ≤ B ^ 2 :=
        (lifetimeMemory_le_sq sHat p.1 p.2).trans
          (sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (p.1 + p.2)]) hadd)
      exact ENNReal.ofReal_le_ofReal hgm
    exact (PMF.toMeasure_apply_eq_zero_iff reqPMF MeasurableSet.of_discrete).mpr hdisj
  have hle : maxLifetimeMemoryENN sHat reqPMF ≤ ENNReal.ofReal (B ^ 2) := by
    rw [maxLifetimeMemoryENN_def]
    exact essSup_le_of_ae_le _ hae
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- Every pair `(s, o) ∈ reqPMF.support` satisfies `lifetimeMemory sHat s o ≤ maxLifetimeMemory`
under `ValidRequestDist sHat reqPMF`. -/
theorem lifetimeMemory_le_maxLifetimeMemory {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) {p : ℕ × ℕ} (hp : p ∈ reqPMF.support) :
    lifetimeMemory sHat p.1 p.2 ≤ maxLifetimeMemory sHat reqPMF := by
  have hae : ∀ᵐ q ∂reqPMF.toMeasure,
      ENNReal.ofReal (lifetimeMemory sHat q.1 q.2) ≤ maxLifetimeMemoryENN sHat reqPMF := by
    rw [maxLifetimeMemoryENN_def]
    exact ae_le_essSup
  have hle_enn : ENNReal.ofReal (lifetimeMemory sHat p.1 p.2) ≤
      maxLifetimeMemoryENN sHat reqPMF := by
    by_contra hnot
    have hsub : ({p} : Set (ℕ × ℕ)) ⊆
        {q : ℕ × ℕ | ¬ ENNReal.ofReal (lifetimeMemory sHat q.1 q.2) ≤
          maxLifetimeMemoryENN sHat reqPMF} := by
      intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      exact hnot
    have hzero : reqPMF.toMeasure {p} = 0 := measure_mono_null hsub (ae_iff.mp hae)
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p)] at hzero
    exact (reqPMF.mem_support_iff p).mp hp hzero
  have hle_real := ENNReal.toReal_mono (maxLifetimeMemoryENN_ne_top hv) hle_enn
  rwa [ENNReal.toReal_ofReal (lifetimeMemory_nonneg sHat p.1 p.2), ← maxLifetimeMemory_def]
    at hle_real

/-- Under `ValidRequestDist sHat reqPMF`, `1 ≤ maxLifetimeMemory sHat reqPMF`. -/
theorem one_le_maxLifetimeMemory {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) :
    1 ≤ maxLifetimeMemory sHat reqPMF := by
  obtain ⟨p, hp⟩ := reqPMF.support_nonempty
  exact (one_le_lifetimeMemory (hv.decode_pos p hp)).trans
    (lifetimeMemory_le_maxLifetimeMemory hv hp)

/-- Under `ValidRequestDist sHat reqPMF` and `0 < M`, `0 < lyapunovThreshold sHat M reqPMF`. -/
theorem lyapunovThreshold_pos {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) {M : ℝ} (hM : 0 < M) :
    0 < lyapunovThreshold sHat M reqPMF := by
  rw [lyapunovThreshold_def]
  have h1 := one_le_maxLifetimeMemory hv
  nlinarith

/-- Total remaining demand of a valid state is at most `maxLifetimeMemory * requests.length`. -/
theorem sysRemDemand_le_maxLifetimeMemory_mul_length {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (x : ValidSystemState sHat M reqPMF) :
    sysRemDemand sHat x ≤ maxLifetimeMemory sHat reqPMF * (x.state.requests.length : ℝ) := by
  rw [sysRemDemand_def, totalRemDemand_def]
  have haux : ∀ (rs : List (ActiveRequest sHat)),
      (∀ r ∈ rs, (r.promptLen, r.decodeLen) ∈ reqPMF.support) →
        (rs.map (remDemand sHat)).sum ≤ maxLifetimeMemory sHat reqPMF * (rs.length : ℝ) := by
    intro rs
    induction rs with
    | nil =>
      intro _
      simp
    | cons r rs ih =>
      intro hvalid
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hr_le : remDemand sHat r ≤ maxLifetimeMemory sHat reqPMF :=
        (remDemand_le_lifetimeMemory sHat r).trans
          (lifetimeMemory_le_maxLifetimeMemory hv (hvalid r List.mem_cons_self))
      have hrs_le := ih fun r' hr' ↦ hvalid r' (List.mem_cons_of_mem r hr')
      linarith
  exact haux x.state.requests x.valid

/-- If `V(x) > K`, then there are strictly more than `M` unfinished requests in `x`
(`proof.tex:154-158`). -/
theorem length_gt_of_lyapunovThreshold_lt {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (x : ValidSystemState sHat M reqPMF)
    (hgt : lyapunovThreshold sHat M reqPMF < sysRemDemand sHat x) :
    M < (x.state.requests.length : ℝ) := by
  have hle := sysRemDemand_le_maxLifetimeMemory_mul_length hv x
  rw [lyapunovThreshold_def] at hgt
  have h1 := one_le_maxLifetimeMemory hv
  nlinarith

/-- Every supported request has single-step demand bounded by `memorySlack M reqPMF * M`
(`proof.tex:159-161`). -/
theorem stepDemand_le_memorySlack_mul {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) {r : ActiveRequest sHat}
    (hp : (r.promptLen, r.decodeLen) ∈ reqPMF.support) :
    stepDemand sHat r ≤ memorySlack M reqPMF * M := by
  rw [memorySlack_def, div_mul_cancel₀ _ hM.ne']
  exact (stepDemand_le_add sHat r).trans
    (add_le_maxRequestTokensReal_of_mem_support hv.essSup_ne_top hp)

/-- Work-conserving saturation bound (`proof.tex:159-166`): whenever `V(x) > K`, any
work-conserving batch fulfills at least `M * (1 - δ)` units of KV cache demand. -/
theorem workConserving_saturation_of_gt_threshold {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (x : ValidSystemState sHat M reqPMF)
    {sel : List Bool} (hwc : IsWorkConservingBatch sHat M x.state.requests sel)
    (hgt : lyapunovThreshold sHat M reqPMF < sysRemDemand sHat x) :
    M * (1 - memorySlack M reqPMF) ≤ batchMemory sHat x.state.requests sel := by
  by_cases hall : ∀ b ∈ sel, b = true
  · have hlen := length_le_batchMemory_of_forall_true hv.sHat_pos x.state.requests sel hwc.1.1 hall
    have hMlt := length_gt_of_lyapunovThreshold_lt hv x hgt
    have hδ := memorySlack_pos hv hM
    nlinarith
  · obtain ⟨r, hr_zip⟩ :=
      exists_false_mem_zip_of_not_forall_true x.state.requests sel hwc.1.1 hall
    have hr_mem : r ∈ x.state.requests := (List.of_mem_zip hr_zip).2
    have hstep := stepDemand_le_memorySlack_mul hv hM (x.valid r hr_mem)
    have hmax := hwc.2 false r hr_zip rfl
    linarith

/-! ### 4. Compound-Slot Markov Chain Kernel and Communicating Class -/

/-- Restricts `reqPMF` to its support subtype `{p : ℕ × ℕ // p ∈ reqPMF.support}`. -/
noncomputable def supportPMF (reqPMF : PMF (ℕ × ℕ)) :
    PMF {p : ℕ × ℕ // p ∈ reqPMF.support} :=
  ⟨fun q ↦ reqPMF q.1,
    (hasSum_subtype_iff_of_support_subset (fun _ hp ↦ hp)).mpr reqPMF.property⟩

@[simp]
theorem supportPMF_apply (reqPMF : PMF (ℕ × ℕ)) (q : {p : ℕ × ℕ // p ∈ reqPMF.support}) :
    supportPMF reqPMF q = reqPMF q.1 := by
  rw [supportPMF]; rfl

/-- Pushing `supportPMF reqPMF` forward along `Subtype.val` recovers `reqPMF`. -/
theorem map_val_supportPMF (reqPMF : PMF (ℕ × ℕ)) :
    (supportPMF reqPMF).map Subtype.val = reqPMF := by
  ext p
  rw [PMF.map_apply]
  by_cases hp : p ∈ reqPMF.support
  · rw [tsum_eq_single ⟨p, hp⟩]
    · simp
    · intro q hq
      have hne : p ≠ q.1 := fun h ↦ hq (Subtype.ext h.symm)
      simp [hne]
  · have hp0 : reqPMF p = 0 := (reqPMF.apply_eq_zero_iff p).mpr hp
    rw [tsum_eq_zero_iff.mpr, hp0]
    intro q
    have hne : p ≠ q.1 := fun h ↦ hp (h ▸ q.2)
    simp [hne]

/-- Expectations of real-valued functions over `supportPMF reqPMF` equal expectations over
`reqPMF`. -/
theorem tsum_supportPMF_toReal_mul (reqPMF : PMF (ℕ × ℕ)) (f : ℕ × ℕ → ℝ) :
    (∑' q : {p : ℕ × ℕ // p ∈ reqPMF.support}, (supportPMF reqPMF q).toReal * f q.1) =
      ∑' p : ℕ × ℕ, (reqPMF p).toReal * f p := by
  simp only [supportPMF_apply]
  refine tsum_subtype_eq_of_support_subset (f := fun p : ℕ × ℕ ↦ (reqPMF p).toReal * f p) ?_
  intro p hp
  by_contra hnot
  have hp0 : reqPMF p = 0 := (reqPMF.apply_eq_zero_iff p).mpr hnot
  simp only [Function.mem_support, hp0, ENNReal.toReal_zero, zero_mul, ne_eq,
    not_true_eq_false] at hp

/-- Compound batch-slot arrival distribution of newly arrived waiting requests: the arrival count
`n` is drawn from `countPMF`, and `n` i.i.d. request types are drawn from `supportPMF reqPMF`. -/
noncomputable def slotArrivalsPMF {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (countPMF : PMF ℕ) :
    PMF (List (ActiveRequest sHat)) :=
  countPMF.bind fun n ↦
    (PMF.iidPMF n (supportPMF reqPMF)).map fun f ↦
      List.ofFn fun i ↦
        waitingRequest sHat (f i).1.1 (f i).1.2
          (hv.prompt_pos _ (f i).2) (hv.decode_pos _ (f i).2) (hv.chunk_dvd _ (f i).2)

/-- Definitional expansion of `slotArrivalsPMF`. -/
theorem slotArrivalsPMF_def {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (countPMF : PMF ℕ) :
    slotArrivalsPMF hv countPMF =
      countPMF.bind fun n ↦
        (PMF.iidPMF n (supportPMF reqPMF)).map fun f ↦
          List.ofFn fun i ↦
            waitingRequest sHat (f i).1.1 (f i).1.2
              (hv.prompt_pos _ (f i).2) (hv.decode_pos _ (f i).2) (hv.chunk_dvd _ (f i).2) := by
  rw [slotArrivalsPMF]

/-- Every newly arrived request in the support of `slotArrivalsPMF` is a waiting request with
supported `(promptLen, decodeLen)`. -/
theorem mem_support_slotArrivalsPMF {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (countPMF : PMF ℕ)
    {newReqs : List (ActiveRequest sHat)}
    (hmem : newReqs ∈ (slotArrivalsPMF hv countPMF).support) :
    ∀ r ∈ newReqs, (r.promptLen, r.decodeLen) ∈ reqPMF.support ∧ r.inGPU = false := by
  rw [slotArrivalsPMF, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨n, _, hmap⟩
  rw [PMF.mem_support_map_iff] at hmap
  rcases hmap with ⟨f, _, rfl⟩
  intro r hr
  rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩
  refine ⟨?_, waitingRequest_inGPU _ _ _ _ _ _⟩
  rw [waitingRequest_promptLen, waitingRequest_decodeLen]
  exact (f i).2

/-- Whenever `0 < countPMF 0`, the empty arrival list `[]` has strictly positive probability
under `slotArrivalsPMF`. -/
theorem slotArrivalsPMF_apply_nil_pos {sHat : ℕ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) {countPMF : PMF ℕ} (hzero : 0 < countPMF 0) :
    0 < slotArrivalsPMF hv countPMF [] := by
  rw [slotArrivalsPMF, PMF.bind_apply]
  have hle : countPMF 0 *
      ((PMF.iidPMF 0 (supportPMF reqPMF)).map (fun f ↦ List.ofFn fun i ↦
        waitingRequest sHat (f i).1.1 (f i).1.2
          (hv.prompt_pos _ (f i).2) (hv.decode_pos _ (f i).2) (hv.chunk_dvd _ (f i).2))) [] ≤
      ∑' n : ℕ, countPMF n *
        ((PMF.iidPMF n (supportPMF reqPMF)).map (fun f ↦ List.ofFn fun i ↦
          waitingRequest sHat (f i).1.1 (f i).1.2
            (hv.prompt_pos _ (f i).2) (hv.decode_pos _ (f i).2) (hv.chunk_dvd _ (f i).2))) [] :=
    le_tsum (fun n : ℕ ↦ countPMF n *
      ((PMF.iidPMF n (supportPMF reqPMF)).map (fun f ↦ List.ofFn fun i ↦
        waitingRequest sHat (f i).1.1 (f i).1.2
          (hv.prompt_pos _ (f i).2) (hv.decode_pos _ (f i).2) (hv.chunk_dvd _ (f i).2))) []) 0
  have hmap0 :
      ((PMF.iidPMF 0 (supportPMF reqPMF)).map (fun f ↦ List.ofFn fun i ↦
        waitingRequest sHat (f i).1.1 (f i).1.2
          (hv.prompt_pos _ (f i).2) (hv.decode_pos _ (f i).2) (hv.chunk_dvd _ (f i).2))) [] =
        1 := by
    simp only [PMF.map_apply, PMF.iidPMF_zero, PMF.pure_apply]
    rw [tsum_eq_single Fin.elim0]
    · simp
    · intro f hf
      exact False.elim (hf (Subsingleton.elim _ _))
  rw [hmap0, mul_one] at hle
  exact lt_of_lt_of_le hzero hle

/-- Transitions a valid system state `x` across one batch slot under work-conserving policy `pol`
and valid newly arriving waiting requests `newReqs`. -/
def stepValidSystemState {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (pol : BatchingPolicy sHat M) (x : ValidSystemState sHat M reqPMF)
    (newReqs : List (ActiveRequest sHat))
    (hnew : ∀ r ∈ newReqs, (r.promptLen, r.decodeLen) ∈ reqPMF.support ∧ r.inGPU = false) :
    ValidSystemState sHat M reqPMF where
  state :=
    { requests := stepRequests sHat x.state.requests (pol.select x.state.requests) ++ newReqs
      mem_le := by
        rw [List.map_append, List.sum_append]
        have h1 : ((stepRequests sHat x.state.requests (pol.select x.state.requests)).map
            (gpuMemory sHat)).sum ≤ M :=
          (gpuMemory_sum_stepRequests_le sHat x.state.requests (pol.select x.state.requests)).trans
            (pol.workConserving x.state.requests).1.2
        have h2 : (newReqs.map (gpuMemory sHat)).sum = 0 := by
          refine List.sum_eq_zero fun y hy ↦ ?_
          rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩
          rw [gpuMemory_apply, (hnew r hr).2]
          simp
        linarith }
  valid := by
    intro r hr
    rcases List.mem_append.mp hr with hold | hnew_mem
    · obtain ⟨r₀, hr₀, hp, hd⟩ :=
        mem_stepRequests_promptLen_decodeLen sHat x.state.requests (pol.select x.state.requests)
          hold
      have hmem := x.valid r₀ hr₀
      rwa [hp, hd]
    · exact (hnew r hnew_mem).1

/-- Exact single-slot remaining-demand recursion (`proof.tex`, Eq. `\label{eq:recursion}`) on
`ValidSystemState`. -/
theorem sysRemDemand_stepValidSystemState {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (pol : BatchingPolicy sHat M) (x : ValidSystemState sHat M reqPMF)
    (newReqs : List (ActiveRequest sHat))
    (hnew : ∀ r ∈ newReqs, (r.promptLen, r.decodeLen) ∈ reqPMF.support ∧ r.inGPU = false) :
    sysRemDemand sHat (stepValidSystemState pol x newReqs hnew) =
      sysRemDemand sHat x - batchMemory sHat x.state.requests (pol.select x.state.requests) +
        (newReqs.map (remDemand sHat)).sum := by
  rw [sysRemDemand_def, sysRemDemand_def, totalRemDemand_def, totalRemDemand_def,
    stepValidSystemState]
  simp only [List.map_append, List.sum_append]
  rw [remDemand_sum_stepRequests sHat x.state.requests (pol.select x.state.requests)
    (pol.workConserving x.state.requests).1.1]

/-- Applies `stepValidSystemState` when `newReqs` consists of valid waiting requests, and keeps `x`
unchanged otherwise. -/
noncomputable def stepValidSystemStateOrSelf {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (pol : BatchingPolicy sHat M) (x : ValidSystemState sHat M reqPMF)
    (newReqs : List (ActiveRequest sHat)) : ValidSystemState sHat M reqPMF := by
  classical
  exact if hnew : ∀ r ∈ newReqs,
      (r.promptLen, r.decodeLen) ∈ reqPMF.support ∧ r.inGPU = false then
    stepValidSystemState pol x newReqs hnew
  else
    x

/-- When `newReqs` consists of valid waiting requests, `stepValidSystemStateOrSelf` reduces to
`stepValidSystemState`. -/
theorem stepValidSystemStateOrSelf_of_valid {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (pol : BatchingPolicy sHat M) (x : ValidSystemState sHat M reqPMF)
    (newReqs : List (ActiveRequest sHat))
    (hnew : ∀ r ∈ newReqs, (r.promptLen, r.decodeLen) ∈ reqPMF.support ∧ r.inGPU = false) :
    stepValidSystemStateOrSelf pol x newReqs = stepValidSystemState pol x newReqs hnew := by
  rw [stepValidSystemStateOrSelf, dite_eq_left hnew]

/-- For every `newReqs ∈ (slotArrivalsPMF hv countPMF).support`, `stepValidSystemStateOrSelf`
satisfies the exact single-slot remaining-demand recursion. -/
theorem sysRemDemand_stepValidSystemStateOrSelf_of_mem_support {sHat : ℕ} {M : ℝ}
    {reqPMF : PMF (ℕ × ℕ)} (hv : ValidRequestDist sHat reqPMF) (pol : BatchingPolicy sHat M)
    (countPMF : PMF ℕ) (x : ValidSystemState sHat M reqPMF)
    {newReqs : List (ActiveRequest sHat)}
    (hmem : newReqs ∈ (slotArrivalsPMF hv countPMF).support) :
    sysRemDemand sHat (stepValidSystemStateOrSelf pol x newReqs) =
      sysRemDemand sHat x - batchMemory sHat x.state.requests (pol.select x.state.requests) +
        (newReqs.map (remDemand sHat)).sum := by
  have hnew := mem_support_slotArrivalsPMF hv countPMF hmem
  rw [stepValidSystemStateOrSelf, dite_eq_left hnew]
  exact sysRemDemand_stepValidSystemState pol x newReqs hnew

/-- Single-slot transition `PMF` of the discrete-time LLM inference Markov chain from state `x`. -/
noncomputable def llmQueuePMF {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (pol : BatchingPolicy sHat M) (countPMF : PMF ℕ)
    (x : ValidSystemState sHat M reqPMF) :
    PMF (ValidSystemState sHat M reqPMF) :=
  (slotArrivalsPMF hv countPMF).map (stepValidSystemStateOrSelf pol x)

/-- Definitional expansion of `llmQueuePMF`. -/
theorem llmQueuePMF_def {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (pol : BatchingPolicy sHat M) (countPMF : PMF ℕ)
    (x : ValidSystemState sHat M reqPMF) :
    llmQueuePMF hv pol countPMF x =
      (slotArrivalsPMF hv countPMF).map (stepValidSystemStateOrSelf pol x) := by
  rw [llmQueuePMF]

/-- Discrete-time Markov transition kernel of the LLM inference queueing system (`model.tex:79`). -/
noncomputable def llmQueueKernel {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (pol : BatchingPolicy sHat M) (countPMF : PMF ℕ) :
    Kernel (ValidSystemState sHat M reqPMF) (ValidSystemState sHat M reqPMF) :=
  Kernel.ofPMF (llmQueuePMF hv pol countPMF)

/-- Definitional expansion of `llmQueueKernel`. -/
theorem llmQueueKernel_def {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (pol : BatchingPolicy sHat M) (countPMF : PMF ℕ) :
    llmQueueKernel hv pol countPMF = Kernel.ofPMF (llmQueuePMF hv pol countPMF) := by
  rw [llmQueueKernel]

/-- Singleton transition mass under `llmQueueKernel` in `ℝ`. -/
theorem llmQueueKernel_real_singleton {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (pol : BatchingPolicy sHat M) (countPMF : PMF ℕ)
    (x y : ValidSystemState sHat M reqPMF) :
    (llmQueueKernel hv pol countPMF x).real {y} = (llmQueuePMF hv pol countPMF x y).toReal := by
  rw [Measure.real_def, llmQueueKernel, Kernel.ofPMF_apply_singleton]

/-- Whenever `0 < M`, `memorySlack M reqPMF ≤ 1`, and `0 < countPMF 0`, every valid system state
reaches `emptySystemState` under `llmQueueKernel`. -/
theorem reaches_emptySystemState {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (hδ : memorySlack M reqPMF ≤ 1)
    {countPMF : PMF ℕ} (hzero : 0 < countPMF 0) (pol : BatchingPolicy sHat M)
    (x : ValidSystemState sHat M reqPMF) :
    (llmQueueKernel hv pol countPMF).Reaches x (emptySystemState sHat hM.le reqPMF) := by
  generalize hn : (x.state.requests.map (remDemandNat sHat)).sum = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hemp : x.state.requests = []
    · have hxeq : x = emptySystemState sHat hM.le reqPMF := by
        ext1
        ext1
        rw [emptySystemState_state, emptyQueue_requests]
        exact hemp
      subst hxeq
      exact Kernel.Reaches.refl _
    · let x' : ValidSystemState sHat M reqPMF := stepValidSystemState pol x [] (by simp)
      have hleM : ∀ r ∈ x.state.requests, stepDemand sHat r ≤ M := by
        intro r hr
        calc stepDemand sHat r
            ≤ memorySlack M reqPMF * M := stepDemand_le_memorySlack_mul hv hM (x.valid r hr)
          _ ≤ 1 * M := mul_le_mul_of_nonneg_right hδ hM.le
          _ = M := one_mul M
      have hlt : (x'.state.requests.map (remDemandNat sHat)).sum <
          (x.state.requests.map (remDemandNat sHat)).sum := by
        dsimp only [x', stepValidSystemState]
        rw [List.append_nil]
        exact remDemandNat_sum_stepRequests_lt hv.sHat_pos hemp
          (pol.workConserving x.state.requests) hleM
      have hstep : (llmQueueKernel hv pol countPMF).Reaches x x' := by
        refine Kernel.reaches_of_pos ?_
        rw [llmQueueKernel, Kernel.ofPMF_apply_singleton, llmQueuePMF_def, PMF.map_apply]
        have hnil_eq : stepValidSystemStateOrSelf pol x [] = x' := by
          rw [stepValidSystemStateOrSelf, dite_eq_left (by simp)]
        have h0 : slotArrivalsPMF hv countPMF [] =
            @ite ℝ≥0∞ (x' = stepValidSystemStateOrSelf pol x []) (Classical.propDecidable _)
              (slotArrivalsPMF hv countPMF []) 0 := by
          simp [hnil_eq]
        have hle : slotArrivalsPMF hv countPMF [] ≤
            ∑' a : List (ActiveRequest sHat),
              @ite ℝ≥0∞ (x' = stepValidSystemStateOrSelf pol x a) (Classical.propDecidable _)
                (slotArrivalsPMF hv countPMF a) 0 := by
          rw [h0]
          exact le_tsum (fun a : List (ActiveRequest sHat) ↦
            @ite ℝ≥0∞ (x' = stepValidSystemStateOrSelf pol x a) (Classical.propDecidable _)
              (slotArrivalsPMF hv countPMF a) 0) []
        exact lt_of_lt_of_le (slotArrivalsPMF_apply_nil_pos hv hzero) hle
      exact hstep.trans (ih _ (hn ▸ hlt) x' rfl)

/-- Communicating state space consisting of valid system states reachable from `emptySystemState`
under `llmQueueKernel`. -/
structure ReachableSystemState {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (pol : BatchingPolicy sHat M)
    (countPMF : PMF ℕ) where
  /-- Underlying valid system state. -/
  val : ValidSystemState sHat M reqPMF
  /-- Proof that `val` is reachable from `emptySystemState` under `llmQueueKernel`. -/
  reaches : (llmQueueKernel hv pol countPMF).Reaches (emptySystemState sHat hM.le reqPMF) val

namespace ReachableSystemState

/-- Extensionality for `ReachableSystemState` via `val`. -/
@[ext]
theorem ext {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    {hv : ValidRequestDist sHat reqPMF} {hM : 0 < M} {pol : BatchingPolicy sHat M}
    {countPMF : PMF ℕ} {x y : ReachableSystemState hv hM pol countPMF}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact h

/-- Injectivity of `ReachableSystemState.val`. -/
theorem val_injective {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (pol : BatchingPolicy sHat M)
    (countPMF : PMF ℕ) :
    Function.Injective (ReachableSystemState.val (hv := hv) (hM := hM) (pol := pol)
      (countPMF := countPMF)) :=
  fun _ _ h ↦ ext h

/-- `ReachableSystemState` is countable. -/
instance instCountable {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (pol : BatchingPolicy sHat M)
    (countPMF : PMF ℕ) :
    Countable (ReachableSystemState hv hM pol countPMF) :=
  Function.Injective.countable (val_injective hv hM pol countPMF)

/-- Decidable equality on `ReachableSystemState`. -/
instance instDecidableEq {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (pol : BatchingPolicy sHat M)
    (countPMF : PMF ℕ) :
    DecidableEq (ReachableSystemState hv hM pol countPMF) :=
  Function.Injective.decidableEq (val_injective hv hM pol countPMF)

/-- Discrete measurable space on `ReachableSystemState`. -/
instance instMeasurableSpace {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (pol : BatchingPolicy sHat M)
    (countPMF : PMF ℕ) :
    MeasurableSpace (ReachableSystemState hv hM pol countPMF) := ⊤

/-- Singletons in `ReachableSystemState` are measurable. -/
instance instMeasurableSingletonClass {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (pol : BatchingPolicy sHat M)
    (countPMF : PMF ℕ) :
    MeasurableSingletonClass (ReachableSystemState hv hM pol countPMF) :=
  ⟨fun _ ↦ trivial⟩

end ReachableSystemState

/-- The empty state inside `ReachableSystemState`. -/
def emptyReachableState {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (pol : BatchingPolicy sHat M)
    (countPMF : PMF ℕ) : ReachableSystemState hv hM pol countPMF where
  val := emptySystemState sHat hM.le reqPMF
  reaches := Kernel.Reaches.refl _

/-- Underlying `ValidSystemState` of `emptyReachableState` is `emptySystemState`. -/
@[simp]
theorem emptyReachableState_val {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (pol : BatchingPolicy sHat M)
    (countPMF : PMF ℕ) :
    (emptyReachableState hv hM pol countPMF).val = emptySystemState sHat hM.le reqPMF := by
  rw [emptyReachableState]

/-- Single-slot transition `PMF` restricted to `ReachableSystemState`. -/
noncomputable def reachableQueuePMF {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (pol : BatchingPolicy sHat M)
    (countPMF : PMF ℕ) (x : ReachableSystemState hv hM pol countPMF) :
    PMF (ReachableSystemState hv hM pol countPMF) :=
  ⟨fun y ↦ llmQueuePMF hv pol countPMF x.val y.val, by
    let S := {z : ValidSystemState sHat M reqPMF //
      (llmQueueKernel hv pol countPMF).Reaches (emptySystemState sHat hM.le reqPMF) z}
    have hsub : Function.support (fun z ↦ llmQueuePMF hv pol countPMF x.val z) ⊆
        {z : ValidSystemState sHat M reqPMF |
          (llmQueueKernel hv pol countPMF).Reaches (emptySystemState sHat hM.le reqPMF) z} := by
      intro z hz
      have hpos : 0 < llmQueuePMF hv pol countPMF x.val z := pos_iff_ne_zero.mpr hz
      have hstep : (llmQueueKernel hv pol countPMF).Reaches x.val z := by
        refine Kernel.reaches_of_pos ?_
        rw [llmQueueKernel, Kernel.ofPMF_apply_singleton]
        exact hpos
      exact x.reaches.trans hstep
    have hcomp : HasSum (fun z : S ↦ llmQueuePMF hv pol countPMF x.val z.1) 1 :=
      (hasSum_subtype_iff_of_support_subset hsub).mpr (llmQueuePMF hv pol countPMF x.val).property
    let e : ReachableSystemState hv hM pol countPMF ≃ S :=
      { toFun := fun y ↦ ⟨y.val, y.reaches⟩
        invFun := fun z ↦ ⟨z.1, z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (Equiv.hasSum_iff e).mpr hcomp⟩

@[simp]
theorem reachableQueuePMF_apply {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (pol : BatchingPolicy sHat M)
    (countPMF : PMF ℕ) (x y : ReachableSystemState hv hM pol countPMF) :
    reachableQueuePMF hv hM pol countPMF x y = llmQueuePMF hv pol countPMF x.val y.val := by
  rw [reachableQueuePMF]; rfl

/-- Markov transition kernel restricted to the reachable communicating class
`ReachableSystemState`. -/
noncomputable def reachableQueueKernel {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (pol : BatchingPolicy sHat M)
    (countPMF : PMF ℕ) :
    Kernel (ReachableSystemState hv hM pol countPMF) (ReachableSystemState hv hM pol countPMF) :=
  Kernel.ofPMF (reachableQueuePMF hv hM pol countPMF)

/-- Definitional expansion of `reachableQueueKernel`. -/
theorem reachableQueueKernel_def {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (pol : BatchingPolicy sHat M)
    (countPMF : PMF ℕ) :
    reachableQueueKernel hv hM pol countPMF =
      Kernel.ofPMF (reachableQueuePMF hv hM pol countPMF) := by
  rw [reachableQueueKernel]

/-- Singleton transition mass under `reachableQueueKernel` in `ℝ`. -/
theorem reachableQueueKernel_real_singleton {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (pol : BatchingPolicy sHat M)
    (countPMF : PMF ℕ) (x y : ReachableSystemState hv hM pol countPMF) :
    (reachableQueueKernel hv hM pol countPMF x).real {y} =
      (llmQueuePMF hv pol countPMF x.val y.val).toReal := by
  rw [Measure.real_def, reachableQueueKernel, Kernel.ofPMF_apply_singleton, reachableQueuePMF_apply]

private theorem reachableQueueKernel_reaches_of_reaches {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (pol : BatchingPolicy sHat M)
    (countPMF : PMF ℕ) {x y : ReachableSystemState hv hM pol countPMF}
    (h : (llmQueueKernel hv pol countPMF).Reaches x.val y.val) :
    (reachableQueueKernel hv hM pol countPMF).Reaches x y := by
  rw [Kernel.reaches_def] at h
  rcases h with ⟨n, hn⟩
  revert x y
  induction n with
  | zero =>
    intro x y hn
    rw [show ((llmQueueKernel hv pol countPMF) ^ 0) = Kernel.id from rfl,
      Kernel.id_apply, Measure.dirac_apply] at hn
    by_cases hxy : y.val = x.val
    · obtain rfl : x = y := ReachableSystemState.ext hxy.symm
      exact Kernel.Reaches.refl x
    · simp [hxy] at hn
  | succ n ih =>
    intro x y hn
    rw [Kernel.pow_add_apply_singleton] at hn
    simp only [pow_one] at hn
    have hex : ∃ z : ValidSystemState sHat M reqPMF,
        0 < ((llmQueueKernel hv pol countPMF) ^ n) x.val {z} *
          llmQueueKernel hv pol countPMF z {y.val} := by
      by_contra hnot
      push Not at hnot
      have hzero : (∑' z : ValidSystemState sHat M reqPMF,
          ((llmQueueKernel hv pol countPMF) ^ n) x.val {z} *
            llmQueueKernel hv pol countPMF z {y.val}) = 0 :=
        tsum_eq_zero_iff.mpr fun z ↦ nonpos_iff_eq_zero.mp (hnot z)
      rw [hzero] at hn
      exact lt_irrefl 0 hn
    obtain ⟨z, hz⟩ := hex
    have hz_ne : ((llmQueueKernel hv pol countPMF) ^ n) x.val {z} *
        llmQueueKernel hv pol countPMF z {y.val} ≠ 0 := hz.ne'
    have hz1 : 0 < ((llmQueueKernel hv pol countPMF) ^ n) x.val {z} :=
      pos_iff_ne_zero.mpr (mul_ne_zero_iff.mp hz_ne).1
    have hz2 : 0 < llmQueueKernel hv pol countPMF z {y.val} :=
      pos_iff_ne_zero.mpr (mul_ne_zero_iff.mp hz_ne).2
    let z' : ReachableSystemState hv hM pol countPMF :=
      ⟨z, x.reaches.trans ((Kernel.reaches_def _ _).mpr ⟨n, hz1⟩)⟩
    have hxz' : (reachableQueueKernel hv hM pol countPMF).Reaches x z' := ih hz1
    have hz'y : (reachableQueueKernel hv hM pol countPMF).Reaches z' y := by
      refine Kernel.reaches_of_pos ?_
      rw [reachableQueueKernel, Kernel.ofPMF_apply_singleton, reachableQueuePMF_apply]
      rw [llmQueueKernel, Kernel.ofPMF_apply_singleton] at hz2
      exact hz2
    exact hxz'.trans hz'y

/-- Under `0 < M`, `memorySlack M reqPMF ≤ 1`, and `0 < countPMF 0`, the restricted kernel
`reachableQueueKernel` is irreducible with respect to `Measure.count` (`model.tex:79`). -/
theorem isIrreducible_reachableQueueKernel {sHat : ℕ} {M : ℝ} {reqPMF : PMF (ℕ × ℕ)}
    (hv : ValidRequestDist sHat reqPMF) (hM : 0 < M) (hδ : memorySlack M reqPMF ≤ 1)
    {countPMF : PMF ℕ} (hzero : 0 < countPMF 0) (pol : BatchingPolicy sHat M) :
    Kernel.IsIrreducible Measure.count (reachableQueueKernel hv hM pol countPMF) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  have hx0 : (reachableQueueKernel hv hM pol countPMF).Reaches
      x (emptyReachableState hv hM pol countPMF) :=
    reachableQueueKernel_reaches_of_reaches hv hM pol countPMF
      (reaches_emptySystemState hv hM hδ hzero pol x.val)
  have h0y : (reachableQueueKernel hv hM pol countPMF).Reaches
      (emptyReachableState hv hM pol countPMF) y :=
    reachableQueueKernel_reaches_of_reaches hv hM pol countPMF y.reaches
  exact hx0.trans h0y

end Papers.arxiv_2605_04595
