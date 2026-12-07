module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Jaillet, Jiashuo Jiang, Konstantina
   Mellou, Marco Molinaro, Chara Podimata, Zijie Zhou, "Online Scheduling for LLM Inference with
   KV Cache Constraints", arXiv:2502.07115 (v1), https://arxiv.org/abs/2502.07115v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Model and Hindsight Optimal Integer Program for KV-Cache Inference

Core mathematical definitions and hindsight optimal integer programming formulation for
`arXiv:2502.07115v1`:

1. **Discrete KV-cache scheduling model (`sec:model`)**: requests (`KVRequest`), memory volume
   (`memVolume`), non-preemptive schedules (`KVSchedule`), active memory footprint
   (`KVSchedule.memUsageAt`), feasibility (`IsFeasibleSchedule`), and hindsight optimal
   end-to-end latency (`optLatency`).
2. **Hindsight Optimal Integer Program (`sec:HO`)**: binary IP formulation (`IsHOIPFeasible`,
   `hoIPObjective`) using `Optimization.IsBinary` and exact correspondence with feasible schedules
   (`IsFeasibleSchedule.to_isHOIPFeasible`, `IsHOIPFeasible.to_schedule`).

## Main declarations

- `Papers.arxiv_2502_07115.KVRequest`, `Papers.arxiv_2502_07115.KVRequest.peakMem`,
  `Papers.arxiv_2502_07115.memVolume`.
- `Papers.arxiv_2502_07115.KVSchedule`, `Papers.arxiv_2502_07115.IsFeasibleSchedule`,
  `Papers.arxiv_2502_07115.optLatency`,
  `Papers.arxiv_2502_07115.exists_isFeasibleSchedule_of_peak_le`.
- `Papers.arxiv_2502_07115.IsHOIPFeasible`, `Papers.arxiv_2502_07115.hoIPObjective`,
  `Papers.arxiv_2502_07115.IsFeasibleSchedule.to_isHOIPFeasible`,
  `Papers.arxiv_2502_07115.IsHOIPFeasible.to_schedule`.

## Source correspondence

Corresponds to `model.tex` and
`HO.tex` (`\label{sec:HO}`, `\eqref{eq:objective}`–`\eqref{eq:integrality}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_07115

open Optimization (IsBinary)

/-! ### Requests, KV-Cache Memory Volume, and Schedules -/

/-- A prompt inference request with arrival time `arrival`, prompt token length `promptSize`, and
response output token length `outputLen`. -/
@[ext]
structure KVRequest where
  /-- Discrete arrival time `a_i`. -/
  arrival : ℕ
  /-- Number of tokens in the prompt `s_i`. -/
  promptSize : ℕ
  /-- Number of generated output tokens `o_i`. -/
  outputLen : ℕ
  deriving DecidableEq, Repr

/-- Peak KV-cache memory occupied by a single request `r`, namely `s_i + o_i`. -/
@[expose] def KVRequest.peakMem (r : KVRequest) : ℕ :=
  r.promptSize + r.outputLen

lemma KVRequest.peakMem_def (r : KVRequest) :
    r.peakMem = r.promptSize + r.outputLen := rfl

@[simp, grind =]
lemma KVRequest.peakMem_apply (r : KVRequest) :
    r.peakMem = r.promptSize + r.outputLen := rfl

/-- Total KV-cache memory-time volume `s * o + o * (o + 1) / 2` consumed over the `o` active steps
of a request with prompt size `s` and output length `o`. -/
@[expose] def memVolume (s o : ℕ) : ℕ :=
  s * o + o * (o + 1) / 2

lemma memVolume_def (s o : ℕ) :
    memVolume s o = s * o + o * (o + 1) / 2 := rfl

@[simp, grind =]
lemma memVolume_zero (s : ℕ) : memVolume s 0 = 0 := by
  simp [memVolume]

/-- Twice `memVolume s o` equals `2 * s * o + o * (o + 1)`. -/
theorem two_mul_memVolume (s o : ℕ) :
    2 * memVolume s o = 2 * s * o + o * (o + 1) := by
  rw [memVolume]
  have hEven : 2 ∣ o * (o + 1) := Nat.even_mul_succ_self o |>.two_dvd
  have hDiv : 2 * (o * (o + 1) / 2) = o * (o + 1) := Nat.mul_div_cancel' hEven
  rw [Nat.mul_add, hDiv]
  ring

/-- Cast of `memVolume s o` to `ℝ`. -/
theorem memVolume_cast (s o : ℕ) :
    (memVolume s o : ℝ) = (s : ℝ) * o + (o : ℝ) * (o + 1) / 2 := by
  have h := congrArg (Nat.cast (R := ℝ)) (two_mul_memVolume s o)
  push_cast at h
  linarith

/-- `memVolume s o` equals the sum of step memory usages `∑ j ∈ Icc 1 o, (s + j)`. -/
theorem memVolume_eq_sum (s o : ℕ) :
    memVolume s o = ∑ j ∈ Finset.Icc 1 o, (s + j) := by
  induction o with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ← ih]
    have h1 := two_mul_memVolume s k
    have h2 := two_mul_memVolume s (k + 1)
    have hEq : 2 * memVolume s (k + 1) = 2 * (memVolume s k + (s + (k + 1))) := by
      linarith [h1, h2]
    omega

/-- Monotonicity of `memVolume s` in the output length `o`. -/
theorem memVolume_mono {s o₁ o₂ : ℕ} (h : o₁ ≤ o₂) :
    memVolume s o₁ ≤ memVolume s o₂ := by
  have h1 := two_mul_memVolume s o₁
  have h2 := two_mul_memVolume s o₂
  have hmul : o₁ * (o₁ + 1) ≤ o₂ * (o₂ + 1) :=
    Nat.mul_le_mul h (Nat.add_le_add_right h 1)
  have hsmul : 2 * s * o₁ ≤ 2 * s * o₂ := Nat.mul_le_mul_left (2 * s) h
  omega

/-- Strict lower bound `2 * memVolume s o > o * (s + o)` for `o ≥ 1`. -/
theorem mul_add_lt_two_mul_memVolume (s : ℕ) {o : ℕ} (ho : 0 < o) :
    o * (s + o) < 2 * memVolume s o := by
  rw [two_mul_memVolume]
  nlinarith

/-- A non-preemptive schedule assigning a start round `start i` to each request `i : ι`. -/
@[ext]
structure KVSchedule (ι : Type*) where
  /-- Round at which request `i` begins processing (`p_i`). -/
  start : ι → ℕ

section ScheduleDefs
variable {ι : Type*}

/-- Completion time `c_i = p_i + o_i` of request `i`. -/
@[expose] def KVSchedule.completion (req : ι → KVRequest) (sched : KVSchedule ι) (i : ι) : ℕ :=
  sched.start i + (req i).outputLen

lemma KVSchedule.completion_def (req : ι → KVRequest) (sched : KVSchedule ι) (i : ι) :
    sched.completion req i = sched.start i + (req i).outputLen := rfl

@[simp, grind =]
lemma KVSchedule.completion_apply (req : ι → KVRequest) (sched : KVSchedule ι) (i : ι) :
    sched.completion req i = sched.start i + (req i).outputLen := rfl

/-- End-to-end latency `c_i - a_i` of request `i`. -/
@[expose] def KVSchedule.latency (req : ι → KVRequest) (sched : KVSchedule ι) (i : ι) : ℕ :=
  sched.completion req i - (req i).arrival

lemma KVSchedule.latency_def (req : ι → KVRequest) (sched : KVSchedule ι) (i : ι) :
    sched.latency req i = sched.completion req i - (req i).arrival := rfl

@[simp, grind =]
lemma KVSchedule.latency_apply (req : ι → KVRequest) (sched : KVSchedule ι) (i : ι) :
    sched.latency req i = sched.completion req i - (req i).arrival := rfl

/-- Total end-to-end latency `TEL(I; sched) = ∑ i, (c_i - a_i)`. -/
@[expose] def KVSchedule.totalLatency [Fintype ι] (req : ι → KVRequest)
    (sched : KVSchedule ι) : ℕ :=
  ∑ i : ι, sched.latency req i

lemma KVSchedule.totalLatency_def [Fintype ι] (req : ι → KVRequest) (sched : KVSchedule ι) :
    sched.totalLatency req = ∑ i : ι, sched.latency req i := rfl

/-- Request `i` is actively occupying KV-cache memory at time step `t` iff `p_i < t ≤ p_i + o_i`. -/
@[expose] def KVSchedule.isActiveAt (req : ι → KVRequest) (sched : KVSchedule ι)
    (i : ι) (t : ℕ) : Prop :=
  sched.start i < t ∧ t ≤ sched.completion req i

lemma KVSchedule.isActiveAt_def (req : ι → KVRequest) (sched : KVSchedule ι) (i : ι) (t : ℕ) :
    sched.isActiveAt req i t = (sched.start i < t ∧ t ≤ sched.completion req i) := rfl

@[simp, grind =]
lemma KVSchedule.isActiveAt_iff (req : ι → KVRequest) (sched : KVSchedule ι) (i : ι) (t : ℕ) :
    sched.isActiveAt req i t ↔ sched.start i < t ∧ t ≤ sched.completion req i := Iff.rfl

/-- Decidability instance for `KVSchedule.isActiveAt`. -/
scoped instance KVSchedule.instDecidableIsActiveAt
    (req : ι → KVRequest) (sched : KVSchedule ι) (i : ι) (t : ℕ) :
    Decidable (sched.isActiveAt req i t) :=
  inferInstanceAs (Decidable (sched.start i < t ∧ t ≤ sched.completion req i))

open scoped Papers.arxiv_2502_07115.KVSchedule

/-- Total KV-cache memory used at time step `t` under schedule `sched`. -/
@[expose] def KVSchedule.memUsageAt [Fintype ι] (req : ι → KVRequest) (sched : KVSchedule ι)
    (t : ℕ) : ℕ :=
  ∑ i : ι with sched.isActiveAt req i t, ((req i).promptSize + (t - sched.start i))

lemma KVSchedule.memUsageAt_def [Fintype ι] (req : ι → KVRequest) (sched : KVSchedule ι)
    (t : ℕ) :
    sched.memUsageAt req t =
      ∑ i : ι with sched.isActiveAt req i t, ((req i).promptSize + (t - sched.start i)) := rfl

/-- Alternative sum-over-all-requests form for `memUsageAt`. -/
theorem KVSchedule.memUsageAt_eq_sum_ite [Fintype ι] (req : ι → KVRequest) (sched : KVSchedule ι)
    (t : ℕ) :
    sched.memUsageAt req t =
      ∑ i : ι,
        if sched.isActiveAt req i t then (req i).promptSize + (t - sched.start i) else 0 := by
  rw [memUsageAt, Finset.sum_filter]

/-- Total memory-time volume consumed by request `i` over `[1, T]` is at most `memVolume`. -/
theorem KVSchedule.sum_active_mem_le_memVolume (req : ι → KVRequest) (sched : KVSchedule ι)
    (i : ι) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T,
      (if sched.isActiveAt req i t then (req i).promptSize + (t - sched.start i) else 0) ≤
      memVolume (req i).promptSize (req i).outputLen := by
  rw [memVolume_eq_sum, ← Finset.sum_filter]
  let S := (Finset.Icc 1 T).filter (fun t ↦ sched.isActiveAt req i t)
  have hinj : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ - sched.start i = t₂ - sched.start i → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ hEq
    simp only [S, Finset.mem_filter, isActiveAt_iff] at ht₁ ht₂
    omega
  have hmap : S.image (fun t ↦ t - sched.start i) ⊆ Finset.Icc 1 (req i).outputLen := by
    intro j hj
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
    simp only [S, Finset.mem_filter, isActiveAt_iff, completion_apply] at ht
    simp only [Finset.mem_Icc]
    omega
  have hsumEq :
      (∑ t ∈ S, ((req i).promptSize + (t - sched.start i))) =
        ∑ j ∈ S.image (fun t ↦ t - sched.start i), ((req i).promptSize + j) := by
    symm
    refine Finset.sum_image (f := fun j ↦ (req i).promptSize + j) ?_
    intro t₁ ht₁ t₂ ht₂ hEq
    exact hinj t₁ ht₁ t₂ ht₂ hEq
  rw [hsumEq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ ↦ Nat.zero_le _)

/-- Exact memory-time volume of request `i` over `[1, T]` when `sched.completion req i ≤ T`. -/
theorem KVSchedule.sum_active_mem_eq_memVolume (req : ι → KVRequest) (sched : KVSchedule ι)
    (i : ι) {T : ℕ} (hT : sched.completion req i ≤ T) :
    ∑ t ∈ Finset.Icc 1 T,
      (if sched.isActiveAt req i t then (req i).promptSize + (t - sched.start i) else 0) =
      memVolume (req i).promptSize (req i).outputLen := by
  rw [memVolume_eq_sum, ← Finset.sum_filter]
  rw [completion_apply] at hT
  refine Finset.sum_nbij' (fun t ↦ t - sched.start i) (fun j ↦ sched.start i + j)
    (fun t ht ↦ ?_) (fun j hj ↦ ?_) (fun t ht ↦ ?_) (fun j hj ↦ ?_) (fun t ht ↦ ?_)
  · simp only [Finset.mem_filter, isActiveAt_iff, completion_apply] at ht
    simp only [Finset.mem_Icc]
    omega
  · simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_filter, Finset.mem_Icc, isActiveAt_iff, completion_apply]
    omega
  · simp only [Finset.mem_filter, isActiveAt_iff] at ht
    omega
  · simp
  · simp

/-- A schedule is feasible for memory limit `M` iff every request starts at or after arrival and
total KV-cache memory usage never exceeds `M`. -/
@[expose] def IsFeasibleSchedule [Fintype ι] (M : ℕ) (req : ι → KVRequest)
    (sched : KVSchedule ι) : Prop :=
  (∀ i : ι, (req i).arrival ≤ sched.start i) ∧ ∀ t : ℕ, sched.memUsageAt req t ≤ M

lemma isFeasibleSchedule_def [Fintype ι] (M : ℕ) (req : ι → KVRequest) (sched : KVSchedule ι) :
    IsFeasibleSchedule M req sched =
      ((∀ i : ι, (req i).arrival ≤ sched.start i) ∧ ∀ t : ℕ, sched.memUsageAt req t ≤ M) := rfl

@[simp, grind =]
lemma isFeasibleSchedule_iff [Fintype ι] (M : ℕ) (req : ι → KVRequest) (sched : KVSchedule ι) :
    IsFeasibleSchedule M req sched ↔
      ((∀ i : ι, (req i).arrival ≤ sched.start i) ∧ ∀ t : ℕ, sched.memUsageAt req t ≤ M) := Iff.rfl

/-- Hindsight optimal latency `OPT(I)`: minimum total end-to-end latency over feasible
schedules. Totalizes to `0` if no feasible schedule exists. -/
noncomputable def optLatency [Fintype ι] (M : ℕ) (req : ι → KVRequest) : ℕ :=
  sInf {L : ℕ | ∃ sched : KVSchedule ι, IsFeasibleSchedule M req sched ∧ sched.totalLatency req = L}

lemma optLatency_def [Fintype ι] (M : ℕ) (req : ι → KVRequest) :
    optLatency M req = sInf {L : ℕ |
      ∃ sched : KVSchedule ι,
        IsFeasibleSchedule M req sched ∧ sched.totalLatency req = L} := by
  unfold optLatency; rfl

/-- `optLatency` lower-bounds the total latency of every feasible schedule. -/
theorem optLatency_le [Fintype ι] {M : ℕ} {req : ι → KVRequest} {sched : KVSchedule ι}
    (hsched : IsFeasibleSchedule M req sched) :
    optLatency M req ≤ sched.totalLatency req := by
  rw [optLatency_def]
  exact Nat.sInf_le ⟨sched, hsched, rfl⟩

/-- Whenever at least one feasible schedule exists, there is a feasible schedule attaining
`optLatency M req`. -/
theorem exists_opt_schedule [Fintype ι] {M : ℕ} {req : ι → KVRequest}
    (hfeas : ∃ sched : KVSchedule ι, IsFeasibleSchedule M req sched) :
    ∃ sched : KVSchedule ι, IsFeasibleSchedule M req sched ∧
      sched.totalLatency req = optLatency M req := by
  classical
  let S : Set ℕ :=
    {L : ℕ | ∃ sched : KVSchedule ι, IsFeasibleSchedule M req sched ∧ sched.totalLatency req = L}
  have hne : S.Nonempty := by
    obtain ⟨sched, hs⟩ := hfeas
    exact ⟨sched.totalLatency req, sched, hs, rfl⟩
  rw [optLatency_def]
  exact Nat.sInf_mem hne

/-- If every single request has peak memory at most `M`, running requests sequentially yields a
feasible schedule. -/
theorem exists_isFeasibleSchedule_of_peak_le [Fintype ι] {M : ℕ} {req : ι → KVRequest}
    (hpeak : ∀ i : ι, (req i).peakMem ≤ M) :
    ∃ sched : KVSchedule ι, IsFeasibleSchedule M req sched := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let base : ℕ := Finset.univ.sup (fun i ↦ (req i).arrival)
  let prefixDur : Fin (Fintype.card ι) → ℕ :=
    fun k ↦ ∑ j : Fin (Fintype.card ι) with j < k, (req (e.symm j)).outputLen
  let sched : KVSchedule ι := ⟨fun i ↦ base + prefixDur (e i)⟩
  refine ⟨sched, fun i ↦ ?_, fun t ↦ ?_⟩
  · have hle : (req i).arrival ≤ base :=
      Finset.le_sup (f := fun i ↦ (req i).arrival) (Finset.mem_univ i)
    change (req i).arrival ≤ base + prefixDur (e i)
    omega
  · rw [KVSchedule.memUsageAt_eq_sum_ite]
    by_cases hActive : ∃ i₀ : ι, sched.isActiveAt req i₀ t
    · obtain ⟨i₀, hi₀⟩ := hActive
      have hUnique : ∀ j : ι, sched.isActiveAt req j t → j = i₀ := by
        intro j hj
        by_contra hne
        have hlt : e j < e i₀ ∨ e i₀ < e j := lt_or_gt_of_ne (fun h ↦ hne (e.injective h))
        have hgap : ∀ a b : Fin (Fintype.card ι), a < b →
            prefixDur a + (req (e.symm a)).outputLen ≤ prefixDur b := by
          intro a b hab
          have hsub : insert a (Finset.univ.filter (fun m ↦ m < a)) ⊆
              Finset.univ.filter (fun m ↦ m < b) := by
            intro m hm
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
            rcases hm with rfl | hm <;> omega
          have hsum := Finset.sum_le_sum_of_subset
            (f := fun m ↦ (req (e.symm m)).outputLen) hsub
          rw [Finset.sum_insert (by simp)] at hsum
          dsimp [prefixDur]
          omega
        rcases hlt with h1 | h2
        · have hg := hgap (e j) (e i₀) h1
          simp only [Equiv.symm_apply_apply] at hg
          simp only [KVSchedule.isActiveAt_iff, KVSchedule.completion_apply, sched] at hj hi₀
          omega
        · have hg := hgap (e i₀) (e j) h2
          simp only [Equiv.symm_apply_apply] at hg
          simp only [KVSchedule.isActiveAt_iff, KVSchedule.completion_apply, sched] at hj hi₀
          omega
      have hsum : (∑ i : ι, if sched.isActiveAt req i t
          then (req i).promptSize + (t - sched.start i) else 0) =
          (req i₀).promptSize + (t - sched.start i₀) := by
        rw [Finset.sum_eq_single i₀]
        · split_ifs; rfl
        · intro j _ hjne
          split_ifs with h
          · exact absurd (hUnique j h) hjne
          · rfl
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
      rw [hsum]
      simp only [KVSchedule.isActiveAt_iff, KVSchedule.completion_apply] at hi₀
      have hp := hpeak i₀
      rw [KVRequest.peakMem_apply] at hp
      omega
    · push Not at hActive
      have hz : (∑ i : ι, if sched.isActiveAt req i t
          then (req i).promptSize + (t - sched.start i) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun i _ ↦ ?_)
        split_ifs with h
        · exact absurd h (hActive i)
        · rfl
      rw [hz]
      exact Nat.zero_le _

end ScheduleDefs

/-! ### Hindsight Optimal Integer Programming Formulation (`sec:HO`) -/

section HindsightIP
open scoped Papers.arxiv_2502_07115.KVSchedule
variable {ι : Type*}

/-- Hindsight Optimal Integer Program objective (`eq:objective`):
`∑ i, (∑ t ∈ Icc a_i Tbar, t * x_{i,t} + o_i - a_i)`. -/
@[expose] noncomputable def hoIPObjective [Fintype ι] (Tbar : ℕ) (req : ι → KVRequest)
    (x : ι → ℕ → ℝ) : ℝ :=
  ∑ i : ι,
    ((∑ t ∈ Finset.Icc (req i).arrival Tbar, (t : ℝ) * x i t) +
      ((req i).outputLen : ℝ) - ((req i).arrival : ℝ))

lemma hoIPObjective_def [Fintype ι] (Tbar : ℕ) (req : ι → KVRequest) (x : ι → ℕ → ℝ) :
    hoIPObjective Tbar req x =
      ∑ i : ι,
        ((∑ t ∈ Finset.Icc (req i).arrival Tbar, (t : ℝ) * x i t) +
          ((req i).outputLen : ℝ) - ((req i).arrival : ℝ)) := rfl

/-- Feasibility predicate for the Hindsight Optimal Integer Program (`eq:start_once`–
`eq:integrality`). Binary variables `x i t ∈ {0, 1}` are represented via `Optimization.IsBinary`.
Variables outside `Icc (req i).arrival Tbar` vanish. -/
@[expose] def IsHOIPFeasible [Fintype ι] (M Tbar : ℕ) (req : ι → KVRequest)
    (x : ι → ℕ → ℝ) : Prop :=
  (∀ i : ι, ∑ t ∈ Finset.Icc (req i).arrival Tbar, x i t = 1) ∧
    (∀ t ∈ Finset.Icc 1 Tbar,
      ∑ i : ι, ∑ k ∈ Finset.Icc (max (req i).arrival (t - (req i).outputLen)) (t - 1),
        (((req i).promptSize + t - k : ℕ) : ℝ) * x i k ≤ (M : ℝ)) ∧
    (∀ i : ι, ∀ t : ℕ, IsBinary (x i t)) ∧
    (∀ i : ι, ∀ t : ℕ, t < (req i).arrival ∨ Tbar < t → x i t = 0)

lemma isHOIPFeasible_def [Fintype ι] (M Tbar : ℕ) (req : ι → KVRequest) (x : ι → ℕ → ℝ) :
    IsHOIPFeasible M Tbar req x =
      ((∀ i : ι, ∑ t ∈ Finset.Icc (req i).arrival Tbar, x i t = 1) ∧
        (∀ t ∈ Finset.Icc 1 Tbar,
          ∑ i : ι, ∑ k ∈ Finset.Icc (max (req i).arrival (t - (req i).outputLen)) (t - 1),
            (((req i).promptSize + t - k : ℕ) : ℝ) * x i k ≤ (M : ℝ)) ∧
        (∀ i : ι, ∀ t : ℕ, IsBinary (x i t)) ∧
        (∀ i : ι, ∀ t : ℕ, t < (req i).arrival ∨ Tbar < t → x i t = 0)) := rfl

@[simp, grind =]
lemma isHOIPFeasible_iff [Fintype ι] (M Tbar : ℕ) (req : ι → KVRequest) (x : ι → ℕ → ℝ) :
    IsHOIPFeasible M Tbar req x ↔
      ((∀ i : ι, ∑ t ∈ Finset.Icc (req i).arrival Tbar, x i t = 1) ∧
        (∀ t ∈ Finset.Icc 1 Tbar,
          ∑ i : ι, ∑ k ∈ Finset.Icc (max (req i).arrival (t - (req i).outputLen)) (t - 1),
            (((req i).promptSize + t - k : ℕ) : ℝ) * x i k ≤ (M : ℝ)) ∧
        (∀ i : ι, ∀ t : ℕ, IsBinary (x i t)) ∧
        (∀ i : ι, ∀ t : ℕ, t < (req i).arrival ∨ Tbar < t → x i t = 0)) := Iff.rfl

/-- Indicator variable `x_{i,t}` induced by a schedule `sched`. -/
@[expose] noncomputable def KVSchedule.toIPVar (sched : KVSchedule ι) (i : ι) (t : ℕ) : ℝ :=
  if sched.start i = t then 1 else 0

lemma KVSchedule.toIPVar_def (sched : KVSchedule ι) (i : ι) (t : ℕ) :
    sched.toIPVar i t = if sched.start i = t then 1 else 0 := rfl

/-- Any feasible schedule completing by `Tbar` produces a feasible solution to the Hindsight
Optimal IP with identical objective value. -/
theorem IsFeasibleSchedule.to_isHOIPFeasible [Fintype ι] {M Tbar : ℕ} {req : ι → KVRequest}
    {sched : KVSchedule ι} (hsched : IsFeasibleSchedule M req sched)
    (hbound : ∀ i : ι, sched.start i ≤ Tbar) :
    IsHOIPFeasible M Tbar req sched.toIPVar ∧
      hoIPObjective Tbar req sched.toIPVar = (sched.totalLatency req : ℝ) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    have hmem : sched.start i ∈ Finset.Icc (req i).arrival Tbar :=
      Finset.mem_Icc.mpr ⟨hsched.1 i, hbound i⟩
    rw [Finset.sum_eq_single (sched.start i)]
    · simp [KVSchedule.toIPVar]
    · intro t _ ht
      simp [KVSchedule.toIPVar, Ne.symm ht]
    · intro h
      exact absurd hmem h
  · intro t ht
    rw [Finset.mem_Icc] at ht
    have hmem := hsched.2 t
    rw [KVSchedule.memUsageAt_eq_sum_ite] at hmem
    have hcast : (∑ i : ι, if sched.isActiveAt req i t
        then (((req i).promptSize + (t - sched.start i) : ℕ) : ℝ) else 0) ≤ (M : ℝ) := by
      exact_mod_cast hmem
    refine le_trans (le_of_eq ?_) hcast
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    by_cases hAct : sched.isActiveAt req i t
    · split_ifs
      simp only [KVSchedule.isActiveAt_iff, KVSchedule.completion_apply] at hAct
      have hkm : sched.start i ∈
          Finset.Icc (max (req i).arrival (t - (req i).outputLen)) (t - 1) := by
        rw [Finset.mem_Icc]
        have ha := hsched.1 i
        omega
      rw [Finset.sum_eq_single (sched.start i)]
      · simp only [KVSchedule.toIPVar, ↓reduceIte, mul_one]
        have hle : sched.start i ≤ (req i).promptSize + t := by omega
        congr 1
        omega
      · intro k _ hkne
        simp [KVSchedule.toIPVar, Ne.symm hkne]
      · intro h
        exact absurd hkm h
    · split_ifs
      refine Finset.sum_eq_zero (fun k hk ↦ ?_)
      rw [Finset.mem_Icc] at hk
      have hk_ne : sched.start i ≠ k := by
        intro hEq
        apply hAct
        rw [KVSchedule.isActiveAt_iff, KVSchedule.completion_apply, hEq]
        omega
      simp [KVSchedule.toIPVar, hk_ne]
  · intro i t
    by_cases h : sched.start i = t
    · right; simp [KVSchedule.toIPVar, h]
    · left; simp [KVSchedule.toIPVar, h]
  · intro i t ht
    have hne : sched.start i ≠ t := by
      have ha := hsched.1 i
      have hb := hbound i
      omega
    simp [KVSchedule.toIPVar, hne]
  · rw [hoIPObjective, KVSchedule.totalLatency]
    push_cast
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    have hmem : sched.start i ∈ Finset.Icc (req i).arrival Tbar :=
      Finset.mem_Icc.mpr ⟨hsched.1 i, hbound i⟩
    have hinner : (∑ t ∈ Finset.Icc (req i).arrival Tbar, (t : ℝ) * sched.toIPVar i t) =
        (sched.start i : ℝ) := by
      rw [Finset.sum_eq_single (sched.start i)]
      · simp [KVSchedule.toIPVar]
      · intro t _ ht
        simp [KVSchedule.toIPVar, Ne.symm ht]
      · intro h
        exact absurd hmem h
    rw [hinner]
    have ha : (req i).arrival ≤ sched.start i + (req i).outputLen := by
      have := hsched.1 i
      omega
    rw [KVSchedule.latency_apply, KVSchedule.completion_apply, Nat.cast_sub ha, Nat.cast_add]

/-- From any IP-feasible vector `x` (over horizon `Tbar` covering all active times), extract an
equivalent `KVSchedule` with matching total latency. -/
theorem IsHOIPFeasible.to_schedule [Fintype ι] {M Tbar : ℕ} {req : ι → KVRequest}
    {x : ι → ℕ → ℝ} (hx : IsHOIPFeasible M Tbar req x)
    (hhorizon : ∀ i t, x i t = 1 → t + (req i).outputLen ≤ Tbar) :
    ∃ sched : KVSchedule ι,
      IsFeasibleSchedule M req sched ∧ hoIPObjective Tbar req x = (sched.totalLatency req : ℝ) := by
  classical
  have huniq : ∀ i : ι, ∃! t, t ∈ Finset.Icc (req i).arrival Tbar ∧ x i t = 1 := by
    intro i
    have hsum := hx.1 i
    have hbin : ∀ t ∈ Finset.Icc (req i).arrival Tbar, x i t = 0 ∨ x i t = 1 :=
      fun t _ ↦ hx.2.2.1 i t
    by_contra hno
    have hex : ∃ t ∈ Finset.Icc (req i).arrival Tbar, x i t = 1 := by
      by_contra hnone
      push Not at hnone
      have hzero : ∀ t ∈ Finset.Icc (req i).arrival Tbar, x i t = 0 := fun t ht ↦
        (hbin t ht).resolve_right (hnone t ht)
      rw [Finset.sum_eq_zero hzero] at hsum
      norm_num at hsum
    obtain ⟨t₁, ht₁, hx₁⟩ := hex
    refine hno ⟨t₁, ⟨ht₁, hx₁⟩, fun t₂ ⟨ht₂, hx₂⟩ ↦ ?_⟩
    by_contra hne
    have hge : 2 ≤ ∑ t ∈ Finset.Icc (req i).arrival Tbar, x i t := by
      have hpair : ({t₁, t₂} : Finset ℕ) ⊆ Finset.Icc (req i).arrival Tbar := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hnonneg : ∀ t ∈ Finset.Icc (req i).arrival Tbar, 0 ≤ x i t := fun t ht ↦ by
        rcases hbin t ht with h0 | h1 <;> linarith
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun t ht _ ↦ hnonneg t ht)
      rw [Finset.sum_pair (Ne.symm hne), hx₁, hx₂] at hsub
      linarith
    linarith
  let startFn : ι → ℕ := fun i ↦ Classical.choose (huniq i)
  have hspec : ∀ i : ι, (startFn i ∈ Finset.Icc (req i).arrival Tbar ∧ x i (startFn i) = 1) ∧
      ∀ t, t ∈ Finset.Icc (req i).arrival Tbar ∧ x i t = 1 → t = startFn i :=
    fun i ↦ Classical.choose_spec (huniq i)
  have hx_eq : ∀ i t, x i t = if t = startFn i then 1 else 0 := by
    intro i t
    split_ifs with ht
    · rw [ht, (hspec i).1.2]
    · rcases hx.2.2.1 i t with h0 | h1
      · exact h0
      · exfalso
        by_cases hmem : t ∈ Finset.Icc (req i).arrival Tbar
        · exact ht ((hspec i).2 t ⟨hmem, h1⟩)
        · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hmem
          have h0 := hx.2.2.2 i t hmem
          linarith
  let sched : KVSchedule ι := ⟨startFn⟩
  refine ⟨sched, ⟨fun i ↦ (Finset.mem_Icc.mp (hspec i).1.1).1, fun t ↦ ?_⟩, ?_⟩
  · by_cases ht0 : t = 0
    · subst ht0
      rw [KVSchedule.memUsageAt_eq_sum_ite]
      have hz : (∑ i : ι, if sched.isActiveAt req i 0
          then (req i).promptSize + (0 - sched.start i) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun i _ ↦ ?_)
        split_ifs with h
        · simp [KVSchedule.isActiveAt_iff] at h
        · rfl
      rw [hz]
      exact Nat.zero_le _
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      by_cases htT : t ≤ Tbar
      · have hmem := hx.2.1 t (Finset.mem_Icc.mpr ⟨ht1, htT⟩)
        rw [KVSchedule.memUsageAt_eq_sum_ite]
        have hEq : (∑ i : ι, if sched.isActiveAt req i t
            then (((req i).promptSize + (t - sched.start i) : ℕ) : ℝ) else 0) =
            ∑ i : ι, ∑ k ∈ Finset.Icc (max (req i).arrival (t - (req i).outputLen)) (t - 1),
              (((req i).promptSize + t - k : ℕ) : ℝ) * x i k := by
          refine Finset.sum_congr rfl (fun i _ ↦ ?_)
          by_cases hAct : sched.isActiveAt req i t
          · split_ifs
            simp only [KVSchedule.isActiveAt_iff, KVSchedule.completion_apply] at hAct
            have hst_eq : sched.start i = startFn i := rfl
            have hkm : startFn i ∈
                Finset.Icc (max (req i).arrival (t - (req i).outputLen)) (t - 1) := by
              rw [Finset.mem_Icc]
              have ha := (Finset.mem_Icc.mp (hspec i).1.1).1
              rw [hst_eq] at hAct
              omega
            symm
            rw [Finset.sum_eq_single (startFn i)]
            · rw [hx_eq i (startFn i)]
              simp only [↓reduceIte, mul_one]
              rw [hst_eq]
              have hle : startFn i ≤ (req i).promptSize + t := by omega
              congr 1
              omega
            · intro k _ hkne
              rw [hx_eq i k]
              split_ifs with hk
              · exact absurd hk hkne
              · exact mul_zero _
            · intro h
              exact absurd hkm h
          · split_ifs
            symm
            refine Finset.sum_eq_zero (fun k hk ↦ ?_)
            rw [Finset.mem_Icc] at hk
            have hne : k ≠ startFn i := by
              intro hEq
              apply hAct
              rw [KVSchedule.isActiveAt_iff, KVSchedule.completion_apply]
              change startFn i < t ∧ t ≤ startFn i + (req i).outputLen
              rw [← hEq]
              omega
            rw [hx_eq i k]
            split_ifs with hk
            · exact absurd hk hne
            · exact mul_zero _
        have hleR : (∑ i : ι, if sched.isActiveAt req i t
            then (((req i).promptSize + (t - sched.start i) : ℕ) : ℝ) else 0) ≤ (M : ℝ) := by
          rw [hEq]; exact hmem
        exact_mod_cast hleR
      · rw [KVSchedule.memUsageAt_eq_sum_ite]
        have hz : (∑ i : ι, if sched.isActiveAt req i t
            then (req i).promptSize + (t - sched.start i) else 0) = 0 := by
          refine Finset.sum_eq_zero (fun i _ ↦ ?_)
          split_ifs with hAct
          · exfalso
            simp only [KVSchedule.isActiveAt_iff, KVSchedule.completion_apply] at hAct
            have hfin := hhorizon i (startFn i) (hspec i).1.2
            change startFn i < t ∧ t ≤ startFn i + (req i).outputLen at hAct
            omega
          · rfl
        rw [hz]
        exact Nat.zero_le _
  · rw [hoIPObjective, KVSchedule.totalLatency]
    push_cast
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    have hinner : (∑ t ∈ Finset.Icc (req i).arrival Tbar, (t : ℝ) * x i t) =
        (startFn i : ℝ) := by
      rw [Finset.sum_eq_single (startFn i)]
      · rw [hx_eq i (startFn i)]
        simp only [↓reduceIte, mul_one]
      · intro t _ hne
        rw [hx_eq i t]
        split_ifs with ht
        · exact absurd ht hne
        · exact mul_zero _
      · intro h
        exact absurd (hspec i).1.1 h
    rw [hinner]
    have ha : (req i).arrival ≤ startFn i + (req i).outputLen := by
      have ha' := (Finset.mem_Icc.mp (hspec i).1.1).1
      omega
    change (startFn i : ℝ) + ((req i).outputLen : ℝ) - ((req i).arrival : ℝ) =
      ((startFn i + (req i).outputLen - (req i).arrival : ℕ) : ℝ)
    rw [Nat.cast_sub ha, Nat.cast_add]

end HindsightIP

end Papers.arxiv_2502_07115
