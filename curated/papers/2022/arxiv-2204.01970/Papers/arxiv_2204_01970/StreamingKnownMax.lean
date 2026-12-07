module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Fu, Yumei Huo, Hairong Zhao, "Streaming
   Algorithms for Multitasking Scheduling with Shared Processing", arXiv:2204.01970,
   https://arxiv.org/abs/2204.01970. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01970.BucketStream
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.MultiPass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streaming Algorithms with Exact or Estimated $p_{\max}$ (Sections 2.2–2.3)

Formalizes Algorithm 2, its two-pass schedule-construction extension, and the Section 2.3 estimate
variant using `Cslib.Streaming.Algorithm` and `Cslib.Streaming.MultiPass` from `CslibFrontier`:

* **Theorem 4** (`theorem_streaming_alg_pmax`, `main.tex:403-413`):
  One-pass streaming algorithm given exact $p_{\max}$, with $O(1)$ per-job time (`≤ 6` ticks),
  $O(\tilde{n} + \frac{m^2}{\epsilon e_0 m_1} \log \frac{2m}{\epsilon e_0})$ space at every prefix,
  and $O(\tilde{n} + t_1)$ post-processing time outputting a $(1+\epsilon)$-approximate makespan.
* **Theorem 5** (`theorem_two_pass_streaming_pmax`, `main.tex:439-451`):
  Two-pass streaming algorithm given exact $p_{\max}$ with $O(1)$ per-job time in both passes
  (`≤ 6` ticks in Pass 1, `≤ 4` ticks in Pass 2), the same working space bound, and
  $O(\tilde{n} + t_1)$ post-processing time returning a valid $(1+\epsilon)$-approximate schedule.
* **Corollary 6** (`corollary_streaming_alg_pmax_estimate`, `main.tex:460-463`):
  One-pass and two-pass streaming algorithms given an estimate $p_{\max} \le p_{\max}^E \le
  \alpha p_{\max}$, with explicit space bound
  $O(\tilde{n} + \frac{m^2}{\epsilon e_0 m_1}(\log \frac{2m}{\epsilon e_0} + \log(2\alpha)))$
  (matching $O(\tilde{n} + \frac{m^2}{\epsilon e_0 m_1} \log \frac{2m}{\epsilon e_0})$ for
  constant $\alpha$).

## Main definitions

* `TwoPassState`, `twoPassWorkingSpace`, `twoPassUpdateT`, `mkBucketTwoPass`.
* `alg2OnePass`, `alg2TwoPass`, `alg2TwoPassSchedule`.
* `alg2EstOnePass`, `alg2EstTwoPass`, `alg2EstTwoPassSchedule`.

## Main results

* `theorem_streaming_alg_pmax` (Theorem 4).
* `theorem_two_pass_streaming_pmax` (Theorem 5).
* `corollary_streaming_alg_pmax_estimate` and `corollary_streaming_alg_pmax_estimate_const_alpha`
  (Corollary 6).
-/

public section

namespace Papers.arxiv_2204_01970

open Finset
open Cslib.Algorithms.Lean
open Cslib.Streaming

/-! ### Two-pass streaming wrapper on `Cslib.Streaming.MultiPass` -/

/-- State of the two-pass streaming algorithms (`pass1` runs Pass 1 buckets; `pass2` runs Pass 2
online small-job scheduling and streams machine assignments to a write-only output list). -/
inductive TwoPassState (m : ℕ) where
  /-- Pass-1 bucket accumulator state. -/
  | pass1 (st : BucketStreamState) : TwoPassState m
  /-- Pass-2 working `SmallSchedState`, current job index, and write-only emitted output. -/
  | pass2 (sched : SmallSchedState m) (idx : ℕ) (emittedRev : List (Fin m)) : TwoPassState m

/-- Working memory (in words) of a `TwoPassState` (excluding the write-only emitted output). -/
def twoPassWorkingSpace {m : ℕ} (cfg : MachineConfig m) : TwoPassState m → ℕ
  | .pass1 st => bucketStreamWorkingSpace cfg st
  | .pass2 sched _ _ => cfg.totalIntervals + m + smallSchedSpaceWords sched + 1

/-- Timed single-item update step for `TwoPassState` across Pass 1 (`≤ 6` ticks) and Pass 2
(`≤ 4` ticks). -/
noncomputable def twoPassUpdateT {m : ℕ} (cfg : MachineConfig m) (N₀ : ℕ) (baseQ : ℤ)
    (st : TwoPassState m) (pj : ℝ) : TimeM ℕ (TwoPassState m) :=
  match st with
  | .pass1 s => do
    let s' ← bucketStreamStepT N₀ baseQ s pj
    ⟨.pass1 s', 0⟩
  | .pass2 sched idx out =>
    if m = 1 then
      ⟨.pass2 sched (idx + 1) (⟨0, cfg.m_pos⟩ :: out), 1⟩
    else do
      let step ← smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le sched idx pj
      ⟨.pass2 step.2 (idx + 1) (step.1 :: out), 0⟩

/-- Every single-item update in BOTH Pass 1 and Pass 2 takes at most `6` ticks (`O(1)` time). -/
theorem twoPassUpdateT_time_le {m : ℕ} (cfg : MachineConfig m) (N₀ : ℕ) (baseQ : ℤ)
    (st : TwoPassState m) (pj : ℝ) :
    (twoPassUpdateT cfg N₀ baseQ st pj).time ≤ 6 := by
  cases st with
  | pass1 s =>
    simp only [twoPassUpdateT, TimeM.time_bind]
    have h := bucketStreamStepT_time_le N₀ baseQ s pj
    omega
  | pass2 sched idx out =>
    simp only [twoPassUpdateT]
    by_cases hm1 : m = 1
    · rw [ite_eq_left hm1]; simp
    · rw [ite_eq_right hm1]
      simp only [TimeM.time_bind]
      have h := smallSchedStepT_time_le cfg.m₁ cfg.m₁_pos cfg.m₁_le sched idx pj
      omega

private theorem foldl_pass2_eq_runSmallSched {m : ℕ} (cfg : MachineConfig m) (hm1 : m ≠ 1)
    (N₀ : ℕ) (baseQ : ℤ) (sched : SmallSchedState m) (idx : ℕ) (out : List (Fin m))
    (jobs : List ℝ) :
    let res := jobs.foldl (fun s pj => (twoPassUpdateT cfg N₀ baseQ s pj).ret)
      (.pass2 sched idx out)
    ∃ sched' idx',
      res = .pass2 sched' idx'
        ((runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le sched idx jobs).ret.1.reverse ++ out) := by
  induction jobs generalizing sched idx out with
  | nil =>
    rw [runSmallSchedAuxT_nil]
    exact ⟨sched, idx, by simp⟩
  | cons pj rest ih =>
    rw [List.foldl_cons, runSmallSchedAuxT_cons]
    have hstep : (twoPassUpdateT cfg N₀ baseQ (.pass2 sched idx out) pj).ret =
        .pass2 (smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le sched idx pj).ret.2 (idx + 1)
          ((smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le sched idx pj).ret.1 :: out) := by
      simp [twoPassUpdateT, hm1]
    rw [hstep]
    obtain ⟨sched', idx', hrec⟩ :=
      ih (smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le sched idx pj).ret.2 (idx + 1)
        ((smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le sched idx pj).ret.1 :: out)
    refine ⟨sched', idx', ?_⟩
    rw [hrec]
    simp only [TimeM.ret_bind, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem foldl_pass2_m1 {m : ℕ} (cfg : MachineConfig m) (hm1 : m = 1)
    (N₀ : ℕ) (baseQ : ℤ) (sched : SmallSchedState m) (idx : ℕ) (out : List (Fin m))
    (jobs : List ℝ) :
    ∃ idx',
      jobs.foldl (fun s pj => (twoPassUpdateT cfg N₀ baseQ s pj).ret) (.pass2 sched idx out) =
        .pass2 sched idx' (List.replicate jobs.length ⟨0, cfg.m_pos⟩ ++ out) := by
  induction jobs generalizing idx out with
  | nil => exact ⟨idx, by simp⟩
  | cons pj rest ih =>
    rw [List.foldl_cons]
    have hstep : (twoPassUpdateT cfg N₀ baseQ (.pass2 sched idx out) pj).ret =
        .pass2 sched (idx + 1) (⟨0, cfg.m_pos⟩ :: out) := by
      simp [twoPassUpdateT, hm1]
    rw [hstep]
    obtain ⟨idx', h'⟩ := ih (idx + 1) (⟨0, cfg.m_pos⟩ :: out)
    refine ⟨idx', ?_⟩
    rw [h']
    have hrep : List.replicate rest.length ⟨0, cfg.m_pos⟩ ++ ⟨0, cfg.m_pos⟩ :: out =
        List.replicate (pj :: rest).length ⟨0, cfg.m_pos⟩ ++ out := by
      rw [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [hrep]

private theorem foldl_pass2_space_le {m : ℕ} (cfg : MachineConfig m)
    (N₀ : ℕ) (baseQ : ℤ) (sched : SmallSchedState m) (idx : ℕ) (out : List (Fin m))
    (pref : List ℝ) :
    twoPassWorkingSpace cfg
      (pref.foldl (fun s pj => (twoPassUpdateT cfg N₀ baseQ s pj).ret)
        (.pass2 sched idx out)) ≤
      cfg.totalIntervals + m + smallSchedSpaceWords sched + 1 := by
  induction pref generalizing sched idx out with
  | nil => simp [twoPassWorkingSpace]
  | cons pj rest ih =>
    rw [List.foldl_cons]
    by_cases hm1 : m = 1
    · have hstep : (twoPassUpdateT cfg N₀ baseQ (.pass2 sched idx out) pj).ret =
          .pass2 sched (idx + 1) (⟨0, cfg.m_pos⟩ :: out) := by
        simp [twoPassUpdateT, hm1]
      rw [hstep]
      exact ih sched (idx + 1) (⟨0, cfg.m_pos⟩ :: out)
    · have hstep : (twoPassUpdateT cfg N₀ baseQ (.pass2 sched idx out) pj).ret =
          .pass2 (smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le sched idx pj).ret.2 (idx + 1)
            ((smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le sched idx pj).ret.1 :: out) := by
        simp [twoPassUpdateT, hm1]
      rw [hstep]
      have h1 := smallSchedStepT_space_le cfg.m₁ cfg.m₁_pos cfg.m₁_le sched idx pj
      have h2 := ih (smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le sched idx pj).ret.2
        (idx + 1) ((smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le sched idx pj).ret.1 :: out)
      omega

/-- Build a `Cslib.Streaming.MultiPass` two-pass streaming algorithm for given `(baseQ, numBuckets,
useSeenMax)`. -/
noncomputable def mkBucketTwoPass {m : ℕ} (cfg : MachineConfig m) (ε : ℝ)
    (baseQ : ℤ) (numBuckets : ℕ) (useSeenMax : Bool) :
    Cslib.Streaming.MultiPass (TwoPassState m) ℝ (List (Fin m)) where
  init := .pass1 (initBucketStreamState numBuckets)
  update st pj := (twoPassUpdateT cfg (nZero m cfg.m₁ cfg.e₀ ε) baseQ st pj).ret
  endPass st :=
    match st with
    | .pass1 s => .pass2 (bucketPostProcessT cfg ε baseQ useSeenMax s).ret.2 0 []
    | .pass2 sched idx out => .pass2 sched idx out
  output st :=
    match st with
    | .pass1 _ => []
    | .pass2 _ _ out => out.reverse

private theorem mkBucketTwoPass_run_eq {m : ℕ} (cfg : MachineConfig m) (ε : ℝ)
    (baseQ : ℤ) (numBuckets : ℕ) (useSeenMax : Bool) (jobs : List ℝ) :
    let N₀ := nZero m cfg.m₁ cfg.e₀ ε
    let st1 := jobs.foldl (fun s pj => (bucketStreamStepT N₀ baseQ s pj).ret)
      (initBucketStreamState numBuckets)
    let st0 := (bucketPostProcessT cfg ε baseQ useSeenMax st1).ret.2
    (mkBucketTwoPass cfg ε baseQ numBuckets useSeenMax).run 2 jobs =
      if m = 1 then List.replicate jobs.length ⟨0, cfg.m_pos⟩
      else (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le st0 0 jobs).ret.1 := by
  intro N₀ st1 st0
  have hpass1 : ∀ (l : List ℝ) (s : BucketStreamState),
      (mkBucketTwoPass cfg ε baseQ numBuckets useSeenMax).stateFrom (.pass1 s) l =
        .pass1 (l.foldl (fun u pj => (bucketStreamStepT N₀ baseQ u pj).ret) s) := by
    intro l s
    induction l generalizing s with
    | nil => rfl
    | cons a tl ih =>
      simp only [Algorithm.stateFrom_cons, mkBucketTwoPass, twoPassUpdateT, TimeM.ret_bind,
        List.foldl_cons]
      exact ih _
  have hp1 : (mkBucketTwoPass cfg ε baseQ numBuckets useSeenMax).passes jobs 1 =
      .pass2 st0 0 [] := by
    simp only [MultiPass.passes, Function.iterate_one, MultiPass.pass]
    change (mkBucketTwoPass cfg ε baseQ numBuckets useSeenMax).endPass
      ((mkBucketTwoPass cfg ε baseQ numBuckets useSeenMax).stateFrom
        (.pass1 (initBucketStreamState numBuckets)) jobs) = _
    rw [hpass1]
    rfl
  rw [MultiPass.run, MultiPass.passes_succ, hp1, MultiPass.pass]
  by_cases hm1 : m = 1
  · rw [ite_eq_left hm1]
    obtain ⟨idx', h2⟩ := foldl_pass2_m1 cfg hm1 N₀ baseQ st0 0 [] jobs
    change (mkBucketTwoPass cfg ε baseQ numBuckets useSeenMax).output
      ((mkBucketTwoPass cfg ε baseQ numBuckets useSeenMax).endPass
        (jobs.foldl (fun s pj => (twoPassUpdateT cfg N₀ baseQ s pj).ret) (.pass2 st0 0 []))) = _
    rw [h2]
    simp [mkBucketTwoPass]
  · rw [ite_eq_right hm1]
    obtain ⟨sched', idx', h2⟩ := foldl_pass2_eq_runSmallSched cfg hm1 N₀ baseQ st0 0 [] jobs
    change (mkBucketTwoPass cfg ε baseQ numBuckets useSeenMax).output
      ((mkBucketTwoPass cfg ε baseQ numBuckets useSeenMax).endPass
        (jobs.foldl (fun s pj => (twoPassUpdateT cfg N₀ baseQ s pj).ret) (.pass2 st0 0 []))) = _
    rw [h2]
    simp [mkBucketTwoPass]

/-! ### Algorithm 2 (Section 2.2) — Theorems 4 and 5 (`main.tex:403-451`) -/

/-- **Algorithm 2** (`main.tex:356-400`) as a one-pass `Cslib.Streaming.Algorithm` when exact
`pMax` is given as input. -/
noncomputable def alg2OnePass {m : ℕ} (cfg : MachineConfig m) (ε pMax : ℝ) :
    Cslib.Streaming.Algorithm BucketStreamState ℝ ℝ where
  init := initBucketStreamState (if m = 1 then 0 else gammaZero m cfg.m₁ cfg.e₀ ε + 1)
  update st pj :=
    (bucketStreamStepT (nZero m cfg.m₁ cfg.e₀ ε) (qZero m cfg.m₁ cfg.e₀ ε pMax) st pj).ret
  output st :=
    (bucketPostProcessT cfg ε (qZero m cfg.m₁ cfg.e₀ ε pMax) false st).ret.1

/-- Two-pass streaming algorithm when exact `pMax` is given (`main.tex:431-451`), packaged as a
`Cslib.Streaming.MultiPass` algorithm. -/
noncomputable def alg2TwoPass {m : ℕ} (cfg : MachineConfig m) (ε pMax : ℝ) :
    Cslib.Streaming.MultiPass (TwoPassState m) ℝ (List (Fin m)) :=
  mkBucketTwoPass cfg ε (qZero m cfg.m₁ cfg.e₀ ε pMax)
    (if m = 1 then 0 else gammaZero m cfg.m₁ cfg.e₀ ε + 1) false

/-- Valid schedule constructed from the two-pass streaming output of `alg2TwoPass`. -/
noncomputable def alg2TwoPassSchedule {m n : ℕ} (cfg : MachineConfig m)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (ε pMax : ℝ) : ValidSchedule cfg p :=
  contiguousSchedule cfg (fun j => le_of_lt (hp j))
    (fun j => ((alg2TwoPass cfg ε pMax).run 2 (List.ofFn p))[j.val]'(by
      rw [alg2TwoPass, mkBucketTwoPass_run_eq]
      split_ifs <;> simp [runSmallSchedAuxT_length]))

/-- **Theorem 4** (`main.tex:403-413`):
Given $\epsilon \in (0, 1)$ and exact $p_{\max} = \max_j p_j$, Algorithm 2 (`alg2OnePass`) is a
one-pass streaming algorithm for $P_m \mid \text{stream, share}, e_{i,k} \ge e_0 \text{ for }
i \le m_1 \mid C_{\max}$ that:
1. processes each job in universal $O(1)$ time (`≤ 6` ticks),
2. uses $O(\tilde{n} + \frac{m^2}{\epsilon e_0 m_1} \log \frac{2m}{\epsilon e_0})$ space at
   every prefix of the stream,
3. uses $O(\tilde{n} + t_1(m, m_1, \tilde{n}, \epsilon, e_0))$ post-processing time, and
4. outputs a $(1 + \epsilon)$-approximation of $C_{\max}^*$. -/
theorem theorem_streaming_alg_pmax {m n : ℕ} [NeZero n] (cfg : MachineConfig m)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) {ε pMax : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hpMax : pMax = univ.sup' univ_nonempty p) :
    let A := alg2OnePass cfg ε pMax
    let jobs := List.ofFn p
    let N₀ := nZero m cfg.m₁ cfg.e₀ ε
    let q₀ := qZero m cfg.m₁ cfg.e₀ ε pMax
    optMakespan cfg p ≤ A.run jobs ∧
    A.run jobs ≤ (1 + ε) * optMakespan cfg p ∧
    (∀ (st : BucketStreamState) (pj : ℝ), (bucketStreamStepT N₀ q₀ st pj).time ≤ 6) ∧
    (∀ pref : List ℝ,
      (bucketStreamWorkingSpace cfg (A.state pref) : ℝ) ≤
        (cfg.totalIntervals : ℝ) +
          100 * ((m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
            Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀)))) ∧
    ((bucketPostProcessT cfg ε q₀ false (A.state jobs)).time : ℝ) ≤
      24 * ((cfg.totalIntervals : ℝ) +
        t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ + 1) := by
  intro A jobs N₀ q₀
  have hpp := bucketPostProcessT_correct cfg p hp hε hε1 (baseQ := q₀)
    (numBuckets := if m = 1 then 0 else gammaZero m cfg.m₁ cfg.e₀ ε + 1) false
    ⟨(fun _ => by simp [q₀, hpMax]), (fun h => nomatch h), (fun _ hm1 => by simp [hm1])⟩
  rcases hpp with ⟨hlb, hub, _, _, _, htime⟩
  refine ⟨hlb, hub, fun st pj => bucketStreamStepT_time_le N₀ q₀ st pj, fun pref => ?_, htime⟩
  have hsp := bucketStreamWorkingSpace_le cfg N₀
    (if m = 1 then 0 else gammaZero m cfg.m₁ cfg.e₀ ε + 1) q₀ pref
  have hnum_le : (if m = 1 then 0 else gammaZero m cfg.m₁ cfg.e₀ ε + 1) ≤
      gammaZero m cfg.m₁ cfg.e₀ ε + 1 + 0 := by split_ifs <;> omega
  have hsp' : bucketStreamWorkingSpace cfg (A.state pref) ≤
      cfg.totalIntervals + 3 * m + 4 +
        (gammaZero m cfg.m₁ cfg.e₀ ε + 1 + 0) * (3 + 2 * N₀) := by
    have hst_eq : A.state pref =
        pref.foldl (fun st pj => (bucketStreamStepT N₀ q₀ st pj).ret)
          (initBucketStreamState (if m = 1 then 0 else gammaZero m cfg.m₁ cfg.e₀ ε + 1)) := rfl
    rw [hst_eq]
    have hmul := Nat.mul_le_mul_right (3 + 2 * N₀) hnum_le
    omega
  have hspR : (bucketStreamWorkingSpace cfg (A.state pref) : ℝ) ≤
      ((cfg.totalIntervals + 3 * m + 4 +
        (gammaZero m cfg.m₁ cfg.e₀ ε + 1 + 0) * (3 + 2 * N₀) : ℕ) : ℝ) := by exact_mod_cast hsp'
  have hbound := space_words_bound_with_shift cfg hε hε1 0
  simp only [Nat.cast_zero, add_zero] at hbound
  exact hspR.trans hbound

/-- **Theorem 5** (`main.tex:439-451`):
Given $\epsilon \in (0, 1)$ and exact $p_{\max} = \max_j p_j$, `alg2TwoPass` is a two-pass
streaming algorithm for $P_m \mid \text{stream, share}, e_{i,k} \ge e_0 \text{ for } i \le m_1
\mid C_{\max}$ that:
1. processes each job in $O(1)$ time in both Pass 1 and Pass 2 (`≤ 6` ticks),
2. uses $O(\tilde{n} + \frac{m^2}{\epsilon e_0 m_1} \log \frac{2m}{\epsilon e_0})$ working space
   at every prefix of both passes,
3. uses $O(\tilde{n} + t_1(m, m_1, \tilde{n}, \epsilon, e_0))$ inter-pass post-processing time, and
4. returns a valid $(1 + \epsilon)$-approximation schedule `alg2TwoPassSchedule`. -/
theorem theorem_two_pass_streaming_pmax {m n : ℕ} [NeZero n] (cfg : MachineConfig m)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) {ε pMax : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hpMax : pMax = univ.sup' univ_nonempty p) :
    let M := alg2TwoPass cfg ε pMax
    let jobs := List.ofFn p
    let N₀ := nZero m cfg.m₁ cfg.e₀ ε
    let q₀ := qZero m cfg.m₁ cfg.e₀ ε pMax
    let S := alg2TwoPassSchedule cfg p hp ε pMax
    optMakespan cfg p ≤ S.makespan ∧
    S.makespan ≤ (1 + ε) * optMakespan cfg p ∧
    (∀ (st : TwoPassState m) (pj : ℝ), (twoPassUpdateT cfg N₀ q₀ st pj).time ≤ 6) ∧
    (∀ (k : ℕ), k < 2 → ∀ pref : List ℝ,
      (twoPassWorkingSpace cfg (M.stateFrom (M.passes jobs k) pref) : ℝ) ≤
        (cfg.totalIntervals : ℝ) +
          100 * ((m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
            Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀)))) ∧
    ((bucketPostProcessT cfg ε q₀ false
        (jobs.foldl (fun s pj => (bucketStreamStepT N₀ q₀ s pj).ret)
          (initBucketStreamState (if m = 1 then 0 else gammaZero m cfg.m₁ cfg.e₀ ε + 1)))).time :
        ℝ) ≤
      24 * ((cfg.totalIntervals : ℝ) +
        t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ + 1) := by
  intro M jobs N₀ q₀ S
  set numB := if m = 1 then 0 else gammaZero m cfg.m₁ cfg.e₀ ε + 1
  have hpp := bucketPostProcessT_correct cfg p hp hε hε1 (baseQ := q₀) (numBuckets := numB) false
    ⟨(fun _ => by simp [q₀, hpMax]), (fun h => nomatch h), (fun _ hm1 => by simp [numB, hm1])⟩
  rcases hpp with ⟨_, _, hmk_lb, hmk_ub, hst0_sp, htime⟩
  have hmk_eq : S.makespan = assignmentMakespan cfg p
      (if m = 1 then fun _ => ⟨0, cfg.m_pos⟩
       else fun j => (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le
         (bucketPostProcessT cfg ε q₀ false
           (jobs.foldl (fun s pj => (bucketStreamStepT N₀ q₀ s pj).ret)
             (initBucketStreamState numB))).ret.2 0 jobs).ret.1[j.val]'(by
         rw [runSmallSchedAuxT_length, List.length_ofFn]; exact j.isLt)) := by
    dsimp only [S, alg2TwoPassSchedule]
    rw [makespan_contiguousSchedule]
    congr 1
    funext j
    have hrun := mkBucketTwoPass_run_eq cfg ε q₀ numB false jobs
    dsimp only [alg2TwoPass]
    change ((mkBucketTwoPass cfg ε q₀ numB false).run 2 jobs)[j.val]'_ = _
    simp only [hrun]
    by_cases hm1 : m = 1
    · simp [hm1]
    · simp only [hm1, ↓reduceIte]; rfl
  have hbound := space_words_bound_with_shift cfg hε hε1 0
  simp only [Nat.cast_zero, add_zero] at hbound
  refine ⟨by rw [hmk_eq]; exact hmk_lb, by rw [hmk_eq]; exact hmk_ub,
    fun st pj => twoPassUpdateT_time_le cfg N₀ q₀ st pj, fun k hk pref => ?_, htime⟩
  have hpass1 : ∀ (l : List ℝ) (s : BucketStreamState),
      M.stateFrom (.pass1 s) l =
        .pass1 (l.foldl (fun u pj => (bucketStreamStepT N₀ q₀ u pj).ret) s) := by
    intro l s
    induction l generalizing s with
    | nil => rfl
    | cons a tl ih =>
      simp only [Algorithm.stateFrom_cons, M, alg2TwoPass, mkBucketTwoPass, twoPassUpdateT,
        TimeM.ret_bind, List.foldl_cons]
      exact ih _
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · rw [MultiPass.passes_zero]
    change (twoPassWorkingSpace cfg
      (M.stateFrom (.pass1 (initBucketStreamState numB)) pref) : ℝ) ≤ _
    rw [hpass1]
    simp only [twoPassWorkingSpace]
    have hsp := bucketStreamWorkingSpace_le cfg N₀ numB q₀ pref
    have hnum_le : numB ≤ gammaZero m cfg.m₁ cfg.e₀ ε + 1 + 0 := by
      dsimp only [numB]; split_ifs <;> omega
    have hsp' : bucketStreamWorkingSpace cfg
        (pref.foldl (fun u pj => (bucketStreamStepT N₀ q₀ u pj).ret) (initBucketStreamState numB)) ≤
        cfg.totalIntervals + 3 * m + 4 + (gammaZero m cfg.m₁ cfg.e₀ ε + 1 + 0) * (3 + 2 * N₀) := by
      have hmul := Nat.mul_le_mul_right (3 + 2 * N₀) hnum_le
      omega
    have hspR : (bucketStreamWorkingSpace cfg
        (pref.foldl (fun u pj => (bucketStreamStepT N₀ q₀ u pj).ret) (initBucketStreamState numB)) :
        ℝ) ≤
        ((cfg.totalIntervals + 3 * m + 4 +
          (gammaZero m cfg.m₁ cfg.e₀ ε + 1 + 0) * (3 + 2 * N₀) : ℕ) : ℝ) := by exact_mod_cast hsp'
    exact hspR.trans hbound
  · set st1 := jobs.foldl (fun s pj => (bucketStreamStepT N₀ q₀ s pj).ret)
      (initBucketStreamState numB)
    set st0 := (bucketPostProcessT cfg ε q₀ false st1).ret.2
    have hp1 : M.passes jobs 1 = .pass2 st0 0 [] := by
      simp only [MultiPass.passes, Function.iterate_one, MultiPass.pass]
      change M.endPass (M.stateFrom (.pass1 (initBucketStreamState numB)) jobs) = _
      rw [hpass1]
      rfl
    rw [hp1]
    have hsp2 := foldl_pass2_space_le cfg N₀ q₀ st0 0 [] pref
    have hsp2' : twoPassWorkingSpace cfg (M.stateFrom (.pass2 st0 0 []) pref) ≤
        cfg.totalIntervals + 3 * m + 4 +
          (gammaZero m cfg.m₁ cfg.e₀ ε + 1 + 0) * (3 + 2 * N₀) := by
      have h1 : twoPassWorkingSpace cfg (M.stateFrom (.pass2 st0 0 []) pref) ≤
          cfg.totalIntervals + m + smallSchedSpaceWords st0 + 1 := hsp2
      have h2 : smallSchedSpaceWords st0 ≤ 2 * N₀ * (gammaZero m cfg.m₁ cfg.e₀ ε + 1) + 2 * m + 1 :=
        hst0_sp
      have h3 : 2 * N₀ * (gammaZero m cfg.m₁ cfg.e₀ ε + 1) ≤
          (gammaZero m cfg.m₁ cfg.e₀ ε + 1 + 0) * (3 + 2 * N₀) := by nlinarith
      omega
    have hsp2R : (twoPassWorkingSpace cfg (M.stateFrom (.pass2 st0 0 []) pref) : ℝ) ≤
        ((cfg.totalIntervals + 3 * m + 4 +
          (gammaZero m cfg.m₁ cfg.e₀ ε + 1 + 0) * (3 + 2 * N₀) : ℕ) : ℝ) := by exact_mod_cast hsp2'
    exact hsp2R.trans hbound

/-! ### Section 2.3: Streaming Algorithms Given an Estimate of $p_{\max}$ (Corollary 6) -/

/-- One-pass streaming algorithm given an estimate `pMaxE` satisfying `pMax ≤ pMaxE ≤ α * pMax`
(`main.tex:454-463`). -/
noncomputable def alg2EstOnePass {m : ℕ} (cfg : MachineConfig m) (ε α pMaxE : ℝ) :
    Cslib.Streaming.Algorithm BucketStreamState ℝ ℝ where
  init := initBucketStreamState (if m = 1 then 0 else
    gammaZero m cfg.m₁ cfg.e₀ ε + 1 + Nat.ceil (Real.logb 2 α))
  update st pj :=
    (bucketStreamStepT (nZero m cfg.m₁ cfg.e₀ ε)
      (qZero m cfg.m₁ cfg.e₀ ε pMaxE - (Nat.ceil (Real.logb 2 α) : ℤ)) st pj).ret
  output st :=
    (bucketPostProcessT cfg ε
      (qZero m cfg.m₁ cfg.e₀ ε pMaxE - (Nat.ceil (Real.logb 2 α) : ℤ)) true st).ret.1

/-- Two-pass streaming algorithm given an estimate `pMaxE` satisfying `pMax ≤ pMaxE ≤ α * pMax`
(`main.tex:454-463`). -/
noncomputable def alg2EstTwoPass {m : ℕ} (cfg : MachineConfig m) (ε α pMaxE : ℝ) :
    Cslib.Streaming.MultiPass (TwoPassState m) ℝ (List (Fin m)) :=
  mkBucketTwoPass cfg ε
    (qZero m cfg.m₁ cfg.e₀ ε pMaxE - (Nat.ceil (Real.logb 2 α) : ℤ))
    (if m = 1 then 0 else gammaZero m cfg.m₁ cfg.e₀ ε + 1 + Nat.ceil (Real.logb 2 α)) true

/-- Valid schedule constructed from the two-pass streaming output of `alg2EstTwoPass`. -/
noncomputable def alg2EstTwoPassSchedule {m n : ℕ} (cfg : MachineConfig m)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (ε α pMaxE : ℝ) : ValidSchedule cfg p :=
  contiguousSchedule cfg (fun j => le_of_lt (hp j))
    (fun j => ((alg2EstTwoPass cfg ε α pMaxE).run 2 (List.ofFn p))[j.val]'(by
      rw [alg2EstTwoPass, mkBucketTwoPass_run_eq]
      split_ifs <;> simp [runSmallSchedAuxT_length]))

/-- **Corollary 6** (`main.tex:460-463`, duplicate `\label{streaming-alg-pmax}`):
Given $\epsilon \in (0, 1)$ and an estimate $p_{\max}^E$ satisfying $p_{\max} \le p_{\max}^E \le
\alpha p_{\max}$ ($\alpha \ge 1$), `alg2EstOnePass` and `alg2EstTwoPass` give one-pass and two-pass
$(1 + \epsilon)$-approximation streaming algorithms with:
1. $O(1)$ per-job time (`≤ 6` ticks) in every pass,
2. $O(\tilde{n} + \frac{m^2}{\epsilon e_0 m_1} (\log \frac{2m}{\epsilon e_0} + \log(2\alpha)))$
   working space at every prefix (reducing to $O(\tilde{n} + \frac{m^2}{\epsilon e_0 m_1}
   \log \frac{2m}{\epsilon e_0})$ for constant $\alpha$), and
3. $O(\tilde{n} + t_1(m, m_1, \tilde{n}, \epsilon, e_0))$ post-processing time. -/
theorem corollary_streaming_alg_pmax_estimate {m n : ℕ} [NeZero n] (cfg : MachineConfig m)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) {ε α pMaxE : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hα : 1 ≤ α)
    (hpMaxE_lo : univ.sup' univ_nonempty p ≤ pMaxE)
    (hpMaxE_hi : pMaxE ≤ α * univ.sup' univ_nonempty p) :
    let A1 := alg2EstOnePass cfg ε α pMaxE
    let A2 := alg2EstTwoPass cfg ε α pMaxE
    let jobs := List.ofFn p
    let N₀ := nZero m cfg.m₁ cfg.e₀ ε
    let shift := Nat.ceil (Real.logb 2 α)
    let baseQ := qZero m cfg.m₁ cfg.e₀ ε pMaxE - (shift : ℤ)
    let S := alg2EstTwoPassSchedule cfg p hp ε α pMaxE
    optMakespan cfg p ≤ A1.run jobs ∧
    A1.run jobs ≤ (1 + ε) * optMakespan cfg p ∧
    optMakespan cfg p ≤ S.makespan ∧
    S.makespan ≤ (1 + ε) * optMakespan cfg p ∧
    (∀ (st : BucketStreamState) (pj : ℝ), (bucketStreamStepT N₀ baseQ st pj).time ≤ 6) ∧
    (∀ (st : TwoPassState m) (pj : ℝ), (twoPassUpdateT cfg N₀ baseQ st pj).time ≤ 6) ∧
    (∀ pref : List ℝ,
      (bucketStreamWorkingSpace cfg (A1.state pref) : ℝ) ≤
        (cfg.totalIntervals : ℝ) +
          100 * ((m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
            (Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀)) + Real.logb 2 (2 * α)))) ∧
    (∀ (k : ℕ), k < 2 → ∀ pref : List ℝ,
      (twoPassWorkingSpace cfg (A2.stateFrom (A2.passes jobs k) pref) : ℝ) ≤
        (cfg.totalIntervals : ℝ) +
          100 * ((m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
            (Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀)) + Real.logb 2 (2 * α)))) ∧
    ((bucketPostProcessT cfg ε baseQ true (A1.state jobs)).time : ℝ) ≤
      24 * ((cfg.totalIntervals : ℝ) +
        t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ + 1) := by
  intro A1 A2 jobs N₀ shift baseQ S
  set pMax := univ.sup' univ_nonempty p
  have hpMax_pos : 0 < pMax :=
    lt_of_lt_of_le (hp ⟨0, NeZero.pos n⟩) (le_sup' p (mem_univ _))
  have hpMaxE_pos : 0 < pMaxE := lt_of_lt_of_le hpMax_pos hpMaxE_lo
  have hq_lo : baseQ ≤ qZero m cfg.m₁ cfg.e₀ ε pMax := by
    have hc := ceilLog2_le_add_of_le_mul hpMax_pos hpMaxE_pos hα hpMaxE_hi
    dsimp only [baseQ, shift]
    rw [qZero_eq, qZero_eq]
    omega
  have hq_hi : qZero m cfg.m₁ cfg.e₀ ε pMax ≤ qZero m cfg.m₁ cfg.e₀ ε pMaxE := by
    have hc := ceilLog2_mono hpMax_pos hpMaxE_lo
    rw [qZero_eq, qZero_eq]
    omega
  set numB := if m = 1 then 0 else gammaZero m cfg.m₁ cfg.e₀ ε + 1 + shift
  have hpp := bucketPostProcessT_correct cfg p hp hε hε1 (baseQ := baseQ) (numBuckets := numB) true
    ⟨(fun h => nomatch h), (fun _ hm1 => ⟨hq_lo, by
      simp only [numB, hm1, ↓reduceIte]
      have htoNat :
          (qZero m cfg.m₁ cfg.e₀ ε (univ.sup' univ_nonempty p) - baseQ).toNat ≤ shift := by
        dsimp only [pMax] at hq_hi
        dsimp only [baseQ]
        omega
      omega⟩), (fun h => nomatch h)⟩
  rcases hpp with ⟨hlb1, hub1, hlb2, hub2, hst0_sp, htime⟩
  have hmk_eq : S.makespan = assignmentMakespan cfg p
      (if m = 1 then fun _ => ⟨0, cfg.m_pos⟩
       else fun j => (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le
         (bucketPostProcessT cfg ε baseQ true
           (jobs.foldl (fun s pj => (bucketStreamStepT N₀ baseQ s pj).ret)
             (initBucketStreamState numB))).ret.2 0 jobs).ret.1[j.val]'(by
         rw [runSmallSchedAuxT_length, List.length_ofFn]; exact j.isLt)) := by
    dsimp only [S, alg2EstTwoPassSchedule]
    rw [makespan_contiguousSchedule]
    congr 1
    funext j
    have hrun := mkBucketTwoPass_run_eq cfg ε baseQ numB true jobs
    dsimp only [alg2EstTwoPass]
    change ((mkBucketTwoPass cfg ε baseQ numB true).run 2 jobs)[j.val]'_ = _
    simp only [hrun]
    by_cases hm1 : m = 1
    · simp [hm1]
    · simp only [hm1, ↓reduceIte]; rfl
  have hshift_le : (shift : ℝ) ≤ Real.logb 2 (2 * α) := by
    have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
    have hlog_nn : 0 ≤ Real.logb 2 α := Real.logb_nonneg (by norm_num) hα
    have hceil : (shift : ℝ) < Real.logb 2 α + 1 := Nat.ceil_lt_add_one hlog_nn
    have h2α : Real.logb 2 (2 * α) = 1 + Real.logb 2 α := by
      rw [Real.logb_mul (by norm_num) (ne_of_gt hαpos), Real.logb_self_eq_one (by norm_num)]
    linarith
  have hsp_bound : ((cfg.totalIntervals + 3 * m + 4 +
      (gammaZero m cfg.m₁ cfg.e₀ ε + 1 + shift) * (3 + 2 * N₀) : ℕ) : ℝ) ≤
      (cfg.totalIntervals : ℝ) +
        100 * ((m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
          (Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀)) + Real.logb 2 (2 * α))) := by
    have h1 := space_words_bound_with_shift cfg hε hε1 shift
    have hR_nn : 0 ≤ (m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) := by
      have := cfg.e₀_pos; positivity
    have h2 : (m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
        (Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀)) + (shift : ℝ)) ≤
        (m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
          (Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀)) + Real.logb 2 (2 * α)) :=
      mul_le_mul_of_nonneg_left (by linarith) hR_nn
    linarith
  have hpass1_eq : ∀ (l : List ℝ) (s : BucketStreamState),
      A2.stateFrom (.pass1 s) l =
        .pass1 (l.foldl (fun u pj => (bucketStreamStepT N₀ baseQ u pj).ret) s) := by
    intro l s
    induction l generalizing s with
    | nil => rfl
    | cons a tl ih =>
      simp only [Algorithm.stateFrom_cons, A2, alg2EstTwoPass, mkBucketTwoPass, twoPassUpdateT,
        TimeM.ret_bind, List.foldl_cons]
      exact ih _
  refine ⟨hlb1, hub1, by rw [hmk_eq]; exact hlb2, by rw [hmk_eq]; exact hub2,
    fun st pj => bucketStreamStepT_time_le N₀ baseQ st pj,
    fun st pj => twoPassUpdateT_time_le cfg N₀ baseQ st pj,
    fun pref => ?_, fun k hk pref => ?_, htime⟩
  · have hsp := bucketStreamWorkingSpace_le cfg N₀ numB baseQ pref
    have hnum_le : numB ≤ gammaZero m cfg.m₁ cfg.e₀ ε + 1 + shift := by
      dsimp only [numB]; split_ifs <;> omega
    have hsp' : bucketStreamWorkingSpace cfg (A1.state pref) ≤
        cfg.totalIntervals + 3 * m + 4 +
          (gammaZero m cfg.m₁ cfg.e₀ ε + 1 + shift) * (3 + 2 * N₀) := by
      have hst_eq : A1.state pref =
          pref.foldl (fun st pj => (bucketStreamStepT N₀ baseQ st pj).ret)
            (initBucketStreamState numB) := rfl
      rw [hst_eq]
      have hmul := Nat.mul_le_mul_right (3 + 2 * N₀) hnum_le
      omega
    exact (by exact_mod_cast hsp' : (bucketStreamWorkingSpace cfg _ : ℝ) ≤ _).trans hsp_bound
  · have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · rw [MultiPass.passes_zero]
      change (twoPassWorkingSpace cfg (A2.stateFrom (.pass1 (initBucketStreamState numB)) pref) :
        ℝ) ≤ _
      rw [hpass1_eq]
      simp only [twoPassWorkingSpace]
      have hsp := bucketStreamWorkingSpace_le cfg N₀ numB baseQ pref
      have hnum_le : numB ≤ gammaZero m cfg.m₁ cfg.e₀ ε + 1 + shift := by
        dsimp only [numB]; split_ifs <;> omega
      have hsp' : bucketStreamWorkingSpace cfg
          (pref.foldl (fun u pj => (bucketStreamStepT N₀ baseQ u pj).ret)
            (initBucketStreamState numB)) ≤
          cfg.totalIntervals + 3 * m + 4 +
            (gammaZero m cfg.m₁ cfg.e₀ ε + 1 + shift) * (3 + 2 * N₀) := by
        have hmul := Nat.mul_le_mul_right (3 + 2 * N₀) hnum_le
        omega
      exact (by exact_mod_cast hsp' : (bucketStreamWorkingSpace cfg _ : ℝ) ≤ _).trans hsp_bound
    · set st1 := jobs.foldl (fun s pj => (bucketStreamStepT N₀ baseQ s pj).ret)
        (initBucketStreamState numB)
      set st0 := (bucketPostProcessT cfg ε baseQ true st1).ret.2
      have hp1 : A2.passes jobs 1 = .pass2 st0 0 [] := by
        simp only [MultiPass.passes, Function.iterate_one, MultiPass.pass]
        change A2.endPass (A2.stateFrom (.pass1 (initBucketStreamState numB)) jobs) = _
        rw [hpass1_eq]
        rfl
      rw [hp1]
      have hsp2 := foldl_pass2_space_le cfg N₀ baseQ st0 0 [] pref
      have hsp2' : twoPassWorkingSpace cfg (A2.stateFrom (.pass2 st0 0 []) pref) ≤
          cfg.totalIntervals + 3 * m + 4 +
            (gammaZero m cfg.m₁ cfg.e₀ ε + 1 + shift) * (3 + 2 * N₀) := by
        have h1 : twoPassWorkingSpace cfg (A2.stateFrom (.pass2 st0 0 []) pref) ≤
            cfg.totalIntervals + m + smallSchedSpaceWords st0 + 1 := hsp2
        have h2 : smallSchedSpaceWords st0 ≤
            2 * N₀ * (gammaZero m cfg.m₁ cfg.e₀ ε + 1) + 2 * m + 1 := hst0_sp
        have h3 : 2 * N₀ * (gammaZero m cfg.m₁ cfg.e₀ ε + 1) ≤
            (gammaZero m cfg.m₁ cfg.e₀ ε + 1 + shift) * (3 + 2 * N₀) := by nlinarith
        omega
      exact (by exact_mod_cast hsp2' : (twoPassWorkingSpace cfg _ : ℝ) ≤ _).trans hsp_bound

/-- Constant-`α` specialization of Corollary 6 (`main.tex:461`): for any fixed constant `α ≥ 1`,
there exists a constant `C > 0` such that the working space of `alg2EstOnePass` and `alg2EstTwoPass`
is at most `ñ + C * (m² / (ε e₀ m₁)) * log₂(2m / (ε e₀))`. -/
theorem corollary_streaming_alg_pmax_estimate_const_alpha (α : ℝ) (hα : 1 ≤ α) :
    ∃ C > 0, ∀ {m n : ℕ} [NeZero n] (cfg : MachineConfig m)
      (p : Fin n → ℝ) (_hp : ∀ j, 0 < p j) {ε pMaxE : ℝ}
      (_hε : 0 < ε) (_hε1 : ε < 1)
      (_hpMaxE_lo : univ.sup' univ_nonempty p ≤ pMaxE)
      (_hpMaxE_hi : pMaxE ≤ α * univ.sup' univ_nonempty p)
      (pref : List ℝ),
      (bucketStreamWorkingSpace cfg ((alg2EstOnePass cfg ε α pMaxE).state pref) : ℝ) ≤
        (cfg.totalIntervals : ℝ) +
          C * ((m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
            Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀))) ∧
      (∀ k < 2,
        (twoPassWorkingSpace cfg
          ((alg2EstTwoPass cfg ε α pMaxE).stateFrom
            ((alg2EstTwoPass cfg ε α pMaxE).passes (List.ofFn p) k) pref) : ℝ) ≤
          (cfg.totalIntervals : ℝ) +
            C * ((m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
              Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀)))) := by
  have h2α_ge : (2 : ℝ) ≤ 2 * α := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (2 * α) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
    exact h2α_ge
  refine ⟨100 * (1 + Real.logb 2 (2 * α)), by positivity, ?_⟩
  intro m n _ cfg p hp ε pMaxE hε hε1 hlo hhi pref
  have hcor := corollary_streaming_alg_pmax_estimate cfg p hp hε hε1 hα hlo hhi
  have hsp1 := hcor.2.2.2.2.2.2.1 pref
  have hsp2 := hcor.2.2.2.2.2.2.2.1
  have hL_ge1 : (1 : ℝ) ≤ Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀)) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast cfg.m_pos
    have hεe : ε * cfg.e₀ ≤ 1 := by nlinarith [cfg.e₀_le_one]
    have he₀ := cfg.e₀_pos
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one,
      le_div_iff₀ (by positivity)]
    nlinarith
  have hR_nn : 0 ≤ (m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) := by
    have := cfg.e₀_pos; positivity
  have hmul : Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀)) + Real.logb 2 (2 * α) ≤
      (1 + Real.logb 2 (2 * α)) * Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀)) := by nlinarith
  have hprod := mul_le_mul_of_nonneg_left hmul hR_nn
  refine ⟨by linarith, fun k hk => ?_⟩
  have hksp := hsp2 k hk pref
  linarith

end Papers.arxiv_2204_01970
