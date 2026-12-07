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

public import Papers.arxiv_2204_01970.BTreeStream
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streaming Algorithms Without $p_{\max}$ Knowledge (Section 2.4, Theorems 7–8)

Formalizes Section 2.4 of `arXiv:2204.01970` using the dynamic 2-3-4 B-tree engine from
`BTreeStream.lean` and `Cslib.Streaming.{Algorithm, MultiPass}` from `CslibFrontier`:

* **Literal `q₀ = 0` Counterexample (`alg3Literal_fails_approx`, `main.tex:477, 507`)**:
  Demonstrates that literal Algorithm 3 initialized at `q₀ = 0` fails the `(1 + ε)`-approximation
  guarantee on a valid 2-machine, 1-job instance (`p₀ = 1`, `optMakespan = 1`, `ε = 1/2`, literal
  output `≥ 2 > 3/2 = (1 + ε) * optMakespan`).
* **Theorem 7 (`theorem_streaming_alg_unknown_pmax`, `main.tex:557-572`)**:
  One-pass `(1 + ε)`-approximation streaming algorithm with dynamic first-job `q₀` initialization,
  achieving `O(log log(2m / (ε e₀)))` amortized and `O(γ₀ log γ₀)` worst-case per-job time (`O(1)`
  for constant `m, m₁, e₀, ε`), `O(ñ + (m² / (ε e₀ m₁)) log(2m / (ε e₀)))` space at every prefix,
  and `O(ñ + t₁)` post-processing time.
* **Theorem 8 (`theorem_two_pass_streaming_unknown_pmax`, `main.tex:585-598`)**:
  Two-pass `(1 + ε)`-approximation streaming algorithm returning a valid schedule, with the same
  Pass-1 bounds, universal `O(1)` (`≤ 4` ticks) per-job time in Pass 2, the same working space
  bound at every prefix of both passes, and `O(ñ + t₁)` post-processing time.
* **Joint Non-Vacuity Witness (`theorem_nonvacuity_witness`)**:
  Instantiates Lemma 1, Lemma 2, Theorems 3–5, Corollary 6, and Theorems 7–8 simultaneously on a
  concrete non-degenerate 3-machine (`m₁ = 2 < m = 3`), 4-job instance with piecewise-constant
  sharing ratios.

## Main definitions

* `alg3LiteralStep`, `alg3LiteralOutput`, `alg3LiteralCounterexampleCfg`.
* `alg3OnePass`, `Alg3TwoPassState`, `alg3TwoPassWorkingSpace`, `alg3TwoPassUpdateT`,
  `alg3TwoPass`, `alg3TwoPassSchedule`.
* `nonvacuityWitnessCfg`, `nonvacuityWitnessP`.

## Main results

* `alg3Literal_fails_approx` (counterexample to literal `q₀ = 0` initialization in `main.tex:477,
  507`).
* `theorem_streaming_alg_unknown_pmax` (Theorem 7).
* `theorem_two_pass_streaming_unknown_pmax` (Theorem 8).
* `theorem_nonvacuity_witness` (joint non-vacuity of all standing and theorem hypotheses).
-/

public section

namespace Papers.arxiv_2204_01970

open Finset
open Cslib.Algorithms.Lean
open Cslib.DataStructure
open Cslib.Streaming

/-! ### Part 1: Literal Algorithm 3 (`q₀ = 0`) Counterexample (`main.tex:477, 507`) -/

/-- Pure B-tree threshold eviction matching `main.tex:533-538`. -/
def evictLePure (q' : ℤ) : ℕ → BTree ℤ BucketData → ℝ → BTree ℤ BucketData × ℝ
  | 0, tr, pBelow => (tr, pBelow)
  | fuel + 1, tr, pBelow =>
    match BTree.min? tr with
    | none => (tr, pBelow)
    | some (k, _) =>
      if k ≤ q' then
        match BTree.eraseMin? 2 tr with
        | none => (tr, pBelow)
        | some ((_, b), tr') => evictLePure q' fuel tr' (pBelow + b.totalTime)
      else
        (tr, pBelow)

/-- One literal Pass-1 step of Algorithm 3 (`main.tex:512-546`) where `q₀` is initialized to `0`
(`main.tex:477, 507`) and only shifted when `p_j > 2 ^ (q₀ + γ₀ + 1)`. -/
noncomputable def alg3LiteralStep (N₀ γ₀ : ℕ) (st : ℕ × ℤ × ℝ × BTree ℤ BucketData) (pj : ℝ) :
    ℕ × ℤ × ℝ × BTree ℤ BucketData :=
  let (len, q, pBelow, tr) := st
  let e := ceilLog2 pj
  if pj ≤ (2 : ℝ) ^ q then
    (len + 1, q, pBelow + pj, tr)
  else if pj ≤ (2 : ℝ) ^ (q + (γ₀ : ℤ) + 1) then
    let b' := ((BTree.lookup e tr).getD BucketData.empty).addJob N₀ len pj
    (len + 1, q, pBelow, BTree.insert 2 e b' tr)
  else
    let q' := e - (γ₀ : ℤ) - 1
    let (tr1, pB1) := evictLePure q' tr.size tr pBelow
    let b := BucketData.empty.addJob N₀ len pj
    (len + 1, q', pB1, BTree.insert 2 e b tr1)

/-- Literal Algorithm 3 makespan output (`main.tex:507-555`) initialized at `q₀ = 0`. -/
noncomputable def alg3LiteralOutput {m : ℕ} (cfg : MachineConfig m) (ε : ℝ) (jobs : List ℝ) : ℝ :=
  let γ₀ := gammaZero m cfg.m₁ cfg.e₀ ε
  let N₀ := nZero m cfg.m₁ cfg.e₀ ε
  let (_, q₀, pBelow, tr) := jobs.foldl (alg3LiteralStep N₀ γ₀) (0, 0, 0, .leaf)
  let entries := tr.toList
  let totalP := pBelow + (entries.map (fun kv => kv.2.totalTime)).sum
  let kL : ℤ := (entries.filter fun kv => decide (N₀ ≤ kv.2.count)).foldl
    (fun acc kv => max acc (kv.1 - q₀ - 1)) (-1)
  let rawLarge := ((entries.filter fun kv => decide (q₀ + kL + 1 < kv.1)).map
    fun kv => kv.2.jobsRev).flatten
  let largeList := (sortByIdxT rawLarge).ret
  let lb := totalP / (m : ℝ)
  let X := gridMax m cfg.e₀ ε
  let tbls := (buildConfigTablesT cfg).ret
  match (searchLargeAssignmentsDFST tbls totalP lb ε X largeList (fun _ => 0)).ret with
  | some (_, t) => approxFormula m cfg.m₁ cfg.e₀ t q₀ kL
  | none => 0

/-- Valid machine profile `M₁` with segment `(0, 1]` at rate `1/2` and tail rate `1`. -/
noncomputable def counterexampleMachine0 : MachineProfile where
  segments := [(1, 1 / 2)]
  tailRate := 1
  endpoints_strict := by simp
  rates_pos := by simp
  rates_le_one := by simp; norm_num
  tailRate_pos := by norm_num
  tailRate_le_one := le_rfl

/-- Valid 2-machine configuration (`m = 2`, `m₁ = 1`, `e₀ = 1/2`) demonstrating the failure of
literal `q₀ = 0` initialization in Algorithm 3 (`main.tex:477, 507`). -/
noncomputable def alg3LiteralCounterexampleCfg : MachineConfig 2 where
  machines := ![counterexampleMachine0, MachineProfile.fullCapacity]
  m₁ := 1
  m₁_pos := by omega
  m₁_le := by omega
  e₀ := 1 / 2
  e₀_pos := by norm_num
  e₀_le_one := by norm_num
  shared_lower_bound := by
    intro i hi
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    rw [MachineProfile.hasLowerBound_iff]
    refine ⟨?_, ?_⟩
    · intro s hs
      simp only [Matrix.cons_val_zero, counterexampleMachine0, List.mem_singleton] at hs
      subst hs
      norm_num
    · simp only [Matrix.cons_val_zero, counterexampleMachine0]
      norm_num

/-- **Counterexample to literal Algorithm 3 (`main.tex:477, 507`)**:
On the valid instance `alg3LiteralCounterexampleCfg` (`m = 2`, `m₁ = 1`, `e₀ = 1/2`), `ε = 1/2`,
and `n = 1` job with processing time `p₀ = 1 > 0`:
1. `optMakespan = 1` (so `(1 + ε) * optMakespan = 3/2`),
2. Literal Algorithm 3 initialized at `q₀ = 0` routes `p₀ = 1 ≤ 2^0` into `H_{-1}`, leaves the
   B-tree empty with `q₀ = 0`, `k_L = -1`, `JS = ∅`, and outputs
   `t + ⌈(2 - 1)/1⌉ * (1/(1/2)) * 2^(0 + (-1) + 1) = t + 2 ≥ 2 > 3/2 = (1 + ε) * optMakespan`. -/
theorem alg3Literal_fails_approx :
    let cfg := alg3LiteralCounterexampleCfg
    let p : Fin 1 → ℝ := fun _ => 1
    let ε : ℝ := 1 / 2
    (∀ j, 0 < p j) ∧
    (0 < ε ∧ ε < 1) ∧
    optMakespan cfg p = 1 ∧
    (1 + ε) * optMakespan cfg p < alg3LiteralOutput cfg ε (List.ofFn p) := by
  intro cfg p ε
  have hp : ∀ j : Fin 1, 0 < p j := fun _ => zero_lt_one
  have hp_nn : ∀ j : Fin 1, 0 ≤ p j := fun _ => zero_le_one
  have hε : 0 < ε := by norm_num [ε]
  have hε1 : ε < 1 := by norm_num [ε]
  have hM1_full : cfg.machines ⟨1, by omega⟩ = MachineProfile.fullCapacity := rfl
  have hopt_le : optMakespan cfg p ≤ 1 := by
    have h1 := optMakespan_le_assignmentMakespan cfg p (fun _ => ⟨1, by omega⟩)
    refine h1.trans ?_
    rw [assignmentMakespan_le_iff]
    intro i
    fin_cases i
    · have hload0 : Cslib.Algorithms.Lean.Scheduling.load p
          (fun _ : Fin 1 => (⟨1, by omega⟩ : Fin 2)) ⟨0, by omega⟩ = 0 := by
        rw [Cslib.Algorithms.Lean.Scheduling.load_def]
        simp
      rw [hload0, (cfg.machines ⟨0, by omega⟩).invCapacity_zero]
      norm_num
    · have hload1 : Cslib.Algorithms.Lean.Scheduling.load p
          (fun _ : Fin 1 => (⟨1, by omega⟩ : Fin 2)) ⟨1, by omega⟩ = 1 := by
        rw [Cslib.Algorithms.Lean.Scheduling.load_def]
        simp [p]
      rw [hload1]
      exact ((cfg.machines ⟨1, by omega⟩).invCapacity_le_iff zero_le_one zero_le_one).2 (by
        rw [hM1_full, MachineProfile.capacity_fullCapacity zero_le_one])
  have hopt_ge : 1 ≤ optMakespan cfg p := by
    obtain ⟨Sopt, hSopt⟩ := exists_validSchedule_optMakespan cfg hp_nn
    rw [← hSopt]
    set i0 := Sopt.assign ⟨0, by omega⟩
    have h1 : (1 : ℝ) ≤ Cslib.Algorithms.Lean.Scheduling.load p Sopt.assign i0 := by
      rw [Cslib.Algorithms.Lean.Scheduling.load_def]
      have hmem : (⟨0, by omega⟩ : Fin 1) ∈ univ.filter (fun j : Fin 1 => Sopt.assign j = i0) := by
        simp [i0]
      calc (1 : ℝ) = p ⟨0, by omega⟩ := rfl
        _ ≤ ∑ j ∈ univ.filter (fun j : Fin 1 => Sopt.assign j = i0), p j :=
          Finset.single_le_sum (fun j _ => hp_nn j) hmem
    have h2 := Sopt.load_le_capacity_makespan i0
    have h3 := (cfg.machines i0).capacity_le_self Sopt.makespan_nonneg
    linarith
  have hopt_eq : optMakespan cfg p = 1 := le_antisymm hopt_le hopt_ge
  refine ⟨hp, ⟨hε, hε1⟩, hopt_eq, ?_⟩
  set γ₀ := gammaZero 2 cfg.m₁ cfg.e₀ ε
  set N₀ := nZero 2 cfg.m₁ cfg.e₀ ε
  have hfold : (List.ofFn p).foldl (alg3LiteralStep N₀ γ₀) (0, 0, 0, .leaf) =
      (1, 0, 1, .leaf) := by
    have hofFn : List.ofFn p = [1] := rfl
    rw [hofFn, List.foldl_cons, List.foldl_nil]
    unfold alg3LiteralStep
    simp
  have hsort : (sortByIdxT []).ret = [] :=
    List.eq_nil_of_length_eq_zero (by simpa using (sortByIdxT_spec []).1.length_eq)
  have hout_eq : alg3LiteralOutput cfg ε (List.ofFn p) =
      match (searchLargeAssignmentsDFST (buildConfigTablesT cfg).ret 1 (1 / 2) ε
        (gridMax 2 cfg.e₀ ε) [] (fun _ => 0)).ret with
      | some (_, t) => approxFormula 2 cfg.m₁ cfg.e₀ t 0 (-1)
      | none => 0 := by
    unfold alg3LiteralOutput
    dsimp only [γ₀, N₀] at hfold ⊢
    rw [hfold]
    simp only [BTree.toList_leaf, List.map_nil, List.sum_nil, add_zero, List.filter_nil,
      List.foldl_nil, List.flatten_nil, hsort, Nat.cast_ofNat]
    cases (searchLargeAssignmentsDFST (buildConfigTablesT cfg).ret 1 (1 / 2) ε
      (gridMax 2 cfg.e₀ ε) [] (fun _ => 0)).ret with
    | none => rfl
    | some p0 => rfl
  have hdfs := searchLargeAssignmentsDFST_spec cfg 1 (lb := 1 / 2) (by norm_num) hε
    (gridMax 2 cfg.e₀ ε) [] (fun _ => 0)
  have hT_ub : (1 : ℝ) ≤ gridTime (1 / 2) ε (gridMax 2 cfg.e₀ ε) := by
    have h1 := optMakespan_le_div_e₀ cfg hp_nn
    have hsum1 : ∑ j : Fin 1, p j = 1 := by simp [p]
    rw [hopt_eq, hsum1] at h1
    have h2 := div_e₀_le_gridTime_gridMax cfg.m_pos cfg.e₀_pos hε
      (show (0 : ℝ) ≤ 1 by norm_num)
    have hm2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [← hm2] at h2
    exact h1.trans h2
  have hA1 : (1 : ℝ) ≤ cfg.totalCapacity 1 := by
    have hsum1 : ∑ j : Fin 1, p j = 1 := by simp [p]
    have h1 := sum_le_totalCapacity_optMakespan cfg hp_nn
    rwa [hopt_eq, hsum1] at h1
  obtain ⟨asgn, t, hret, _⟩ := hdfs.2.1 (fun _ => ⟨0, by omega⟩) 1 (by norm_num) hT_ub hA1
    (fun i => by simp [largeListLoad_nil, (cfg.machines i).capacity_nonneg])
  have ht_nn : 0 ≤ t := (hdfs.1 asgn t hret).2.1
  rw [hout_eq, hret]
  dsimp only
  rw [approxFormula_eq]
  have hceil1 : (Nat.ceil (((2 - 1 : ℕ) : ℝ) / (cfg.m₁ : ℝ)) : ℝ) = 1 := by
    have hm1 : cfg.m₁ = 1 := rfl
    rw [hm1]; norm_num
  have he0 : cfg.e₀ = 1 / 2 := rfl
  rw [hceil1, he0, hopt_eq]
  norm_num [ε]
  linarith

/-! ### Part 2: Repaired Algorithm 3 One-Pass and Two-Pass Streaming (Theorems 7–8) -/

/-- One-pass streaming algorithm for Algorithm 3 without `pMax` knowledge (`main.tex:485-572`,
Theorem 7), using `Cslib.Streaming.Algorithm` with dynamic first-job `q₀` initialization. -/
noncomputable def alg3OnePass {m : ℕ} (cfg : MachineConfig m) (ε : ℝ) :
    Cslib.Streaming.Algorithm Alg3State ℝ ℝ where
  init := initAlg3State
  update st pj :=
    (alg3StepT m (nZero m cfg.m₁ cfg.e₀ ε) (gammaZero m cfg.m₁ cfg.e₀ ε) st pj).ret
  output st := (alg3PostProcessT cfg ε st).ret.1

/-- **Theorem 7** (`main.tex:557-572`):
For every $\epsilon \in (0, 1)$, repaired Algorithm 3 (`alg3OnePass`) is a one-pass
$(1 + \epsilon)$-approximation streaming algorithm without any prior knowledge of $p_{\max}$:
1. **Approximation**: `optMakespan cfg p ≤ A.run jobs ≤ (1 + ε) * optMakespan cfg p`.
2. **Per-job update time**:
   - *Amortized* over all $n$ jobs: total Pass-1 time is at most
     `n * (18 * Nat.log 2 (γ₀ + 3) + 30)` ($O(\log \log \frac{2m}{\epsilon e_0})$ amortized per job,
     hence $O(1)$ for fixed `m, m₁, e₀, ε`).
   - *Worst-case* per job from any reachable prefix: at most
     `(γ₀ + 3) * (6 * Nat.log 2 (γ₀ + 3) + 9) + 3` ($O(1)$ for fixed `m, m₁, e₀, ε`).
3. **Working space**: at every stream prefix `pref`, at most
   `ñ + 100 * (m² / (ε e₀ m₁)) * log₂(2m / (ε e₀))`.
4. **Post-processing time**: at most `28 * (ñ + t₁ + 1)`. -/
theorem theorem_streaming_alg_unknown_pmax {m n : ℕ} [NeZero n] (cfg : MachineConfig m)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    let A := alg3OnePass cfg ε
    let jobs := List.ofFn p
    let N₀ := nZero m cfg.m₁ cfg.e₀ ε
    let γ₀ := gammaZero m cfg.m₁ cfg.e₀ ε
    optMakespan cfg p ≤ A.run jobs ∧
    A.run jobs ≤ (1 + ε) * optMakespan cfg p ∧
    (alg3Pass1RunT m N₀ γ₀ initAlg3State jobs).time ≤ n * (18 * Nat.log 2 (γ₀ + 3) + 30) ∧
    (∀ (pref : List ℝ) (pj : ℝ),
      (alg3StepT m N₀ γ₀ (A.state pref) pj).time ≤
        (γ₀ + 3) * (6 * Nat.log 2 (γ₀ + 3) + 9) + 3) ∧
    (∀ pref : List ℝ,
      (alg3WorkingSpace cfg (A.state pref) : ℝ) ≤
        (cfg.totalIntervals : ℝ) +
          100 * ((m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
            Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀)))) ∧
    ((alg3PostProcessT cfg ε (A.state jobs)).time : ℝ) ≤
      28 * ((cfg.totalIntervals : ℝ) +
        t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ + 1) := by
  intro A jobs N₀ γ₀
  have hpp := alg3PostProcessT_correct cfg p hp hε hε1
  have hamort := alg3Pass1RunT_time_le_amortized m N₀ γ₀ jobs
  rw [List.length_ofFn] at hamort
  exact ⟨hpp.1, hpp.2.1, hamort, fun pref pj => alg3StepT_time_le_worst m N₀ γ₀ pref pj,
    fun pref => alg3WorkingSpace_le cfg hε hε1 pref, hpp.2.2.2.2.2⟩

/-- Combined two-pass state for Theorem 8 (`main.tex:585-598`):
Pass 1 maintains `Alg3State` (B-tree buckets); Pass 2 maintains `SmallSchedState m`, the current
job index, and the emitted assignment list in reverse order. -/
inductive Alg3TwoPassState (m : ℕ) where
  /-- Pass 1: collecting dynamic B-tree bucket summaries. -/
  | pass1 (st : Alg3State)
  /-- Pass 2: streaming schedule assignment using `SmallSchedState`. -/
  | pass2 (sched : SmallSchedState m) (nextIdx : ℕ) (assignRev : List (Fin m))

/-- Working space (in words) of `Alg3TwoPassState`: Pass 1 counts `alg3WorkingSpace`; Pass 2
counts `ñ + m` interval words plus `smallSchedSpaceWords` plus `1` index scalar (emitted
assignments are streamed to output). -/
def alg3TwoPassWorkingSpace {m : ℕ} (cfg : MachineConfig m) : Alg3TwoPassState m → ℕ
  | .pass1 st => alg3WorkingSpace cfg st
  | .pass2 sched _ _ => cfg.totalIntervals + m + smallSchedSpaceWords sched + 1

/-- Timed per-job update of the Theorem 8 two-pass streaming algorithm:
Pass 1 calls `alg3StepT`; Pass 2 runs `smallSchedStepT` in `≤ 4` ticks (`O(1)` worst-case). -/
noncomputable def alg3TwoPassUpdateT {m : ℕ} (cfg : MachineConfig m) (N₀ γ₀ : ℕ)
    (st : Alg3TwoPassState m) (pj : ℝ) : TimeM ℕ (Alg3TwoPassState m) :=
  match st with
  | .pass1 s => do
    let s' ← alg3StepT m N₀ γ₀ s pj
    ⟨.pass1 s', 0⟩
  | .pass2 sched idx acc =>
    if m = 1 then
      ⟨.pass2 sched (idx + 1) (⟨0, cfg.m_pos⟩ :: acc), 2⟩
    else do
      let (i, sched') ← smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le sched idx pj
      ⟨.pass2 sched' (idx + 1) (i :: acc), 0⟩

private theorem alg3TwoPassUpdateT_pass2_time_le {m : ℕ} (cfg : MachineConfig m) (N₀ γ₀ : ℕ)
    (sc : SmallSchedState m) (idx : ℕ) (acc : List (Fin m)) (pj : ℝ) :
    (alg3TwoPassUpdateT cfg N₀ γ₀ (.pass2 sc idx acc) pj).time ≤ 4 := by
  unfold alg3TwoPassUpdateT
  by_cases hm1 : m = 1
  · simp [hm1]
  · simp only [hm1, ↓reduceIte, TimeM.time_bind, add_zero]
    exact smallSchedStepT_time_le cfg.m₁ cfg.m₁_pos cfg.m₁_le sc idx pj

/-- Two-pass streaming algorithm for Theorem 8 (`main.tex:585-598`), packaged as a
`Cslib.Streaming.MultiPass (Alg3TwoPassState m) ℝ (List (Fin m))`. -/
noncomputable def alg3TwoPass {m : ℕ} (cfg : MachineConfig m) (ε : ℝ) :
    Cslib.Streaming.MultiPass (Alg3TwoPassState m) ℝ (List (Fin m)) where
  init := .pass1 initAlg3State
  update st pj :=
    (alg3TwoPassUpdateT cfg (nZero m cfg.m₁ cfg.e₀ ε) (gammaZero m cfg.m₁ cfg.e₀ ε) st pj).ret
  endPass
    | .pass1 s => .pass2 (alg3PostProcessT cfg ε s).ret.2 0 []
    | .pass2 sc idx acc => .pass2 sc idx acc
  output
    | .pass1 _ => []
    | .pass2 _ _ acc => acc.reverse

private theorem alg3TwoPass_pass1_stateFrom {m : ℕ} (cfg : MachineConfig m) (ε : ℝ)
    (l : List ℝ) (s : Alg3State) :
    (alg3TwoPass cfg ε).stateFrom (.pass1 s) l =
      .pass1 (l.foldl (fun u pj =>
        (alg3StepT m (nZero m cfg.m₁ cfg.e₀ ε) (gammaZero m cfg.m₁ cfg.e₀ ε) u pj).ret) s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a tl ih =>
    simp only [Algorithm.stateFrom_cons, alg3TwoPass, alg3TwoPassUpdateT, TimeM.ret_bind,
      List.foldl_cons]
    exact ih _

private theorem alg3TwoPass_pass2_stateFrom {m : ℕ} (cfg : MachineConfig m) (ε : ℝ)
    (l : List ℝ) (sc : SmallSchedState m) (idx : ℕ) (acc : List (Fin m)) :
    (alg3TwoPass cfg ε).stateFrom (.pass2 sc idx acc) l =
      if m = 1 then
        .pass2 sc (idx + l.length) (List.replicate l.length ⟨0, cfg.m_pos⟩ ++ acc)
      else
        let r := (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le sc idx l).ret
        .pass2 r.2 (idx + l.length) (r.1.reverse ++ acc) := by
  induction l generalizing sc idx acc with
  | nil =>
    simp [Algorithm.stateFrom_nil, runSmallSchedAuxT_nil]
  | cons a tl ih =>
    rw [Algorithm.stateFrom_cons]
    have hupd : (alg3TwoPass cfg ε).update (.pass2 sc idx acc) a =
        if m = 1 then .pass2 sc (idx + 1) (⟨0, cfg.m_pos⟩ :: acc)
        else
          let step := (smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le sc idx a).ret
          .pass2 step.2 (idx + 1) (step.1 :: acc) := by
      dsimp only [alg3TwoPass, alg3TwoPassUpdateT]
      by_cases hm1 : m = 1
      · simp [hm1]
      · simp [hm1]
    rw [hupd]
    by_cases hm1 : m = 1
    · rw [ite_eq_left hm1, ite_eq_left hm1, ih sc (idx + 1) (⟨0, cfg.m_pos⟩ :: acc),
        ite_eq_left hm1]
      simp only [List.length_cons]
      congr 1
      · omega
      · rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    · rw [ite_eq_right hm1, ite_eq_right hm1]
      set step := smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le sc idx a
      rw [ih step.ret.2 (idx + 1) (step.ret.1 :: acc), ite_eq_right hm1]
      simp only [runSmallSchedAuxT_cons, TimeM.ret_bind, List.length_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      congr 1
      omega

private theorem alg3TwoPass_run_eq {m : ℕ} (cfg : MachineConfig m) (ε : ℝ) (jobs : List ℝ) :
    let N₀ := nZero m cfg.m₁ cfg.e₀ ε
    let γ₀ := gammaZero m cfg.m₁ cfg.e₀ ε
    let st1 := jobs.foldl (fun u pj => (alg3StepT m N₀ γ₀ u pj).ret) initAlg3State
    let st0 := (alg3PostProcessT cfg ε st1).ret.2
    (alg3TwoPass cfg ε).run 2 jobs =
      if m = 1 then List.replicate jobs.length ⟨0, cfg.m_pos⟩
      else (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le st0 0 jobs).ret.1 := by
  intro N₀ γ₀ st1 st0
  simp only [MultiPass.run, MultiPass.passes, Function.iterate_succ_apply', MultiPass.pass]
  change (alg3TwoPass cfg ε).output ((alg3TwoPass cfg ε).endPass
    ((alg3TwoPass cfg ε).stateFrom ((alg3TwoPass cfg ε).endPass
      ((alg3TwoPass cfg ε).stateFrom (.pass1 initAlg3State) jobs)) jobs)) = _
  rw [alg3TwoPass_pass1_stateFrom]
  change (alg3TwoPass cfg ε).output ((alg3TwoPass cfg ε).endPass
    ((alg3TwoPass cfg ε).stateFrom (.pass2 st0 0 []) jobs)) = _
  rw [alg3TwoPass_pass2_stateFrom]
  by_cases hm1 : m = 1
  · simp [hm1, alg3TwoPass]
  · simp [hm1, alg3TwoPass]

private theorem alg3TwoPass_pass2_space_le {m : ℕ} (cfg : MachineConfig m) (ε : ℝ)
    (sc : SmallSchedState m) (idx : ℕ) (acc : List (Fin m)) (pref : List ℝ) :
    alg3TwoPassWorkingSpace cfg ((alg3TwoPass cfg ε).stateFrom (.pass2 sc idx acc) pref) ≤
      cfg.totalIntervals + m + smallSchedSpaceWords sc + 1 := by
  induction pref generalizing sc idx acc with
  | nil => simp [Algorithm.stateFrom_nil, alg3TwoPassWorkingSpace]
  | cons a tl ih =>
    rw [Algorithm.stateFrom_cons]
    have hupd : (alg3TwoPass cfg ε).update (.pass2 sc idx acc) a =
        if m = 1 then .pass2 sc (idx + 1) (⟨0, cfg.m_pos⟩ :: acc)
        else
          let step := (smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le sc idx a).ret
          .pass2 step.2 (idx + 1) (step.1 :: acc) := by
      dsimp only [alg3TwoPass, alg3TwoPassUpdateT]
      by_cases hm1 : m = 1
      · simp [hm1]
      · simp [hm1]
    rw [hupd]
    by_cases hm1 : m = 1
    · rw [ite_eq_left hm1]
      exact ih sc (idx + 1) (⟨0, cfg.m_pos⟩ :: acc)
    · rw [ite_eq_right hm1]
      dsimp only
      have hsp := smallSchedStepT_space_le cfg.m₁ cfg.m₁_pos cfg.m₁_le sc idx a
      have htl := ih (smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le sc idx a).ret.2 (idx + 1)
        ((smallSchedStepT cfg.m₁ cfg.m₁_pos cfg.m₁_le sc idx a).ret.1 :: acc)
      omega

/-- Valid schedule constructed from the two-pass streaming output of `alg3TwoPass`. -/
noncomputable def alg3TwoPassSchedule {m n : ℕ} (cfg : MachineConfig m)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (ε : ℝ) : ValidSchedule cfg p :=
  contiguousSchedule cfg (fun j => le_of_lt (hp j))
    (fun j => ((alg3TwoPass cfg ε).run 2 (List.ofFn p))[j.val]'(by
      rw [alg3TwoPass_run_eq]
      split_ifs <;> simp [runSmallSchedAuxT_length]))

/-- **Theorem 8** (`main.tex:585-598`):
For every $\epsilon \in (0, 1)$, `alg3TwoPass` is a two-pass $(1 + \epsilon)$-approximation
streaming algorithm without any prior knowledge of $p_{\max}$:
1. **Schedule approximation**: `optMakespan cfg p ≤ S.makespan ≤ (1 + ε) * optMakespan cfg p`.
2. **Pass-1 per-job time**: amortized `O(log log(2m / (ε e₀)))` over all $n$ jobs
   (`≤ n * (18 * Nat.log 2 (γ₀ + 3) + 30)`) and worst-case
   `≤ (γ₀ + 3) * (6 * Nat.log 2 (γ₀ + 3) + 9) + 3` (`O(1)` for fixed `m, m₁, e₀, ε`).
3. **Pass-2 per-job time**: universal `O(1)` (`≤ 4` ticks) per job.
4. **Working space**: at every prefix of BOTH passes (`k < 2`), at most
   `ñ + 100 * (m² / (ε e₀ m₁)) * log₂(2m / (ε e₀))`.
5. **Post-processing time**: at most `28 * (ñ + t₁ + 1)`. -/
theorem theorem_two_pass_streaming_unknown_pmax {m n : ℕ} [NeZero n] (cfg : MachineConfig m)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    let M := alg3TwoPass cfg ε
    let jobs := List.ofFn p
    let N₀ := nZero m cfg.m₁ cfg.e₀ ε
    let γ₀ := gammaZero m cfg.m₁ cfg.e₀ ε
    let S := alg3TwoPassSchedule cfg p hp ε
    optMakespan cfg p ≤ S.makespan ∧
    S.makespan ≤ (1 + ε) * optMakespan cfg p ∧
    (alg3Pass1RunT m N₀ γ₀ initAlg3State jobs).time ≤ n * (18 * Nat.log 2 (γ₀ + 3) + 30) ∧
    (∀ (pref : List ℝ) (pj : ℝ),
      (alg3StepT m N₀ γ₀
        (pref.foldl (fun u x => (alg3StepT m N₀ γ₀ u x).ret) initAlg3State) pj).time ≤
        (γ₀ + 3) * (6 * Nat.log 2 (γ₀ + 3) + 9) + 3) ∧
    (∀ (sc : SmallSchedState m) (idx : ℕ) (acc : List (Fin m)) (pj : ℝ),
      (alg3TwoPassUpdateT cfg N₀ γ₀ (.pass2 sc idx acc) pj).time ≤ 4) ∧
    (∀ (k : ℕ), k < 2 → ∀ pref : List ℝ,
      (alg3TwoPassWorkingSpace cfg (M.stateFrom (M.passes jobs k) pref) : ℝ) ≤
        (cfg.totalIntervals : ℝ) +
          100 * ((m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
            Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀)))) ∧
    ((alg3PostProcessT cfg ε
        (jobs.foldl (fun u pj => (alg3StepT m N₀ γ₀ u pj).ret) initAlg3State)).time : ℝ) ≤
      28 * ((cfg.totalIntervals : ℝ) +
        t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ + 1) := by
  intro M jobs N₀ γ₀ S
  have hpp := alg3PostProcessT_correct cfg p hp hε hε1
  rcases hpp with ⟨_, _, hmk_lb, hmk_ub, hst0_sp, htime⟩
  have hmk_eq : S.makespan = assignmentMakespan cfg p
      (if m = 1 then fun _ => ⟨0, cfg.m_pos⟩
       else fun j => (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le
         (alg3PostProcessT cfg ε
           (jobs.foldl (fun u pj => (alg3StepT m N₀ γ₀ u pj).ret) initAlg3State)).ret.2
         0 jobs).ret.1[j.val]'(by
           rw [runSmallSchedAuxT_length, List.length_ofFn]; exact j.isLt)) := by
    dsimp only [S, alg3TwoPassSchedule]
    rw [makespan_contiguousSchedule]
    congr 1
    funext j
    have hrun := alg3TwoPass_run_eq cfg ε jobs
    change ((alg3TwoPass cfg ε).run 2 jobs)[j.val]'_ = _
    simp only [hrun]
    by_cases hm1 : m = 1
    · simp [hm1]
    · simp only [hm1, ↓reduceIte]; rfl
  have hamort := alg3Pass1RunT_time_le_amortized m N₀ γ₀ jobs
  rw [List.length_ofFn] at hamort
  refine ⟨by rw [hmk_eq]; exact hmk_lb, by rw [hmk_eq]; exact hmk_ub, hamort,
    fun pref pj => alg3StepT_time_le_worst m N₀ γ₀ pref pj,
    fun sc idx acc pj => alg3TwoPassUpdateT_pass2_time_le cfg N₀ γ₀ sc idx acc pj,
    fun k hk pref => ?_, htime⟩
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · rw [MultiPass.passes_zero]
    change (alg3TwoPassWorkingSpace cfg
      ((alg3TwoPass cfg ε).stateFrom (.pass1 initAlg3State) pref) : ℝ) ≤ _
    rw [alg3TwoPass_pass1_stateFrom]
    exact alg3WorkingSpace_le cfg hε hε1 pref
  · set st1 := jobs.foldl (fun u pj => (alg3StepT m N₀ γ₀ u pj).ret) initAlg3State
    set st0 := (alg3PostProcessT cfg ε st1).ret.2
    have hp1 : M.passes jobs 1 = .pass2 st0 0 [] := by
      simp only [MultiPass.passes, Function.iterate_one, MultiPass.pass]
      change M.endPass ((alg3TwoPass cfg ε).stateFrom (.pass1 initAlg3State) jobs) = _
      rw [alg3TwoPass_pass1_stateFrom]
      rfl
    rw [hp1]
    have hsp2 := alg3TwoPass_pass2_space_le cfg ε st0 0 [] pref
    have hsp2' : alg3TwoPassWorkingSpace cfg (M.stateFrom (.pass2 st0 0 []) pref) ≤
        cfg.totalIntervals + 3 * m + 4 + (γ₀ + 1) * (4 + 2 * N₀) := by
      have h1 : alg3TwoPassWorkingSpace cfg (M.stateFrom (.pass2 st0 0 []) pref) ≤
          cfg.totalIntervals + m + smallSchedSpaceWords st0 + 1 := hsp2
      have h2 : smallSchedSpaceWords st0 ≤ 2 * N₀ * (γ₀ + 1) + 2 * m + 1 := hst0_sp
      have h3 : 2 * N₀ * (γ₀ + 1) ≤ (γ₀ + 1) * (4 + 2 * N₀) := by nlinarith
      omega
    exact (by exact_mod_cast hsp2' : (alg3TwoPassWorkingSpace cfg _ : ℝ) ≤ _).trans
      (alg3_space_words_bound cfg hε hε1)

/-! ### Part 3: Concrete Non-Degenerate Joint Non-Vacuity Witness -/

/-- Non-degenerate machine 0 with breakpoints `(1, 1/2)` and `(3, 3/4)` and tail rate `1`. -/
noncomputable def witnessMachine0 : MachineProfile where
  segments := [(1, 1 / 2), (3, 3 / 4)]
  tailRate := 1
  endpoints_strict := by simp
  rates_pos := by simp
  rates_le_one := by simp; norm_num
  tailRate_pos := by norm_num
  tailRate_le_one := le_rfl

/-- Non-degenerate machine 1 with breakpoint `(2, 2/3)` and tail `1`. -/
noncomputable def witnessMachine1 : MachineProfile where
  segments := [(2, 2 / 3)]
  tailRate := 1
  endpoints_strict := by simp
  rates_pos := by simp
  rates_le_one := by simp; norm_num
  tailRate_pos := by norm_num
  tailRate_le_one := le_rfl

/-- Non-degenerate machine 2 (`i = 2 ≥ m₁ = 2`) with rate `1/4 < e₀ = 1/2`, witnessing that
machines beyond the first `m₁` need not satisfy the lower bound `e₀`. -/
noncomputable def witnessMachine2 : MachineProfile where
  segments := [(2, 1 / 4)]
  tailRate := 1 / 2
  endpoints_strict := by simp
  rates_pos := by simp
  rates_le_one := by simp; norm_num
  tailRate_pos := by norm_num
  tailRate_le_one := by norm_num

/-- Non-degenerate 3-machine configuration (`m = 3`, `m₁ = 2`, `e₀ = 1/2`, `totalIntervals = 4`)
satisfying all standing hypotheses of the paper. -/
noncomputable def nonvacuityWitnessCfg : MachineConfig 3 where
  machines := ![witnessMachine0, witnessMachine1, witnessMachine2]
  m₁ := 2
  m₁_pos := by omega
  m₁_le := by omega
  e₀ := 1 / 2
  e₀_pos := by norm_num
  e₀_le_one := by norm_num
  shared_lower_bound := by
    intro i hi
    rw [MachineProfile.hasLowerBound_iff]
    fin_cases i <;> dsimp only at hi ⊢
    · refine ⟨fun s hs => ?_, ?_⟩
      · change s ∈ witnessMachine0.segments at hs
        simp only [witnessMachine0, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> norm_num
      · change (1 / 2 : ℝ) ≤ witnessMachine0.tailRate
        norm_num [witnessMachine0]
    · refine ⟨fun s hs => ?_, ?_⟩
      · change s ∈ witnessMachine1.segments at hs
        simp only [witnessMachine1, List.mem_singleton] at hs
        subst hs; norm_num
      · change (1 / 2 : ℝ) ≤ witnessMachine1.tailRate
        norm_num [witnessMachine1]
    · omega

/-- Four jobs with distinct positive processing times `p = ![1, 2, 3, 5]`. -/
def nonvacuityWitnessP : Fin 4 → ℝ := ![1, 2, 3, 5]

/-- **Joint Non-Vacuity Witness**:
Verifies on the concrete non-degenerate 3-machine (`m₁ = 2 < m = 3`, `e₀ = 1/2`), 4-job
(`p = ![1, 2, 3, 5]`, `pMax = 5`, `pMaxE = 8`, `α = 2`, `ε = 1/2`) instance that:
1. All standing and theorem hypotheses hold jointly with `optMakespan > 0`, and
2. Every headline result (Theorems 3, 4, 5, Corollary 6, Theorems 7 and 8) produces a valid
   `(1 + ε)`-approximate makespan/schedule on this non-degenerate instance. -/
theorem theorem_nonvacuity_witness :
    let cfg := nonvacuityWitnessCfg
    let p := nonvacuityWitnessP
    let ε : ℝ := 1 / 2
    let pMax : ℝ := 5
    let pMaxE : ℝ := 8
    let α : ℝ := 2
    0 < optMakespan cfg p ∧
    (alg1Schedule cfg p (by intro j; fin_cases j <;> norm_num [p, nonvacuityWitnessP]) ε).makespan
      ≤ (1 + ε) * optMakespan cfg p ∧
    (alg2OnePass cfg ε pMax).run (List.ofFn p) ≤ (1 + ε) * optMakespan cfg p ∧
    (alg2TwoPassSchedule cfg p
      (by intro j; fin_cases j <;> norm_num [p, nonvacuityWitnessP]) ε pMax).makespan
      ≤ (1 + ε) * optMakespan cfg p ∧
    (alg2EstOnePass cfg ε α pMaxE).run (List.ofFn p) ≤ (1 + ε) * optMakespan cfg p ∧
    (alg3OnePass cfg ε).run (List.ofFn p) ≤ (1 + ε) * optMakespan cfg p ∧
    (alg3TwoPassSchedule cfg p
      (by intro j; fin_cases j <;> norm_num [p, nonvacuityWitnessP]) ε).makespan
      ≤ (1 + ε) * optMakespan cfg p := by
  intro cfg p ε pMax pMaxE α
  have hp : ∀ j : Fin 4, 0 < p j := by
    intro j; fin_cases j <;> norm_num [p, nonvacuityWitnessP]
  have hε : 0 < ε := by norm_num [ε]
  have hε1 : ε < 1 := by norm_num [ε]
  have hpMax : pMax = univ.sup' univ_nonempty p := by
    apply le_antisymm
    · exact le_sup' p (mem_univ (⟨3, by omega⟩ : Fin 4))
    · rw [Finset.sup'_le_iff]
      intro j _
      fin_cases j <;> norm_num [p, nonvacuityWitnessP, pMax]
  have hopt_pos : 0 < optMakespan cfg p := by
    have hsum := sum_le_mul_optMakespan cfg (fun j => le_of_lt (hp j))
    have hsum_val : ∑ j : Fin 4, p j = 11 := by
      simp [Fin.sum_univ_four, p, nonvacuityWitnessP]; norm_num
    rw [hsum_val] at hsum
    have h3cast : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3cast] at hsum
    linarith
  obtain ⟨_, _, h3all⟩ := theorem_approx_scheme_linear 3 2 (by omega) (by omega) (1 / 2) ε
    (by norm_num) (by norm_num) hε hε1
  have h3 := h3all 4 cfg rfl rfl p hp
  have h4 := theorem_streaming_alg_pmax cfg p hp hε hε1 hpMax
  have h5 := theorem_two_pass_streaming_pmax cfg p hp hε hε1 hpMax
  have h6 := corollary_streaming_alg_pmax_estimate cfg p hp hε hε1 (α := α) (pMaxE := pMaxE)
    (by norm_num [α]) (by rw [← hpMax]; norm_num [pMax, pMaxE])
    (by rw [← hpMax]; norm_num [pMax, pMaxE, α])
  have h7 := theorem_streaming_alg_unknown_pmax cfg p hp hε hε1
  have h8 := theorem_two_pass_streaming_unknown_pmax cfg p hp hε hε1
  exact ⟨hopt_pos, h3.2.1, h4.2.1, h5.2.1, h6.2.1, h7.2.1, h8.2.1⟩

end Papers.arxiv_2204_01970
