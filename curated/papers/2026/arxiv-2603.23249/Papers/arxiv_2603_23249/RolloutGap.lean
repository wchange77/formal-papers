module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_23249.RolloutOptimality
public import Papers.arxiv_2603_23249.LongestDirectedDistance

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Transitive Reduction Makespan Invariance, Strengthened Theorem 1, and Greedy Optimality Gaps

Formalization under standard Lean axioms of:
1. Minimum feasible makespan invariance under transitive reduction
   (`eliminatedProblem_minMakespan`).
2. Extraction of per-task pool compatibility from any feasible schedule
   (`exists_compat_of_exists_feasibleSchedule`).
3. Strengthened Theorem 1 (`\label{thm1}`, Section 4.2) under schedule feasibility without an
   auxiliary compatibility hypothesis, quantifying over arbitrary greedy tie-breaking and explicit
   reachable SGS schedule sets (`theorem1_part1_of_feasible`, `theorem1_part2_image`,
   `theorem1_part3_allGreedy`).
4. Strengthened Theorem 1(4) covering arbitrary no-skip greedy rollouts and establishing a
   strictly positive optimality gap for `alg2NoSkipGreedySchedule` on `counterexampleP0`
   (`IsAlg2NoSkipGreedyStep`, `IsAlg2NoSkipGreedyRolloutFrom`, `IsAlg2NoSkipGreedyRollout`,
   `IsAlg2NoSkipGreedyRollout.to_noSkipRollout`, `theorem1_part4_allNoSkipGreedy`).
5. Constructive step-score greedy schedule map (`stepScoreGreedyStep`, `stepScoreGreedySteps`,
   `stepScoreGreedySchedule`) and strictly positive optimality gap on `counterexampleP0` under any
   non-decreasing or constant skip score (`exists_isStepScoreGreedyRollout`,
   `makespan_stepScoreGreedySchedule_gt_of_monotone_skip`,
   `optimalityGap_stepScoreGreedy_monotone_skip_pos`,
   `optimalityGap_stepScoreGreedy_const_skip_pos`).

## Source correspondence

- `DAG_scheduling-arxiv.tex`:
  - Section 4.2, Theorem 1 (`\label{thm1}`, lines 630–761): `theorem1_part1_of_feasible`,
    `theorem1_part2_image`, `theorem1_part3_allGreedy`, `theorem1_part4_allNoSkipGreedy`.
  - Section 4.3 (lines 790–801) & Appendix F.1 (lines 1815–1817): `eliminatedProblem_minMakespan`.
  - Section 5.3 (line 951) & Fig. 5 (`\label{fig:counter-fixskip}`, lines 955–960):
    `stepScoreGreedyStep`, `stepScoreGreedySteps`, `stepScoreGreedySchedule`,
    `exists_isStepScoreGreedyRollout`, `makespan_stepScoreGreedySchedule_gt_of_monotone_skip`,
    `optimalityGap_stepScoreGreedy_monotone_skip_pos`,
    `optimalityGap_stepScoreGreedy_const_skip_pos`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_23249

open Finset Function Relation

section TransitiveReductionAndCompatibility

variable {V C : Type*} {r : ℕ}

/-- Minimum feasible makespan is invariant under replacing `P.dag` with its transitive reduction
`eliminatedProblem P`. -/
theorem eliminatedProblem_minMakespan [Fintype V] [DecidableEq C] {P : Problem V C r}
    (hP : P.IsWellFormed) : minMakespan (eliminatedProblem P) = minMakespan P := by
  rw [minMakespan_def, minMakespan_def]
  congr 1
  ext t
  simp only [Set.mem_image, Set.mem_ofPred_eq, eliminatedProblem_isFeasibleSchedule_iff hP,
    eliminatedProblem_makespan]

/-- Every well-formed scheduling instance admitting a feasible schedule has at least one
compatible resource pool `c` for every task `v`. -/
theorem exists_compat_of_exists_feasibleSchedule [Fintype V] [DecidableEq C]
    {P : Problem V C r} (hP : P.IsWellFormed)
    (hfeas : ∃ x : Schedule V C, IsFeasibleSchedule P x) :
    ∀ v : V, ∃ c : C, IsActionCompatible P (v, c) := by
  obtain ⟨x, hx⟩ := hfeas
  intro v
  have hact : 0 < P.actualTime v (x.pool v) :=
    P.actualTime_pos (hP.baseTime_pos v) (hx.compat_pos v)
  have hv_run : v ∈ runningTasks P x (x.start v) (x.pool v) :=
    (mem_runningTasks P x (x.start v) (x.pool v) v).mpr
      ⟨rfl, le_rfl, by rw [Schedule.endTime_def]; linarith⟩
  refine ⟨x.pool v, fun l ↦ ?_, hx.compat_pos v⟩
  exact (Finset.single_le_sum (fun u _ ↦ hP.demand_nonneg u l) hv_run).trans
    (hx.cap (hx.start_nonneg v) (x.pool v) l)

end TransitiveReductionAndCompatibility

section StrengthenedTheorem1

variable {V C : Type*} {r : ℕ}

/-- Strengthened Theorem 1(1): under schedule feasibility alone, every valid Algorithm 2 rollout
(both `Sampling` and arbitrary-tie-breaking `Greedy`) has length at most `2 * Fintype.card V` and
produces a feasible schedule, and `alg2GreedySchedule` is realized by a valid greedy rollout. -/
theorem theorem1_part1_of_feasible [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [LinearOrder V] [LinearOrder C] {P : Problem V C r} (hP : P.IsWellFormed)
    (hfeas : ∃ x : Schedule V C, IsFeasibleSchedule P x)
    (defaultPool : C) (u : V → C → ℝ) (ψ : SkipParams) :
    (∀ ω : List (ExtendedAction V C), IsAlg2Rollout P defaultPool ω →
      ω.length ≤ 2 * Fintype.card V ∧
        IsFeasibleSchedule P (alg2RolloutSchedule P defaultPool ω)) ∧
    (∀ ω : List (ExtendedAction V C), IsAlg2GreedyRollout P defaultPool u ψ ω →
      ω.length ≤ 2 * Fintype.card V ∧
        IsFeasibleSchedule P (alg2RolloutSchedule P defaultPool ω)) ∧
    (∃ ω : List (ExtendedAction V C), IsAlg2GreedyRollout P defaultPool u ψ ω ∧
      ω.length ≤ 2 * Fintype.card V ∧
      alg2GreedySchedule P defaultPool u ψ = alg2RolloutSchedule P defaultPool ω ∧
      IsFeasibleSchedule P (alg2GreedySchedule P defaultPool u ψ)) := by
  have hcompat := exists_compat_of_exists_feasibleSchedule hP hfeas
  obtain ⟨h1, h3⟩ := theorem1_part1 hP hcompat defaultPool u ψ
  exact ⟨h1, fun ω hω ↦ h1 ω hω.isAlg2Rollout, h3⟩

/-- Strengthened Theorem 1(2): in `Sampling` mode, every schedule in the reachable SGS image
`reachableSchedules (IsFeasibleOrder P) (sgsSchedule P)` receives strictly positive probability,
every feasible order admits a strictly order-matching schedule of positive probability, and a
reachable SGS schedule attains `minMakespan P` with positive probability. -/
theorem theorem1_part2_image [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [LinearOrder V] {P : Problem V C r} (hP : P.IsWellFormed)
    (hfeas : ∃ x : Schedule V C, IsFeasibleSchedule P x)
    (defaultPool : C) (u : V → C → ℝ) (ψ : SkipParams) :
    (∀ x ∈ reachableSchedules (IsFeasibleOrder P) (sgsSchedule P),
      0 < alg2ScheduleProb P defaultPool u ψ x) ∧
    (∀ w : ScheduleOrder V C, IsFeasibleOrder P w →
      ∃ x : Schedule V C, IsFeasibleSchedule P x ∧ extractOrder x = w ∧
        0 < alg2ScheduleProb P defaultPool u ψ x) ∧
    (∃ xStar ∈ reachableSchedules (IsFeasibleOrder P) (sgsSchedule P),
      IsFeasibleSchedule P xStar ∧ makespan P xStar = minMakespan P ∧
      (∀ x : Schedule V C, IsFeasibleSchedule P x → makespan P xStar ≤ makespan P x) ∧
      0 < alg2ScheduleProb P defaultPool u ψ xStar) := by
  obtain ⟨h1, h2, wStar, hwStar, hmin, hopt, hprob⟩ := theorem1_part2 hP hfeas defaultPool u ψ
  refine ⟨?_, h2, sgsSchedule P wStar, ⟨wStar, hwStar, rfl⟩,
    isFeasibleSchedule_sgsSchedule hP hwStar, hmin, hopt, hprob⟩
  rintro x ⟨w, hw, rfl⟩
  exact (h1 w hw).1

private lemma mem_taskVertices_of_mem_task_gap {ω : List (ExtendedAction V C)} {v : V} {c : C}
    (hm : .task v c ∈ ω) : v ∈ ExtendedAction.taskVertices ω := by
  induction ω with
  | nil => simp at hm
  | cons a l ih =>
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp
    · cases a <;> simp [ih hm']

private lemma taskVertices_append_gap (ω₁ ω₂ : List (ExtendedAction V C)) :
    ExtendedAction.taskVertices (ω₁ ++ ω₂) =
      ExtendedAction.taskVertices ω₁ ++ ExtendedAction.taskVertices ω₂ := by
  induction ω₁ with
  | nil => rfl
  | cons a l ih => cases a <;> simp [ih]

private lemma task_notMem_prefix_of_nodup_gap {ω₁ ω₂ : List (ExtendedAction V C)}
    {v : V} {c₁ c₂ : C}
    (hnd : (ExtendedAction.taskVertices (ω₁ ++ .task v c₁ :: ω₂)).Nodup) :
    .task v c₂ ∉ ω₁ := by
  intro hm
  have h1 : v ∈ ExtendedAction.taskVertices ω₁ := mem_taskVertices_of_mem_task_gap hm
  rw [taskVertices_append_gap, ExtendedAction.taskVertices_cons_task] at hnd
  exact (List.nodup_append.mp hnd).2.2 v h1 v List.mem_cons_self rfl

private lemma idxOf_append_cons_eq_length_gap [DecidableEq V] [DecidableEq C]
    {pfx sfx : List (ExtendedAction V C)} {a : ExtendedAction V C} (ha : a ∉ pfx) :
    (pfx ++ a :: sfx).idxOf a = pfx.length := by
  induction pfx with
  | nil => simp
  | cons b l ih =>
    simp only [List.mem_cons, not_or] at ha
    have hne : b ≠ a := Ne.symm ha.1
    simp [hne, ih ha.2]

private lemma length_le_idxOf_append_cons_gap [DecidableEq V] [DecidableEq C]
    {pfx sfx : List (ExtendedAction V C)} {a b : ExtendedAction V C}
    (hnp : b ∉ pfx) (hne : b ≠ a) :
    pfx.length + 1 ≤ (pfx ++ a :: sfx).idxOf b := by
  induction pfx with
  | nil => simp [hne.symm]
  | cons c l ih =>
    simp only [List.mem_cons, not_or] at hnp
    have hnc : c ≠ b := Ne.symm hnp.1
    simp only [List.cons_append, List.idxOf_cons, beq_iff_eq, hnc, ↓reduceIte, List.length_cons]
    exact Nat.succ_le_succ (ih hnp.2)

private lemma idxOf_lt_length_append_cons_gap [DecidableEq V] [DecidableEq C]
    {pfx sfx : List (ExtendedAction V C)} {a b : ExtendedAction V C} (hms : b ∈ sfx) :
    (pfx ++ a :: sfx).idxOf b < (pfx ++ a :: sfx).length :=
  List.idxOf_lt_length_iff.mpr (List.mem_append_right _ (List.mem_cons_of_mem a hms))

private lemma exists_optimal_sgsSchedule_gap [Fintype V] [DecidableEq C] [Finite C]
    {P : Problem V C r} (hP : P.IsWellFormed)
    (hfeas : ∃ x : Schedule V C, IsFeasibleSchedule P x) :
    ∃ wStar : ScheduleOrder V C,
      IsFeasibleOrder P wStar ∧
      (∀ x : Schedule V C, IsFeasibleSchedule P x →
        makespan P (sgsSchedule P wStar) ≤ makespan P x) ∧
      makespan P (sgsSchedule P wStar) = minMakespan P := by
  classical
  obtain ⟨xOpt, hxOpt, hopt⟩ := exists_optimal_feasibleSchedule hP hfeas
  obtain ⟨linV, -⟩ := Digraph.isAcyclic_iff_exists_linearOrder.mp hP.isAcyclic
  let wStar := @extractOrder V C _ (Classical.decEq V) _ linV xOpt
  have hwStar : IsFeasibleOrder P wStar :=
    @isFeasibleOrder_extractOrder V C r _ (Classical.decEq V) _ linV P xOpt hP hxOpt
  have hcomp : IsOrderCompatible xOpt wStar :=
    @isOrderCompatible_extractOrder V C _ (Classical.decEq V) _ linV xOpt
  have hdom := (sgsSchedule_dominates_compatible hP hwStar hxOpt hcomp).2
  have hle_all : ∀ x : Schedule V C, IsFeasibleSchedule P x →
      makespan P (sgsSchedule P wStar) ≤ makespan P x := fun x hx ↦ hdom.trans (hopt x hx)
  refine ⟨wStar, hwStar, hle_all, le_antisymm ?_
    (minMakespan_le_makespan hP (isFeasibleSchedule_sgsSchedule hP hwStar))⟩
  rw [minMakespan_def]
  refine le_csInf ⟨makespan P xOpt, xOpt, hxOpt, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hle_all x hx

private lemma exists_strictMax_params_of_rollout [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] [Nonempty V] {P : Problem V C r} (hP : P.IsWellFormed) (defaultPool : C)
    {ωStar : List (ExtendedAction V C)} (hωStar : IsAlg2Rollout P defaultPool ωStar) :
    ∃ (u : V → C → ℝ) (ψ : SkipParams),
      ψ.IsPositive ∧
      ∀ (pfx : List (ExtendedAction V C)) (a : ExtendedAction V C)
        (sfx : List (ExtendedAction V C)), ωStar = pfx ++ a :: sfx →
        let st := alg2RunTrace P (initPartialSchedule defaultPool) pfx
        ∀ b ∈ eligibleActions P st, b ≠ a →
          actionScore (Fintype.card V) u ψ pfx.length b <
            actionScore (Fintype.card V) u ψ pfx.length a := by
  have hn : 0 < Fintype.card V := Fintype.card_pos
  let n : ℕ := Fintype.card V
  let N : ℕ := ωStar.length
  let ψ : SkipParams := SkipParams.default
  have hψ : ψ.IsPositive := SkipParams.isPositive_default
  have hanti := skipScore_strictAnti hn hψ
  let diffs : Finset ℝ := (Finset.range (N - 1)).image fun k ↦
    skipScore n ψ k - skipScore n ψ (k + 1)
  let Δ : ℝ := if hd : diffs.Nonempty then diffs.min' hd else 1
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ]
    split_ifs with hd
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem diffs hd)
      rw [← hk]
      exact skipScore_sub_succ_pos hn hψ k
    · exact one_pos
  have hΔ_le : ∀ k : ℕ, k + 1 < N → Δ ≤ skipScore n ψ k - skipScore n ψ (k + 1) := by
    intro k hk
    have hk_mem : skipScore n ψ k - skipScore n ψ (k + 1) ∈ diffs :=
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    have hd : diffs.Nonempty := ⟨_, hk_mem⟩
    dsimp only [Δ]
    rw [dite_eq_left hd]
    exact Finset.min'_le diffs _ hk_mem
  let ε : ℝ := Δ / 4
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  let u : V → C → ℝ := fun v c ↦
    if (.task v c) ∈ ωStar then skipScore n ψ (ωStar.idxOf (.task v c)) + 2 * ε
    else skipScore n ψ N - 2 * ε
  have hnd_verts : (ExtendedAction.taskVertices ωStar).Nodup :=
    (hωStar.isExtendedActionSeq hP).2.1
  refine ⟨u, ψ, hψ, fun pfx a sfx heq b hb_elig hba ↦ ?_⟩
  let st := alg2RunTrace P (initPartialSchedule defaultPool) pfx
  have hvalid_pfx : IsAlg2StepsValid P (initPartialSchedule defaultPool) pfx :=
    ((isAlg2StepsValid_append P (initPartialSchedule defaultPool) pfx (a :: sfx)).mp
      (heq ▸ hωStar.1)).1
  have hdone_pfx : st.done = (ExtendedAction.taskVertices pfx).toFinset := by
    dsimp only [st]
    rw [hvalid_pfx.done_eq, initPartialSchedule_done, Finset.empty_union]
  have ht_lt_N : pfx.length < N := by
    dsimp only [N]; rw [heq, List.length_append, List.length_cons]; omega
  have hnot_pfx : ∀ v c, b = .task v c → .task v c ∉ pfx := by
    rintro v c rfl hmem
    have hv_elig := ((mem_eligibleActions P st (.task v c)).mp hb_elig).1
    apply hv_elig
    rw [hdone_pfx, List.mem_toFinset, ExtendedAction.taskVertices_eq_map_fst, List.mem_map]
    exact ⟨(v, c), ExtendedAction.mem_taskActions_iff.mpr hmem, rfl⟩
  cases a with
  | skip =>
    cases b with
    | skip => exact (hba rfl).elim
    | task v c =>
      rw [actionScore_task, actionScore_skip]
      by_cases hmem : (.task v c) ∈ ωStar
      · have hm_pfx := hnot_pfx v c rfl
        have hm_sfx : (.task v c) ∈ sfx := by
          rw [heq] at hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · exact (hm_pfx h1).elim
          · rcases List.mem_cons.mp h2 with h3 | h4
            · exact (hba h3).elim
            · exact h4
        let j := ωStar.idxOf (.task v c)
        have hj_ge : pfx.length + 1 ≤ j := by
          dsimp only [j]; rw [heq]
          exact length_le_idxOf_append_cons_gap hm_pfx hba
        have hj_lt : j < N := by
          dsimp only [j, N]; rw [heq]
          exact idxOf_lt_length_append_cons_gap hm_sfx
        have hle_score : skipScore n ψ j ≤ skipScore n ψ (pfx.length + 1) :=
          hanti.antitone hj_ge
        have hgap := hΔ_le pfx.length (by omega)
        dsimp only [u]
        rw [ite_eq_left hmem]
        dsimp only [ε] at hε_pos ⊢
        linarith
      · dsimp only [u]
        rw [ite_eq_right hmem]
        have hle_score : skipScore n ψ N ≤ skipScore n ψ pfx.length :=
          hanti.antitone ht_lt_N.le
        linarith
  | task vt ct =>
    have hmem_a : (.task vt ct) ∈ ωStar := by
      rw [heq]; exact List.mem_append_right _ List.mem_cons_self
    have hidx_a : ωStar.idxOf (.task vt ct) = pfx.length := by
      rw [heq]
      exact idxOf_append_cons_eq_length_gap
        (task_notMem_prefix_of_nodup_gap (heq ▸ hnd_verts))
    have hscore_a : actionScore n u ψ pfx.length (.task vt ct) =
        skipScore n ψ pfx.length + 2 * ε := by
      rw [actionScore_task]
      dsimp only [u]
      rw [ite_eq_left hmem_a, hidx_a]
    rw [hscore_a]
    cases b with
    | skip =>
      rw [actionScore_skip]
      linarith
    | task v c =>
      rw [actionScore_task]
      by_cases hmem : (.task v c) ∈ ωStar
      · have hm_pfx := hnot_pfx v c rfl
        have hm_sfx : (.task v c) ∈ sfx := by
          rw [heq] at hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · exact (hm_pfx h1).elim
          · rcases List.mem_cons.mp h2 with h3 | h4
            · exact (hba h3).elim
            · exact h4
        let j := ωStar.idxOf (.task v c)
        have hj_gt : pfx.length < j := by
          dsimp only [j]; rw [heq]
          exact Nat.lt_of_succ_le (length_le_idxOf_append_cons_gap hm_pfx hba)
        have hlt_score : skipScore n ψ j < skipScore n ψ pfx.length := hanti hj_gt
        dsimp only [u]
        rw [ite_eq_left hmem]
        linarith
      · dsimp only [u]
        rw [ite_eq_right hmem]
        have hle_score : skipScore n ψ N ≤ skipScore n ψ pfx.length :=
          hanti.antitone ht_lt_N.le
        linarith

/-- Strengthened Theorem 1(3): there exist static task scores `u` and positive skip parameters
`ψ` such that `alg2GreedySchedule P defaultPool u ψ` achieves `minMakespan P` AND every valid
greedy rollout `ω` (under arbitrary tie-breaking) realizes the exact same optimal schedule. -/
theorem theorem1_part3_allGreedy [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [LinearOrder V] [LinearOrder C] {P : Problem V C r} (hP : P.IsWellFormed)
    (hfeas : ∃ x : Schedule V C, IsFeasibleSchedule P x) (defaultPool : C) :
    ∃ (u : V → C → ℝ) (ψ : SkipParams),
      ψ.IsPositive ∧
      IsFeasibleSchedule P (alg2GreedySchedule P defaultPool u ψ) ∧
      makespan P (alg2GreedySchedule P defaultPool u ψ) = minMakespan P ∧
      (∀ x : Schedule V C, IsFeasibleSchedule P x →
        makespan P (alg2GreedySchedule P defaultPool u ψ) ≤ makespan P x) ∧
      (∀ ω : List (ExtendedAction V C), IsAlg2GreedyRollout P defaultPool u ψ ω →
        alg2RolloutSchedule P defaultPool ω = alg2GreedySchedule P defaultPool u ψ ∧
        IsFeasibleSchedule P (alg2RolloutSchedule P defaultPool ω) ∧
        makespan P (alg2RolloutSchedule P defaultPool ω) = minMakespan P) := by
  by_cases hneV : Nonempty V
  · obtain ⟨wStar, hwStar, hopt, hmin⟩ := exists_optimal_sgsSchedule_gap hP hfeas
    obtain ⟨ωStar, hωStar, hωStar_eq⟩ := exists_isAlg2Rollout_eq_sgsSchedule hP hwStar defaultPool
    obtain ⟨u, ψ, hψ, hstrict⟩ := exists_strictMax_params_of_rollout hP defaultPool hωStar
    obtain ⟨_, huniq, hgreedy⟩ := alg2Greedy_eq_of_strictMax defaultPool u ψ hωStar hstrict
    have hsched_eq : alg2GreedySchedule P defaultPool u ψ = sgsSchedule P wStar :=
      hgreedy.trans hωStar_eq
    have hfeas_g : IsFeasibleSchedule P (alg2GreedySchedule P defaultPool u ψ) :=
      hsched_eq ▸ isFeasibleSchedule_sgsSchedule hP hwStar
    have hmin_g : makespan P (alg2GreedySchedule P defaultPool u ψ) = minMakespan P := by
      rw [hsched_eq, hmin]
    have hopt_g : ∀ x : Schedule V C, IsFeasibleSchedule P x →
        makespan P (alg2GreedySchedule P defaultPool u ψ) ≤ makespan P x := by
      rw [hsched_eq]; exact hopt
    refine ⟨u, ψ, hψ, hfeas_g, hmin_g, hopt_g, fun ω hω ↦ ?_⟩
    have hroll_eq : alg2RolloutSchedule P defaultPool ω =
        alg2GreedySchedule P defaultPool u ψ := by
      rw [huniq ω hω, ← hgreedy]
    exact ⟨hroll_eq, hroll_eq ▸ hfeas_g, hroll_eq ▸ hmin_g⟩
  · have hmk_zero : ∀ x : Schedule V C, makespan P x = 0 := fun x ↦ by
      rw [makespan_def, dite_eq_right hneV]
    have hmin_zero : minMakespan P = 0 := by
      obtain ⟨x₀, hx₀⟩ := hfeas
      have hset : makespan P '' {x | IsFeasibleSchedule P x} = {0} := by
        ext t
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ hmk_zero x, fun ht ↦ ⟨x₀, hx₀, ht ▸ hmk_zero x₀⟩⟩
      rw [minMakespan_def, hset, csInf_singleton]
    have hcompat := exists_compat_of_exists_feasibleSchedule hP hfeas
    let u : V → C → ℝ := fun _ _ ↦ 0
    let ψ : SkipParams := SkipParams.default
    have hfeas_g : IsFeasibleSchedule P (alg2GreedySchedule P defaultPool u ψ) :=
      alg2GreedySchedule_isFeasibleSchedule hP hcompat defaultPool u ψ
    refine ⟨u, ψ, SkipParams.isPositive_default, hfeas_g,
      (hmk_zero _).trans hmin_zero.symm, fun x _ ↦ by rw [hmk_zero, hmk_zero], fun ω hω ↦ ?_⟩
    cases ω with
    | nil =>
      have hcard0 : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hneV)
      have hsched_eq : alg2RolloutSchedule P defaultPool [] =
          alg2GreedySchedule P defaultPool u ψ := by
        simp [alg2RolloutSchedule_def, alg2GreedySchedule_def, hcard0]
      exact ⟨hsched_eq, hsched_eq ▸ hfeas_g, (hmk_zero _).trans hmin_zero.symm⟩
    | cons a ω' =>
      have hdone_univ : (initPartialSchedule (V := V) defaultPool).done = Finset.univ := by
        ext v; exact (hneV ⟨v⟩).elim
      exact (hω.1 hdone_univ).elim

end StrengthenedTheorem1

section StrengthenedTheorem1Part4

variable {V C : Type*} {r : ℕ}

/-- Greedy action selection predicate at `(k, st)` when `a_skip` is removed from the action
space (`noSkipEligibleActions`). -/
@[expose] def IsAlg2NoSkipGreedyStep [Fintype V] [Fintype C] [DecidableEq C]
    (P : Problem V C r) (st : PartialSchedule V C) (u : V → C → ℝ) (ψ : SkipParams) (k : ℕ)
    (a : ExtendedAction V C) : Prop :=
  a ∈ noSkipEligibleActions P st ∧
    ∀ b ∈ noSkipEligibleActions P st,
      actionScore (Fintype.card V) u ψ k b ≤ actionScore (Fintype.card V) u ψ k a

@[simp, grind =] theorem isAlg2NoSkipGreedyStep_iff [Fintype V] [Fintype C] [DecidableEq C]
    {P : Problem V C r} {st : PartialSchedule V C} {u : V → C → ℝ} {ψ : SkipParams} {k : ℕ}
    {a : ExtendedAction V C} :
    IsAlg2NoSkipGreedyStep P st u ψ k a ↔
      a ∈ noSkipEligibleActions P st ∧
        ∀ b ∈ noSkipEligibleActions P st,
          actionScore (Fintype.card V) u ψ k b ≤ actionScore (Fintype.card V) u ψ k a := .rfl

/-- Greedy rollout predicate for Algorithm 2 with `a_skip` removed, starting from `(k, st)`. -/
@[expose] def IsAlg2NoSkipGreedyRolloutFrom [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (P : Problem V C r) (u : V → C → ℝ) (ψ : SkipParams) :
    ℕ → PartialSchedule V C → List (ExtendedAction V C) → Prop
  | _, st, [] => st.done = Finset.univ
  | k, st, a :: ω => st.done ≠ Finset.univ ∧
      IsAlg2NoSkipGreedyStep P st u ψ k a ∧
      IsAlg2NoSkipGreedyRolloutFrom P u ψ (k + 1) (applyExtendedAction P st a) ω

@[simp, grind =] theorem isAlg2NoSkipGreedyRolloutFrom_nil [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] (P : Problem V C r) (u : V → C → ℝ) (ψ : SkipParams)
    (k : ℕ) (st : PartialSchedule V C) :
    IsAlg2NoSkipGreedyRolloutFrom P u ψ k st [] ↔ st.done = Finset.univ := .rfl

@[simp, grind =] theorem isAlg2NoSkipGreedyRolloutFrom_cons [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] (P : Problem V C r) (u : V → C → ℝ) (ψ : SkipParams)
    (k : ℕ) (st : PartialSchedule V C) (a : ExtendedAction V C)
    (ω : List (ExtendedAction V C)) :
    IsAlg2NoSkipGreedyRolloutFrom P u ψ k st (a :: ω) ↔
      st.done ≠ Finset.univ ∧ IsAlg2NoSkipGreedyStep P st u ψ k a ∧
        IsAlg2NoSkipGreedyRolloutFrom P u ψ (k + 1)
          (applyExtendedAction P st a) ω := .rfl

/-- Complete no-skip `Greedy` rollout from `initPartialSchedule defaultPool`. -/
@[expose] def IsAlg2NoSkipGreedyRollout [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (defaultPool : C) (u : V → C → ℝ) (ψ : SkipParams)
    (ω : List (ExtendedAction V C)) : Prop :=
  IsAlg2NoSkipGreedyRolloutFrom P u ψ 0 (initPartialSchedule defaultPool) ω

theorem isAlg2NoSkipGreedyRollout_iff [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {defaultPool : C} {u : V → C → ℝ} {ψ : SkipParams}
    {ω : List (ExtendedAction V C)} :
    IsAlg2NoSkipGreedyRollout P defaultPool u ψ ω ↔
      IsAlg2NoSkipGreedyRolloutFrom P u ψ 0 (initPartialSchedule defaultPool) ω := .rfl

/-- Every valid no-skip greedy rollout from `(k, st)` is a valid no-skip rollout from `st`. -/
theorem IsAlg2NoSkipGreedyRolloutFrom.to_noSkipRolloutFrom [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] {P : Problem V C r} {u : V → C → ℝ} {ψ : SkipParams}
    {k : ℕ} {st : PartialSchedule V C} {ω : List (ExtendedAction V C)}
    (hω : IsAlg2NoSkipGreedyRolloutFrom P u ψ k st ω) :
    IsAlg2NoSkipRolloutFrom P st ω := by
  induction ω generalizing k st with
  | nil => exact hω
  | cons a ω ih =>
    rcases hω with ⟨hne, hg, hr⟩
    exact ⟨hne, (mem_noSkipEligibleActions P st a).mp hg.1, ih hr⟩

/-- Every complete no-skip greedy rollout is a valid no-skip Algorithm 2 rollout. -/
theorem IsAlg2NoSkipGreedyRollout.to_noSkipRollout [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] {P : Problem V C r} {defaultPool : C} {u : V → C → ℝ} {ψ : SkipParams}
    {ω : List (ExtendedAction V C)} (hω : IsAlg2NoSkipGreedyRollout P defaultPool u ψ ω) :
    IsAlg2NoSkipRollout P defaultPool ω :=
  IsAlg2NoSkipGreedyRolloutFrom.to_noSkipRolloutFrom hω

/-- Strengthened Theorem 1(4): on `counterexampleP0`, every valid no-skip greedy rollout (for any
scores `u`, skip parameters `ψ`, and tie-breaking rule) outputs `x0P0` with makespan `4`, and
`alg2NoSkipGreedySchedule` incurs a strictly positive optimality gap (`4 / 5 > 0`). -/
theorem theorem1_part4_allNoSkipGreedy :
    (∀ (u : Fin 8 → Unit → ℝ) (ψ : SkipParams) (ω : List (ExtendedAction (Fin 8) Unit)),
      IsAlg2NoSkipGreedyRollout counterexampleP0 () u ψ ω →
      alg2RolloutSchedule counterexampleP0 () ω = x0P0 ∧
        makespan counterexampleP0 (alg2RolloutSchedule counterexampleP0 () ω) = 4) ∧
    0 < optimalityGap counterexampleP0
      (fun _ : (Fin 8 → Unit → ℝ) × SkipParams ↦ True)
      (fun p ↦ alg2NoSkipGreedySchedule counterexampleP0 () p.1 p.2) := by
  refine ⟨fun u ψ ω hω ↦ ?_, ?_⟩
  · have hns : IsAlg2NoSkipRollout counterexampleP0 () ω := hω.to_noSkipRollout
    have hseq : IsActionSeq counterexampleP0 (ExtendedAction.taskActions ω) :=
      (hns.to_alg2Rollout.isExtendedActionSeq counterexampleP0_isWellFormed).isActionSeq_taskActions
    have hsched : alg2RolloutSchedule counterexampleP0 () ω = x0P0 :=
      hns.toSchedule_eq_listSchedule.trans (listSchedule_counterexampleP0_eq_x0P0 hseq)
    exact ⟨hsched, hsched ▸ makespan_x0P0⟩
  · let valid : (Fin 8 → Unit → ℝ) × SkipParams → Prop := fun _ ↦ True
    let S : (Fin 8 → Unit → ℝ) × SkipParams → Schedule (Fin 8) Unit :=
      fun p ↦ alg2NoSkipGreedySchedule counterexampleP0 () p.1 p.2
    let p₀ : (Fin 8 → Unit → ℝ) × SkipParams := (fun _ _ ↦ 0, SkipParams.default)
    have hne :
        (makespan counterexampleP0 '' reachableSchedules valid S).Nonempty :=
      ⟨makespan counterexampleP0 (S p₀), S p₀, ⟨p₀, trivial, rfl⟩, rfl⟩
    have hge4 : 4 ≤ generatorMinMakespan counterexampleP0 valid S := by
      rw [generatorMinMakespan_def]
      refine le_csInf hne ?_
      rintro _ ⟨x, ⟨p, _, rfl⟩, rfl⟩
      exact (theorem1_part4 p.1 p.2).2.2.2.1.ge
    rw [optimalityGap_def, minMakespan_counterexampleP0]
    linarith

end StrengthenedTheorem1Part4

section StepScoreGreedyConstructive

variable {V C : Type*} {r : ℕ}

private noncomputable def gapCompletedSet (P : Problem V C r)
    (st : PartialSchedule V C) : Finset V :=
  @Finset.filter _ (fun u ↦ st.start u + P.actualTime u (st.pool u) ≤ st.tCur)
    (Classical.decPred _) st.done

private lemma mem_gapCompletedSet {P : Problem V C r}
    {st : PartialSchedule V C} {u : V} :
    u ∈ gapCompletedSet P st ↔
      u ∈ st.done ∧ st.start u + P.actualTime u (st.pool u) ≤ st.tCur := by
  simp only [gapCompletedSet, @Finset.mem_filter _ _ (Classical.decPred _)]

private noncomputable def gapRolloutPotential [Fintype V] (P : Problem V C r)
    (st : PartialSchedule V C) : ℕ :=
  (Fintype.card V - st.done.card) + (Fintype.card V - (gapCompletedSet P st).card)

private lemma gapRolloutPotential_le [Fintype V] (P : Problem V C r)
    (st : PartialSchedule V C) : gapRolloutPotential P st ≤ 2 * Fintype.card V := by
  dsimp only [gapRolloutPotential]; omega

private lemma done_eq_univ_of_gapRolloutPotential_zero [Fintype V] {P : Problem V C r}
    {st : PartialSchedule V C} (hpot : gapRolloutPotential P st ≤ 0) :
    st.done = Finset.univ :=
  Finset.eq_univ_of_card st.done
    (le_antisymm (Finset.card_le_univ _) (by dsimp only [gapRolloutPotential] at hpot; omega))

private lemma gapRolloutPotential_lt_applyExtendedAction [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {st : PartialSchedule V C} (hne : st.done ≠ Finset.univ)
    {a : ExtendedAction V C} (ha : IsExtendedActionEligible P st a) :
    gapRolloutPotential P (applyExtendedAction P st a) < gapRolloutPotential P st := by
  have hlt_done := (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)).trans_eq Finset.card_univ
  cases a with
  | task v c =>
    have hle : (gapCompletedSet P st).card ≤
        (gapCompletedSet P (dispatchStep st v c)).card :=
      Finset.card_le_card fun u hu ↦
        let ⟨hd, he⟩ := mem_gapCompletedSet.mp hu
        mem_gapCompletedSet.mpr ⟨Finset.mem_insert_of_mem hd,
          by simpa [show u ≠ v from fun h ↦ ha.1 (h ▸ hd)] using he⟩
    dsimp only [gapRolloutPotential]
    rw [applyExtendedAction_task, dispatchStep_done, Finset.card_insert_of_notMem ha.1]; omega
  | skip =>
    obtain ⟨w, hw_done, _, _, hw_eq⟩ := exists_running_endTime_eq_nextCompletionTime ha
    have hlt : (gapCompletedSet P st).card <
        (gapCompletedSet P (advanceStep P st)).card :=
      Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun u hu ↦
        let ⟨hd, he⟩ := mem_gapCompletedSet.mp hu
        mem_gapCompletedSet.mpr ⟨hd, he.trans (tCur_le_nextCompletionTime P st)⟩).mpr
        ⟨w, mem_gapCompletedSet.mpr ⟨hw_done, by simp [hw_eq]⟩,
          fun hm ↦ by linarith [(mem_gapCompletedSet.mp hm).2]⟩
    have := Finset.card_le_univ (gapCompletedSet P (advanceStep P st))
    dsimp only [gapRolloutPotential]
    rw [applyExtendedAction_skip, advanceStep_done]; omega

/-- Deterministic greedy action selection at `(k, st)` under step-dependent skip score `uSkip`,
static task scores `u`, and tie-breaking linear order `tieOrder`. -/
noncomputable def stepScoreGreedyStep [Fintype V] [Fintype C] [DecidableEq C]
    (tieOrder : LinearOrder (ExtendedAction V C)) (P : Problem V C r)
    (st : PartialSchedule V C) (uSkip : ℕ → ℝ) (u : V → C → ℝ) (k : ℕ) :
    Option (ExtendedAction V C) :=
  let S := eligibleActions P st
  let s := stepActionScore uSkip u k
  let W := @Finset.filter _ (fun a ↦ ∀ b ∈ S, s b ≤ s a) (Classical.decPred _) S
  if hw : W.Nonempty then some (@Finset.max' _ tieOrder W hw) else none

lemma stepScoreGreedyStep_def [Fintype V] [Fintype C] [DecidableEq C]
    (tieOrder : LinearOrder (ExtendedAction V C)) (P : Problem V C r)
    (st : PartialSchedule V C) (uSkip : ℕ → ℝ) (u : V → C → ℝ) (k : ℕ) :
    stepScoreGreedyStep tieOrder P st uSkip u k =
      let S := eligibleActions P st
      let s := stepActionScore uSkip u k
      let W := @Finset.filter _ (fun a ↦ ∀ b ∈ S, s b ≤ s a) (Classical.decPred _) S
      if hw : W.Nonempty then some (@Finset.max' _ tieOrder W hw) else none := by
  rw [stepScoreGreedyStep]

/-- When `eligibleActions P st` is nonempty, `stepScoreGreedyStep` returns `some a` satisfying
`IsStepScoreGreedyStep tieOrder P st uSkip u k a`. -/
theorem stepScoreGreedyStep_eq_some_of_nonempty [Fintype V] [Fintype C] [DecidableEq C]
    (tieOrder : LinearOrder (ExtendedAction V C)) {P : Problem V C r}
    {st : PartialSchedule V C} (hne : (eligibleActions P st).Nonempty)
    (uSkip : ℕ → ℝ) (u : V → C → ℝ) (k : ℕ) :
    ∃ a, stepScoreGreedyStep tieOrder P st uSkip u k = some a ∧
      IsStepScoreGreedyStep tieOrder P st uSkip u k a := by
  let S := eligibleActions P st
  let s := stepActionScore uSkip u k
  let W := @Finset.filter _ (fun a ↦ ∀ b ∈ S, s b ≤ s a) (Classical.decPred _) S
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S s hne
  have hmW : m ∈ W := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hm, hmax⟩
  have hw : W.Nonempty := ⟨m, hmW⟩
  let a := @Finset.max' _ tieOrder W hw
  have haW : a ∈ W := @Finset.max'_mem _ tieOrder W hw
  obtain ⟨haS, haMax⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp haW
  refine ⟨a, ?_, haS, fun b hbS hba ↦ ?_⟩
  · rw [stepScoreGreedyStep_def, dite_eq_left hw]
  · rcases lt_or_eq_of_le (haMax b hbS) with hlt | heq
    · exact .inl hlt
    · have hbW : b ∈ W := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨hbS, fun c hcS ↦ heq ▸ haMax c hcS⟩
      have hle : tieOrder.le b a := @Finset.le_max' _ tieOrder W b hbW
      exact .inr ⟨heq, @lt_of_le_of_ne _ tieOrder.toPartialOrder b a hle hba⟩

/-- Iterate deterministic step-score greedy transitions up to `m` decisions from `(k, st)`. -/
noncomputable def stepScoreGreedySteps [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (tieOrder : LinearOrder (ExtendedAction V C)) (P : Problem V C r)
    (uSkip : ℕ → ℝ) (u : V → C → ℝ) :
    ℕ → ℕ → PartialSchedule V C → PartialSchedule V C
  | 0, _, st => st
  | m + 1, k, st =>
    if st.done = Finset.univ then st
    else match stepScoreGreedyStep tieOrder P st uSkip u k with
      | some a => stepScoreGreedySteps tieOrder P uSkip u m (k + 1) (applyExtendedAction P st a)
      | none => st

@[simp] theorem stepScoreGreedySteps_zero [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (tieOrder : LinearOrder (ExtendedAction V C)) (P : Problem V C r)
    (uSkip : ℕ → ℝ) (u : V → C → ℝ) (k : ℕ) (st : PartialSchedule V C) :
    stepScoreGreedySteps tieOrder P uSkip u 0 k st = st := by
  rw [stepScoreGreedySteps]

@[simp] theorem stepScoreGreedySteps_succ [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (tieOrder : LinearOrder (ExtendedAction V C)) (P : Problem V C r)
    (uSkip : ℕ → ℝ) (u : V → C → ℝ) (m k : ℕ) (st : PartialSchedule V C) :
    stepScoreGreedySteps tieOrder P uSkip u (m + 1) k st =
      if st.done = Finset.univ then st
      else match stepScoreGreedyStep tieOrder P st uSkip u k with
        | some a => stepScoreGreedySteps tieOrder P uSkip u m (k + 1) (applyExtendedAction P st a)
        | none => st := by
  rw [stepScoreGreedySteps]; congr

/-- Constructive schedule produced by greedy rollout under step-dependent skip score `uSkip`,
static task scores `u`, and tie-breaking linear order `tieOrder`. -/
noncomputable def stepScoreGreedySchedule [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (tieOrder : LinearOrder (ExtendedAction V C)) (P : Problem V C r) (defaultPool : C)
    (uSkip : ℕ → ℝ) (u : V → C → ℝ) : Schedule V C :=
  (stepScoreGreedySteps tieOrder P uSkip u (2 * Fintype.card V) 0
    (initPartialSchedule defaultPool)).toSchedule

lemma stepScoreGreedySchedule_def [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (tieOrder : LinearOrder (ExtendedAction V C)) (P : Problem V C r) (defaultPool : C)
    (uSkip : ℕ → ℝ) (u : V → C → ℝ) :
    stepScoreGreedySchedule tieOrder P defaultPool uSkip u =
      (stepScoreGreedySteps tieOrder P uSkip u (2 * Fintype.card V) 0
        (initPartialSchedule defaultPool)).toSchedule := by
  rw [stepScoreGreedySchedule]

/-- On any well-formed instance `P` admitting a feasible schedule, `stepScoreGreedySchedule` is
realized by a valid `IsStepScoreGreedyRollout` of length at most `2 * Fintype.card V` and
outputs a feasible schedule. -/
theorem exists_isStepScoreGreedyRollout [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (tieOrder : LinearOrder (ExtendedAction V C)) {P : Problem V C r} (hP : P.IsWellFormed)
    (hfeas : ∃ x : Schedule V C, IsFeasibleSchedule P x)
    (defaultPool : C) (uSkip : ℕ → ℝ) (u : V → C → ℝ) :
    ∃ ω : List (ExtendedAction V C),
      IsStepScoreGreedyRollout tieOrder P defaultPool uSkip u ω ∧
        ω.length ≤ 2 * Fintype.card V ∧
        stepScoreGreedySchedule tieOrder P defaultPool uSkip u =
          alg2RolloutSchedule P defaultPool ω ∧
        IsFeasibleSchedule P (stepScoreGreedySchedule tieOrder P defaultPool uSkip u) := by
  have hcompat := exists_compat_of_exists_feasibleSchedule hP hfeas
  have hmain : ∀ (m k : ℕ) (st : PartialSchedule V C),
      st.IsSound P → gapRolloutPotential P st ≤ m →
      ∃ ω : List (ExtendedAction V C),
        IsStepScoreGreedyRolloutFrom tieOrder P uSkip u k st ω ∧
        stepScoreGreedySteps tieOrder P uSkip u m k st = alg2RunTrace P st ω := by
    intro m
    induction m with
    | zero =>
      intro k st _ hpot
      exact ⟨[], done_eq_univ_of_gapRolloutPotential_zero hpot,
        by rw [stepScoreGreedySteps_zero, alg2RunTrace_nil]⟩
    | succ m ih =>
      intro k st hs hpot
      by_cases hd : st.done = Finset.univ
      · exact ⟨[], hd, by rw [stepScoreGreedySteps_succ, ite_eq_left hd, alg2RunTrace_nil]⟩
      · obtain ⟨a, ha_step, hg⟩ := stepScoreGreedyStep_eq_some_of_nonempty tieOrder
          (eligibleActions_nonempty_of_ne_univ hP hcompat hs hd) uSkip u k
        have ha_el : IsExtendedActionEligible P st a := (mem_eligibleActions P st a).mp hg.1
        have hlt := gapRolloutPotential_lt_applyExtendedAction hd ha_el
        obtain ⟨ω, hω, htrace⟩ := ih (k + 1) _ (hs.applyExtendedAction hP ha_el) (by omega)
        refine ⟨a :: ω, ⟨hd, hg, hω⟩, ?_⟩
        rw [stepScoreGreedySteps_succ, ite_eq_right hd, ha_step]
        dsimp only
        rw [htrace, alg2RunTrace_cons]
  obtain ⟨ω, hω, hsteps⟩ := hmain (2 * Fintype.card V) 0 (initPartialSchedule defaultPool)
    (isSound_initPartialSchedule hP defaultPool) (gapRolloutPotential_le P _)
  have hω' : IsStepScoreGreedyRollout tieOrder P defaultPool uSkip u ω := hω
  have hsched : stepScoreGreedySchedule tieOrder P defaultPool uSkip u =
      alg2RolloutSchedule P defaultPool ω := by
    rw [stepScoreGreedySchedule_def, alg2RolloutSchedule_def, hsteps]
  exact ⟨ω, hω', hω'.isAlg2Rollout.length_le, hsched,
    hsched ▸ hω'.isAlg2Rollout.isFeasibleSchedule hP⟩

/-- For any non-decreasing skip score `uSkip`, static task scores `u`, and tie-breaking order
`tieOrder`, `stepScoreGreedySchedule` on `counterexampleP0` has makespan strictly greater than
`16 / 5`. -/
theorem makespan_stepScoreGreedySchedule_gt_of_monotone_skip (uSkip : ℕ → ℝ)
    (huSkip : Monotone uSkip) (u : Fin 8 → Unit → ℝ)
    (tieOrder : LinearOrder (ExtendedAction (Fin 8) Unit)) :
    16 / 5 < makespan counterexampleP0
      (stepScoreGreedySchedule tieOrder counterexampleP0 () uSkip u) := by
  obtain ⟨ω, hω, _, hsched, _⟩ := exists_isStepScoreGreedyRollout tieOrder
    counterexampleP0_isWellFormed ⟨xStarP0, isFeasibleSchedule_xStarP0⟩ () uSkip u
  rw [hsched]
  exact no_optimal_greedy_of_monotone_skip uSkip huSkip u tieOrder hω

/-- On `counterexampleP0`, for any non-decreasing skip score `uSkip` and tie-breaking order
`tieOrder`, the generation map `stepScoreGreedySchedule tieOrder counterexampleP0 () uSkip`
over static task scores `u : Fin 8 → Unit → ℝ` has strictly positive optimality gap. -/
theorem optimalityGap_stepScoreGreedy_monotone_skip_pos (uSkip : ℕ → ℝ)
    (huSkip : Monotone uSkip) (tieOrder : LinearOrder (ExtendedAction (Fin 8) Unit)) :
    0 < optimalityGap counterexampleP0 (fun _ : Fin 8 → Unit → ℝ ↦ True)
      (stepScoreGreedySchedule tieOrder counterexampleP0 () uSkip) := by
  let S : Finset (List (ExtendedAction (Fin 8) Unit)) :=
    @Finset.filter _ (fun ω ↦ ∃ u : Fin 8 → Unit → ℝ,
      IsStepScoreGreedyRollout tieOrder counterexampleP0 () uSkip u ω)
      (Classical.decPred _) (alg2Rollouts counterexampleP0 ())
  obtain ⟨ω₀, hω₀, _, _, _⟩ := exists_isStepScoreGreedyRollout tieOrder
    counterexampleP0_isWellFormed ⟨xStarP0, isFeasibleSchedule_xStarP0⟩ () uSkip (fun _ _ ↦ 0)
  have hω₀_mem : ω₀ ∈ S := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
    ⟨mem_alg2Rollouts.mpr hω₀.isAlg2Rollout, ⟨fun _ _ ↦ 0, hω₀⟩⟩
  have hSne : S.Nonempty := ⟨ω₀, hω₀_mem⟩
  let M : Finset ℝ := S.image fun ω ↦
    makespan counterexampleP0 (alg2RolloutSchedule counterexampleP0 () ω)
  have hMne : M.Nonempty := hSne.image _
  let mStar : ℝ := M.min' hMne
  have hmStar_gt : 16 / 5 < mStar := by
    rw [Finset.lt_min'_iff]
    intro m hm
    obtain ⟨ω, hωS, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨u, hω⟩ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hωS).2
    exact no_optimal_greedy_of_monotone_skip uSkip huSkip u tieOrder hω
  let valid : (Fin 8 → Unit → ℝ) → Prop := fun _ ↦ True
  let G : (Fin 8 → Unit → ℝ) → Schedule (Fin 8) Unit :=
    stepScoreGreedySchedule tieOrder counterexampleP0 () uSkip
  have hmStar_le : mStar ≤ generatorMinMakespan counterexampleP0 valid G := by
    rw [generatorMinMakespan_def]
    refine le_csInf ⟨makespan counterexampleP0 (G (fun _ _ ↦ 0)),
      G (fun _ _ ↦ 0), ⟨fun _ _ ↦ 0, trivial, rfl⟩, rfl⟩ ?_
    rintro _ ⟨x, ⟨u, _, rfl⟩, rfl⟩
    obtain ⟨ω, hω, _, hsched, _⟩ := exists_isStepScoreGreedyRollout tieOrder
      counterexampleP0_isWellFormed ⟨xStarP0, isFeasibleSchedule_xStarP0⟩ () uSkip u
    have hωS : ω ∈ S := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨mem_alg2Rollouts.mpr hω.isAlg2Rollout, ⟨u, hω⟩⟩
    have hmM : makespan counterexampleP0 (alg2RolloutSchedule counterexampleP0 () ω) ∈ M :=
      Finset.mem_image_of_mem _ hωS
    have hle := Finset.min'_le M _ hmM
    dsimp only [G]
    rw [hsched]
    exact hle
  rw [optimalityGap_def, minMakespan_counterexampleP0]
  linarith

/-- Corollary for constant skip score `fun _ ↦ c`: `stepScoreGreedySchedule` incurs a strictly
positive optimality gap on `counterexampleP0`. -/
theorem optimalityGap_stepScoreGreedy_const_skip_pos (c : ℝ)
    (tieOrder : LinearOrder (ExtendedAction (Fin 8) Unit)) :
    0 < optimalityGap counterexampleP0 (fun _ : Fin 8 → Unit → ℝ ↦ True)
      (stepScoreGreedySchedule tieOrder counterexampleP0 () (fun _ ↦ c)) :=
  optimalityGap_stepScoreGreedy_monotone_skip_pos (fun _ ↦ c) monotone_const tieOrder

end StepScoreGreedyConstructive

end Papers.arxiv_2603_23249
