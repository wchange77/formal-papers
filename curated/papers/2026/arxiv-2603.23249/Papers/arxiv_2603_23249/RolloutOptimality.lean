module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_23249.SkipExtended
public import Papers.arxiv_2603_23249.ListSchedulingGap

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Theorem 1 (Optimality of Algorithm 2) and Failure of Non-Decreasing Skip Scores

Formalization under standard Lean axioms of Theorem 1 (`\label{thm1}`, parts (1)–(4),
Section 4.2) and the Section 5.3 / Figure 5 failure of
non-decreasing and constant skip scores on `counterexampleP0`, from Ruisong Zhou, Haijun Zou,
Li Zhou, Chumin Sun, and Zaiwen Wen, *A Learning Method with Gap-Aware Generation for
Heterogeneous DAG Scheduling*, `arXiv:2603.23249v2` (`https://arxiv.org/abs/2603.23249v2`):

1. **Theorem 1(1) (`theorem1_part1`)**: Every valid Algorithm 2 rollout terminates in at most
   `2 * Fintype.card V` decisions and outputs a feasible schedule (`Sampling` and `Greedy`).
2. **Theorem 1(2) (`theorem1_part2`, `theorem1_part2_sgs`)**: Under any task scores `u` and
   skip parameters `ψ`, Algorithm 2 `Sampling` assigns strictly positive probability to every
   `sgsSchedule P w` (`IsFeasibleOrder P w`), hence to an order-compatible schedule for every
   feasible order `w`, to a schedule strictly satisfying `extractOrder x = w` (by serializing
   along a topological order of `augmentedDigraph P w`), and to an optimal schedule.
3. **Theorem 1(3) (`theorem1_part3`)**: In `Greedy` mode, there exist static task scores `u`
   and positive skip parameters `ψ` for which `alg2GreedySchedule P defaultPool u ψ` outputs an
   optimal schedule.
4. **Theorem 1(4) (`theorem1_part4`)**: On `counterexampleP0`, removing `a_skip` gives zero
   sampling probability on every optimal schedule and forces `alg2NoSkipGreedySchedule` to
   output `x0P0` with makespan `4 > 16 / 5`.
5. **Section 5.3 / Figure 5 (`no_optimal_greedy_of_monotone_skip`,
   `no_optimal_greedy_of_const_skip`)**: On `counterexampleP0`, any non-decreasing (in
   particular constant) step-dependent skip score `uSkip : ℕ → ℝ`, any static task scores `u`,
   and any tie-breaking linear order fail to reach any schedule of makespan `≤ 16 / 5`.

## Source correspondence

- `DAG_scheduling-arxiv.tex`:
  - Section 4.2, Theorem 1 (`\label{thm1}`, lines 630–761): `theorem1_part1`,
    `theorem1_part2_sgs`, `theorem1_part2_strictOrder`, `theorem1_part2`, `theorem1_part3`,
    `theorem1_part4`.
  - Section 5.3 (line 951) & Fig. 5 (`\label{fig:counter-fixskip}`, lines 955–960):
    `IsStepScoreGreedyStep`, `IsStepScoreGreedyRolloutFrom`, `IsStepScoreGreedyRollout`,
    `no_optimal_greedy_of_monotone_skip`, `no_optimal_greedy_of_const_skip`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_23249

open Finset Function Relation

section Theorem1Part1

variable {V C : Type*} {r : ℕ}

private noncomputable def rolloutCompleted (P : Problem V C r)
    (st : PartialSchedule V C) : Finset V :=
  @Finset.filter _ (fun u ↦ st.start u + P.actualTime u (st.pool u) ≤ st.tCur)
    (Classical.decPred _) st.done

private lemma mem_rolloutCompleted {P : Problem V C r}
    {st : PartialSchedule V C} {u : V} :
    u ∈ rolloutCompleted P st ↔
      u ∈ st.done ∧ st.start u + P.actualTime u (st.pool u) ≤ st.tCur := by
  simp only [rolloutCompleted, @Finset.mem_filter _ _ (Classical.decPred _)]

private noncomputable def rolloutPotential [Fintype V] (P : Problem V C r)
    (st : PartialSchedule V C) : ℕ :=
  (Fintype.card V - st.done.card) + (Fintype.card V - (rolloutCompleted P st).card)

private lemma rolloutPotential_le [Fintype V] (P : Problem V C r)
    (st : PartialSchedule V C) : rolloutPotential P st ≤ 2 * Fintype.card V := by
  dsimp only [rolloutPotential]; omega

private lemma done_eq_univ_of_rolloutPotential_zero [Fintype V] {P : Problem V C r}
    {st : PartialSchedule V C} (hpot : rolloutPotential P st ≤ 0) : st.done = Finset.univ :=
  Finset.eq_univ_of_card st.done
    (le_antisymm (Finset.card_le_univ _) (by dsimp only [rolloutPotential] at hpot; omega))

private lemma rolloutPotential_lt_applyExtendedAction [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {st : PartialSchedule V C} (hne : st.done ≠ Finset.univ)
    {a : ExtendedAction V C} (ha : IsExtendedActionEligible P st a) :
    rolloutPotential P (applyExtendedAction P st a) < rolloutPotential P st := by
  have hlt_done := (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)).trans_eq Finset.card_univ
  cases a with
  | task v c =>
    have hle : (rolloutCompleted P st).card ≤
        (rolloutCompleted P (dispatchStep st v c)).card :=
      Finset.card_le_card fun u hu ↦
        let ⟨hd, he⟩ := mem_rolloutCompleted.mp hu
        mem_rolloutCompleted.mpr ⟨Finset.mem_insert_of_mem hd,
          by simpa [show u ≠ v from fun h ↦ ha.1 (h ▸ hd)] using he⟩
    dsimp only [rolloutPotential]
    rw [applyExtendedAction_task, dispatchStep_done, Finset.card_insert_of_notMem ha.1]; omega
  | skip =>
    obtain ⟨w, hw_done, _, _, hw_eq⟩ := exists_running_endTime_eq_nextCompletionTime ha
    have hlt : (rolloutCompleted P st).card <
        (rolloutCompleted P (advanceStep P st)).card :=
      Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun u hu ↦
        let ⟨hd, he⟩ := mem_rolloutCompleted.mp hu
        mem_rolloutCompleted.mpr ⟨hd, he.trans (tCur_le_nextCompletionTime P st)⟩).mpr
        ⟨w, mem_rolloutCompleted.mpr ⟨hw_done, by simp [hw_eq]⟩,
          fun hm ↦ by linarith [(mem_rolloutCompleted.mp hm).2]⟩
    have := Finset.card_le_univ (rolloutCompleted P (advanceStep P st))
    dsimp only [rolloutPotential]
    rw [applyExtendedAction_skip, advanceStep_done]; omega

/-- In `Greedy` mode on a well-formed compatible instance, `alg2GreedySchedule` is realized by a
valid greedy rollout `ω` of length at most `2 * Fintype.card V`. -/
theorem exists_isAlg2GreedyRollout [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [LinearOrder V] [LinearOrder C] {P : Problem V C r} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, ∃ c : C, IsActionCompatible P (v, c))
    (defaultPool : C) (u : V → C → ℝ) (ψ : SkipParams) :
    ∃ ω : List (ExtendedAction V C),
      IsAlg2GreedyRollout P defaultPool u ψ ω ∧
        ω.length ≤ 2 * Fintype.card V ∧
        alg2GreedySchedule P defaultPool u ψ = alg2RolloutSchedule P defaultPool ω := by
  have hmain : ∀ (m k : ℕ) (st : PartialSchedule V C), st.IsSound P → rolloutPotential P st ≤ m →
      ∃ ω : List (ExtendedAction V C), IsAlg2GreedyRolloutFrom P u ψ k st ω ∧
        alg2GreedySteps P u ψ m k st = alg2RunTrace P st ω := by
    intro m; induction m with
    | zero =>
      intro k st _ hpot
      exact ⟨[], done_eq_univ_of_rolloutPotential_zero hpot,
        by rw [alg2GreedySteps_zero, alg2RunTrace_nil]⟩
    | succ m ih =>
      intro k st hs hpot
      by_cases hd : st.done = Finset.univ
      · exact ⟨[], hd, by rw [alg2GreedySteps_succ, ite_eq_left hd, alg2RunTrace_nil]⟩
      · obtain ⟨a, ha_step, hg⟩ := alg2GreedyStep_eq_some_of_nonempty
          (eligibleActions_nonempty_of_ne_univ hP hcompat hs hd) u ψ k
        have ha_el : IsExtendedActionEligible P st a := (mem_eligibleActions P st a).mp hg.1
        have hlt := rolloutPotential_lt_applyExtendedAction hd ha_el
        obtain ⟨ω, hω, htrace⟩ := ih (k + 1) _ (hs.applyExtendedAction hP ha_el) (by omega)
        refine ⟨a :: ω, ⟨hd, hg, hω⟩, ?_⟩
        rw [alg2GreedySteps_succ, ite_eq_right hd, ha_step]
        dsimp only
        rw [htrace, alg2RunTrace_cons]
  obtain ⟨ω, hω, hsteps⟩ := hmain (2 * Fintype.card V) 0 (initPartialSchedule defaultPool)
    (isSound_initPartialSchedule hP defaultPool) (rolloutPotential_le P _)
  have hω' : IsAlg2GreedyRollout P defaultPool u ψ ω := hω
  refine ⟨ω, hω', hω'.isAlg2Rollout.length_le, ?_⟩
  rw [alg2GreedySchedule_def, alg2RolloutSchedule_def, hsteps]

/-- **Theorem 1(1)**: Every valid Algorithm 2 rollout terminates in at most
`2 * Fintype.card V` decisions and outputs a feasible schedule, and in `Greedy` mode on any
well-formed compatible instance `alg2GreedySchedule` is realized by a valid greedy rollout of
length at most `2 * Fintype.card V` producing a feasible schedule. -/
theorem theorem1_part1 [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [LinearOrder V] [LinearOrder C] {P : Problem V C r} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, ∃ c : C, IsActionCompatible P (v, c))
    (defaultPool : C) (u : V → C → ℝ) (ψ : SkipParams) :
    (∀ ω : List (ExtendedAction V C), IsAlg2Rollout P defaultPool ω →
      ω.length ≤ 2 * Fintype.card V ∧
        IsFeasibleSchedule P (alg2RolloutSchedule P defaultPool ω)) ∧
    (∃ ω : List (ExtendedAction V C), IsAlg2GreedyRollout P defaultPool u ψ ω ∧
      ω.length ≤ 2 * Fintype.card V ∧
      alg2GreedySchedule P defaultPool u ψ = alg2RolloutSchedule P defaultPool ω ∧
      IsFeasibleSchedule P (alg2GreedySchedule P defaultPool u ψ)) := by
  refine ⟨fun ω hω ↦ ⟨hω.length_le, hω.isFeasibleSchedule hP⟩, ?_⟩
  obtain ⟨ω, hω, hlen, hsched⟩ := exists_isAlg2GreedyRollout hP hcompat defaultPool u ψ
  exact ⟨ω, hω, hlen, hsched, alg2GreedySchedule_isFeasibleSchedule hP hcompat defaultPool u ψ⟩

end Theorem1Part1

section Theorem1Part2

variable {V C : Type*} {r : ℕ}

/-- Every schedule `sgsSchedule P w` (`IsFeasibleOrder P w`) receives strictly positive probability
under Algorithm 2 in `Sampling` mode for any scores `u` and skip parameters `ψ`. -/
theorem theorem1_part2_sgs [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} (hP : P.IsWellFormed) {w : ScheduleOrder V C} (hw : IsFeasibleOrder P w)
    (defaultPool : C) (u : V → C → ℝ) (ψ : SkipParams) :
    0 < alg2ScheduleProb P defaultPool u ψ (sgsSchedule P w) :=
  alg2ScheduleProb_pos_of_exists_rollout u ψ
    (exists_isAlg2Rollout_eq_sgsSchedule hP hw defaultPool)

private lemma serialized_step_exists [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} (hP : P.IsWellFormed) {w : ScheduleOrder V C} (hw : IsFeasibleOrder P w)
    (σ : V ≃ Fin (Fintype.card V))
    (hσ : ∀ ⦃u v : V⦄, (augmentedDigraph P w).Adj u v → σ u < σ v) :
    ∀ (k : ℕ) (_hk : k ≤ Fintype.card V) (st : PartialSchedule V C),
      st.IsSound P →
      (∀ z : V, z ∈ st.done ↔ (σ z).1 < k) →
      (∀ z ∈ st.done, st.pool z = w.pool z) →
      (∀ z ∈ st.done, st.start z + P.actualTime z (st.pool z) ≤ st.tCur) →
      (∀ a b : Fin (Fintype.card V), a.1 < k → b.1 < k → a < b →
        st.start (σ.symm a) < st.start (σ.symm b)) →
      ∃ ω : List (ExtendedAction V C),
        IsAlg2RolloutFrom P st ω ∧
        let x := (alg2RunTrace P st ω).toSchedule
        (∀ z : V, x.pool z = w.pool z) ∧
        (∀ a b : Fin (Fintype.card V), a < b → x.start (σ.symm a) < x.start (σ.symm b)) := by
  intro k
  induction hrem : Fintype.card V - k generalizing k with
  | zero =>
    intro hk st _ hdone hpool _ hstrict
    have hkeq : k = Fintype.card V := by omega
    subst hkeq
    have hdone_univ : st.done = Finset.univ := by
      ext z; simp [hdone z]
    refine ⟨[], (isAlg2RolloutFrom_nil P st).mpr hdone_univ, ?_, ?_⟩
    · intro z
      simpa [alg2RunTrace_nil] using hpool z (hdone_univ ▸ Finset.mem_univ z)
    · intro a b hab
      simpa [alg2RunTrace_nil] using hstrict a b a.2 b.2 hab
  | succ rem ih =>
    intro hk st hs hdone hpool hfin hstrict
    have hk_lt : k < Fintype.card V := by omega
    let v : V := σ.symm ⟨k, hk_lt⟩
    have hσv : (σ v).1 = k := by simp [v]
    have hv_not : v ∉ st.done := by rw [hdone, hσv]; omega
    have hdone_ne : st.done ≠ Finset.univ := fun hu ↦ hv_not (hu ▸ Finset.mem_univ v)
    have hact_empty : partialActiveTasks P st st.tCur (w.pool v) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨hzd, _, _, hz_lt⟩ := (mem_partialActiveTasks P st st.tCur (w.pool v) z).mp hz
      linarith [hfin z hzd]
    have hv_elig : IsDispatchEligible P st v (w.pool v) := by
      refine ⟨hv_not, fun u hadj ↦ ?_, fun l ↦ ?_, (hw.isScheduleOrder.compatible v).2⟩
      · have hu_done : u ∈ st.done := by
          rw [hdone, ← hσv]
          exact Fin.lt_def.mp (hσ (.inl hadj))
        exact ⟨hu_done, hfin u hu_done⟩
      · rw [hact_empty, Finset.sum_empty, add_zero]
        exact (hw.isScheduleOrder.compatible v).1 l
    let st1 := dispatchStep st v (w.pool v)
    have hs1 : st1.IsSound P := hs.dispatchStep hP hv_elig
    have hdone1 : ∀ z : V, z ∈ st1.done ↔ (σ z).1 < k + 1 := by
      intro z
      rw [dispatchStep_done, Finset.mem_insert, hdone]
      refine ⟨?_, ?_⟩
      · rintro (rfl | hz)
        · rw [hσv]; omega
        · omega
      · intro hz
        rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | heq
        · exact .inr hlt
        · exact .inl (σ.injective (Fin.ext (heq.trans hσv.symm)))
    have hpool1 : ∀ z ∈ st1.done, st1.pool z = w.pool z := by
      intro z hz
      rw [dispatchStep_done] at hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · simp [st1]
      · have hzv : z ≠ v := fun h ↦ hv_not (h ▸ hz')
        simpa [st1, hzv] using hpool z hz'
    have hstrict1 : ∀ a b : Fin (Fintype.card V), a.1 < k + 1 → b.1 < k + 1 → a < b →
        st1.start (σ.symm a) < st1.start (σ.symm b) := by
      intro a b ha hb hab
      have ha_lt : a.1 < k := Nat.lt_of_lt_of_le (Fin.lt_def.mp hab) (Nat.le_of_lt_succ hb)
      have hav : σ.symm a ≠ v := by
        intro heq
        have := congrArg (fun z ↦ (σ z).1) heq
        simp only [Equiv.apply_symm_apply, hσv] at this
        omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hbk
      · have hbv : σ.symm b ≠ v := by
          intro heq
          have := congrArg (fun z ↦ (σ z).1) heq
          simp only [Equiv.apply_symm_apply, hσv] at this
          omega
        simpa [st1, hav, hbv] using hstrict a b ha_lt hb' hab
      · have hau : σ.symm a ∈ st.done := by rw [hdone]; simp [ha_lt]
        have hb_eq : σ.symm b = v := σ.symm_apply_eq.mpr (Fin.ext (hbk.trans hσv.symm))
        have hfin_a := hfin _ hau
        have hact_pos := P.actualTime_pos (hP.baseTime_pos (σ.symm a)) (hs.2.1 _ hau).2.2
        have hle_a : st.start (σ.symm a) < st.tCur := by linarith
        simpa [st1, hav, hb_eq] using hle_a
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_lt) with hlast | hk1_lt
    · have hdone1_univ : st1.done = Finset.univ := by
        ext z
        simp only [hdone1 z, Finset.mem_univ, iff_true]
        exact lt_of_lt_of_eq (σ z).2 hlast.symm
      refine ⟨[.task v (w.pool v)], ?_, ?_, ?_⟩
      · exact (isAlg2RolloutFrom_cons P st _ []).mpr
          ⟨hdone_ne, isExtendedActionEligible_task.mpr hv_elig,
            (isAlg2RolloutFrom_nil P st1).mpr hdone1_univ⟩
      · intro z
        simpa [alg2RunTrace_cons, alg2RunTrace_nil, applyExtendedAction_task, st1] using
          hpool1 z (hdone1_univ ▸ Finset.mem_univ z)
      · intro a b hab
        simpa [alg2RunTrace_cons, alg2RunTrace_nil, applyExtendedAction_task, st1] using
          hstrict1 a b (by omega) (by omega) hab
    · have hdone1_ne : st1.done ≠ Finset.univ := by
        intro hu
        let v1 : V := σ.symm ⟨k + 1, hk1_lt⟩
        have hv1 : v1 ∈ st1.done := hu ▸ Finset.mem_univ v1
        have h1 := (hdone1 v1).mp hv1
        simp only [v1, Equiv.apply_symm_apply] at h1
        omega
      have hv_act : 0 < P.actualTime v (w.pool v) :=
        P.actualTime_pos (hP.baseTime_pos v) (hw.isScheduleOrder.compatible v).2
      have hv_run : HasRunningTask P st1 :=
        ⟨v, by simp [st1], by simp [st1], by simp [st1, hv_act]⟩
      let st2 := advanceStep P st1
      have hs2 : st2.IsSound P := hs1.advanceStep
      have hnext_eq : nextCompletionTime P st1 = st.tCur + P.actualTime v (w.pool v) := by
        have hle : nextCompletionTime P st1 ≤ st.tCur + P.actualTime v (w.pool v) := by
          simpa [st1] using nextCompletionTime_le_endTime (P := P) (st := st1) (u := v)
            (by simp [st1]) (by simp [st1]) (by simp [st1, hv_act])
        obtain ⟨u, hud, hu1, hu2, hueq⟩ := exists_running_endTime_eq_nextCompletionTime hv_run
        rw [dispatchStep_done] at hud
        rcases Finset.mem_insert.mp hud with rfl | hu_old
        · simpa [st1] using hueq.symm
        · have huv : u ≠ v := fun h ↦ hv_not (h ▸ hu_old)
          have hfin_u := hfin u hu_old
          simp [st1, huv] at hu2
          linarith
      have hfin2 : ∀ z ∈ st2.done, st2.start z + P.actualTime z (st2.pool z) ≤ st2.tCur := by
        intro z hz
        rw [advanceStep_done, dispatchStep_done] at hz
        rw [advanceStep_tCur, hnext_eq, advanceStep_start, advanceStep_pool]
        rcases Finset.mem_insert.mp hz with rfl | hz_old
        · simp [st1]
        · have hzv : z ≠ v := fun h ↦ hv_not (h ▸ hz_old)
          simp only [st1, dispatchStep_start, dispatchStep_pool, hzv, ↓reduceIte]
          linarith [hfin z hz_old, hv_act]
      obtain ⟨ω, hω, hω_pool, hω_strict⟩ :=
        ih (k + 1) (by omega) hk1_lt.le st2 hs2 hdone1 hpool1 hfin2 hstrict1
      refine ⟨.task v (w.pool v) :: .skip :: ω, ?_, ?_, ?_⟩
      · exact (isAlg2RolloutFrom_cons P st _ _).mpr
          ⟨hdone_ne, isExtendedActionEligible_task.mpr hv_elig,
            (isAlg2RolloutFrom_cons P st1 .skip ω).mpr
              ⟨hdone1_ne, isExtendedActionEligible_skip.mpr hv_run, hω⟩⟩
      · simpa [alg2RunTrace_cons, applyExtendedAction_task, applyExtendedAction_skip] using hω_pool
      · simpa [alg2RunTrace_cons, applyExtendedAction_task, applyExtendedAction_skip] using
          hω_strict

/-- **Theorem 1(2)(i) (Strict order realization)**: Under `[LinearOrder V]`, for every feasible
schedule order `w` (`IsFeasibleOrder P w`), there exists a feasible schedule `x` strictly
satisfying `extractOrder x = w` with `0 < alg2ScheduleProb P defaultPool u ψ x`. -/
theorem theorem1_part2_strictOrder [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [LinearOrder V] {P : Problem V C r} (hP : P.IsWellFormed) {w : ScheduleOrder V C}
    (hw : IsFeasibleOrder P w) (defaultPool : C) (u : V → C → ℝ) (ψ : SkipParams) :
    ∃ x : Schedule V C,
      IsFeasibleSchedule P x ∧
      extractOrder x = w ∧
      0 < alg2ScheduleProb P defaultPool u ψ x := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hw.isAcyclic
  obtain ⟨ω, hω, hpool, hstrict_idx⟩ :=
    serialized_step_exists hP hw σ hσ 0 (Nat.zero_le _) (initPartialSchedule defaultPool)
      (isSound_initPartialSchedule hP defaultPool) (fun _ ↦ by simp) (fun _ h ↦ by simp at h)
      (fun _ h ↦ by simp at h) (fun _ _ ha _ _ ↦ by omega)
  have hω_roll : IsAlg2Rollout P defaultPool ω := hω
  let x := alg2RolloutSchedule P defaultPool ω
  have hx_feas : IsFeasibleSchedule P x := hω_roll.isFeasibleSchedule hP
  have hstrict_pool : ∀ a b : V, a ≠ b → w.pool a = w.pool b → x.start a ≠ x.start b := by
    intro a b hab _
    have hne_idx : σ a ≠ σ b := fun h ↦ hab (σ.injective h)
    rcases lt_or_gt_of_ne hne_idx with hlt | hgt
    · exact ne_of_lt (by simpa [x, alg2RolloutSchedule_def] using hstrict_idx (σ a) (σ b) hlt)
    · exact ne_of_gt (by simpa [x, alg2RolloutSchedule_def] using hstrict_idx (σ b) (σ a) hgt)
  have hcomp : IsOrderCompatible x w := by
    refine ⟨hpool, fun a b hp hr ↦ ?_⟩
    have hlt := hσ (.inr ⟨hp, hr⟩)
    exact le_of_lt (by simpa [x, alg2RolloutSchedule_def] using hstrict_idx (σ a) (σ b) hlt)
  have hextract : extractOrder x = w :=
    extractOrder_eq_of_isOrderCompatible_of_strict hw.isScheduleOrder hcomp hstrict_pool
  exact ⟨x, hx_feas, hextract, alg2ScheduleProb_pos_of_exists_rollout u ψ ⟨ω, hω_roll, rfl⟩⟩

private lemma exists_optimal_sgsSchedule [Fintype V] [DecidableEq C] [Finite C]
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

/-- **Theorem 1(2)**: In `Sampling` mode, for any real-valued scores `u` and
parameters `ψ`, Algorithm 2 assigns strictly positive probability to:
- every schedule `sgsSchedule P w` for `IsFeasibleOrder P w` (hence an order-compatible feasible
  schedule for `w`),
- a feasible schedule `x` strictly satisfying `extractOrder x = w` (under `[LinearOrder V]`),
- and (when feasible schedules exist) an optimal feasible schedule `xStar` in the image of
  `sgsSchedule P`. -/
theorem theorem1_part2 [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [LinearOrder V]
    {P : Problem V C r} (hP : P.IsWellFormed)
    (hfeas : ∃ x : Schedule V C, IsFeasibleSchedule P x)
    (defaultPool : C) (u : V → C → ℝ) (ψ : SkipParams) :
    (∀ w : ScheduleOrder V C, IsFeasibleOrder P w →
      0 < alg2ScheduleProb P defaultPool u ψ (sgsSchedule P w) ∧
      IsOrderCompatible (sgsSchedule P w) w) ∧
    (∀ w : ScheduleOrder V C, IsFeasibleOrder P w →
      ∃ x : Schedule V C, IsFeasibleSchedule P x ∧ extractOrder x = w ∧
        0 < alg2ScheduleProb P defaultPool u ψ x) ∧
    (∃ wStar : ScheduleOrder V C, IsFeasibleOrder P wStar ∧
      makespan P (sgsSchedule P wStar) = minMakespan P ∧
      (∀ x : Schedule V C, IsFeasibleSchedule P x →
        makespan P (sgsSchedule P wStar) ≤ makespan P x) ∧
      0 < alg2ScheduleProb P defaultPool u ψ (sgsSchedule P wStar)) := by
  refine ⟨fun w hw ↦ ⟨theorem1_part2_sgs hP hw defaultPool u ψ, isOrderCompatible_sgsSchedule hw⟩,
    fun w hw ↦ theorem1_part2_strictOrder hP hw defaultPool u ψ, ?_⟩
  obtain ⟨wStar, hwStar, hopt, hmin⟩ := exists_optimal_sgsSchedule hP hfeas
  exact ⟨wStar, hwStar, hmin, hopt, theorem1_part2_sgs hP hwStar defaultPool u ψ⟩

end Theorem1Part2

section Theorem1Part3

variable {V C : Type*} {r : ℕ}

private lemma mem_taskVertices_of_mem_task {ω : List (ExtendedAction V C)} {v : V} {c : C}
    (hm : .task v c ∈ ω) : v ∈ ExtendedAction.taskVertices ω := by
  induction ω with
  | nil => simp at hm
  | cons a l ih =>
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp
    · cases a with
      | task _ _ => simp [ih hm']
      | skip => simp [ih hm']

private lemma taskVertices_append (ω₁ ω₂ : List (ExtendedAction V C)) :
    ExtendedAction.taskVertices (ω₁ ++ ω₂) =
      ExtendedAction.taskVertices ω₁ ++ ExtendedAction.taskVertices ω₂ := by
  induction ω₁ with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | task _ _ => simp [ih]
    | skip => simp [ih]

private lemma task_notMem_prefix_of_nodup_taskVertices {ω₁ ω₂ : List (ExtendedAction V C)}
    {v : V} {c₁ c₂ : C}
    (hnd : (ExtendedAction.taskVertices (ω₁ ++ .task v c₁ :: ω₂)).Nodup) :
    .task v c₂ ∉ ω₁ := by
  intro hm
  have h1 : v ∈ ExtendedAction.taskVertices ω₁ := mem_taskVertices_of_mem_task hm
  rw [taskVertices_append, ExtendedAction.taskVertices_cons_task] at hnd
  exact (List.nodup_append.mp hnd).2.2 v h1 v List.mem_cons_self rfl

private lemma idxOf_append_cons_eq_length [DecidableEq V] [DecidableEq C]
    {pfx sfx : List (ExtendedAction V C)} {a : ExtendedAction V C} (ha : a ∉ pfx) :
    (pfx ++ a :: sfx).idxOf a = pfx.length := by
  induction pfx with
  | nil => simp
  | cons b l ih =>
    simp only [List.mem_cons, not_or] at ha
    have hne : b ≠ a := Ne.symm ha.1
    simp [hne, ih ha.2]

private lemma length_le_idxOf_append_cons [DecidableEq V] [DecidableEq C]
    {pfx sfx : List (ExtendedAction V C)} {a b : ExtendedAction V C}
    (hnp : b ∉ pfx) (hne : b ≠ a) :
    pfx.length + 1 ≤ (pfx ++ a :: sfx).idxOf b := by
  induction pfx with
  | nil =>
    simp [hne.symm]
  | cons c l ih =>
    simp only [List.mem_cons, not_or] at hnp
    have hnc : c ≠ b := Ne.symm hnp.1
    simp only [List.cons_append, List.idxOf_cons, beq_iff_eq, hnc, ↓reduceIte, List.length_cons]
    exact Nat.succ_le_succ (ih hnp.2)

private lemma idxOf_lt_length_append_cons [DecidableEq V] [DecidableEq C]
    {pfx sfx : List (ExtendedAction V C)} {a b : ExtendedAction V C} (hms : b ∈ sfx) :
    (pfx ++ a :: sfx).idxOf b < (pfx ++ a :: sfx).length :=
  List.idxOf_lt_length_iff.mpr (List.mem_append_right _ (List.mem_cons_of_mem a hms))

private lemma isAlg2StepsValid_of_append [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {st : PartialSchedule V C} {ω₁ ω₂ : List (ExtendedAction V C)}
    (h : IsAlg2RolloutFrom P st (ω₁ ++ ω₂)) : IsAlg2StepsValid P st ω₁ :=
  (isAlg2StepsValid_append P st ω₁ ω₂).mp h.1 |>.1

/-- **Theorem 1(3)**: In `Greedy` mode on any well-formed finite instance `P`
admitting a feasible schedule, there exist static task-pool scores `u : V → C → ℝ` and strictly
positive skip parameters `ψ : SkipParams` such that `alg2GreedySchedule P defaultPool u ψ` is
feasible and globally optimal. -/
theorem theorem1_part3 [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [LinearOrder V] [LinearOrder C] {P : Problem V C r} (hP : P.IsWellFormed)
    (hfeas : ∃ x : Schedule V C, IsFeasibleSchedule P x) (defaultPool : C) :
    ∃ (u : V → C → ℝ) (ψ : SkipParams),
      ψ.IsPositive ∧
      IsFeasibleSchedule P (alg2GreedySchedule P defaultPool u ψ) ∧
      ∀ x : Schedule V C, IsFeasibleSchedule P x →
        makespan P (alg2GreedySchedule P defaultPool u ψ) ≤ makespan P x := by
  by_cases hneV : Nonempty V
  · have hn : 0 < Fintype.card V := Fintype.card_pos
    obtain ⟨wStar, hwStar, hopt, _⟩ := exists_optimal_sgsSchedule hP hfeas
    obtain ⟨ωStar, hωStar, hωStar_eq⟩ := exists_isAlg2Rollout_eq_sgsSchedule hP hwStar defaultPool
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
    have hseq : IsExtendedActionSeq P ωStar := hωStar.isExtendedActionSeq hP
    have hnd_verts : (ExtendedAction.taskVertices ωStar).Nodup := hseq.2.1
    have hstrict : ∀ (pfx : List (ExtendedAction V C)) (a : ExtendedAction V C)
        (sfx : List (ExtendedAction V C)), ωStar = pfx ++ a :: sfx →
        let st := alg2RunTrace P (initPartialSchedule defaultPool) pfx
        ∀ b ∈ eligibleActions P st, b ≠ a →
          actionScore n u ψ pfx.length b < actionScore n u ψ pfx.length a := by
      intro pfx a sfx heq st b hb_elig hba
      have hvalid_pfx : IsAlg2StepsValid P (initPartialSchedule defaultPool) pfx :=
        isAlg2StepsValid_of_append (heq ▸ hωStar)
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
              exact length_le_idxOf_append_cons hm_pfx hba
            have hj_lt : j < N := by
              dsimp only [j, N]; rw [heq]
              exact idxOf_lt_length_append_cons hm_sfx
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
          exact idxOf_append_cons_eq_length
            (task_notMem_prefix_of_nodup_taskVertices (heq ▸ hnd_verts))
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
              exact Nat.lt_of_succ_le (length_le_idxOf_append_cons hm_pfx hba)
            have hlt_score : skipScore n ψ j < skipScore n ψ pfx.length := hanti hj_gt
            dsimp only [u]
            rw [ite_eq_left hmem]
            linarith
          · dsimp only [u]
            rw [ite_eq_right hmem]
            have hle_score : skipScore n ψ N ≤ skipScore n ψ pfx.length :=
              hanti.antitone ht_lt_N.le
            linarith
    have hgreedy := (alg2Greedy_eq_of_strictMax defaultPool u ψ hωStar hstrict).2.2
    have hsched_eq : alg2GreedySchedule P defaultPool u ψ = sgsSchedule P wStar :=
      hgreedy.trans hωStar_eq
    refine ⟨u, ψ, hψ, hsched_eq ▸ isFeasibleSchedule_sgsSchedule hP hwStar, fun x hx ↦ ?_⟩
    rw [hsched_eq]
    exact hopt x hx
  · rw [not_nonempty_iff] at hneV
    refine ⟨fun _ _ ↦ 0, SkipParams.default, SkipParams.isPositive_default, ?_, fun x _ ↦ ?_⟩
    · exact alg2GreedySchedule_isFeasibleSchedule hP (fun v ↦ (IsEmpty.false v).elim)
        defaultPool (fun _ _ ↦ 0) SkipParams.default
    · simp [makespan_def, dite_eq_right (not_nonempty_iff.mpr hneV)]

end Theorem1Part3

section Theorem1Part4

private lemma counterexampleP0_compat_all :
    ∀ v : Fin 8, ∃ c : Unit, IsActionCompatible counterexampleP0 (v, c) := by
  intro v
  refine ⟨(), ?_⟩
  rw [isActionCompatible_iff, Fin.forall_fin_one]
  refine ⟨?_, by simp⟩
  rw [counterexampleP0_demand, counterexampleP0_capacity]; split_ifs <;> norm_num

/-- **Theorem 1(4)**: On `counterexampleP0`, removing `a_skip` breaks both
(2) and (3): every optimal schedule (including `xStarP0`) receives probability `0` under
`Sampling`, and deterministic `Greedy` mode outputs `x0P0` with makespan `4 > 16 / 5`. -/
theorem theorem1_part4 (u : Fin 8 → Unit → ℝ) (ψ : SkipParams) :
    (∀ x : Schedule (Fin 8) Unit,
      IsFeasibleSchedule counterexampleP0 x →
      makespan counterexampleP0 x = 16 / 5 →
      alg2NoSkipScheduleProb counterexampleP0 () u ψ x = 0) ∧
    alg2NoSkipScheduleProb counterexampleP0 () u ψ xStarP0 = 0 ∧
    alg2NoSkipGreedySchedule counterexampleP0 () u ψ = x0P0 ∧
    makespan counterexampleP0 (alg2NoSkipGreedySchedule counterexampleP0 () u ψ) = 4 ∧
    16 / 5 < makespan counterexampleP0 (alg2NoSkipGreedySchedule counterexampleP0 () u ψ) := by
  have hnot_mem : ∀ x : Schedule (Fin 8) Unit, makespan counterexampleP0 x = 16 / 5 →
      x ∉ reachableSchedules (IsActionSeq counterexampleP0)
        (listSchedule counterexampleP0) := by
    intro x hmk hmem
    rw [reachableSchedules_listSchedule_counterexampleP0, Set.mem_singleton_iff] at hmem
    subst hmem
    rw [makespan_x0P0] at hmk
    norm_num at hmk
  have hgreedy_mem := alg2NoSkipGreedySchedule_mem_reachable_listSchedule
    counterexampleP0_isWellFormed counterexampleP0_compat_all () u ψ
  rw [reachableSchedules_listSchedule_counterexampleP0, Set.mem_singleton_iff] at hgreedy_mem
  refine ⟨fun x _ hmk ↦ alg2NoSkipScheduleProb_eq_zero_of_not_mem_listSchedule
      counterexampleP0_isWellFormed () u ψ (hnot_mem x hmk),
    alg2NoSkipScheduleProb_eq_zero_of_not_mem_listSchedule counterexampleP0_isWellFormed () u ψ
      (hnot_mem xStarP0 makespan_xStarP0),
    hgreedy_mem, ?_, ?_⟩
  · rw [hgreedy_mem, makespan_x0P0]
  · rw [hgreedy_mem, makespan_x0P0]; norm_num

end Theorem1Part4

section NonDecreasingSkipFailure

section StepScoreGreedyDefs

variable {V C : Type*} {r : ℕ}

/-- Action score at decision index `k` using a step-dependent skip score `uSkip : ℕ → ℝ` and
static task-pool scores `u : V → C → ℝ`. -/
@[expose] def stepActionScore (uSkip : ℕ → ℝ) (u : V → C → ℝ) (k : ℕ) :
    ExtendedAction V C → ℝ
  | .task v c => u v c
  | .skip => uSkip k

@[simp, grind =] theorem stepActionScore_task (uSkip : ℕ → ℝ) (u : V → C → ℝ) (k : ℕ)
    (v : V) (c : C) : stepActionScore uSkip u k (.task v c) = u v c := rfl

@[simp, grind =] theorem stepActionScore_skip (uSkip : ℕ → ℝ) (u : V → C → ℝ) (k : ℕ) :
    stepActionScore uSkip u k .skip = uSkip k := rfl

/-- Greedy selection step at `(k, st)` under step-dependent skip score `uSkip`, static task
scores `u`, and tie-breaking linear order `tieOrder` (preferring larger `(score, a)`
lexicographically). -/
@[expose] def IsStepScoreGreedyStep [Fintype V] [Fintype C] [DecidableEq C]
    (tieOrder : LinearOrder (ExtendedAction V C)) (P : Problem V C r)
    (st : PartialSchedule V C) (uSkip : ℕ → ℝ) (u : V → C → ℝ) (k : ℕ)
    (a : ExtendedAction V C) : Prop :=
  a ∈ eligibleActions P st ∧
    ∀ b ∈ eligibleActions P st, b ≠ a →
      stepActionScore uSkip u k b < stepActionScore uSkip u k a ∨
        (stepActionScore uSkip u k b = stepActionScore uSkip u k a ∧ tieOrder.lt b a)

@[simp, grind =] theorem isStepScoreGreedyStep_iff [Fintype V] [Fintype C] [DecidableEq C]
    {tieOrder : LinearOrder (ExtendedAction V C)} {P : Problem V C r}
    {st : PartialSchedule V C} {uSkip : ℕ → ℝ} {u : V → C → ℝ} {k : ℕ}
    {a : ExtendedAction V C} :
    IsStepScoreGreedyStep tieOrder P st uSkip u k a ↔
      a ∈ eligibleActions P st ∧
        ∀ b ∈ eligibleActions P st, b ≠ a →
          stepActionScore uSkip u k b < stepActionScore uSkip u k a ∨
            (stepActionScore uSkip u k b = stepActionScore uSkip u k a ∧ tieOrder.lt b a) := .rfl

/-- Rollout predicate for greedy selection with step-dependent skip score `uSkip` starting from
`(k, st)`. -/
@[expose] def IsStepScoreGreedyRolloutFrom [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (tieOrder : LinearOrder (ExtendedAction V C)) (P : Problem V C r)
    (uSkip : ℕ → ℝ) (u : V → C → ℝ) :
    ℕ → PartialSchedule V C → List (ExtendedAction V C) → Prop
  | _, st, [] => st.done = Finset.univ
  | k, st, a :: ω => st.done ≠ Finset.univ ∧
      IsStepScoreGreedyStep tieOrder P st uSkip u k a ∧
      IsStepScoreGreedyRolloutFrom tieOrder P uSkip u (k + 1) (applyExtendedAction P st a) ω

@[simp, grind =] theorem isStepScoreGreedyRolloutFrom_nil [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (tieOrder : LinearOrder (ExtendedAction V C)) (P : Problem V C r)
    (uSkip : ℕ → ℝ) (u : V → C → ℝ) (k : ℕ) (st : PartialSchedule V C) :
    IsStepScoreGreedyRolloutFrom tieOrder P uSkip u k st [] ↔ st.done = Finset.univ := .rfl

@[simp, grind =] theorem isStepScoreGreedyRolloutFrom_cons [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] (tieOrder : LinearOrder (ExtendedAction V C))
    (P : Problem V C r) (uSkip : ℕ → ℝ) (u : V → C → ℝ) (k : ℕ) (st : PartialSchedule V C)
    (a : ExtendedAction V C) (ω : List (ExtendedAction V C)) :
    IsStepScoreGreedyRolloutFrom tieOrder P uSkip u k st (a :: ω) ↔
      st.done ≠ Finset.univ ∧ IsStepScoreGreedyStep tieOrder P st uSkip u k a ∧
        IsStepScoreGreedyRolloutFrom tieOrder P uSkip u (k + 1)
          (applyExtendedAction P st a) ω := .rfl

/-- Complete greedy rollout from `initPartialSchedule defaultPool` under `uSkip`, `u`, and
`tieOrder`. -/
@[expose] def IsStepScoreGreedyRollout [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (tieOrder : LinearOrder (ExtendedAction V C)) (P : Problem V C r) (defaultPool : C)
    (uSkip : ℕ → ℝ) (u : V → C → ℝ) (ω : List (ExtendedAction V C)) : Prop :=
  IsStepScoreGreedyRolloutFrom tieOrder P uSkip u 0 (initPartialSchedule defaultPool) ω

theorem isStepScoreGreedyRollout_iff [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {tieOrder : LinearOrder (ExtendedAction V C)} {P : Problem V C r} {defaultPool : C}
    {uSkip : ℕ → ℝ} {u : V → C → ℝ} {ω : List (ExtendedAction V C)} :
    IsStepScoreGreedyRollout tieOrder P defaultPool uSkip u ω ↔
      IsStepScoreGreedyRolloutFrom tieOrder P uSkip u 0
        (initPartialSchedule defaultPool) ω := .rfl

theorem IsStepScoreGreedyRolloutFrom.isAlg2RolloutFrom [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] {tieOrder : LinearOrder (ExtendedAction V C)} {P : Problem V C r}
    {uSkip : ℕ → ℝ} {u : V → C → ℝ} {k : ℕ} {st : PartialSchedule V C}
    {ω : List (ExtendedAction V C)}
    (hω : IsStepScoreGreedyRolloutFrom tieOrder P uSkip u k st ω) :
    IsAlg2RolloutFrom P st ω := by
  induction ω generalizing k st with
  | nil => exact (isAlg2RolloutFrom_nil P st).mpr hω
  | cons a ω ih =>
    rcases hω with ⟨hne, hg, hr⟩
    exact (isAlg2RolloutFrom_cons P st a ω).mpr
      ⟨hne, (mem_eligibleActions P st a).mp hg.1, ih hr⟩

theorem IsStepScoreGreedyRollout.isAlg2Rollout [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] {tieOrder : LinearOrder (ExtendedAction V C)} {P : Problem V C r}
    {defaultPool : C} {uSkip : ℕ → ℝ} {u : V → C → ℝ} {ω : List (ExtendedAction V C)}
    (hω : IsStepScoreGreedyRollout tieOrder P defaultPool uSkip u ω) :
    IsAlg2Rollout P defaultPool ω :=
  IsStepScoreGreedyRolloutFrom.isAlg2RolloutFrom hω

end StepScoreGreedyDefs

section MonotoneSkipCounterexample

private def scoreLexLt {α : Type*} (tieOrder : LinearOrder α) (s : α → ℝ) (b a : α) : Prop :=
  s b < s a ∨ (s b = s a ∧ tieOrder.lt b a)

private lemma scoreLexLt_asymm {α : Type*} (tieOrder : LinearOrder α) (s : α → ℝ) {a b : α}
    (h1 : scoreLexLt tieOrder s b a) (h2 : scoreLexLt tieOrder s a b) : False := by
  rcases h1 with hlt1 | ⟨heq1, hord1⟩ <;> rcases h2 with hlt2 | ⟨heq2, hord2⟩
  · linarith
  · linarith
  · linarith
  · exact @lt_asymm _ tieOrder.toPreorder a b hord2 hord1

private lemma scoreLexLt_trans {α : Type*} (tieOrder : LinearOrder α) (s : α → ℝ) {a b c : α}
    (h1 : scoreLexLt tieOrder s c b) (h2 : scoreLexLt tieOrder s b a) :
    scoreLexLt tieOrder s c a := by
  rcases h1 with hlt1 | ⟨heq1, hord1⟩ <;> rcases h2 with hlt2 | ⟨heq2, hord2⟩
  · exact .inl (hlt1.trans hlt2)
  · exact .inl (heq2 ▸ hlt1)
  · exact .inl (heq1 ▸ hlt2)
  · exact .inr ⟨heq1.trans heq2, @lt_trans _ tieOrder.toPreorder c b a hord1 hord2⟩

private lemma skipBeats_mono {V C : Type*} (tieOrder : LinearOrder (ExtendedAction V C))
    {uSkip : ℕ → ℝ} {u : V → C → ℝ} {k₁ k₂ : ℕ} (hk : uSkip k₁ ≤ uSkip k₂) {v : V} {c : C}
    (h : scoreLexLt tieOrder (stepActionScore uSkip u k₁) (.task v c) .skip) :
    scoreLexLt tieOrder (stepActionScore uSkip u k₂) (.task v c) .skip := by
  rcases h with hlt | ⟨heq, hord⟩
  · exact .inl (by simp only [stepActionScore_task, stepActionScore_skip] at hlt ⊢; linarith)
  · rcases lt_or_eq_of_le hk with hlt | heq'
    · exact .inl (by simp only [stepActionScore_task, stepActionScore_skip] at heq ⊢; linarith)
    · exact .inr
        ⟨by simp only [stepActionScore_task, stepActionScore_skip] at heq ⊢; linarith, hord⟩

private lemma isStepScoreGreedyRolloutFrom_append {V C : Type*} {r : ℕ} [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] {tieOrder : LinearOrder (ExtendedAction V C)}
    {P : Problem V C r} {uSkip : ℕ → ℝ} {u : V → C → ℝ} {k : ℕ} {st : PartialSchedule V C}
    {pfx : List (ExtendedAction V C)} {a : ExtendedAction V C}
    {sfx : List (ExtendedAction V C)}
    (h : IsStepScoreGreedyRolloutFrom tieOrder P uSkip u k st (pfx ++ a :: sfx)) :
    let st' := alg2RunTrace P st pfx
    st'.done ≠ Finset.univ ∧
      IsStepScoreGreedyStep tieOrder P st' uSkip u (k + pfx.length) a ∧
      IsStepScoreGreedyRolloutFrom tieOrder P uSkip u (k + pfx.length + 1)
        (applyExtendedAction P st' a) sfx := by
  induction pfx generalizing k st with
  | nil => simpa [alg2RunTrace_nil] using h
  | cons b pfx ih =>
    rcases h with ⟨_, _, hrest⟩
    simpa [alg2RunTrace_cons, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using ih hrest

private lemma isAlg2StepsValid_start_pool_eq {V C : Type*} {r : ℕ} [Fintype V] [DecidableEq V]
    [DecidableEq C] {P : Problem V C r} {st : PartialSchedule V C}
    {ω : List (ExtendedAction V C)} (hω : IsAlg2StepsValid P st ω) {v : V} (hv : v ∈ st.done) :
    v ∈ (alg2RunTrace P st ω).done ∧
      (alg2RunTrace P st ω).start v = st.start v ∧
      (alg2RunTrace P st ω).pool v = st.pool v := by
  induction ω generalizing st with
  | nil => simp [hv]
  | cons a l ih =>
    rcases hω with ⟨_, ha, hr⟩
    cases a with
    | task v' c' =>
      have hne : v ≠ v' := fun h ↦ ha.1 (h ▸ hv)
      rw [applyExtendedAction_task] at hr
      obtain ⟨h1, h2, h3⟩ := ih hr (Finset.mem_insert_of_mem hv)
      rw [alg2RunTrace_cons, applyExtendedAction_task]
      simp only [dispatchStep_start, dispatchStep_pool, hne, ↓reduceIte] at h2 h3
      exact ⟨h1, h2, h3⟩
    | skip =>
      simpa [alg2RunTrace_cons, applyExtendedAction_skip] using ih hr hv

private lemma isAlg2StepsValid_tCur_le_start {V C : Type*} {r : ℕ} [Fintype V] [DecidableEq V]
    [DecidableEq C] {P : Problem V C r} {st : PartialSchedule V C}
    {ω : List (ExtendedAction V C)} (hω : IsAlg2StepsValid P st ω) {v : V} (hv : v ∉ st.done)
    (hfin : v ∈ (alg2RunTrace P st ω).done) :
    st.tCur ≤ (alg2RunTrace P st ω).start v := by
  induction ω generalizing st with
  | nil => rw [alg2RunTrace_nil] at hfin; exact (hv hfin).elim
  | cons a l ih =>
    rcases hω with ⟨_, ha, hr⟩
    cases a with
    | task v' c' =>
      by_cases hvv : v = v'
      · subst hvv
        have hdone' : v ∈ (dispatchStep st v c').done := by simp
        obtain ⟨_, hs, _⟩ := isAlg2StepsValid_start_pool_eq hr hdone'
        simpa [alg2RunTrace_cons, applyExtendedAction_task] using hs.symm.le
      · have hnot' : v ∉ (dispatchStep st v' c').done := by simp [hv, hvv]
        rw [alg2RunTrace_cons, applyExtendedAction_task] at hfin ⊢
        simpa using ih hr hnot' hfin
    | skip =>
      rw [alg2RunTrace_cons, applyExtendedAction_skip] at hfin ⊢
      exact (tCur_le_nextCompletionTime P st).trans (by simpa using ih hr hv hfin)

private lemma isAlg2StepsValid_tCur_mono {V C : Type*} {r : ℕ} [Fintype V] [DecidableEq V]
    [DecidableEq C] {P : Problem V C r} {st : PartialSchedule V C}
    {ω : List (ExtendedAction V C)} (hω : IsAlg2StepsValid P st ω) :
    st.tCur ≤ (alg2RunTrace P st ω).tCur := by
  induction ω generalizing st with
  | nil => simp
  | cons a l ih =>
    rcases hω with ⟨_, _, hr⟩
    cases a with
    | task v c => simpa [alg2RunTrace_cons, applyExtendedAction_task] using ih hr
    | skip =>
      rw [alg2RunTrace_cons, applyExtendedAction_skip]
      exact (tCur_le_nextCompletionTime P st).trans (by simpa using ih hr)

private lemma isAlg2RolloutFrom_exists_task_split {V C : Type*} {r : ℕ} [Fintype V]
    [DecidableEq V] [DecidableEq C] {P : Problem V C r} {st : PartialSchedule V C}
    {ω : List (ExtendedAction V C)} (hω : IsAlg2RolloutFrom P st ω) {v : V}
    (hv : v ∉ st.done) :
    ∃ (pfx : List (ExtendedAction V C)) (c : C) (sfx : List (ExtendedAction V C)),
      ω = pfx ++ .task v c :: sfx := by
  induction ω generalizing st with
  | nil =>
    have hd := (isAlg2RolloutFrom_nil P st).mp hω
    exact (hv (hd ▸ Finset.mem_univ v)).elim
  | cons a l ih =>
    rcases (isAlg2RolloutFrom_cons P st a l).mp hω with ⟨_, _, hr⟩
    cases a with
    | skip =>
      obtain ⟨pfx, c, sfx, rfl⟩ := ih hr hv
      exact ⟨.skip :: pfx, c, sfx, rfl⟩
    | task v' c' =>
      by_cases hvv : v' = v
      · subst hvv; exact ⟨[], c', l, rfl⟩
      · have hv' : v ∉ (dispatchStep st v' c').done := by simp [hv, Ne.symm hvv]
        obtain ⟨pfx, c, sfx, rfl⟩ := ih hr hv'
        exact ⟨.task v' c' :: pfx, c, sfx, rfl⟩

private lemma exists_first_skip {α : Type*} (x : α) (l : List α) (hx : x ∈ l) :
    ∃ pfx sfx : List α, l = pfx ++ x :: sfx ∧ x ∉ pfx := by
  classical
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact ⟨[], t, rfl, by simp⟩
    · by_cases hax : a = x
      · subst hax; exact ⟨[], t, rfl, by simp⟩
      · obtain ⟨pfx, sfx, rfl, hnp⟩ := ih ht
        exact ⟨a :: pfx, sfx, rfl, fun h ↦ (List.mem_cons.mp h).elim (Ne.symm hax) hnp⟩

private lemma no_skip_alg2RunTrace_tCur_zero {V C : Type*} {r : ℕ} [DecidableEq V]
    {P : Problem V C r} {st : PartialSchedule V C} (ht : st.tCur = 0)
    {pfx : List (ExtendedAction V C)} (hns : .skip ∉ pfx) :
    (alg2RunTrace P st pfx).tCur = 0 := by
  induction pfx generalizing st with
  | nil => simpa using ht
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at hns
    cases a with
    | skip => exact (hns.1 rfl).elim
    | task v c =>
      rw [alg2RunTrace_cons, applyExtendedAction_task]
      exact ih (by simpa using ht) hns.2

private lemma counterexampleP0_feasible_bounds {x : Schedule (Fin 8) Unit}
    (hx : IsFeasibleSchedule counterexampleP0 x) (hm : makespan counterexampleP0 x ≤ 16 / 5) :
    x.start 0 < 1 ∧ x.start 1 < 1 ∧ x.start 2 < 1 ∧
      1 ≤ x.start 3 ∧ x.start 3 ≤ 6 / 5 ∧
      11 / 10 ≤ x.start 4 ∧ x.start 4 ≤ 6 / 5 ∧
      6 / 5 < x.start 5 ∧ x.start 5 ≤ 11 / 5 ∧
      2 ≤ x.start 6 ∧ x.start 6 ≤ 11 / 5 ∧
      21 / 10 ≤ x.start 7 ∧ x.start 7 ≤ 11 / 5 := by
  have hend : ∀ v : Fin 8, x.endTime counterexampleP0 v ≤ 16 / 5 := fun v ↦
    (endTime_le_makespan counterexampleP0 x v).trans hm
  have hpool : ∀ v : Fin 8, x.pool v = () := fun _ ↦ rfl
  have h0_nn : 0 ≤ x.start 0 := hx.start_nonneg 0
  have h1_nn : 0 ≤ x.start 1 := hx.start_nonneg 1
  have h2_nn : 0 ≤ x.start 2 := hx.start_nonneg 2
  have h03 : x.endTime counterexampleP0 0 ≤ x.start 3 := hx.prec (by simp)
  have h05 : x.endTime counterexampleP0 0 ≤ x.start 5 := hx.prec (by simp)
  have h36 : x.endTime counterexampleP0 3 ≤ x.start 6 := hx.prec (by simp)
  have h14 : x.endTime counterexampleP0 1 ≤ x.start 4 := hx.prec (by simp)
  have h47 : x.endTime counterexampleP0 4 ≤ x.start 7 := hx.prec (by simp)
  have he0 : x.endTime counterexampleP0 0 = x.start 0 + 1 := by
    simp [Schedule.endTime_def, hpool]
  have he1 : x.endTime counterexampleP0 1 = x.start 1 + 11 / 10 := by
    simp [Schedule.endTime_def, hpool]
  have he2 : x.endTime counterexampleP0 2 = x.start 2 + 6 / 5 := by
    simp [Schedule.endTime_def, hpool]
  have he3 : x.endTime counterexampleP0 3 = x.start 3 + 1 := by
    simp [Schedule.endTime_def, hpool]
  have he4 : x.endTime counterexampleP0 4 = x.start 4 + 1 := by
    simp [Schedule.endTime_def, hpool]
  have he5 : x.endTime counterexampleP0 5 = x.start 5 + 1 := by
    simp [Schedule.endTime_def, hpool]
  have he6 : x.endTime counterexampleP0 6 = x.start 6 + 1 := by
    simp [Schedule.endTime_def, hpool]
  have he7 : x.endTime counterexampleP0 7 = x.start 7 + 1 := by
    simp [Schedule.endTime_def, hpool]
  have hs3_ge : 1 ≤ x.start 3 := by linarith
  have hs3_le : x.start 3 ≤ 6 / 5 := by linarith [hend 6]
  have hs4_ge : 11 / 10 ≤ x.start 4 := by linarith
  have hs4_le : x.start 4 ≤ 6 / 5 := by linarith [hend 7]
  have hs5_ge : 1 ≤ x.start 5 := by linarith
  have hs5_le : x.start 5 ≤ 11 / 5 := by linarith [hend 5]
  have hs6_ge : 2 ≤ x.start 6 := by linarith
  have hs6_le : x.start 6 ≤ 11 / 5 := by linarith [hend 6]
  have hs7_ge : 21 / 10 ≤ x.start 7 := by linarith
  have hs7_le : x.start 7 ≤ 11 / 5 := by linarith [hend 7]
  have hs0_lt : x.start 0 < 1 := by linarith [hend 6]
  have hs1_lt : x.start 1 < 1 := by linarith [hend 7]
  have hcap_contra : ∀ (S : Finset (Fin 8)) (τ : ℝ), 0 ≤ τ →
      (∀ v ∈ S, x.start v ≤ τ ∧ τ < x.endTime counterexampleP0 v) →
      3 < ∑ v ∈ S, counterexampleP0.demand v 0 → False := by
    intro S τ hτ hrun hsum_gt
    have hsub : S ⊆ runningTasks counterexampleP0 x τ () := by
      intro v hv
      rw [mem_runningTasks]
      exact ⟨rfl, (hrun v hv).1, (hrun v hv).2⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦
      counterexampleP0_isWellFormed.demand_nonneg z 0
    have hcap := hx.cap hτ () 0
    rw [counterexampleP0_capacity] at hcap
    linarith
  have hs5_gt : 6 / 5 < x.start 5 := by
    by_contra hle
    push Not at hle
    let τ := max (x.start 5) (max (x.start 3) (x.start 4))
    have hτ_ge : 11 / 10 ≤ τ := le_max_of_le_right (le_max_of_le_right hs4_ge)
    have hτ_le : τ ≤ 6 / 5 := max_le hle (max_le hs3_le hs4_le)
    refine hcap_contra {3, 4, 5} τ (by linarith) ?_ (by simp; norm_num)
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨le_max_of_le_right (le_max_left _ _), by linarith⟩
    · exact ⟨le_max_of_le_right (le_max_right _ _), by linarith⟩
    · exact ⟨le_max_left _ _, by linarith⟩
  have hs2_lt : x.start 2 < 1 := by
    by_contra hge
    push Not at hge
    rcases le_or_gt (x.start 2) (6 / 5) with hs2_le | hs2_gt
    · let τ := max (x.start 2) (max (x.start 3) (x.start 4))
      have hτ_ge : 11 / 10 ≤ τ := le_max_of_le_right (le_max_of_le_right hs4_ge)
      have hτ_le : τ ≤ 6 / 5 := max_le hs2_le (max_le hs3_le hs4_le)
      refine hcap_contra {2, 3, 4} τ (by linarith) ?_ (by simp; norm_num)
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨le_max_left _ _, by linarith⟩
      · exact ⟨le_max_of_le_right (le_max_left _ _), by linarith⟩
      · exact ⟨le_max_of_le_right (le_max_right _ _), by linarith⟩
    · have hs2_le : x.start 2 ≤ 2 := by linarith [hend 2]
      refine hcap_contra {2, 5, 6, 7} (11 / 5) (by norm_num) ?_ (by simp; norm_num)
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨hs5_le, by linarith⟩
      · exact ⟨hs6_le, by linarith⟩
      · exact ⟨hs7_le, by linarith⟩
  exact ⟨hs0_lt, hs1_lt, hs2_lt, hs3_ge, hs3_le, hs4_ge, hs4_le, hs5_gt, hs5_le,
    hs6_ge, hs6_le, hs7_ge, hs7_le⟩

private lemma counterexampleP0_s4_eligible {st : PartialSchedule (Fin 8) Unit}
    (ht : st.tCur = 1) (hd : st.done = {0, 1, 2}) (hs : ∀ z ∈ st.done, st.start z = 0) :
    .task (5 : Fin 8) () ∈ eligibleActions counterexampleP0 st ∧
      .skip ∈ eligibleActions counterexampleP0 st ∧
      ∀ b ∈ eligibleActions counterexampleP0 st, b = .skip ∨ b = .task 5 () := by
  have hs0 : st.start 0 = 0 := hs 0 (by simp [hd])
  have hs1 : st.start 1 = 0 := hs 1 (by simp [hd])
  have hs2 : st.start 2 = 0 := hs 2 (by simp [hd])
  have hpool : ∀ z : Fin 8, st.pool z = () := fun _ ↦ rfl
  have hact_sub : partialActiveTasks counterexampleP0 st 1 () ⊆ {1, 2} := by
    intro z hz
    rw [mem_partialActiveTasks] at hz
    have hzd : z ∈ ({0, 1, 2} : Finset (Fin 8)) := hd ▸ hz.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzd ⊢
    rcases hzd with rfl | rfl | rfl
    · exfalso; simp [hs0, hpool] at hz
    · exact .inl rfl
    · exact .inr rfl
  have h1_act : (1 : Fin 8) ∈ partialActiveTasks counterexampleP0 st 1 () := by
    rw [mem_partialActiveTasks]; simp [hd, hs1, hpool]; norm_num
  have h2_act : (2 : Fin 8) ∈ partialActiveTasks counterexampleP0 st 1 () := by
    rw [mem_partialActiveTasks]; simp [hd, hs2, hpool]; norm_num
  have hact_eq : partialActiveTasks counterexampleP0 st 1 () = {1, 2} := by
    apply Finset.Subset.antisymm hact_sub
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hel5 : IsExtendedActionEligible counterexampleP0 st (.task 5 ()) := by
    rw [isExtendedActionEligible_task, isDispatchEligible_iff, Fin.forall_fin_one, ht, hact_eq]
    refine ⟨by simp [hd], fun u hu ↦ ?_, by simp; norm_num, by simp⟩
    rw [counterexampleP0_dag_adj] at hu
    rcases hu with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · simp at h
    · exact ⟨by simp [hd], by simp [hs0, hpool]⟩
    · simp at h
    · simp at h
    · simp at h
  have hel_skip : IsExtendedActionEligible counterexampleP0 st .skip := by
    rw [isExtendedActionEligible_skip]
    exact ⟨1, by simp [hd], by simp [hs1, ht], by simp [hs1, ht, hpool]; norm_num⟩
  refine ⟨(mem_eligibleActions counterexampleP0 st _).mpr hel5,
    (mem_eligibleActions counterexampleP0 st _).mpr hel_skip, fun b hb ↦ ?_⟩
  cases b with
  | skip => exact .inl rfl
  | task v c =>
    cases c
    have hel := (mem_eligibleActions counterexampleP0 st _).mp hb
    rw [isExtendedActionEligible_task, isDispatchEligible_iff, Fin.forall_fin_one,
      ht, hact_eq] at hel
    rcases hel with ⟨hv_not, hv_prec, hv_cap, _⟩
    fin_cases v
    · exact absurd (by simp [hd]) hv_not
    · exact absurd (by simp [hd]) hv_not
    · exact absurd (by simp [hd]) hv_not
    · simp at hv_cap; norm_num at hv_cap
    · obtain ⟨_, h1e⟩ := hv_prec 1 (by simp)
      simp [hs1, hpool] at h1e; norm_num at h1e
    · exact .inr rfl
    · obtain ⟨h3d, _⟩ := hv_prec 3 (by simp)
      simp [hd] at h3d
    · obtain ⟨h4d, _⟩ := hv_prec 4 (by simp)
      simp [hd] at h4d

private lemma counterexampleP0_s5_task6_eligible {st : PartialSchedule (Fin 8) Unit}
    (hs : st.IsSound counterexampleP0) (hno : ¬ HasRunningTask counterexampleP0 st)
    (h3d : (3 : Fin 8) ∈ st.done) (h6n : (6 : Fin 8) ∉ st.done) :
    .task (6 : Fin 8) () ∈ eligibleActions counterexampleP0 st := by
  refine (mem_eligibleActions counterexampleP0 st _).mpr ?_
  rw [isExtendedActionEligible_task, isDispatchEligible_iff, Fin.forall_fin_one]
  have hact_empty : partialActiveTasks counterexampleP0 st st.tCur () = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨hud, _, h1, h2⟩ := (mem_partialActiveTasks _ _ _ _ _).mp hu
    exact hno ⟨u, hud, h1, h2⟩
  refine ⟨h6n, fun u hu ↦ ?_, by rw [hact_empty]; simp, by simp⟩
  rw [counterexampleP0_dag_adj] at hu
  rcases hu with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  · simp at h
  · refine ⟨h3d, ?_⟩
    by_contra hlt
    push Not at hlt
    exact hno ⟨3, h3d, (hs.2.1 3 h3d).2.1, hlt⟩
  · simp at h
  · simp at h

private lemma counterexampleP0_s5_task7_eligible {st : PartialSchedule (Fin 8) Unit}
    (hs : st.IsSound counterexampleP0) (hno : ¬ HasRunningTask counterexampleP0 st)
    (h4d : (4 : Fin 8) ∈ st.done) (h7n : (7 : Fin 8) ∉ st.done) :
    .task (7 : Fin 8) () ∈ eligibleActions counterexampleP0 st := by
  refine (mem_eligibleActions counterexampleP0 st _).mpr ?_
  rw [isExtendedActionEligible_task, isDispatchEligible_iff, Fin.forall_fin_one]
  have hact_empty : partialActiveTasks counterexampleP0 st st.tCur () = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨hud, _, h1, h2⟩ := (mem_partialActiveTasks _ _ _ _ _).mp hu
    exact hno ⟨u, hud, h1, h2⟩
  refine ⟨h7n, fun u hu ↦ ?_, by rw [hact_empty]; simp, by simp⟩
  rw [counterexampleP0_dag_adj] at hu
  rcases hu with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · refine ⟨h4d, ?_⟩
    by_contra hlt
    push Not at hlt
    exact hno ⟨4, h4d, (hs.2.1 4 h4d).2.1, hlt⟩

/-- **Section 5.3 / Figure 5 impossibility**: On `counterexampleP0`,
for ANY non-decreasing skip score function `uSkip : ℕ → ℝ` (`Monotone uSkip`), ANY static task
scores `u : Fin 8 → Unit → ℝ`, and ANY fixed tie-breaking linear order `tieOrder`, every valid
greedy rollout achieves makespan strictly greater than `16 / 5`. -/
theorem no_optimal_greedy_of_monotone_skip (uSkip : ℕ → ℝ) (huSkip : Monotone uSkip)
    (u : Fin 8 → Unit → ℝ) (tieOrder : LinearOrder (ExtendedAction (Fin 8) Unit))
    {ω : List (ExtendedAction (Fin 8) Unit)}
    (hω : IsStepScoreGreedyRollout tieOrder counterexampleP0 () uSkip u ω) :
    16 / 5 < makespan counterexampleP0 (alg2RolloutSchedule counterexampleP0 () ω) := by
  by_contra hm_not
  push Not at hm_not
  have hroll : IsAlg2Rollout counterexampleP0 () ω := hω.isAlg2Rollout
  let x := alg2RolloutSchedule counterexampleP0 () ω
  have hx : IsFeasibleSchedule counterexampleP0 x :=
    hroll.isFeasibleSchedule counterexampleP0_isWellFormed
  obtain ⟨hs0_lt, hs1_lt, hs2_lt, _, hs3_le, hs4_ge, hs4_le, hs5_gt, hs5_le,
    hs6_ge, hs6_le, hs7_ge, _⟩ := counterexampleP0_feasible_bounds hx hm_not
  have hskip_mem : .skip ∈ ω := by
    by_contra hns
    have ht0 := no_skip_alg2RunTrace_tCur_zero (P := counterexampleP0)
      (initPartialSchedule_tCur ()) hns
    have hs_fin := hroll.1.isSound counterexampleP0_isWellFormed
      (isSound_initPartialSchedule counterexampleP0_isWellFormed ())
    have hx_s3 : x.start 3 ≤ 0 := by
      have hle := (hs_fin.2.1 3 (hroll.2 ▸ Finset.mem_univ 3)).2.1
      simpa [x, alg2RolloutSchedule_def, ht0] using hle
    have hx_3ge : 1 ≤ x.start 3 := by
      have hp := hx.prec (by simp : counterexampleP0.dag.Adj 0 3)
      have h0 := hx.start_nonneg 0
      simp [Schedule.endTime_def] at hp; linarith
    linarith
  obtain ⟨pfx, sfx, rfl, hns⟩ := exists_first_skip .skip ω hskip_mem
  let st := alg2RunTrace counterexampleP0 (initPartialSchedule ()) pfx
  have hvalid_pfx : IsAlg2StepsValid counterexampleP0 (initPartialSchedule ()) pfx :=
    (isAlg2StepsValid_append _ _ pfx _).mp hroll.1 |>.1
  have hs_st : st.IsSound counterexampleP0 :=
    hvalid_pfx.isSound counterexampleP0_isWellFormed
      (isSound_initPartialSchedule counterexampleP0_isWellFormed ())
  have ht0 : st.tCur = 0 := no_skip_alg2RunTrace_tCur_zero (initPartialSchedule_tCur ()) hns
  have hstart0 : ∀ z ∈ st.done, st.start z = 0 := fun z hz ↦
    le_antisymm (by simpa [ht0] using (hs_st.2.1 z hz).2.1) (hs_st.2.1 z hz).1
  have hdone_sub : st.done ⊆ {0, 1, 2} := by
    intro z hz
    have hp := hs_st.2.2.1
    fin_cases z
    · simp
    · simp
    · simp
    · obtain ⟨h0d, h0e⟩ := hp 0 3 (by simp) hz
      simp [hstart0 0 h0d, hstart0 3 hz] at h0e; linarith
    · obtain ⟨h1d, h1e⟩ := hp 1 4 (by simp) hz
      simp [hstart0 1 h1d, hstart0 4 hz] at h1e; norm_num at h1e
    · obtain ⟨h0d, h0e⟩ := hp 0 5 (by simp) hz
      simp [hstart0 0 h0d, hstart0 5 hz] at h0e; linarith
    · obtain ⟨h3d, _⟩ := hp 3 6 (by simp) hz
      obtain ⟨h0d, h0e⟩ := hp 0 3 (by simp) h3d
      simp [hstart0 0 h0d, hstart0 3 h3d] at h0e; linarith
    · obtain ⟨h4d, _⟩ := hp 4 7 (by simp) hz
      obtain ⟨h1d, h1e⟩ := hp 1 4 (by simp) h4d
      simp [hstart0 1 h1d, hstart0 4 h4d] at h1e; norm_num at h1e
  obtain ⟨_, hstep_skip, hsfx_raw⟩ := isStepScoreGreedyRolloutFrom_append hω
  let st4 := advanceStep counterexampleP0 st
  have hsfx : IsStepScoreGreedyRolloutFrom tieOrder counterexampleP0 uSkip u
      (pfx.length + 1) st4 sfx := by
    simpa [st, st4, applyExtendedAction_skip] using hsfx_raw
  have hrun_st : HasRunningTask counterexampleP0 st := by
    have hel := (mem_eligibleActions counterexampleP0 st .skip).mp hstep_skip.1
    simpa [isExtendedActionEligible_skip] using hel
  have h1_le_st4 : 1 ≤ st4.tCur := by
    obtain ⟨u_run, hud, _, _, hueq⟩ := exists_running_endTime_eq_nextCompletionTime hrun_st
    have hu012 : u_run ∈ ({0, 1, 2} : Finset (Fin 8)) := hdone_sub hud
    have hus0 : st.start u_run = 0 := hstart0 u_run hud
    have hact1 : 1 ≤ counterexampleP0.actualTime u_run () := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu012
      rcases hu012 with rfl | rfl | rfl <;> simp <;> norm_num
    have hst4_t : st4.tCur = nextCompletionTime counterexampleP0 st := rfl
    rw [hst4_t, ← hueq, hus0, zero_add]
    exact hact1
  have hsfx_roll : IsAlg2RolloutFrom counterexampleP0 st4 sfx := hsfx.isAlg2RolloutFrom
  have hx_eq_sfx : x = (alg2RunTrace counterexampleP0 st4 sfx).toSchedule := by
    simp [x, alg2RolloutSchedule_def, alg2RunTrace_append, alg2RunTrace_cons, st, st4]
  have hdone_012 : ∀ v ∈ ({0, 1, 2} : Finset (Fin 8)), v ∈ st.done := by
    intro v hv
    by_contra hvn
    have hvn4 : v ∉ st4.done := by simpa [st4] using hvn
    have hle := isAlg2StepsValid_tCur_le_start hsfx_roll.1 hvn4 (hsfx_roll.2 ▸ Finset.mem_univ v)
    have hge1 : 1 ≤ x.start v := by rw [hx_eq_sfx]; exact h1_le_st4.trans hle
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> linarith
  have hdone_eq : st.done = {0, 1, 2} :=
    Finset.Subset.antisymm hdone_sub fun v hv ↦ hdone_012 v hv
  have hnext_st : nextCompletionTime counterexampleP0 st = 1 := by
    have hle : nextCompletionTime counterexampleP0 st ≤ 1 := by
      have h0d : (0 : Fin 8) ∈ st.done := by simp [hdone_eq]
      have h0s : st.start 0 = 0 := hstart0 0 h0d
      simpa [h0s, ht0] using nextCompletionTime_le_endTime (P := counterexampleP0) (st := st)
        (u := 0) h0d (by simp [h0s, ht0]) (by simp [h0s, ht0])
    exact le_antisymm hle h1_le_st4
  have hst4_t : st4.tCur = 1 := by simp [st4, hnext_st]
  have hst4_done : st4.done = {0, 1, 2} := by simpa [st4] using hdone_eq
  have hst4_start : ∀ z ∈ st4.done, st4.start z = 0 := fun z hz ↦ hstart0 z hz
  have hs4_elig := counterexampleP0_s4_eligible hst4_t hst4_done hst4_start
  rcases sfx with _ | ⟨a4, sfx1⟩
  · have hd := (isStepScoreGreedyRolloutFrom_nil _ _ _ _ _ _).mp hsfx
    rw [hst4_done] at hd; exact absurd hd (by decide)
  rcases (isStepScoreGreedyRolloutFrom_cons _ _ _ _ _ _ _ _).mp hsfx with
    ⟨_, hstep4, hsfx1_raw⟩
  let k0 := pfx.length + 1
  have ha4_skip : a4 = .skip := by
    rcases hs4_elig.2.2 a4 hstep4.1 with rfl | rfl
    · rfl
    · have h5d : (5 : Fin 8) ∈ (dispatchStep st4 5 ()).done := by simp
      have h1r : IsStepScoreGreedyRolloutFrom tieOrder counterexampleP0 uSkip u
          (k0 + 1) (dispatchStep st4 5 ()) sfx1 := by
        simpa [k0, applyExtendedAction_task] using hsfx1_raw
      have hs5_eq := (isAlg2StepsValid_start_pool_eq h1r.isAlg2RolloutFrom.1 h5d).2.1
      have hx5 : x.start 5 = 1 := by
        simpa [hx_eq_sfx, alg2RunTrace_cons, applyExtendedAction_task, hst4_t] using hs5_eq
      linarith
  subst ha4_skip
  have hskip_beats_5_k0 :
      scoreLexLt tieOrder (stepActionScore uSkip u k0) (.task 5 ()) .skip := by
    simpa [scoreLexLt, k0] using hstep4.2 (.task 5 ()) hs4_elig.1 (by simp)
  let st4' := advanceStep counterexampleP0 st4
  have hsfx1 : IsStepScoreGreedyRolloutFrom tieOrder counterexampleP0 uSkip u
      (k0 + 1) st4' sfx1 := by
    simpa [k0, st4', applyExtendedAction_skip] using hsfx1_raw
  have hnext_st4 : nextCompletionTime counterexampleP0 st4 = 11 / 10 := by
    have h1d : (1 : Fin 8) ∈ st4.done := by simp [hst4_done]
    have h1s : st4.start 1 = 0 := hst4_start 1 h1d
    have hle : nextCompletionTime counterexampleP0 st4 ≤ 11 / 10 := by
      simpa [h1s] using nextCompletionTime_le_endTime (P := counterexampleP0) (st := st4)
        (u := 1) h1d (by simp [h1s, hst4_t]) (by simp [h1s, hst4_t]; norm_num)
    have hrun4 : HasRunningTask counterexampleP0 st4 :=
      (mem_eligibleActions counterexampleP0 st4 .skip).mp hs4_elig.2.1
    obtain ⟨z, hzd, _, hz2, hzeq⟩ := exists_running_endTime_eq_nextCompletionTime hrun4
    have hzs : st4.start z = 0 := hst4_start z hzd
    have hz012 : z ∈ ({0, 1, 2} : Finset (Fin 8)) := hst4_done ▸ hzd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz012
    rcases hz012 with rfl | rfl | rfl
    · simp [hzs, hst4_t] at hz2
    · rw [← hzeq, hzs]; simp
    · rw [← hzeq, hzs]; simp at hzeq; linarith
  have hst4'_t : st4'.tCur = 11 / 10 := by simp [st4', hnext_st4]
  have hst4'_done : st4'.done = {0, 1, 2} := by simpa [st4'] using hst4_done
  have hs4'_sound : st4'.IsSound counterexampleP0 :=
    (hs_st.advanceStep).advanceStep
  have h5_not4' : (5 : Fin 8) ∉ st4'.done := by simp [hst4'_done]
  obtain ⟨pfx5, c5, sfx5, rfl⟩ :=
    isAlg2RolloutFrom_exists_task_split hsfx1.isAlg2RolloutFrom h5_not4'
  cases c5
  let k5 := k0 + 1 + pfx5.length
  let st5 := alg2RunTrace counterexampleP0 st4' pfx5
  obtain ⟨_, hstep5_raw, hsfx5_raw⟩ := isStepScoreGreedyRolloutFrom_append hsfx1
  have hstep5 : IsStepScoreGreedyStep tieOrder counterexampleP0 st5 uSkip u k5 (.task 5 ()) :=
    hstep5_raw
  have hs_st5 : st5.IsSound counterexampleP0 :=
    ((isAlg2StepsValid_append _ _ pfx5 _).mp hsfx1.isAlg2RolloutFrom.1).1.isSound
      counterexampleP0_isWellFormed hs4'_sound
  have hskip_beats_5_k5 :
      scoreLexLt tieOrder (stepActionScore uSkip u k5) (.task 5 ()) .skip :=
    skipBeats_mono tieOrder (huSkip (by dsimp [k5]; omega)) hskip_beats_5_k0
  have hno_run5 : ¬ HasRunningTask counterexampleP0 st5 := by
    intro hrun5
    have hskip_el5 : .skip ∈ eligibleActions counterexampleP0 st5 :=
      (mem_eligibleActions counterexampleP0 st5 .skip).mpr hrun5
    exact scoreLexLt_asymm tieOrder (stepActionScore uSkip u k5)
      (hstep5.2 .skip hskip_el5 (by simp)) hskip_beats_5_k5
  have hrem5_roll : IsAlg2RolloutFrom counterexampleP0 st5 (.task 5 () :: sfx5) :=
    ⟨((isAlg2StepsValid_append _ _ pfx5 _).mp hsfx1.isAlg2RolloutFrom.1).2,
      by simpa [st5, alg2RunTrace_append] using hsfx1.isAlg2RolloutFrom.2⟩
  have hx_eq_st5 : x = (alg2RunTrace counterexampleP0 st5 (.task 5 () :: sfx5)).toSchedule := by
    simp [hx_eq_sfx, alg2RunTrace_cons, alg2RunTrace_append, applyExtendedAction_skip, st4', st5]
  have hx_start_done5 : ∀ z ∈ st5.done, x.start z = st5.start z := fun z hz ↦ by
    simpa [hx_eq_st5] using (isAlg2StepsValid_start_pool_eq hrem5_roll.1 hz).2.1
  have hx_start_not5 : ∀ z ∉ st5.done, st5.tCur ≤ x.start z := fun z hz ↦ by
    simpa [hx_eq_st5] using isAlg2StepsValid_tCur_le_start hrem5_roll.1 hz
      (hrem5_roll.2 ▸ Finset.mem_univ z)
  let st6 := dispatchStep st5 5 ()
  have hsfx5 : IsStepScoreGreedyRolloutFrom tieOrder counterexampleP0 uSkip u
      (k5 + 1) st6 sfx5 := by
    simpa [k5, st5, st6, applyExtendedAction_task] using hsfx5_raw
  have hx_start5 : x.start 5 = st5.tCur := by
    have h5d : (5 : Fin 8) ∈ st6.done := by simp [st6]
    have h5s := (isAlg2StepsValid_start_pool_eq hsfx5.isAlg2RolloutFrom.1 h5d).2.1
    simpa [hx_eq_st5, alg2RunTrace_cons, applyExtendedAction_task, st6] using h5s
  have hdone5_3 : (3 : Fin 8) ∈ st5.done := by
    by_contra h3n; have := hx_start_not5 3 h3n; linarith
  have hdone5_4 : (4 : Fin 8) ∈ st5.done := by
    by_contra h4n; have := hx_start_not5 4 h4n; linarith
  have hdone5_6 : (6 : Fin 8) ∉ st5.done := by
    intro h6d
    have hle : st5.start 6 + 1 ≤ st5.tCur := by
      by_contra hlt; push Not at hlt
      exact hno_run5 ⟨6, h6d, (hs_st5.2.1 6 h6d).2.1, by simp; linarith⟩
    rw [← hx_start_done5 6 h6d] at hle; linarith
  have hdone5_7 : (7 : Fin 8) ∉ st5.done := by
    intro h7d
    have hle : st5.start 7 + 1 ≤ st5.tCur := by
      by_contra hlt; push Not at hlt
      exact hno_run5 ⟨7, h7d, (hs_st5.2.1 7 h7d).2.1, by simp; linarith⟩
    rw [← hx_start_done5 7 h7d] at hle; linarith
  have hdone5_5 : (5 : Fin 8) ∉ st5.done :=
    ((mem_eligibleActions counterexampleP0 st5 _).mp hstep5.1).1
  have h21_le_T : 21 / 10 ≤ st5.tCur := by
    have hle : st5.start 4 + 1 ≤ st5.tCur := by
      by_contra hlt; push Not at hlt
      exact hno_run5 ⟨4, hdone5_4, (hs_st5.2.1 4 hdone5_4).2.1, by simp; linarith⟩
    rw [← hx_start_done5 4 hdone5_4] at hle; linarith
  have h6_elig5 := counterexampleP0_s5_task6_eligible hs_st5 hno_run5 hdone5_3 hdone5_6
  have h7_elig5 := counterexampleP0_s5_task7_eligible hs_st5 hno_run5 hdone5_4 hdone5_7
  have h5_beats_6 :
      scoreLexLt tieOrder (stepActionScore uSkip u k5) (.task 6 ()) (.task 5 ()) :=
    hstep5.2 (.task 6 ()) h6_elig5 (by simp)
  have h5_beats_7 :
      scoreLexLt tieOrder (stepActionScore uSkip u k5) (.task 7 ()) (.task 5 ()) :=
    hstep5.2 (.task 7 ()) h7_elig5 (by simp)
  have h012_done5 : ({0, 1, 2} : Finset (Fin 8)) ⊆ st5.done := by
    intro z hz
    have hzd4 : z ∈ st4'.done := hst4'_done ▸ hz
    have hv_pfx := ((isAlg2StepsValid_append _ _ pfx5 _).mp hsfx1.isAlg2RolloutFrom.1).1
    exact (isAlg2StepsValid_start_pool_eq hv_pfx hzd4).1
  have hdone6 : st6.done = {0, 1, 2, 3, 4, 5} := by
    ext z
    rw [dispatchStep_done, Finset.mem_insert]
    have hz0 : (0 : Fin 8) ∈ st5.done := h012_done5 (by decide)
    have hz1 : (1 : Fin 8) ∈ st5.done := h012_done5 (by decide)
    have hz2 : (2 : Fin 8) ∈ st5.done := h012_done5 (by decide)
    fin_cases z <;> simp [hz0, hz1, hz2, hdone5_3, hdone5_4, hdone5_6, hdone5_7]
  rcases sfx5 with _ | ⟨a6, sfx6⟩
  · have hd := (isStepScoreGreedyRolloutFrom_nil _ _ _ _ _ _).mp hsfx5
    rw [hdone6] at hd; exact absurd hd (by decide)
  rcases (isStepScoreGreedyRolloutFrom_cons _ _ _ _ _ _ _ _).mp hsfx5 with
    ⟨_, hstep6, hsfx6_raw⟩
  have hrun6 : HasRunningTask counterexampleP0 st6 := by
    refine ⟨5, by simp [st6], by simp [st6], by simp [st6]⟩
  have hskip_elig6 : .skip ∈ eligibleActions counterexampleP0 st6 :=
    (mem_eligibleActions counterexampleP0 st6 .skip).mpr hrun6
  have hskip_beats_5_k6 :
      scoreLexLt tieOrder (stepActionScore uSkip u (k5 + 1)) (.task 5 ()) .skip :=
    skipBeats_mono tieOrder (huSkip (by dsimp [k5]; omega)) hskip_beats_5_k0
  have h5_beats_6_k6 :
      scoreLexLt tieOrder (stepActionScore uSkip u (k5 + 1)) (.task 6 ()) (.task 5 ()) := by
    simpa [scoreLexLt] using h5_beats_6
  have h5_beats_7_k6 :
      scoreLexLt tieOrder (stepActionScore uSkip u (k5 + 1)) (.task 7 ()) (.task 5 ()) := by
    simpa [scoreLexLt] using h5_beats_7
  have hskip_beats_6_k6 := scoreLexLt_trans tieOrder _ h5_beats_6_k6 hskip_beats_5_k6
  have hskip_beats_7_k6 := scoreLexLt_trans tieOrder _ h5_beats_7_k6 hskip_beats_5_k6
  have ha6_skip : a6 = .skip := by
    cases ha6 : a6 with
    | skip => rfl
    | task v c =>
      cases c
      have hstep6' : IsStepScoreGreedyStep tieOrder counterexampleP0 st6 uSkip u (k5 + 1)
          (.task v ()) := ha6 ▸ hstep6
      have hv_not6 : v ∉ st6.done :=
        ((mem_eligibleActions counterexampleP0 st6 (.task v ())).mp hstep6'.1).1
      have hv67 : v = 6 ∨ v = 7 := by
        rw [hdone6] at hv_not6
        fin_cases v <;> simp at hv_not6 ⊢
      rcases hv67 with rfl | rfl
      · exact (scoreLexLt_asymm tieOrder _ (hstep6'.2 .skip hskip_elig6 (by simp))
          hskip_beats_6_k6).elim
      · exact (scoreLexLt_asymm tieOrder _ (hstep6'.2 .skip hskip_elig6 (by simp))
          hskip_beats_7_k6).elim
  subst ha6_skip
  have hnext6 : nextCompletionTime counterexampleP0 st6 = st5.tCur + 1 := by
    have hle : nextCompletionTime counterexampleP0 st6 ≤ st5.tCur + 1 := by
      simpa [st6] using nextCompletionTime_le_endTime (P := counterexampleP0) (st := st6)
        (u := 5) (by simp [st6]) (by simp [st6]) (by simp [st6])
    obtain ⟨z, hzd, hz1, hz2, hzeq⟩ := exists_running_endTime_eq_nextCompletionTime hrun6
    rw [dispatchStep_done] at hzd
    rcases Finset.mem_insert.mp hzd with rfl | hz_old
    · simpa [st6] using hzeq.symm
    · have hzv : z ≠ 5 := fun h ↦ hdone5_5 (h ▸ hz_old)
      simp only [st6, dispatchStep_tCur, dispatchStep_start, dispatchStep_pool, hzv, ↓reduceIte]
        at hz1 hz2
      exact (hno_run5 ⟨z, hz_old, hz1, hz2⟩).elim
  let st7 := advanceStep counterexampleP0 st6
  have hsfx6 : IsStepScoreGreedyRolloutFrom tieOrder counterexampleP0 uSkip u
      (k5 + 1 + 1) st7 sfx6 := by
    simpa [st7, applyExtendedAction_skip] using hsfx6_raw
  have hst7_t : st7.tCur = st5.tCur + 1 := by simp [st7, hnext6]
  have h6_not7 : (6 : Fin 8) ∉ st7.done := by simp [st7, hdone6]
  have hx6_ge := isAlg2StepsValid_tCur_le_start hsfx6.isAlg2RolloutFrom.1 h6_not7
    (hsfx6.isAlg2RolloutFrom.2 ▸ Finset.mem_univ 6)
  have hx6_eq : (alg2RunTrace counterexampleP0 st7 sfx6).start 6 = x.start 6 := by
    simp [hx_eq_st5, alg2RunTrace_cons, applyExtendedAction_task, applyExtendedAction_skip,
      st6, st7]
  linarith

/-- **Section 5.3 / Figure 5 corollary**: Constant skip score
`fun _ ↦ c` fails to reach any schedule of makespan `≤ 16 / 5` on `counterexampleP0` under any
static task scores `u` and any tie-breaking order `tieOrder`. -/
theorem no_optimal_greedy_of_const_skip (c : ℝ) (u : Fin 8 → Unit → ℝ)
    (tieOrder : LinearOrder (ExtendedAction (Fin 8) Unit))
    {ω : List (ExtendedAction (Fin 8) Unit)}
    (hω : IsStepScoreGreedyRollout tieOrder counterexampleP0 () (fun _ ↦ c) u ω) :
    16 / 5 < makespan counterexampleP0 (alg2RolloutSchedule counterexampleP0 () ω) :=
  no_optimal_greedy_of_monotone_skip (fun _ ↦ c) monotone_const u tieOrder hω

end MonotoneSkipCounterexample

end NonDecreasingSkipFailure

end Papers.arxiv_2603_23249
