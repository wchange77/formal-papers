module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_23249.ListScheduling

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Counterexample $\mathcal{P}_0$ and Nonzero Optimality Gap of List Scheduling

Formalization under standard Lean axioms of the 8-task single-pool counterexample $\mathcal{P}_0$
from Section 3.3 and Figure 2 of Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen,
*A Learning Method with Gap-Aware Generation for Heterogeneous DAG Scheduling*,
`arXiv:2603.23249v2` (`https://arxiv.org/abs/2603.23249v2`).

In `counterexampleP0`, vertices `0..7 : Fin 8` correspond to 1-indexed paper tasks `1..8`, pool
`() : Unit` corresponds to $c_1$, and resource index `0 : Fin 1` carries capacity `3`. Under
`listSchedule`, every valid action sequence produces the unique schedule `x0P0` of makespan `4`,
whereas the optimal schedule `xStarP0` achieves global minimum makespan `16 / 5 = 3.2`.
Consequently, both `listSchedule` and its order-space lift `listScheduleOnOrder` incur optimality
gap `4 / 5 > 0`, miss the optimal order fiber `extractOrder xStarP0`, and fail
`IsOrderCompatibleOCO` and `IsStrictOCO`.

## Main declarations

- `Papers.arxiv_2603_23249.counterexampleP0`,
  `Papers.arxiv_2603_23249.counterexampleP0_isWellFormed`
- `Papers.arxiv_2603_23249.xStarP0`, `Papers.arxiv_2603_23249.isFeasibleSchedule_xStarP0`,
  `Papers.arxiv_2603_23249.makespan_xStarP0`,
  `Papers.arxiv_2603_23249.le_makespan_counterexampleP0`,
  `Papers.arxiv_2603_23249.minMakespan_counterexampleP0`
- `Papers.arxiv_2603_23249.x0P0`, `Papers.arxiv_2603_23249.isFeasibleSchedule_x0P0`,
  `Papers.arxiv_2603_23249.makespan_x0P0`,
  `Papers.arxiv_2603_23249.listSchedule_counterexampleP0_eq_x0P0`,
  `Papers.arxiv_2603_23249.reachableSchedules_listSchedule_counterexampleP0`,
  `Papers.arxiv_2603_23249.optimalityGap_listSchedule_counterexampleP0`,
  `Papers.arxiv_2603_23249.extractOrder_xStarP0_notMem_image_listSchedule`
- `Papers.arxiv_2603_23249.listScheduleOnOrder_counterexampleP0_eq_x0P0`,
  `Papers.arxiv_2603_23249.optimalityGap_listScheduleOnOrder_counterexampleP0`

## Source correspondence

- `DAG_scheduling-arxiv.tex`:
  - Section 3.3 (lines 416–432, Fig. 2 `pic-counter.jpg` at lines 451–455): `counterexampleP0`,
    `le_makespan_counterexampleP0`, `minMakespan_counterexampleP0`, `x0P0`,
    `listSchedule_counterexampleP0_eq_x0P0`, `reachableSchedules_listSchedule_counterexampleP0`,
    `optimalityGap_listSchedule_counterexampleP0`, `extractOrder_xStarP0_notMem_image_listSchedule`,
    and lifted `listScheduleOnOrder` results.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_23249

open Finset

section CounterexampleInstance

/-- Counterexample instance $\mathcal{P}_0$ (`V = Fin 8`, `C = Unit`, `r = 1`), where `0..7`
correspond to 1-indexed paper tasks `1..8`, edges are `(0,3)`, `(0,5)`, `(3,6)`, `(1,4)`, `(4,7)`,
base processing times are `11/10` on task `1`, `6/5` on task `2`, and `1` elsewhere, task `3`
has demand `2` while all others have demand `1`, pool capacity is `3`, and compatibilities are
`1`. -/
noncomputable def counterexampleP0 : Problem (Fin 8) Unit 1 where
  dag := ⟨fun u v ↦
    (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 5) ∨ (u = 3 ∧ v = 6) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 7)⟩
  baseTime v := if v = 1 then (11 : ℝ) / 10 else if v = 2 then (6 : ℝ) / 5 else 1
  demand v _ := if v = 3 then 2 else 1
  capacity _ _ := 3
  compat _ _ := 1

lemma counterexampleP0_def :
    counterexampleP0 =
      { dag := ⟨fun u v ↦
          (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 5) ∨ (u = 3 ∧ v = 6) ∨
            (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 7)⟩
        baseTime := fun v ↦ if v = 1 then (11 : ℝ) / 10 else if v = 2 then (6 : ℝ) / 5 else 1
        demand := fun v _ ↦ if v = 3 then 2 else 1
        capacity := fun _ _ ↦ 3
        compat := fun _ _ ↦ 1 } := by
  rw [counterexampleP0]

@[simp, grind =] theorem counterexampleP0_dag_adj (u v : Fin 8) :
    counterexampleP0.dag.Adj u v ↔
      (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 5) ∨ (u = 3 ∧ v = 6) ∨
        (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 7) := by
  rw [counterexampleP0_def]

@[simp, grind =] theorem counterexampleP0_baseTime (v : Fin 8) :
    counterexampleP0.baseTime v =
      if v = 1 then (11 : ℝ) / 10 else if v = 2 then (6 : ℝ) / 5 else 1 := by
  rw [counterexampleP0_def]

@[simp, grind =] theorem counterexampleP0_demand (v : Fin 8) (l : Fin 1) :
    counterexampleP0.demand v l = if v = 3 then 2 else 1 := by
  rw [counterexampleP0_def]

@[simp, grind =] theorem counterexampleP0_capacity (c : Unit) (l : Fin 1) :
    counterexampleP0.capacity c l = 3 := by
  rw [counterexampleP0_def]

@[simp, grind =] theorem counterexampleP0_compat (v : Fin 8) (c : Unit) :
    counterexampleP0.compat v c = 1 := by
  rw [counterexampleP0_def]

@[simp, grind =] theorem counterexampleP0_actualTime (v : Fin 8) (c : Unit) :
    counterexampleP0.actualTime v c =
      if v = 1 then (11 : ℝ) / 10 else if v = 2 then (6 : ℝ) / 5 else 1 := by
  rw [Problem.actualTime_def, counterexampleP0_baseTime, counterexampleP0_compat, div_one]

/-- The counterexample instance `counterexampleP0` is well-formed (`Problem.IsWellFormed`). -/
theorem counterexampleP0_isWellFormed : counterexampleP0.IsWellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.refl (Fin 8), fun u v huv ↦ ?_⟩
    rw [counterexampleP0_dag_adj] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      decide
  · intro v; rw [counterexampleP0_baseTime]; split_ifs <;> norm_num
  · intro v l; rw [counterexampleP0_demand]; split_ifs <;> norm_num
  · intro c l; rw [counterexampleP0_capacity]; norm_num
  · intro v c; rw [counterexampleP0_compat]; norm_num

end CounterexampleInstance

section OptimalSchedule

/-- Optimal schedule $x^\star$ for `counterexampleP0` (`0,1,2 ↦ 0`, `3 ↦ 11/10`, `4 ↦ 6/5`,
`5,6 ↦ 21/10`, `7 ↦ 11/5`), achieving makespan `16 / 5 = 3.2`. -/
noncomputable def xStarP0 : Schedule (Fin 8) Unit where
  start v :=
    if v = 3 then (11 : ℝ) / 10
    else if v = 4 then (6 : ℝ) / 5
    else if v = 5 then (21 : ℝ) / 10
    else if v = 6 then (21 : ℝ) / 10
    else if v = 7 then (11 : ℝ) / 5
    else 0
  pool _ := ()

lemma xStarP0_def :
    xStarP0 =
      { start := fun v ↦
          if v = 3 then (11 : ℝ) / 10
          else if v = 4 then (6 : ℝ) / 5
          else if v = 5 then (21 : ℝ) / 10
          else if v = 6 then (21 : ℝ) / 10
          else if v = 7 then (11 : ℝ) / 5
          else 0
        pool := fun _ ↦ () } := by
  rw [xStarP0]

@[simp, grind =] theorem xStarP0_start (v : Fin 8) :
    xStarP0.start v =
      if v = 3 then (11 : ℝ) / 10
      else if v = 4 then (6 : ℝ) / 5
      else if v = 5 then (21 : ℝ) / 10
      else if v = 6 then (21 : ℝ) / 10
      else if v = 7 then (11 : ℝ) / 5
      else 0 := by
  rw [xStarP0_def]

@[simp, grind =] theorem xStarP0_pool (v : Fin 8) : xStarP0.pool v = () := by
  rw [xStarP0_def]

private lemma runningTasks_cap_of_subset {x : Schedule (Fin 8) Unit} (τ : ℝ) (c : Unit) (l : Fin 1)
    {S : Finset (Fin 8)} (hsub : runningTasks counterexampleP0 x τ c ⊆ S)
    (hsum : ∑ v ∈ S, counterexampleP0.demand v l ≤ 3) :
    ∑ v ∈ runningTasks counterexampleP0 x τ c, counterexampleP0.demand v l ≤
      counterexampleP0.capacity c l := by
  rw [counterexampleP0_capacity]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦
    counterexampleP0_isWellFormed.demand_nonneg z l).trans hsum

/-- The schedule `xStarP0` is feasible for `counterexampleP0`. -/
theorem isFeasibleSchedule_xStarP0 : IsFeasibleSchedule counterexampleP0 xStarP0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v huv
    rw [counterexampleP0_dag_adj] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Schedule.endTime_def] <;> norm_num
  · intro τ _ c l
    by_cases h1 : τ < (11 : ℝ) / 10
    · refine runningTasks_cap_of_subset τ c l (S := {0, 1, 2}) ?_ ?_
      · intro u hu; rw [mem_runningTasks] at hu
        fin_cases u <;> simp [Schedule.endTime_def] at hu ⊢ <;> linarith
      · simp; norm_num
    · by_cases h2 : τ < (6 : ℝ) / 5
      · refine runningTasks_cap_of_subset τ c l (S := {2, 3}) ?_ ?_
        · intro u hu; rw [mem_runningTasks] at hu
          fin_cases u <;> simp [Schedule.endTime_def] at hu ⊢ <;> linarith
        · simp; norm_num
      · by_cases h3 : τ < (21 : ℝ) / 10
        · refine runningTasks_cap_of_subset τ c l (S := {3, 4}) ?_ ?_
          · intro u hu; rw [mem_runningTasks] at hu
            fin_cases u <;> simp [Schedule.endTime_def] at hu ⊢ <;> linarith
          · simp; norm_num
        · by_cases h4 : τ < (11 : ℝ) / 5
          · refine runningTasks_cap_of_subset τ c l (S := {4, 5, 6}) ?_ ?_
            · intro u hu; rw [mem_runningTasks] at hu
              fin_cases u <;> simp [Schedule.endTime_def] at hu ⊢ <;> linarith
            · simp; norm_num
          · refine runningTasks_cap_of_subset τ c l (S := {5, 6, 7}) ?_ ?_
            · intro u hu; rw [mem_runningTasks] at hu
              fin_cases u <;> simp [Schedule.endTime_def] at hu ⊢ <;> linarith
            · simp; norm_num
  · intro v; simp
  · intro v; fin_cases v <;> simp <;> norm_num

/-- The makespan of `xStarP0` on `counterexampleP0` equals `16 / 5`. -/
theorem makespan_xStarP0 : makespan counterexampleP0 xStarP0 = 16 / 5 := by
  refine le_antisymm ?_ ?_
  · rw [makespan_le_iff]
    intro v; fin_cases v <;> simp [Schedule.endTime_def] <;> norm_num
  · calc
      (16 : ℝ) / 5 = xStarP0.endTime counterexampleP0 7 := by
        simp [Schedule.endTime_def]; norm_num
      _ ≤ makespan counterexampleP0 xStarP0 := endTime_le_makespan counterexampleP0 xStarP0 7

private lemma contra_234_running {x : Schedule (Fin 8) Unit}
    (hx : IsFeasibleSchedule counterexampleP0 x) {t : ℝ} (ht : 0 ≤ t)
    (h2 : x.start 2 ≤ t ∧ t < x.endTime counterexampleP0 2)
    (h3 : x.start 3 ≤ t ∧ t < x.endTime counterexampleP0 3)
    (h4 : x.start 4 ≤ t ∧ t < x.endTime counterexampleP0 4) : False := by
  have hsub : ({2, 3, 4} : Finset (Fin 8)) ⊆ runningTasks counterexampleP0 x t () := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rw [mem_runningTasks]
    rcases hu with rfl | rfl | rfl
    · exact ⟨rfl, h2⟩
    · exact ⟨rfl, h3⟩
    · exact ⟨rfl, h4⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦
    counterexampleP0_isWellFormed.demand_nonneg z 0
  have hcap := hx.cap ht () 0
  rw [counterexampleP0_capacity] at hcap
  have hval : ∑ v ∈ ({2, 3, 4} : Finset (Fin 8)), counterexampleP0.demand v 0 = 4 := by
    simp; norm_num
  linarith

/-- Global optimality of `16 / 5`: every feasible schedule `x` of `counterexampleP0` has
makespan at least `16 / 5`. -/
theorem le_makespan_counterexampleP0 (x : Schedule (Fin 8) Unit)
    (hx : IsFeasibleSchedule counterexampleP0 x) :
    16 / 5 ≤ makespan counterexampleP0 x := by
  by_contra hlt
  push Not at hlt
  have hend : ∀ v : Fin 8, x.endTime counterexampleP0 v < 16 / 5 := fun v ↦
    (endTime_le_makespan counterexampleP0 x v).trans_lt hlt
  have h0_nn : 0 ≤ x.start 0 := hx.start_nonneg 0
  have h1_nn : 0 ≤ x.start 1 := hx.start_nonneg 1
  have h2_nn : 0 ≤ x.start 2 := hx.start_nonneg 2
  have h03 : x.endTime counterexampleP0 0 ≤ x.start 3 :=
    hx.prec (by simp)
  have h36 : x.endTime counterexampleP0 3 ≤ x.start 6 :=
    hx.prec (by simp)
  have h14 : x.endTime counterexampleP0 1 ≤ x.start 4 :=
    hx.prec (by simp)
  have h47 : x.endTime counterexampleP0 4 ≤ x.start 7 :=
    hx.prec (by simp)
  have hpool : ∀ v : Fin 8, x.pool v = () := fun _ ↦ rfl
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
  have he6 : x.endTime counterexampleP0 6 = x.start 6 + 1 := by
    simp [Schedule.endTime_def, hpool]
  have he7 : x.endTime counterexampleP0 7 = x.start 7 + 1 := by
    simp [Schedule.endTime_def, hpool]
  have hs3_ge : 1 ≤ x.start 3 := by linarith
  have hs3_lt : x.start 3 < 6 / 5 := by linarith [hend 6]
  have hs4_ge : (11 : ℝ) / 10 ≤ x.start 4 := by linarith
  have hs4_lt : x.start 4 < 6 / 5 := by linarith [hend 7]
  have hs2_lt : x.start 2 < 2 := by linarith [hend 2]
  let τ : ℝ := max (x.start 3) (x.start 4)
  have hτ_ge : (11 : ℝ) / 10 ≤ τ := le_max_of_le_right hs4_ge
  have hτ_lt : τ < 6 / 5 := max_lt hs3_lt hs4_lt
  rcases le_or_gt (x.start 2) τ with hs2_le | hτ_lt2
  · exact contra_234_running hx (by linarith)
      ⟨hs2_le, by linarith⟩
      ⟨le_max_left _ _, by linarith⟩
      ⟨le_max_right _ _, by linarith⟩
  · exact contra_234_running hx h2_nn
      ⟨le_rfl, by linarith⟩
      ⟨(le_max_left _ _).trans hτ_lt2.le, by linarith⟩
      ⟨(le_max_right _ _).trans hτ_lt2.le, by linarith⟩

/-- The minimum feasible makespan `minMakespan counterexampleP0` equals `16 / 5`. -/
theorem minMakespan_counterexampleP0 : minMakespan counterexampleP0 = 16 / 5 := by
  refine le_antisymm ?_ ?_
  · rw [← makespan_xStarP0]
    exact minMakespan_le_makespan counterexampleP0_isWellFormed isFeasibleSchedule_xStarP0
  · rw [minMakespan_def]
    refine le_csInf ⟨makespan counterexampleP0 xStarP0, xStarP0, isFeasibleSchedule_xStarP0, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact le_makespan_counterexampleP0 x hx

end OptimalSchedule

section ListSchedulingOutcome

/-- The unique schedule $x_0$ produced by `listSchedule` on `counterexampleP0` (`0,1,2 ↦ 0`,
`5 ↦ 1`, `4 ↦ 11/10`, `3 ↦ 2`, `7 ↦ 21/10`, `6 ↦ 3`), with makespan `4`. -/
noncomputable def x0P0 : Schedule (Fin 8) Unit where
  start v :=
    if v = 3 then (2 : ℝ)
    else if v = 4 then (11 : ℝ) / 10
    else if v = 5 then (1 : ℝ)
    else if v = 6 then (3 : ℝ)
    else if v = 7 then (21 : ℝ) / 10
    else 0
  pool _ := ()

lemma x0P0_def :
    x0P0 =
      { start := fun v ↦
          if v = 3 then (2 : ℝ)
          else if v = 4 then (11 : ℝ) / 10
          else if v = 5 then (1 : ℝ)
          else if v = 6 then (3 : ℝ)
          else if v = 7 then (21 : ℝ) / 10
          else 0
        pool := fun _ ↦ () } := by
  rw [x0P0]

@[simp, grind =] theorem x0P0_start (v : Fin 8) :
    x0P0.start v =
      if v = 3 then (2 : ℝ)
      else if v = 4 then (11 : ℝ) / 10
      else if v = 5 then (1 : ℝ)
      else if v = 6 then (3 : ℝ)
      else if v = 7 then (21 : ℝ) / 10
      else 0 := by
  rw [x0P0_def]

@[simp, grind =] theorem x0P0_pool (v : Fin 8) : x0P0.pool v = () := by
  rw [x0P0_def]

/-- The schedule `x0P0` is feasible for `counterexampleP0`. -/
theorem isFeasibleSchedule_x0P0 : IsFeasibleSchedule counterexampleP0 x0P0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v huv
    rw [counterexampleP0_dag_adj] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Schedule.endTime_def] <;> norm_num
  · intro τ _ c l
    by_cases h1 : τ < 1
    · refine runningTasks_cap_of_subset τ c l (S := {0, 1, 2}) ?_ ?_
      · intro u hu; rw [mem_runningTasks] at hu
        fin_cases u <;> simp [Schedule.endTime_def] at hu ⊢ <;> linarith
      · simp; norm_num
    · by_cases h2 : τ < (11 : ℝ) / 10
      · refine runningTasks_cap_of_subset τ c l (S := {1, 2, 5}) ?_ ?_
        · intro u hu; rw [mem_runningTasks] at hu
          fin_cases u <;> simp [Schedule.endTime_def] at hu ⊢ <;> linarith
        · simp; norm_num
      · by_cases h3 : τ < (6 : ℝ) / 5
        · refine runningTasks_cap_of_subset τ c l (S := {2, 4, 5}) ?_ ?_
          · intro u hu; rw [mem_runningTasks] at hu
            fin_cases u <;> simp [Schedule.endTime_def] at hu ⊢ <;> linarith
          · simp; norm_num
        · by_cases h4 : τ < 2
          · refine runningTasks_cap_of_subset τ c l (S := {4, 5}) ?_ ?_
            · intro u hu; rw [mem_runningTasks] at hu
              fin_cases u <;> simp [Schedule.endTime_def] at hu ⊢ <;> linarith
            · simp; norm_num
          · by_cases h5 : τ < (21 : ℝ) / 10
            · refine runningTasks_cap_of_subset τ c l (S := {3, 4}) ?_ ?_
              · intro u hu; rw [mem_runningTasks] at hu
                fin_cases u <;> simp [Schedule.endTime_def] at hu ⊢ <;> linarith
              · simp; norm_num
            · by_cases h6 : τ < 3
              · refine runningTasks_cap_of_subset τ c l (S := {3, 7}) ?_ ?_
                · intro u hu; rw [mem_runningTasks] at hu
                  fin_cases u <;> simp [Schedule.endTime_def] at hu ⊢ <;> linarith
                · simp; norm_num
              · refine runningTasks_cap_of_subset τ c l (S := {6, 7}) ?_ ?_
                · intro u hu; rw [mem_runningTasks] at hu
                  fin_cases u <;> simp [Schedule.endTime_def] at hu ⊢ <;> linarith
                · simp; norm_num
  · intro v; simp
  · intro v; fin_cases v <;> simp <;> norm_num

/-- The makespan of `x0P0` on `counterexampleP0` equals `4`. -/
theorem makespan_x0P0 : makespan counterexampleP0 x0P0 = 4 := by
  refine le_antisymm ?_ ?_
  · rw [makespan_le_iff]
    intro v; fin_cases v <;> simp [Schedule.endTime_def] <;> norm_num
  · calc
      (4 : ℝ) = x0P0.endTime counterexampleP0 6 := by
        simp [Schedule.endTime_def]; norm_num
      _ ≤ makespan counterexampleP0 x0P0 := endTime_le_makespan counterexampleP0 x0P0 6

private lemma listScheduleStep_eq_dispatchStep_of_unique {ω : List (Fin 8 × Unit)}
    (hω : IsActionSeq counterexampleP0 ω) {st : PartialSchedule (Fin 8) Unit}
    (hd : st.done ≠ Finset.univ) {v₀ : Fin 8}
    (huniq : ∀ v : Fin 8, IsDispatchEligible counterexampleP0 st v () ↔ v = v₀) :
    listScheduleStep counterexampleP0 ω st = dispatchStep st v₀ () := by
  rw [listScheduleStep_def, ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
  have hmem : (v₀, ()) ∈ ω := by
    obtain ⟨c, hc⟩ := hω.exists_mem_of_vertex v₀
    simpa using hc
  have hne : ω.find?
      (fun a ↦ @decide (IsDispatchEligible counterexampleP0 st a.1 a.2)
        (Classical.propDecidable _)) ≠ none := by
    intro hnone
    exact absurd (@decide_eq_true _ (Classical.propDecidable _) ((huniq v₀).mpr rfl))
      (List.find?_eq_none.mp hnone (v₀, ()) hmem)
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne
  have ha_p := List.find?_some ha
  have ha_elig : IsDispatchEligible counterexampleP0 st a.1 a.2 :=
    @of_decide_eq_true _ (Classical.propDecidable _) ha_p
  have ha1 : a.1 = v₀ := (huniq a.1).mp (by simpa using ha_elig)
  have ha_eq : a = (v₀, ()) := Prod.ext ha1 rfl
  rw [ha, ha_eq]

private lemma listScheduleStep_eq_advanceStep_of_none {ω : List (Fin 8 × Unit)}
    {st : PartialSchedule (Fin 8) Unit} (hd : st.done ≠ Finset.univ)
    (hnone : ∀ v : Fin 8, ¬ IsDispatchEligible counterexampleP0 st v ())
    (hrun : HasRunningTask counterexampleP0 st) :
    listScheduleStep counterexampleP0 ω st = advanceStep counterexampleP0 st := by
  rw [listScheduleStep_def, ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
  have hfind : ω.find?
      (fun a ↦ @decide (IsDispatchEligible counterexampleP0 st a.1 a.2)
        (Classical.propDecidable _)) = none := by
    rw [List.find?_eq_none]
    intro a _ hpa
    exact hnone a.1 (by simpa using @of_decide_eq_true _ (Classical.propDecidable _) hpa)
  rw [hfind]
  exact ite_eq_left_iff.mpr fun h ↦
    (h (@decide_eq_true _ (Classical.propDecidable _) hrun)).elim

private lemma nextCompletionTime_eq_of_le (st : PartialSchedule (Fin 8) Unit) (t₀ : ℝ)
    (u₀ : Fin 8) (hu₀ : u₀ ∈ st.done) (h1 : st.start u₀ ≤ st.tCur)
    (h2 : st.tCur < st.start u₀ + counterexampleP0.actualTime u₀ ())
    (heq : st.start u₀ + counterexampleP0.actualTime u₀ () = t₀)
    (hmin : ∀ u ∈ st.done, st.start u ≤ st.tCur →
      st.tCur < st.start u + counterexampleP0.actualTime u () →
      t₀ ≤ st.start u + counterexampleP0.actualTime u ()) :
    nextCompletionTime counterexampleP0 st = t₀ := by
  have hle : nextCompletionTime counterexampleP0 st ≤ t₀ :=
    heq ▸ nextCompletionTime_le_endTime hu₀ h1 h2
  obtain ⟨u, hud, hu1, hu2, hueq⟩ :=
    exists_running_endTime_eq_nextCompletionTime ⟨u₀, hu₀, h1, h2⟩
  exact le_antisymm hle (hueq ▸ hmin u hud hu1 hu2)

private lemma eligible_at_initPhase {st : PartialSchedule (Fin 8) Unit}
    (ht : st.tCur = 0) (hsub : st.done ⊆ ({0, 1, 2} : Finset (Fin 8)))
    (hs : st.start = fun _ ↦ 0) (v : Fin 8) :
    IsDispatchEligible counterexampleP0 st v () ↔
      v ∈ ({0, 1, 2} : Finset (Fin 8)) \ st.done := by
  rw [isDispatchEligible_iff, Fin.forall_fin_one, ht, hs]
  refine ⟨fun ⟨hv_not, hprec, _, _⟩ ↦ ?_, fun hv ↦ ?_⟩
  · rw [Finset.mem_sdiff]
    refine ⟨?_, hv_not⟩
    by_contra hv_not_012
    fin_cases v <;> simp at hv_not_012
    · obtain ⟨_, h0e⟩ := hprec 0 (by simp)
      simp at h0e; norm_num at h0e
    · obtain ⟨_, h1e⟩ := hprec 1 (by simp)
      simp at h1e; norm_num at h1e
    · obtain ⟨_, h0e⟩ := hprec 0 (by simp)
      simp at h0e; norm_num at h0e
    · exact absurd (hsub (hprec 3 (by simp)).1) (by decide)
    · exact absurd (hsub (hprec 4 (by simp)).1) (by decide)
  · obtain ⟨hv012, hv_not⟩ := Finset.mem_sdiff.mp hv
    refine ⟨hv_not, fun u hadj ↦ ?_, ?_, by simp⟩
    · fin_cases v <;> simp at hv012 hadj
    · have hact_sub : partialActiveTasks counterexampleP0 st 0 () ⊆
          ({0, 1, 2} : Finset (Fin 8)).erase v := by
        intro u hu
        rw [mem_partialActiveTasks] at hu
        exact Finset.mem_erase.mpr ⟨fun h ↦ hv_not (h ▸ hu.1), hsub hu.1⟩
      have hsum_le : ∑ u ∈ partialActiveTasks counterexampleP0 st 0 (),
          counterexampleP0.demand u 0 ≤ 2 := by
        have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hact_sub fun z _ _ ↦
          counterexampleP0_isWellFormed.demand_nonneg z 0
        have hle2 : ∑ u ∈ ({0, 1, 2} : Finset (Fin 8)).erase v,
            counterexampleP0.demand u 0 = 2 := by
          fin_cases v <;> simp at hv012 ⊢ <;> norm_num
        exact hle1.trans hle2.le
      have hdv : counterexampleP0.demand v 0 = 1 := by
        fin_cases v <;> simp at hv012 ⊢
      rw [counterexampleP0_capacity, hdv]
      linarith

private lemma initPhase_step {ω : List (Fin 8 × Unit)} (hω : IsActionSeq counterexampleP0 ω)
    {st : PartialSchedule (Fin 8) Unit} (ht : st.tCur = 0)
    (hsub : st.done ⊆ ({0, 1, 2} : Finset (Fin 8))) (hs : st.start = fun _ ↦ 0)
    (hcard : st.done.card < 3) :
    (listScheduleStep counterexampleP0 ω st).tCur = 0 ∧
      (listScheduleStep counterexampleP0 ω st).done ⊆ {0, 1, 2} ∧
      (listScheduleStep counterexampleP0 ω st).start = (fun _ ↦ 0) ∧
      (listScheduleStep counterexampleP0 ω st).done.card = st.done.card + 1 := by
  have hdiff : (({0, 1, 2} : Finset (Fin 8)) \ st.done).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have := Finset.card_le_card hemp
    simp at this
    omega
  obtain ⟨w, hw⟩ := hdiff
  have hd_ne : st.done ≠ Finset.univ := by
    intro h
    have : (3 : Fin 8) ∈ ({0, 1, 2} : Finset (Fin 8)) := hsub (h ▸ Finset.mem_univ 3)
    simp at this
  have hw_elig :
      @decide (IsDispatchEligible counterexampleP0 st w ()) (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _)
      ((eligible_at_initPhase ht hsub hs w).mpr hw)
  have hw_mem : (w, ()) ∈ ω := by
    obtain ⟨c, hc⟩ := hω.exists_mem_of_vertex w
    simpa using hc
  have hne : ω.find?
      (fun a ↦ @decide (IsDispatchEligible counterexampleP0 st a.1 a.2)
        (Classical.propDecidable _)) ≠ none :=
    fun hnone ↦ absurd hw_elig (List.find?_eq_none.mp hnone _ hw_mem)
  obtain ⟨⟨v, c⟩, hfind⟩ := Option.ne_none_iff_exists'.mp hne
  have hfind_p := List.find?_some hfind
  have hv_elig : IsDispatchEligible counterexampleP0 st v () := by
    simpa using @of_decide_eq_true _ (Classical.propDecidable _) hfind_p
  have hv_diff := (eligible_at_initPhase ht hsub hs v).mp hv_elig
  obtain ⟨hv012, hv_not⟩ := Finset.mem_sdiff.mp hv_diff
  have hstep : listScheduleStep counterexampleP0 ω st = dispatchStep st v c := by
    rw [listScheduleStep_def, ite_eq_right_iff.mpr fun h ↦ (hd_ne h).elim, hfind]
  rw [hstep]
  refine ⟨ht, Finset.insert_subset_iff.mpr ⟨hv012, hsub⟩, ?_,
    Finset.card_insert_of_notMem hv_not⟩
  ext u
  simp [dispatchStep_start, ht, hs]

private noncomputable def s3P0 : PartialSchedule (Fin 8) Unit :=
  ⟨0, {0, 1, 2}, fun _ ↦ 0, fun _ ↦ ()⟩

private noncomputable def s4P0 : PartialSchedule (Fin 8) Unit :=
  ⟨1, {0, 1, 2}, fun _ ↦ 0, fun _ ↦ ()⟩

private noncomputable def s5P0 : PartialSchedule (Fin 8) Unit :=
  ⟨1, {0, 1, 2, 5}, fun u ↦ if u = 5 then 1 else 0, fun _ ↦ ()⟩

private noncomputable def s6P0 : PartialSchedule (Fin 8) Unit :=
  ⟨(11 : ℝ) / 10, {0, 1, 2, 5}, fun u ↦ if u = 5 then 1 else 0, fun _ ↦ ()⟩

private noncomputable def s7P0 : PartialSchedule (Fin 8) Unit :=
  ⟨(11 : ℝ) / 10, {0, 1, 2, 4, 5},
    fun u ↦ if u = 4 then (11 : ℝ) / 10 else if u = 5 then 1 else 0, fun _ ↦ ()⟩

private noncomputable def s8P0 : PartialSchedule (Fin 8) Unit :=
  ⟨(6 : ℝ) / 5, {0, 1, 2, 4, 5},
    fun u ↦ if u = 4 then (11 : ℝ) / 10 else if u = 5 then 1 else 0, fun _ ↦ ()⟩

private noncomputable def s9P0 : PartialSchedule (Fin 8) Unit :=
  ⟨2, {0, 1, 2, 4, 5},
    fun u ↦ if u = 4 then (11 : ℝ) / 10 else if u = 5 then 1 else 0, fun _ ↦ ()⟩

private noncomputable def s10P0 : PartialSchedule (Fin 8) Unit :=
  ⟨2, {0, 1, 2, 3, 4, 5},
    fun u ↦ if u = 3 then 2 else if u = 4 then (11 : ℝ) / 10 else if u = 5 then 1 else 0,
    fun _ ↦ ()⟩

private noncomputable def s11P0 : PartialSchedule (Fin 8) Unit :=
  ⟨(21 : ℝ) / 10, {0, 1, 2, 3, 4, 5},
    fun u ↦ if u = 3 then 2 else if u = 4 then (11 : ℝ) / 10 else if u = 5 then 1 else 0,
    fun _ ↦ ()⟩

private noncomputable def s12P0 : PartialSchedule (Fin 8) Unit :=
  ⟨(21 : ℝ) / 10, {0, 1, 2, 3, 4, 5, 7},
    fun u ↦ if u = 7 then (21 : ℝ) / 10 else if u = 3 then 2
      else if u = 4 then (11 : ℝ) / 10 else if u = 5 then 1 else 0,
    fun _ ↦ ()⟩

private noncomputable def s13P0 : PartialSchedule (Fin 8) Unit :=
  ⟨3, {0, 1, 2, 3, 4, 5, 7},
    fun u ↦ if u = 7 then (21 : ℝ) / 10 else if u = 3 then 2
      else if u = 4 then (11 : ℝ) / 10 else if u = 5 then 1 else 0,
    fun _ ↦ ()⟩

private noncomputable def s14P0 : PartialSchedule (Fin 8) Unit :=
  ⟨3, Finset.univ, x0P0.start, fun _ ↦ ()⟩

private lemma steps3_eq_s3P0 {ω : List (Fin 8 × Unit)} (hω : IsActionSeq counterexampleP0 ω) :
    listScheduleSteps counterexampleP0 ω 3 (initPartialSchedule ()) = s3P0 := by
  have h1 := initPhase_step hω (st := initPartialSchedule ()) rfl (Finset.empty_subset _) rfl
    (by simp)
  have h2 := initPhase_step hω h1.1 h1.2.1 h1.2.2.1 (by rw [h1.2.2.2]; simp)
  have h3 := initPhase_step hω h2.1 h2.2.1 h2.2.2.1 (by rw [h2.2.2.2, h1.2.2.2]; simp)
  let st3 := listScheduleSteps counterexampleP0 ω 3 (initPartialSchedule ())
  have hst3 : st3 = listScheduleStep counterexampleP0 ω
      (listScheduleStep counterexampleP0 ω (listScheduleStep counterexampleP0 ω
        (initPartialSchedule ()))) := rfl
  have hcard : st3.done.card = 3 := by
    rw [hst3, h3.2.2.2, h2.2.2.2, h1.2.2.2]; simp
  have hdone : st3.done = {0, 1, 2} :=
    Finset.eq_of_subset_of_card_le h3.2.1 (by rw [hcard]; simp)
  exact PartialSchedule.ext h3.1 hdone h3.2.2.1 (funext fun _ ↦ rfl)

private lemma step_s3_s4 {ω : List (Fin 8 × Unit)} :
    listScheduleStep counterexampleP0 ω s3P0 = s4P0 := by
  have hact : partialActiveTasks counterexampleP0 s3P0 s3P0.tCur () = {0, 1, 2} := by
    ext u; rw [mem_partialActiveTasks]; fin_cases u <;> simp [s3P0]
  have hnone : ∀ v : Fin 8, ¬ IsDispatchEligible counterexampleP0 s3P0 v () := by
    intro v hv; rw [isDispatchEligible_iff, Fin.forall_fin_one, hact] at hv
    fin_cases v <;> simp [s3P0] at hv <;> norm_num at hv
  have hrun : HasRunningTask counterexampleP0 s3P0 :=
    ⟨0, by simp [s3P0], by simp [s3P0], by simp [s3P0]⟩
  rw [listScheduleStep_eq_advanceStep_of_none (by decide) hnone hrun]
  have hnxt : nextCompletionTime counterexampleP0 s3P0 = 1 := by
    refine nextCompletionTime_eq_of_le s3P0 1 0 (by simp [s3P0]) (by simp [s3P0])
      (by simp [s3P0]) (by simp [s3P0]) (fun u hu h1 h2 ↦ ?_)
    fin_cases u <;> simp [s3P0] at hu h1 h2 ⊢ <;> norm_num
  exact PartialSchedule.ext hnxt rfl rfl rfl

private lemma step_s4_s5 {ω : List (Fin 8 × Unit)} (hω : IsActionSeq counterexampleP0 ω) :
    listScheduleStep counterexampleP0 ω s4P0 = s5P0 := by
  have hact : partialActiveTasks counterexampleP0 s4P0 s4P0.tCur () = {1, 2} := by
    ext u; rw [mem_partialActiveTasks]; fin_cases u <;> simp [s4P0] <;> norm_num
  have huniq : ∀ v : Fin 8, IsDispatchEligible counterexampleP0 s4P0 v () ↔ v = 5 := by
    intro v
    rw [isDispatchEligible_iff, Fin.forall_fin_one, hact]
    fin_cases v <;> simp [s4P0] <;> norm_num
  rw [listScheduleStep_eq_dispatchStep_of_unique hω (by decide) huniq]
  exact PartialSchedule.ext rfl (by ext x; fin_cases x <;> decide)
    (funext fun u ↦ by fin_cases u <;> simp [s4P0, s5P0])
    (funext fun _ ↦ rfl)

private lemma step_s5_s6 {ω : List (Fin 8 × Unit)} :
    listScheduleStep counterexampleP0 ω s5P0 = s6P0 := by
  have hact : partialActiveTasks counterexampleP0 s5P0 s5P0.tCur () = {1, 2, 5} := by
    ext u; rw [mem_partialActiveTasks]; fin_cases u <;> simp [s5P0] <;> norm_num
  have hnone : ∀ v : Fin 8, ¬ IsDispatchEligible counterexampleP0 s5P0 v () := by
    intro v hv; rw [isDispatchEligible_iff, Fin.forall_fin_one, hact] at hv
    fin_cases v <;> simp [s5P0] at hv <;> norm_num at hv
  have hrun : HasRunningTask counterexampleP0 s5P0 :=
    ⟨1, by simp [s5P0], by simp [s5P0], by simp [s5P0]; norm_num⟩
  rw [listScheduleStep_eq_advanceStep_of_none (by decide) hnone hrun]
  have hnxt : nextCompletionTime counterexampleP0 s5P0 = (11 : ℝ) / 10 := by
    refine nextCompletionTime_eq_of_le s5P0 ((11 : ℝ) / 10) 1 (by simp [s5P0])
      (by simp [s5P0]) (by simp [s5P0]; norm_num) (by simp [s5P0]) (fun u hu h1 h2 ↦ ?_)
    fin_cases u <;> simp [s5P0] at hu h1 h2 ⊢ <;> norm_num at *
  exact PartialSchedule.ext hnxt rfl rfl rfl

private lemma step_s6_s7 {ω : List (Fin 8 × Unit)} (hω : IsActionSeq counterexampleP0 ω) :
    listScheduleStep counterexampleP0 ω s6P0 = s7P0 := by
  have hact : partialActiveTasks counterexampleP0 s6P0 s6P0.tCur () = {2, 5} := by
    ext u; rw [mem_partialActiveTasks]; fin_cases u <;> simp [s6P0] <;> norm_num
  have huniq : ∀ v : Fin 8, IsDispatchEligible counterexampleP0 s6P0 v () ↔ v = 4 := by
    intro v
    rw [isDispatchEligible_iff, Fin.forall_fin_one, hact]
    fin_cases v <;> simp [s6P0] <;> norm_num
  rw [listScheduleStep_eq_dispatchStep_of_unique hω (by decide) huniq]
  exact PartialSchedule.ext rfl (by ext x; fin_cases x <;> decide)
    (funext fun u ↦ by fin_cases u <;> simp [s6P0, s7P0])
    (funext fun _ ↦ rfl)

private lemma step_s7_s8 {ω : List (Fin 8 × Unit)} :
    listScheduleStep counterexampleP0 ω s7P0 = s8P0 := by
  have hact : partialActiveTasks counterexampleP0 s7P0 s7P0.tCur () = {2, 4, 5} := by
    ext u; rw [mem_partialActiveTasks]; fin_cases u <;> simp [s7P0] <;> norm_num
  have hnone : ∀ v : Fin 8, ¬ IsDispatchEligible counterexampleP0 s7P0 v () := by
    intro v hv; rw [isDispatchEligible_iff, Fin.forall_fin_one, hact] at hv
    fin_cases v <;> simp [s7P0] at hv <;> norm_num at hv
  have hrun : HasRunningTask counterexampleP0 s7P0 :=
    ⟨2, by simp [s7P0], by simp [s7P0]; norm_num, by simp [s7P0]; norm_num⟩
  rw [listScheduleStep_eq_advanceStep_of_none (by decide) hnone hrun]
  have hnxt : nextCompletionTime counterexampleP0 s7P0 = (6 : ℝ) / 5 := by
    refine nextCompletionTime_eq_of_le s7P0 ((6 : ℝ) / 5) 2 (by simp [s7P0])
      (by simp [s7P0]; norm_num) (by simp [s7P0]; norm_num) (by simp [s7P0])
      (fun u hu h1 h2 ↦ ?_)
    fin_cases u <;> simp [s7P0] at hu h1 h2 ⊢ <;> norm_num at *
  exact PartialSchedule.ext hnxt rfl rfl rfl

private lemma step_s8_s9 {ω : List (Fin 8 × Unit)} :
    listScheduleStep counterexampleP0 ω s8P0 = s9P0 := by
  have hact : partialActiveTasks counterexampleP0 s8P0 s8P0.tCur () = {4, 5} := by
    ext u; rw [mem_partialActiveTasks]; fin_cases u <;> simp [s8P0] <;> norm_num
  have hnone : ∀ v : Fin 8, ¬ IsDispatchEligible counterexampleP0 s8P0 v () := by
    intro v hv; rw [isDispatchEligible_iff, Fin.forall_fin_one, hact] at hv
    fin_cases v <;> simp [s8P0] at hv <;> norm_num at hv
  have hrun : HasRunningTask counterexampleP0 s8P0 :=
    ⟨5, by simp [s8P0], by simp [s8P0]; norm_num, by simp [s8P0]; norm_num⟩
  rw [listScheduleStep_eq_advanceStep_of_none (by decide) hnone hrun]
  have hnxt : nextCompletionTime counterexampleP0 s8P0 = 2 := by
    refine nextCompletionTime_eq_of_le s8P0 2 5 (by simp [s8P0])
      (by simp [s8P0]; norm_num) (by simp [s8P0]; norm_num) (by simp [s8P0]; norm_num)
      (fun u hu h1 h2 ↦ ?_)
    fin_cases u <;> simp [s8P0] at hu h1 h2 ⊢ <;> norm_num at *
  exact PartialSchedule.ext hnxt rfl rfl rfl

private lemma step_s9_s10 {ω : List (Fin 8 × Unit)} (hω : IsActionSeq counterexampleP0 ω) :
    listScheduleStep counterexampleP0 ω s9P0 = s10P0 := by
  have hact : partialActiveTasks counterexampleP0 s9P0 s9P0.tCur () = {4} := by
    ext u; rw [mem_partialActiveTasks]; fin_cases u <;> simp [s9P0] <;> norm_num
  have huniq : ∀ v : Fin 8, IsDispatchEligible counterexampleP0 s9P0 v () ↔ v = 3 := by
    intro v
    rw [isDispatchEligible_iff, Fin.forall_fin_one, hact]
    fin_cases v <;> simp [s9P0] <;> norm_num
  rw [listScheduleStep_eq_dispatchStep_of_unique hω (by decide) huniq]
  exact PartialSchedule.ext rfl (by ext x; fin_cases x <;> decide)
    (funext fun u ↦ by fin_cases u <;> simp [s9P0, s10P0])
    (funext fun _ ↦ rfl)

private lemma step_s10_s11 {ω : List (Fin 8 × Unit)} :
    listScheduleStep counterexampleP0 ω s10P0 = s11P0 := by
  have hact : partialActiveTasks counterexampleP0 s10P0 s10P0.tCur () = {3, 4} := by
    ext u; rw [mem_partialActiveTasks]; fin_cases u <;> simp [s10P0] <;> norm_num
  have hnone : ∀ v : Fin 8, ¬ IsDispatchEligible counterexampleP0 s10P0 v () := by
    intro v hv; rw [isDispatchEligible_iff, Fin.forall_fin_one, hact] at hv
    fin_cases v <;> simp [s10P0] at hv <;> norm_num at hv
  have hrun : HasRunningTask counterexampleP0 s10P0 :=
    ⟨4, by simp [s10P0], by simp [s10P0]; norm_num, by simp [s10P0]; norm_num⟩
  rw [listScheduleStep_eq_advanceStep_of_none (by decide) hnone hrun]
  have hnxt : nextCompletionTime counterexampleP0 s10P0 = (21 : ℝ) / 10 := by
    refine nextCompletionTime_eq_of_le s10P0 ((21 : ℝ) / 10) 4 (by simp [s10P0])
      (by simp [s10P0]; norm_num) (by simp [s10P0]; norm_num) (by simp [s10P0]; norm_num)
      (fun u hu h1 h2 ↦ ?_)
    fin_cases u <;> simp [s10P0] at hu h1 h2 ⊢ <;> norm_num at *
  exact PartialSchedule.ext hnxt rfl rfl rfl

private lemma step_s11_s12 {ω : List (Fin 8 × Unit)} (hω : IsActionSeq counterexampleP0 ω) :
    listScheduleStep counterexampleP0 ω s11P0 = s12P0 := by
  have hact : partialActiveTasks counterexampleP0 s11P0 s11P0.tCur () = {3} := by
    ext u; rw [mem_partialActiveTasks]; fin_cases u <;> simp [s11P0] <;> norm_num
  have huniq : ∀ v : Fin 8, IsDispatchEligible counterexampleP0 s11P0 v () ↔ v = 7 := by
    intro v
    rw [isDispatchEligible_iff, Fin.forall_fin_one, hact]
    fin_cases v <;> simp [s11P0] <;> norm_num
  rw [listScheduleStep_eq_dispatchStep_of_unique hω (by decide) huniq]
  exact PartialSchedule.ext rfl (by ext x; fin_cases x <;> decide)
    (funext fun u ↦ by fin_cases u <;> simp [s11P0, s12P0])
    (funext fun _ ↦ rfl)

private lemma step_s12_s13 {ω : List (Fin 8 × Unit)} :
    listScheduleStep counterexampleP0 ω s12P0 = s13P0 := by
  have hact : partialActiveTasks counterexampleP0 s12P0 s12P0.tCur () = {3, 7} := by
    ext u; rw [mem_partialActiveTasks]; fin_cases u <;> simp [s12P0] <;> norm_num
  have hnone : ∀ v : Fin 8, ¬ IsDispatchEligible counterexampleP0 s12P0 v () := by
    intro v hv; rw [isDispatchEligible_iff, Fin.forall_fin_one, hact] at hv
    fin_cases v <;> simp [s12P0] at hv; norm_num at hv
  have hrun : HasRunningTask counterexampleP0 s12P0 :=
    ⟨3, by simp [s12P0], by simp [s12P0]; norm_num, by simp [s12P0]; norm_num⟩
  rw [listScheduleStep_eq_advanceStep_of_none (by decide) hnone hrun]
  have hnxt : nextCompletionTime counterexampleP0 s12P0 = 3 := by
    refine nextCompletionTime_eq_of_le s12P0 3 3 (by simp [s12P0])
      (by simp [s12P0]; norm_num) (by simp [s12P0]; norm_num) (by simp [s12P0]; norm_num)
      (fun u hu h1 h2 ↦ ?_)
    fin_cases u <;> simp [s12P0] at hu h1 h2 ⊢ <;> norm_num at *
  exact PartialSchedule.ext hnxt rfl rfl rfl

private lemma step_s13_s14 {ω : List (Fin 8 × Unit)} (hω : IsActionSeq counterexampleP0 ω) :
    listScheduleStep counterexampleP0 ω s13P0 = s14P0 := by
  have hact : partialActiveTasks counterexampleP0 s13P0 s13P0.tCur () = {7} := by
    ext u; rw [mem_partialActiveTasks]; fin_cases u <;> simp [s13P0] <;> norm_num
  have huniq : ∀ v : Fin 8, IsDispatchEligible counterexampleP0 s13P0 v () ↔ v = 6 := by
    intro v
    rw [isDispatchEligible_iff, Fin.forall_fin_one, hact]
    fin_cases v <;> simp [s13P0]; norm_num
  rw [listScheduleStep_eq_dispatchStep_of_unique hω (by decide) huniq]
  exact PartialSchedule.ext rfl (by ext x; fin_cases x <;> decide)
    (funext fun u ↦ by fin_cases u <;> simp [s13P0, s14P0])
    (funext fun _ ↦ rfl)

private lemma listScheduleSteps_add_p0 (ω : List (Fin 8 × Unit)) (a b : ℕ)
    (st : PartialSchedule (Fin 8) Unit) :
    listScheduleSteps counterexampleP0 ω (a + b) st =
      listScheduleSteps counterexampleP0 ω b (listScheduleSteps counterexampleP0 ω a st) := by
  induction a generalizing st with
  | zero => simp [listScheduleSteps_zero]
  | succ a ih =>
    rw [Nat.succ_add, listScheduleSteps_succ, listScheduleSteps_succ, ih]

/-- On `counterexampleP0`, every valid action sequence `ω` produces the unique schedule `x0P0`
under `listSchedule`. -/
theorem listSchedule_counterexampleP0_eq_x0P0 {ω : List (Fin 8 × Unit)}
    (hω : IsActionSeq counterexampleP0 ω) :
    listSchedule counterexampleP0 ω = x0P0 := by
  rw [listSchedule_def]
  have hcard : 2 * Fintype.card (Fin 8) = 3 + 13 := by norm_num
  have hunit : Classical.arbitrary Unit = () := rfl
  rw [hcard, hunit]
  rw [listScheduleSteps_add_p0, steps3_eq_s3P0 hω]
  have hsteps11 : listScheduleSteps counterexampleP0 ω 11 s3P0 = s14P0 := by
    simp only [listScheduleSteps_succ, listScheduleSteps_zero, step_s3_s4, step_s4_s5 hω,
      step_s5_s6, step_s6_s7 hω, step_s7_s8, step_s8_s9, step_s9_s10 hω, step_s10_s11,
      step_s11_s12 hω, step_s12_s13, step_s13_s14 hω]
  have hstep14 : listScheduleStep counterexampleP0 ω s14P0 = s14P0 := by
    rw [listScheduleStep_def]
    exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have h13 : (13 : ℕ) = 11 + 2 := rfl
  rw [h13, listScheduleSteps_add_p0, hsteps11, listScheduleSteps_succ, hstep14,
    listScheduleSteps_succ, hstep14, listScheduleSteps_zero]
  ext v; simp [s14P0]

private lemma exists_isActionSeq_counterexampleP0 :
    ∃ ω : List (Fin 8 × Unit), IsActionSeq counterexampleP0 ω := by
  refine ⟨(List.finRange 8).map fun v ↦ (v, ()), by simp, fun a ha ↦ ?_, ?_⟩
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    rw [isActionCompatible_iff, Fin.forall_fin_one]
    refine ⟨?_, by simp⟩
    fin_cases v <;> simp; norm_num
  · rw [List.map_map]
    simpa [Function.comp_def] using List.nodup_finRange 8

/-- The reachable schedule set of `listSchedule` on `counterexampleP0` is the singleton
`{x0P0}`. -/
theorem reachableSchedules_listSchedule_counterexampleP0 :
    reachableSchedules (IsActionSeq counterexampleP0)
      (listSchedule counterexampleP0) = {x0P0} := by
  ext x
  simp only [mem_reachableSchedules, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨ω, hω, rfl⟩
    exact listSchedule_counterexampleP0_eq_x0P0 hω
  · rintro rfl
    obtain ⟨ω, hω⟩ := exists_isActionSeq_counterexampleP0
    exact ⟨ω, hω, listSchedule_counterexampleP0_eq_x0P0 hω⟩

/-- The optimality gap of `listSchedule` on `counterexampleP0` equals `4 / 5` (`0.8`). -/
theorem optimalityGap_listSchedule_counterexampleP0 :
    optimalityGap counterexampleP0 (IsActionSeq counterexampleP0)
      (listSchedule counterexampleP0) = 4 / 5 := by
  rw [optimalityGap_def, generatorMinMakespan_def,
    reachableSchedules_listSchedule_counterexampleP0, Set.image_singleton, csInf_singleton,
    makespan_x0P0, minMakespan_counterexampleP0]
  norm_num

/-- The optimality gap of `listSchedule` on `counterexampleP0` is strictly positive. -/
theorem optimalityGap_listSchedule_counterexampleP0_pos :
    0 < optimalityGap counterexampleP0 (IsActionSeq counterexampleP0)
      (listSchedule counterexampleP0) := by
  rw [optimalityGap_listSchedule_counterexampleP0]
  norm_num

/-- List scheduling on `counterexampleP0` misses the optimal order fiber `extractOrder xStarP0`.
-/
theorem extractOrder_xStarP0_notMem_image_listSchedule :
    ∀ ω : List (Fin 8 × Unit), IsActionSeq counterexampleP0 ω →
      extractOrder (listSchedule counterexampleP0 ω) ≠ extractOrder xStarP0 := by
  intro ω hω heq
  rw [listSchedule_counterexampleP0_eq_x0P0 hω] at heq
  have hw := isScheduleOrder_extractOrder counterexampleP0_isWellFormed isFeasibleSchedule_xStarP0
  have hne_rank : (extractOrder xStarP0).rank 3 ≠ (extractOrder xStarP0).rank 5 := by
    intro hr
    have h35 : (3 : Fin 8) = 5 := hw.eq_of_pool_eq_of_rank_eq rfl hr
    norm_num at h35
  rcases lt_or_gt_of_ne hne_rank with hlt | hgt
  · have hle := (isOrderCompatible_extractOrder x0P0).start_le (u := 3) (v := 5)
      (by simp) (by simpa [heq] using hlt)
    simp at hle
  · have hle := (isOrderCompatible_extractOrder xStarP0).start_le (u := 5) (v := 3)
      (by simp) hgt
    simp at hle
    norm_num at hle

/-- Every valid schedule order of `counterexampleP0` also maps to `x0P0` under the lifted map
`listScheduleOnOrder`. -/
theorem listScheduleOnOrder_counterexampleP0_eq_x0P0 {w : ScheduleOrder (Fin 8) Unit}
    (hw : IsScheduleOrder counterexampleP0 w) :
    listScheduleOnOrder hw = x0P0 :=
  (listScheduleOnOrder_def hw).trans
    (listSchedule_counterexampleP0_eq_x0P0 (isActionSeq_orderToActionSeq hw))

/-- The lifted list scheduling map `listScheduleOnOrder` misses the optimal order fiber
`extractOrder xStarP0` on `counterexampleP0`. -/
theorem extractOrder_listScheduleOnOrder_counterexampleP0_ne {w : ScheduleOrder (Fin 8) Unit}
    (hw : IsScheduleOrder counterexampleP0 w) :
    extractOrder (listScheduleOnOrder hw) ≠ extractOrder xStarP0 := by
  have h := extractOrder_xStarP0_notMem_image_listSchedule _ (isActionSeq_orderToActionSeq hw)
  exact (congrArg extractOrder (listScheduleOnOrder_def hw)).trans_ne h

/-- The reachable schedule set of `listScheduleOnOrder` over valid schedule orders of
`counterexampleP0` is the singleton `{x0P0}`. -/
theorem reachableSchedules_listScheduleOnOrder_counterexampleP0 :
    reachableSchedules
      (fun _ : {w : ScheduleOrder (Fin 8) Unit // IsScheduleOrder counterexampleP0 w} ↦ True)
      (fun w ↦ listScheduleOnOrder w.2) = {x0P0} := by
  ext x
  simp only [mem_reachableSchedules, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, -, rfl⟩
    exact listScheduleOnOrder_counterexampleP0_eq_x0P0 w.2
  · rintro rfl
    have hw := isScheduleOrder_extractOrder counterexampleP0_isWellFormed isFeasibleSchedule_xStarP0
    exact ⟨⟨extractOrder xStarP0, hw⟩, trivial, listScheduleOnOrder_counterexampleP0_eq_x0P0 hw⟩

/-- The optimality gap of the lifted map `listScheduleOnOrder` on `counterexampleP0` equals
`4 / 5`. -/
theorem optimalityGap_listScheduleOnOrder_counterexampleP0 :
    optimalityGap counterexampleP0
      (fun _ : {w : ScheduleOrder (Fin 8) Unit // IsScheduleOrder counterexampleP0 w} ↦ True)
      (fun w ↦ listScheduleOnOrder w.2) = 4 / 5 := by
  rw [optimalityGap_def, generatorMinMakespan_def,
    reachableSchedules_listScheduleOnOrder_counterexampleP0, Set.image_singleton, csInf_singleton,
    makespan_x0P0, minMakespan_counterexampleP0]
  norm_num

/-- The optimality gap of `listScheduleOnOrder` on `counterexampleP0` is strictly positive. -/
theorem optimalityGap_listScheduleOnOrder_counterexampleP0_pos :
    0 < optimalityGap counterexampleP0
      (fun _ : {w : ScheduleOrder (Fin 8) Unit // IsScheduleOrder counterexampleP0 w} ↦ True)
      (fun w ↦ listScheduleOnOrder w.2) := by
  rw [optimalityGap_listScheduleOnOrder_counterexampleP0]
  norm_num

/-- `listSchedule` does not satisfy `IsOrderCompatibleOCO` on `counterexampleP0`. -/
theorem not_isOrderCompatibleOCO_listSchedule_counterexampleP0 :
    ¬ IsOrderCompatibleOCO counterexampleP0 (IsActionSeq counterexampleP0)
      (listSchedule counterexampleP0) := by
  intro hoco
  have hsub : reachableSchedules (IsActionSeq counterexampleP0)
      (listSchedule counterexampleP0) ⊆ {x | IsFeasibleSchedule counterexampleP0 x} := by
    rintro x ⟨ω, hω, rfl⟩
    exact isFeasibleSchedule_listSchedule counterexampleP0_isWellFormed hω
  have hgap := optimalityGap_eq_zero_of_isOrderCompatibleOCO counterexampleP0_isWellFormed hsub hoco
  rw [optimalityGap_listSchedule_counterexampleP0] at hgap
  norm_num at hgap

/-- `listSchedule` does not satisfy `IsStrictOCO` on `counterexampleP0`. -/
theorem not_isStrictOCO_listSchedule_counterexampleP0 :
    ¬ IsStrictOCO counterexampleP0 (IsActionSeq counterexampleP0)
      (listSchedule counterexampleP0) := by
  intro hoco
  have hsub : reachableSchedules (IsActionSeq counterexampleP0)
      (listSchedule counterexampleP0) ⊆ {x | IsFeasibleSchedule counterexampleP0 x} := by
    rintro x ⟨ω, hω, rfl⟩
    exact isFeasibleSchedule_listSchedule counterexampleP0_isWellFormed hω
  have hgap := optimalityGap_eq_zero_of_isStrictOCO counterexampleP0_isWellFormed hsub hoco
  rw [optimalityGap_listSchedule_counterexampleP0] at hgap
  norm_num at hgap

end ListSchedulingOutcome

end Papers.arxiv_2603_23249
