module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_23249.MILP
public import Papers.arxiv_2603_23249.LocalSearch
public import Papers.arxiv_2603_23249.LongestDirectedDistance
public import Papers.arxiv_2603_23249.SkipExtended

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Joint Non-Vacuity Witnesses and Formalization-Note Counterexamples

Formalization under standard Lean axioms of joint non-vacuity witnesses on a non-degenerate
heterogeneous multi-pool DAG instance and compiling counterexamples under all standing assumptions
for every statement discrepancy in Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen,
*A Learning Method with Gap-Aware Generation for Heterogeneous DAG Scheduling*,
`arXiv:2603.23249v2` (`https://arxiv.org/abs/2603.23249v2`):

1. **Joint non-vacuity (`hetWitnessProblem : Problem (Fin 4) (Fin 2) 2`)**: well-formed 4-task,
   2-pool, 2-resource DAG instance with incompatible pair `(0, 1)`, redundant arc `(0, 3)`,
   valid action sequence, feasible order, feasible `sgsSchedule`, tight MILP witness,
   `longestDirectedDist` values (`1`, `2`, `-2`) with transitive reduction removing `(0, 3)`, and
   cross-pool insertion neighborhood move.
2. **Discrepancy 1 (eqs. (1)/(9) active window)**: `paperActiveTasks` omits `s(v) +` in its upper
   bound, letting infeasible overlapping schedules pass the literal constraint vacuously.
3. **Discrepancy 2 (Props 3 & 5 tie-breaking)**: concurrent same-pool starts under `sgsSchedule`
   give `extractOrder (sgsSchedule P w) ≠ w`, refute `IsStrictOCO`, and prevent any schedule-only
   map from inverting `sgsSchedule` (`no_map_inverts_sgsSchedule_tieBreakCounterexample`).
4. **Discrepancy 3 (Prop 6 MILP)**: unpinned `tmax` breaks injectivity, and a `Fin 2` large-idle-gap
   feasible schedule fails to lie in the image of feasible `HeterogeneousMILP` solutions.
5. **Discrepancy 4 (Theorem 2, `\label{thm3}` Steps 1 & 2)**: Step 1 needs cross-pool sink
   relocation (`sinkCounterexampleProblem`), and Step 2 fails on idle-delayed and simultaneous
   starts.
6. **Discrepancy 5 (Algorithm 3 `\label{alg:S_d}` multi-pool masking)**: when `rem` actions target a
   busy pool while an unscheduled task fits on another idle pool, `∀ v c, ¬ IsDispatchEligible`
   fails while `eraseFirstPred` returns `none`, requiring fallback `advanceStep`.

## Main declarations

- `Papers.arxiv_2603_23249.hetWitnessProblem`,
  `Papers.arxiv_2603_23249.hetWitnessProblem_isWellFormed`,
  `Papers.arxiv_2603_23249.hetWitnessSeq_isActionSeq`,
  `Papers.arxiv_2603_23249.hetWitnessOrder_isFeasibleOrder`,
  `Papers.arxiv_2603_23249.hetWitnessMILP_isTight`,
  `Papers.arxiv_2603_23249.hetWitnessOrder'_mem_insertNeighborhood`
- `Papers.arxiv_2603_23249.paperActiveTasks`,
  `Papers.arxiv_2603_23249.IsPaperLiteralFeasibleSchedule`,
  `Papers.arxiv_2603_23249.not_isFeasibleSchedule_activeWindowCounterexampleSchedule`
- `Papers.arxiv_2603_23249.extractOrder_sgsSchedule_tieBreakCounterexampleOrder_ne`,
  `Papers.arxiv_2603_23249.not_isStrictOCO_sgsSchedule_tieBreakCounterexample`,
  `Papers.arxiv_2603_23249.no_map_inverts_sgsSchedule_tieBreakCounterexample`
- `Papers.arxiv_2603_23249.milpCounterexampleSol₁_ne_milpCounterexampleSol₂`,
  `Papers.arxiv_2603_23249.milpIdleCounterexampleSchedule_not_in_image`
- `Papers.arxiv_2603_23249.sinkCounterexampleOrder₁_not_reachable_without_crossPool_sink`,
  `Papers.arxiv_2603_23249.sinkCounterexampleOrder₁_mem_insertNeighborhood`,
  `Papers.arxiv_2603_23249.sgsSchedule_extractOrder_idleCounterexampleSchedule_ne`
- `Papers.arxiv_2603_23249.alg3Counterexample_literal_stall_and_repaired_feasible`

## Source correspondence

- `DAG_scheduling-arxiv.tex`:
  - Section 2.1, eq. (1) & Appendix A.1, eq. (9): `DiscrepancyActiveWindow`.
  - Section 3.2, Proposition 3 & Section 3.4, Proposition 5: `DiscrepancyTieBreak`.
  - Appendix A.1, `\eqref{eq:he-milp}` & Proposition 6: `DiscrepancyMILP`.
  - Appendix A.3, Theorem 2: `DiscrepancyLocalSearch`.
  - Appendix A.2, Algorithm 3: `DiscrepancyAlgorithm3`.

## Formalization notes

All five statement discrepancies summarized above are explicitly formalized with compiling
counterexamples under all standing assumptions of the paper.
-/

public section

namespace Papers.arxiv_2603_23249

open Finset Function Relation

private lemma fin2_cases (v : Fin 2) : v = 0 ∨ v = 1 := by fin_cases v <;> decide

private lemma constProblem_isWellFormed {V C : Type*} {r : ℕ} (b d cap co : ℝ)
    (hb : 0 < b) (hd : 0 ≤ d) (hcap : 0 ≤ cap) (hco : 0 ≤ co) :
    Problem.IsWellFormed (V := V) (C := C) (r := r)
      ⟨⊥, fun _ ↦ b, fun _ _ ↦ d, fun _ _ ↦ cap, fun _ _ ↦ co⟩ :=
  ⟨Digraph.isAcyclic_bot, fun _ ↦ hb, fun _ _ ↦ hd, fun _ _ ↦ hcap, fun _ _ ↦ hco⟩

section JointNonVacuityWitness

/-- Heterogeneous 4-task, 2-pool, 2-resource DAG instance witnessing joint non-vacuity. -/
noncomputable def hetWitnessProblem : Problem (Fin 4) (Fin 2) 2 where
  dag := ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3)⟩
  baseTime v := if v = 0 then 1 else if v = 1 then 2 else if v = 2 then 3 else 2
  demand v l :=
    if v = 0 then (if l = 0 then 1 else 2)
    else if v = 1 then (if l = 0 then 2 else 1) else if v = 2 then 1 else 2
  capacity c l := if c = 0 then 3 else if l = 0 then 4 else 3
  compat v c :=
    if v = 0 then (if c = 0 then 2 else 0)
    else if v = 1 then (if c = 0 then 1 else 2)
    else if v = 2 then 1 else (if c = 0 then 2 else 1)

private lemma hetWitness_dag_adj (u v : Fin 4) :
    hetWitnessProblem.dag.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) := by
  rw [hetWitnessProblem]

/-- The heterogeneous witness instance `hetWitnessProblem` is well-formed. -/
theorem hetWitnessProblem_isWellFormed : hetWitnessProblem.IsWellFormed := by
  rw [Problem.isWellFormed_iff]
  refine ⟨?_, fun v ↦ ?_, fun v l ↦ ?_, fun c l ↦ ?_, fun v c ↦ ?_⟩
  · refine Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.refl (Fin 4), fun u v huv ↦ ?_⟩
    rw [hetWitness_dag_adj] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rw [hetWitnessProblem]; fin_cases v <;> simp
  · rw [hetWitnessProblem]; fin_cases v <;> fin_cases l <;> simp
  · rw [hetWitnessProblem]; fin_cases c <;> fin_cases l <;> simp
  · rw [hetWitnessProblem]; fin_cases v <;> fin_cases c <;> simp

/-- Task `0` is incompatible with pool `1` in `hetWitnessProblem`. -/
theorem hetWitness_not_actionCompatible_zero_one :
    ¬ IsActionCompatible hetWitnessProblem ((0 : Fin 4), (1 : Fin 2)) := by
  intro h; rw [isActionCompatible_iff, hetWitnessProblem] at h; norm_num at h

/-- Valid action sequence for `hetWitnessProblem` distributing tasks across both pools. -/
def hetWitnessSeq : List (Fin 4 × Fin 2) := [(0, 0), (1, 1), (2, 0), (3, 1)]

/-- `hetWitnessSeq` is a valid action sequence for `hetWitnessProblem`. -/
theorem hetWitnessSeq_isActionSeq : IsActionSeq hetWitnessProblem hetWitnessSeq := by
  rw [isActionSeq_iff, hetWitnessSeq]
  refine ⟨by decide, fun a ha ↦ ?_, by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;>
    · rw [isActionCompatible_iff, hetWitnessProblem]
      exact ⟨fun l ↦ by fin_cases l <;> simp <;> norm_num, by simp⟩

/-- Feasible schedule order on `hetWitnessProblem`. -/
def hetWitnessOrder : ScheduleOrder (Fin 4) (Fin 2) where
  pool v := if v = 0 ∨ v = 2 then 0 else 1
  rank v := if v = 0 ∨ v = 1 then 1 else 2

/-- `hetWitnessOrder` is a feasible schedule order for `hetWitnessProblem`. -/
theorem hetWitnessOrder_isFeasibleOrder :
    IsFeasibleOrder hetWitnessProblem hetWitnessOrder := by
  rw [isFeasibleOrder_iff, isScheduleOrder_iff]
  refine ⟨⟨fun v ↦ ?_, fun c ↦ ?_⟩, ?_⟩
  · rw [isActionCompatible_iff, hetWitnessProblem, hetWitnessOrder]
    exact ⟨fun l ↦ by fin_cases v <;> fin_cases l <;> simp <;> norm_num,
      by fin_cases v <;> simp⟩
  · revert c; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · have hflt : (Finset.univ.filter fun v : Fin 4 ↦ hetWitnessOrder.pool v = 0) = {0, 2} := by
        ext v; rw [hetWitnessOrder]; fin_cases v <;> simp
      rw [poolCount_def, hflt, hetWitnessOrder]; decide
    · have hflt : (Finset.univ.filter fun v : Fin 4 ↦ hetWitnessOrder.pool v = 1) = {1, 3} := by
        ext v; rw [hetWitnessOrder]; fin_cases v <;> simp
      rw [poolCount_def, hflt, hetWitnessOrder]; decide
  · refine Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.refl (Fin 4), fun u v huv ↦ ?_⟩
    rw [augmentedDigraph_adj, hetWitness_dag_adj, poolOrderRel_iff] at huv
    rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hp, hr⟩
    · decide
    · decide
    · decide
    · decide
    · rw [hetWitnessOrder] at hp hr; fin_cases u <;> fin_cases v <;> simp at hp hr <;> decide

/-- `sgsSchedule hetWitnessProblem hetWitnessOrder` is a feasible schedule. -/
theorem hetWitnessSGS_isFeasibleSchedule :
    IsFeasibleSchedule hetWitnessProblem (sgsSchedule hetWitnessProblem hetWitnessOrder) :=
  isFeasibleSchedule_sgsSchedule hetWitnessProblem_isWellFormed hetWitnessOrder_isFeasibleOrder

/-- Tight MILP witness corresponding to `sgsSchedule hetWitnessProblem hetWitnessOrder`. -/
noncomputable def hetWitnessMILP : HeterogeneousMILP (Fin 4) (Fin 2) :=
  boundedScheduleToMILP hetWitnessProblem (sgsSchedule hetWitnessProblem hetWitnessOrder)

/-- `hetWitnessMILP` is a tight bounded-horizon MILP solution under `defaultC0`/`defaultC1`. -/
theorem hetWitnessMILP_isTight :
    IsTightBoundedMILP hetWitnessProblem (defaultC0 hetWitnessProblem)
      (defaultC1 hetWitnessProblem (defaultC0 hetWitnessProblem)) 0 hetWitnessMILP := by
  rw [hetWitnessMILP]
  exact boundedScheduleToMILP_tight 0 hetWitnessProblem_isWellFormed
    (fun _ _ h ↦ defaultC0_gt_inv hetWitnessProblem h)
    (demand_le_defaultC1 hetWitnessProblem_isWellFormed (defaultC0_pos hetWitnessProblem).le)
    (isBoundedHorizonSchedule_sgsSchedule hetWitnessProblem_isWellFormed
      hetWitnessOrder_isFeasibleOrder (fun _ _ h ↦ defaultC0_gt_inv hetWitnessProblem h))

/-- `hetWitnessMILP` satisfies `IsHeterogeneousMILPFeasible` under `defaultC0` and `defaultC1`. -/
theorem hetWitnessMILP_isFeasible :
    IsHeterogeneousMILPFeasible hetWitnessProblem (defaultC0 hetWitnessProblem)
      (defaultC1 hetWitnessProblem (defaultC0 hetWitnessProblem)) hetWitnessMILP :=
  hetWitnessMILP_isTight.1

private lemma hetWitness_path_length_le_two {u v : Fin 4} {p : List (Fin 4)}
    (hp : IsDirectedPath hetWitnessProblem.dag u v p) : p.length ≤ 2 := by
  rcases p with _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, q⟩⟩⟩
  · simp
  · simp
  · simp
  · exfalso
    rw [isDirectedPath_cons, isDirectedPath_cons, isDirectedPath_cons] at hp
    rcases hp with ⟨h1, h2, h3, -⟩; rw [hetWitness_dag_adj] at h1 h2 h3
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

private lemma hetWitness_reflTransGen_le {u v : Fin 4}
    (h : Relation.ReflTransGen hetWitnessProblem.dag.Adj u v) : u ≤ v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hadj ih =>
    rw [hetWitness_dag_adj] at hadj
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ih.trans (by decide)

private lemma hetWitness_transGen_iff {u v : Fin 4} :
    Relation.TransGen hetWitnessProblem.dag.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (u = 1 ∧ v = 3) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | single hadj =>
      rw [hetWitness_dag_adj] at hadj
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | tail _ hadj ih =>
      rw [hetWitness_dag_adj] at hadj
      rcases ih with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  · rcases h with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact .single ((hetWitness_dag_adj _ _).mpr (by decide))

private lemma hetWitness_longestDirectedDist_eq_one_iff (u v : Fin 4) :
    longestDirectedDist hetWitnessProblem.dag u v = .ofInt 1 ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) := by
  rw [longestDirectedDist_eq_ofInt_one_iff hetWitnessProblem_isWellFormed.isAcyclic,
    hetWitness_dag_adj]
  simp_rw [hetWitness_transGen_iff]; fin_cases u <;> fin_cases v <;> decide

/-- Non-trivial `longestDirectedDist = .ofInt 1` witnesses on `(0, 1)`, `(0, 2)`, `(1, 3)`. -/
theorem longestDirectedDist_hetWitness_eq_one :
    longestDirectedDist hetWitnessProblem.dag 0 1 = .ofInt 1 ∧
      longestDirectedDist hetWitnessProblem.dag 0 2 = .ofInt 1 ∧
      longestDirectedDist hetWitnessProblem.dag 1 3 = .ofInt 1 := by
  simp only [hetWitness_longestDirectedDist_eq_one_iff]; decide

private lemma longestDirectedPathLen_hetWitness_0_3 :
    longestDirectedPathLen hetWitnessProblem.dag 0 3 = 2 := by
  have hp : IsDirectedPath hetWitnessProblem.dag 0 3 [1, 3] := by
    rw [isDirectedPath_cons, isDirectedPath_cons, isDirectedPath_nil,
      hetWitness_dag_adj, hetWitness_dag_adj]
    decide
  obtain ⟨⟨q, hq, hq_len⟩, hmax⟩ :=
    longestDirectedPathLen_spec hetWitnessProblem_isWellFormed.isAcyclic hp.reflTransGen
  exact Nat.le_antisymm (hq_len ▸ hetWitness_path_length_le_two hq)
    (by simpa using hmax [1, 3] hp)

/-- Non-trivial `longestDirectedDist = .ofInt 2` witness across diamond path `0 → 1 → 3`. -/
theorem longestDirectedDist_hetWitness_0_3 :
    longestDirectedDist hetWitnessProblem.dag 0 3 = .ofInt 2 := by
  have hreach : Relation.ReflTransGen hetWitnessProblem.dag.Adj 0 3 :=
    (Relation.ReflTransGen.single ((hetWitness_dag_adj 0 1).mpr (by decide))).tail
      ((hetWitness_dag_adj 1 3).mpr (by decide))
  rw [longestDirectedDist_of_reflTransGen _ hreach, longestDirectedPathLen_hetWitness_0_3]; rfl

/-- Non-trivial negative `longestDirectedDist = .ofInt (-2)` witness on `(3, 0)`. -/
theorem longestDirectedDist_hetWitness_3_0 :
    longestDirectedDist hetWitnessProblem.dag 3 0 = .ofInt (-2) := by
  have hreach : Relation.ReflTransGen hetWitnessProblem.dag.Adj 0 3 :=
    (Relation.ReflTransGen.single ((hetWitness_dag_adj 0 1).mpr (by decide))).tail
      ((hetWitness_dag_adj 1 3).mpr (by decide))
  have hnot : ¬ Relation.ReflTransGen hetWitnessProblem.dag.Adj 3 0 := fun h ↦ by
    have hle := hetWitness_reflTransGen_le h; norm_num at hle
  rw [longestDirectedDist_of_not_reflTransGen_of_rev _ hnot hreach,
    longestDirectedPathLen_hetWitness_0_3]
  rfl

/-- `eliminatedProblem hetWitnessProblem` is well-formed and removes transitive arc `(0, 3)`. -/
theorem eliminatedProblem_hetWitness_isWellFormed_and_eq :
    (eliminatedProblem hetWitnessProblem).IsWellFormed ∧
      eliminatedProblem hetWitnessProblem = removeEdge hetWitnessProblem 0 3 := by
  refine ⟨eliminatedProblem_isWellFormed hetWitnessProblem_isWellFormed, ?_⟩
  ext u v
  · rw [eliminatedProblem_dag_adj, removeEdge_dag_adj,
      hetWitness_longestDirectedDist_eq_one_iff, hetWitness_dag_adj]
    fin_cases u <;> fin_cases v <;> decide
  · rw [eliminatedProblem_baseTime, removeEdge_baseTime]
  · rw [eliminatedProblem_demand, removeEdge_demand]
  · rw [eliminatedProblem_capacity, removeEdge_capacity]
  · rw [eliminatedProblem_compat, removeEdge_compat]

/-- Cross-pool insertion neighbor moving task `2` from pool `0` to rank `2` of pool `1`. -/
def hetWitnessOrder' : ScheduleOrder (Fin 4) (Fin 2) :=
  insertTask hetWitnessOrder 2 1 2

/-- `hetWitnessOrder'` differs from `hetWitnessOrder`. -/
theorem hetWitnessOrder'_ne : hetWitnessOrder' ≠ hetWitnessOrder := by
  intro heq; have hp := congrFun (congrArg ScheduleOrder.pool heq) 2
  rw [hetWitnessOrder', insertTask_pool, hetWitnessOrder] at hp; norm_num at hp

/-- `hetWitnessOrder'` belongs to `insertNeighborhood hetWitnessProblem hetWitnessOrder`. -/
theorem hetWitnessOrder'_mem_insertNeighborhood :
    hetWitnessOrder' ∈ insertNeighborhood hetWitnessProblem hetWitnessOrder := by
  have hdef : hetWitnessOrder' = insertTask hetWitnessOrder 2 1 2 := by rw [hetWitnessOrder']
  have hins : IsInsertMove hetWitnessProblem hetWitnessOrder 2 1 2 := by
    rw [isInsertMove_iff, isActionCompatible_iff, hetWitnessProblem]
    refine ⟨⟨fun l ↦ by fin_cases l <;> simp, by simp⟩, by decide, ?_⟩
    have hflt : (Finset.univ.filter fun v : Fin 4 ↦ hetWitnessOrder.pool v = 1) = {1, 3} := by
      ext v; rw [hetWitnessOrder]; fin_cases v <;> simp
    rw [poolCount_def, hflt, hetWitnessOrder]; simp
  have hsched : IsScheduleOrder hetWitnessProblem hetWitnessOrder' :=
    isScheduleOrder_insertTask hetWitnessOrder_isFeasibleOrder.isScheduleOrder hins
  have hacyc : (augmentedDigraph hetWitnessProblem hetWitnessOrder').IsAcyclic := by
    refine Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.refl (Fin 4), fun u v huv ↦ ?_⟩
    rw [augmentedDigraph_adj, hetWitness_dag_adj, poolOrderRel_iff] at huv
    rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hp, hr⟩
    · decide
    · decide
    · decide
    · decide
    · rw [hetWitnessOrder', insertTask_def, hetWitnessOrder] at hp hr
      fin_cases u <;> fin_cases v <;> simp at hp hr <;> decide
  exact (mem_insertNeighborhood).mpr ⟨⟨hsched, hacyc⟩, 2, 1, 2, hins, hdef⟩

end JointNonVacuityWitness

section DiscrepancyActiveWindow

variable {V C : Type*} {r : ℕ}

/-- Literal paper active-task set from eq. (1) and eq. (9), omitting `x.start v +` in the upper
bound `τ < P.actualTime v (x.pool v)`. -/
noncomputable def paperActiveTasks [Fintype V] [DecidableEq C] (P : Problem V C r)
    (x : Schedule V C) (τ : ℝ) (c : C) : Finset V :=
  @Finset.filter V (fun v ↦ x.pool v = c ∧ x.start v ≤ τ ∧ τ < P.actualTime v (x.pool v))
    (fun v ↦ @instDecidableAnd _ _ (decEq (x.pool v) c)
      (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _)))
    Finset.univ

lemma paperActiveTasks_def [Fintype V] [DecidableEq C] (P : Problem V C r)
    (x : Schedule V C) (τ : ℝ) (c : C) :
    paperActiveTasks P x τ c =
      @Finset.filter V (fun v ↦ x.pool v = c ∧ x.start v ≤ τ ∧ τ < P.actualTime v (x.pool v))
        (fun v ↦ @instDecidableAnd _ _ (decEq (x.pool v) c)
          (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _)))
        Finset.univ := by
  rw [paperActiveTasks]

@[simp, grind =] theorem mem_paperActiveTasks [Fintype V] [DecidableEq C] (P : Problem V C r)
    (x : Schedule V C) (τ : ℝ) (c : C) (v : V) :
    v ∈ paperActiveTasks P x τ c ↔
      x.pool v = c ∧ x.start v ≤ τ ∧ τ < P.actualTime v (x.pool v) := by
  simp [paperActiveTasks_def]

/-- Literal paper feasibility predicate from eq. (1), using `paperActiveTasks`. -/
def IsPaperLiteralFeasibleSchedule [Fintype V] [DecidableEq C] (P : Problem V C r)
    (x : Schedule V C) : Prop :=
  (∀ u v : V, P.dag.Adj u v → x.endTime P u ≤ x.start v) ∧
    (∀ τ : ℝ, 0 ≤ τ → ∀ (c : C) (l : Fin r),
      ∑ v ∈ paperActiveTasks P x τ c, P.demand v l ≤ P.capacity c l) ∧
    (∀ v : V, 0 < P.compat v (x.pool v)) ∧ (∀ v : V, 0 ≤ x.start v)

lemma isPaperLiteralFeasibleSchedule_def [Fintype V] [DecidableEq C] (P : Problem V C r)
    (x : Schedule V C) :
    IsPaperLiteralFeasibleSchedule P x =
      ((∀ u v : V, P.dag.Adj u v → x.endTime P u ≤ x.start v) ∧
        (∀ τ : ℝ, 0 ≤ τ → ∀ (c : C) (l : Fin r),
          ∑ v ∈ paperActiveTasks P x τ c, P.demand v l ≤ P.capacity c l) ∧
        (∀ v : V, 0 < P.compat v (x.pool v)) ∧ (∀ v : V, 0 ≤ x.start v)) := by
  rw [IsPaperLiteralFeasibleSchedule]

@[simp, grind =] theorem isPaperLiteralFeasibleSchedule_iff [Fintype V] [DecidableEq C]
    {P : Problem V C r} {x : Schedule V C} :
    IsPaperLiteralFeasibleSchedule P x ↔
      (∀ u v : V, P.dag.Adj u v → x.endTime P u ≤ x.start v) ∧
        (∀ τ : ℝ, 0 ≤ τ → ∀ (c : C) (l : Fin r),
          ∑ v ∈ paperActiveTasks P x τ c, P.demand v l ≤ P.capacity c l) ∧
        (∀ v : V, 0 < P.compat v (x.pool v)) ∧ (∀ v : V, 0 ≤ x.start v) := by
  rw [isPaperLiteralFeasibleSchedule_def]

/-- Well-formed 2-task, 1-pool instance refuting the literal active-task window. -/
def activeWindowCounterexampleProblem : Problem (Fin 2) Unit 1 :=
  ⟨⊥, fun _ ↦ 1, fun _ _ ↦ 2, fun _ _ ↦ 2, fun _ _ ↦ 1⟩

/-- `activeWindowCounterexampleProblem` is well-formed. -/
theorem activeWindowCounterexampleProblem_isWellFormed :
    activeWindowCounterexampleProblem.IsWellFormed := by
  rw [activeWindowCounterexampleProblem]
  exact constProblem_isWellFormed _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Overlapping schedule starting both tasks of `activeWindowCounterexampleProblem` at time `2`. -/
def activeWindowCounterexampleSchedule : Schedule (Fin 2) Unit := ⟨fun _ ↦ 2, fun _ ↦ ()⟩

/-- Under `paperActiveTasks`, `activeWindowCounterexampleSchedule` has no active tasks at any
time `τ`. -/
theorem paperActiveTasks_activeWindowCounterexample_eq_empty (τ : ℝ) (c : Unit) :
    paperActiveTasks activeWindowCounterexampleProblem activeWindowCounterexampleSchedule τ c =
      ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
  rw [mem_paperActiveTasks, Problem.actualTime_def, activeWindowCounterexampleSchedule,
    activeWindowCounterexampleProblem] at hv
  simp only [div_one] at hv
  exact not_lt_of_ge (hv.2.1.trans' (by norm_num)) hv.2.2

/-- `activeWindowCounterexampleSchedule` satisfies `IsPaperLiteralFeasibleSchedule`. -/
theorem activeWindowCounterexampleSchedule_isPaperLiteralFeasible :
    IsPaperLiteralFeasibleSchedule activeWindowCounterexampleProblem
      activeWindowCounterexampleSchedule := by
  rw [isPaperLiteralFeasibleSchedule_iff]
  refine ⟨fun u v h ↦ ?_, fun τ _ c l ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · simp [activeWindowCounterexampleProblem, Digraph.bot_adj] at h
  · rw [paperActiveTasks_activeWindowCounterexample_eq_empty, Finset.sum_empty,
      activeWindowCounterexampleProblem]
    norm_num
  · simp [activeWindowCounterexampleProblem]
  · simp [activeWindowCounterexampleSchedule]

/-- Yet `activeWindowCounterexampleSchedule` violates `IsFeasibleSchedule` at `τ = 2` (demand
`4 > 2`). -/
theorem not_isFeasibleSchedule_activeWindowCounterexampleSchedule :
    ¬ IsFeasibleSchedule activeWindowCounterexampleProblem activeWindowCounterexampleSchedule := by
  intro hx; have hcap := hx.cap (τ := 2) (by norm_num) () 0
  have hrun : runningTasks activeWindowCounterexampleProblem activeWindowCounterexampleSchedule
      2 () = Finset.univ := by
    ext v; rw [mem_runningTasks, Schedule.endTime_def, Problem.actualTime_def,
      activeWindowCounterexampleSchedule, activeWindowCounterexampleProblem]
    simp only [Finset.mem_univ, div_one, true_and, iff_true]; norm_num
  rw [hrun, activeWindowCounterexampleProblem] at hcap
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hcap; norm_num at hcap

end DiscrepancyActiveWindow

section DiscrepancyTieBreak

/-- Well-formed 2-task, 1-pool instance with capacity `2` allowing concurrent starts. -/
def tieBreakCounterexampleProblem : Problem (Fin 2) Unit 1 :=
  ⟨⊥, fun _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 2, fun _ _ ↦ 1⟩

/-- `tieBreakCounterexampleProblem` is well-formed. -/
theorem tieBreakCounterexampleProblem_isWellFormed :
    tieBreakCounterexampleProblem.IsWellFormed := by
  rw [tieBreakCounterexampleProblem]
  exact constProblem_isWellFormed _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Feasible schedule order placing task `1` at rank `1` and task `0` at rank `2` on pool `()`. -/
def tieBreakCounterexampleOrder : ScheduleOrder (Fin 2) Unit :=
  ⟨fun _ ↦ (), fun v ↦ if v = 0 then 2 else 1⟩

private lemma tieBreakCounterexample_acyclic {w : ScheduleOrder (Fin 2) Unit}
    (h0 : w.rank 0 ≠ w.rank 1) : (augmentedDigraph tieBreakCounterexampleProblem w).IsAcyclic := by
  rcases lt_or_gt_of_ne h0 with hlt | hlt
  · refine Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.refl (Fin 2), fun u v huv ↦ ?_⟩
    rw [augmentedDigraph_adj, tieBreakCounterexampleProblem, poolOrderRel_iff] at huv
    rcases huv with hbot | ⟨_, hr⟩
    · exact ((Digraph.bot_adj _ _).mp hbot).elim
    · rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl <;>
        first | exact absurd hr (lt_irrefl _) | (exfalso; omega) |
          exact (by decide : (Equiv.refl (Fin 2)) 0 < (Equiv.refl (Fin 2)) 1)
  · refine Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.swap 0 1, fun u v huv ↦ ?_⟩
    rw [augmentedDigraph_adj, tieBreakCounterexampleProblem, poolOrderRel_iff] at huv
    rcases huv with hbot | ⟨_, hr⟩
    · exact ((Digraph.bot_adj _ _).mp hbot).elim
    · rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl <;>
        first | exact absurd hr (lt_irrefl _) | (exfalso; omega) |
          exact (by decide : (Equiv.swap (0 : Fin 2) 1) 1 < (Equiv.swap (0 : Fin 2) 1) 0)

private lemma tieBreakCounterexample_isFeasibleOrder {w : ScheduleOrder (Fin 2) Unit}
    (hp : ∀ v, w.pool v = ()) (h0 : w.rank 0 ≠ w.rank 1)
    (h12 : ∀ v, w.rank v = 1 ∨ w.rank v = 2) :
    IsFeasibleOrder tieBreakCounterexampleProblem w := by
  rw [isFeasibleOrder_iff, isScheduleOrder_iff]
  refine ⟨⟨fun v ↦ ?_, fun c ↦ ?_⟩, tieBreakCounterexample_acyclic h0⟩
  · rw [isActionCompatible_iff, tieBreakCounterexampleProblem]
    exact ⟨fun _ ↦ by norm_num, by norm_num⟩
  · cases c
    have huniv : (Finset.univ.filter fun v : Fin 2 ↦ w.pool v = ()) = Finset.univ := by
      ext v; simp [hp v]
    rw [poolCount_def, huniv, Finset.card_fin]
    ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨fun ⟨v, hv⟩ ↦ by rcases h12 v with h | h <;> omega, fun ⟨hk1, hk2⟩ ↦ ?_⟩
    rcases h12 0 with r0 | r0 <;> rcases h12 1 with r1 | r1
    · exact (h0 (r0.trans r1.symm)).elim
    · by_cases hk : k = 1
      · exact ⟨0, hk ▸ r0⟩
      · exact ⟨1, by omega⟩
    · by_cases hk : k = 1
      · exact ⟨1, hk ▸ r1⟩
      · exact ⟨0, by omega⟩
    · exact (h0 (r0.trans r1.symm)).elim

/-- `tieBreakCounterexampleOrder` is a feasible schedule order for
`tieBreakCounterexampleProblem`. -/
theorem tieBreakCounterexampleOrder_isFeasibleOrder :
    IsFeasibleOrder tieBreakCounterexampleProblem tieBreakCounterexampleOrder :=
  tieBreakCounterexample_isFeasibleOrder (fun _ ↦ by rw [tieBreakCounterexampleOrder])
    (by rw [tieBreakCounterexampleOrder]; decide)
    (fun v ↦ by rw [tieBreakCounterexampleOrder]; rcases fin2_cases v with rfl | rfl <;> simp)

/-- Zero-start schedule on `tieBreakCounterexampleProblem`. -/
def tieBreakCounterexampleZeroSchedule : Schedule (Fin 2) Unit := ⟨fun _ ↦ 0, fun _ ↦ ()⟩

private lemma tieBreakCounterexample_isFeasible_of_start (s : Fin 2 → ℝ) (hs : ∀ v, 0 ≤ s v) :
    IsFeasibleSchedule tieBreakCounterexampleProblem ⟨s, fun _ ↦ ()⟩ := by
  rw [isFeasibleSchedule_iff]
  refine ⟨fun u v h ↦ ?_, fun τ _ c l ↦ ?_, fun _ ↦ ?_, hs⟩
  · rw [tieBreakCounterexampleProblem] at h; exact ((Digraph.bot_adj u v).mp h).elim
  · have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (runningTasks tieBreakCounterexampleProblem ⟨s, fun _ ↦ ()⟩ τ c))
      fun z _ _ ↦ tieBreakCounterexampleProblem_isWellFormed.demand_nonneg z l
    rw [tieBreakCounterexampleProblem] at hsum ⊢; simpa using hsum
  · rw [tieBreakCounterexampleProblem]; norm_num

/-- `tieBreakCounterexampleZeroSchedule` is feasible for `tieBreakCounterexampleProblem`. -/
theorem isFeasibleSchedule_tieBreakCounterexampleZeroSchedule :
    IsFeasibleSchedule tieBreakCounterexampleProblem tieBreakCounterexampleZeroSchedule := by
  rw [tieBreakCounterexampleZeroSchedule]
  exact tieBreakCounterexample_isFeasible_of_start _ fun _ ↦ le_rfl

/-- Every feasible order on `tieBreakCounterexampleProblem` produces
`tieBreakCounterexampleZeroSchedule`. -/
theorem sgsSchedule_tieBreakCounterexample_eq_zero {w : ScheduleOrder (Fin 2) Unit}
    (hw : IsFeasibleOrder tieBreakCounterexampleProblem w) :
    sgsSchedule tieBreakCounterexampleProblem w = tieBreakCounterexampleZeroSchedule := by
  have hcomp : IsOrderCompatible tieBreakCounterexampleZeroSchedule w := by
    rw [isOrderCompatible_iff, tieBreakCounterexampleZeroSchedule]
    exact ⟨fun _ ↦ rfl, fun _ _ _ _ ↦ le_rfl⟩
  have hdom := sgsSchedule_dominates_compatible tieBreakCounterexampleProblem_isWellFormed hw
    isFeasibleSchedule_tieBreakCounterexampleZeroSchedule hcomp
  have hfeas := isFeasibleSchedule_sgsSchedule tieBreakCounterexampleProblem_isWellFormed hw
  ext v; exact le_antisymm (hdom.1 v) (hfeas.start_nonneg v)

/-- Both tasks start at time `0` in `sgsSchedule tieBreakCounterexampleProblem`
`tieBreakCounterexampleOrder`. -/
theorem sgsSchedule_tieBreakCounterexampleOrder_starts :
    (sgsSchedule tieBreakCounterexampleProblem tieBreakCounterexampleOrder).start 0 = 0 ∧
      (sgsSchedule tieBreakCounterexampleProblem tieBreakCounterexampleOrder).start 1 = 0 := by
  rw [sgsSchedule_tieBreakCounterexample_eq_zero tieBreakCounterexampleOrder_isFeasibleOrder,
    tieBreakCounterexampleZeroSchedule]
  exact ⟨rfl, rfl⟩

/-- Counterexample to Proposition 3: tie breaking yields
`extractOrder (sgsSchedule tieBreakCounterexampleProblem tieBreakCounterexampleOrder) ≠`
`tieBreakCounterexampleOrder`. -/
theorem extractOrder_sgsSchedule_tieBreakCounterexampleOrder_ne :
    extractOrder (sgsSchedule tieBreakCounterexampleProblem tieBreakCounterexampleOrder) ≠
      tieBreakCounterexampleOrder := by
  rw [sgsSchedule_tieBreakCounterexample_eq_zero tieBreakCounterexampleOrder_isFeasibleOrder]
  intro heq; have hr := congrFun (congrArg ScheduleOrder.rank heq) 0
  have hcard :
      (@Finset.filter (Fin 2)
        (fun u ↦ tieBreakCounterexampleZeroSchedule.pool u =
            tieBreakCounterexampleZeroSchedule.pool 0 ∧
          (tieBreakCounterexampleZeroSchedule.start u <
              tieBreakCounterexampleZeroSchedule.start 0 ∨
            (tieBreakCounterexampleZeroSchedule.start u =
                tieBreakCounterexampleZeroSchedule.start 0 ∧ u < (0 : Fin 2))))
        (fun u ↦ @instDecidableAnd _ _
          (instDecidableEqPUnit (tieBreakCounterexampleZeroSchedule.pool u)
            (tieBreakCounterexampleZeroSchedule.pool 0))
          (Classical.propDecidable _))
        (Finset.univ.erase 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro u hu
    simp only [Finset.mem_filter] at hu
    rcases hu.2.2 with hlt | ⟨_, hlt⟩
    · simp [tieBreakCounterexampleZeroSchedule] at hlt
    · exact Nat.not_lt_zero u.1 hlt
  have hrank0 : (extractOrder tieBreakCounterexampleZeroSchedule).rank 0 = 1 :=
    congrArg (· + 1) hcard
  rw [hrank0, tieBreakCounterexampleOrder] at hr; norm_num at hr

/-- Counterexample to strict OCO in Proposition 5: `sgsSchedule` on
`tieBreakCounterexampleProblem` fails `IsStrictOCO`. -/
theorem not_isStrictOCO_sgsSchedule_tieBreakCounterexample :
    ¬ IsStrictOCO tieBreakCounterexampleProblem (IsFeasibleOrder tieBreakCounterexampleProblem)
      (sgsSchedule tieBreakCounterexampleProblem) := by
  intro hoco; rw [isStrictOCO_iff] at hoco
  let wId : ScheduleOrder (Fin 2) Unit := ⟨fun _ ↦ (), fun v ↦ v.1 + 1⟩
  have hwId : IsFeasibleOrder tieBreakCounterexampleProblem wId :=
    tieBreakCounterexample_isFeasibleOrder (fun _ ↦ rfl) (by decide)
      (fun v ↦ by rcases fin2_cases v with rfl | rfl <;> simp [wId])
  obtain ⟨u₁, hu₁, heq₁⟩ :=
    hoco.1 tieBreakCounterexampleOrder tieBreakCounterexampleOrder_isFeasibleOrder
  obtain ⟨u₂, hu₂, heq₂⟩ := hoco.1 wId hwId
  rw [sgsSchedule_tieBreakCounterexample_eq_zero hu₁] at heq₁
  rw [sgsSchedule_tieBreakCounterexample_eq_zero hu₂] at heq₂
  have hne : tieBreakCounterexampleOrder ≠ wId := by
    intro heq; have hr := congrFun (congrArg ScheduleOrder.rank heq) 0
    rw [tieBreakCounterexampleOrder] at hr; norm_num [wId] at hr
  exact hne (heq₁.symm.trans heq₂)

/-- No deterministic map `T : Schedule (Fin 2) Unit → ScheduleOrder (Fin 2) Unit` depending only on
the realized schedule `(start, pool)` can invert `sgsSchedule tieBreakCounterexampleProblem` across
all feasible schedule orders `IsFeasibleOrder tieBreakCounterexampleProblem`. -/
theorem no_map_inverts_sgsSchedule_tieBreakCounterexample :
    ¬ ∃ T : Schedule (Fin 2) Unit → ScheduleOrder (Fin 2) Unit,
      ∀ w : ScheduleOrder (Fin 2) Unit, IsFeasibleOrder tieBreakCounterexampleProblem w →
        T (sgsSchedule tieBreakCounterexampleProblem w) = w := by
  rintro ⟨T, hT⟩
  let wId : ScheduleOrder (Fin 2) Unit := ⟨fun _ ↦ (), fun v ↦ v.1 + 1⟩
  have hwId : IsFeasibleOrder tieBreakCounterexampleProblem wId :=
    tieBreakCounterexample_isFeasibleOrder (fun _ ↦ rfl) (by decide)
      (fun v ↦ by rcases fin2_cases v with rfl | rfl <;> simp [wId])
  have h1 := hT tieBreakCounterexampleOrder tieBreakCounterexampleOrder_isFeasibleOrder
  have h2 := hT wId hwId
  rw [sgsSchedule_tieBreakCounterexample_eq_zero
    tieBreakCounterexampleOrder_isFeasibleOrder] at h1
  rw [sgsSchedule_tieBreakCounterexample_eq_zero hwId] at h2
  have heq : tieBreakCounterexampleOrder = wId := h1.symm.trans h2
  have hr := congrFun (congrArg ScheduleOrder.rank heq) 0
  rw [tieBreakCounterexampleOrder] at hr
  norm_num [wId] at hr

end DiscrepancyTieBreak

section DiscrepancyMILP

/-- Well-formed 1-task, 1-pool instance witnessing non-injectivity of unpinned `tmax`. -/
def milpCounterexampleProblem : Problem Unit Unit 1 :=
  ⟨⊥, fun _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1⟩

/-- `milpCounterexampleProblem` is well-formed. -/
theorem milpCounterexampleProblem_isWellFormed : milpCounterexampleProblem.IsWellFormed := by
  rw [milpCounterexampleProblem]
  exact constProblem_isWellFormed _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- First feasible `HeterogeneousMILP` solution on `milpCounterexampleProblem` with `tmax = 1`. -/
def milpCounterexampleSol₁ : HeterogeneousMILP Unit Unit :=
  ⟨fun _ ↦ 0, 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ _ ↦ 1, fun _ _ ↦ 1⟩

/-- Second feasible `HeterogeneousMILP` solution on `milpCounterexampleProblem` with `tmax = 2`. -/
def milpCounterexampleSol₂ : HeterogeneousMILP Unit Unit :=
  ⟨fun _ ↦ 0, 2, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ _ ↦ 1, fun _ _ ↦ 1⟩

/-- `milpCounterexampleSol₁` and `milpCounterexampleSol₂` are distinct MILP assignments. -/
theorem milpCounterexampleSol₁_ne_milpCounterexampleSol₂ :
    milpCounterexampleSol₁ ≠ milpCounterexampleSol₂ := by
  intro heq; have ht := congrArg HeterogeneousMILP.tmax heq
  rw [milpCounterexampleSol₁, milpCounterexampleSol₂] at ht; norm_num at ht

private lemma milpCounterexampleSol_feasible_of_ge_one (t : ℝ) (ht : 1 ≤ t) :
    IsHeterogeneousMILPFeasible milpCounterexampleProblem (defaultC0 milpCounterexampleProblem)
      (defaultC1 milpCounterexampleProblem (defaultC0 milpCounterexampleProblem))
      ⟨fun _ ↦ 0, t, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ _ ↦ 1, fun _ _ ↦ 1⟩ := by
  have hC0 : 1 < defaultC0 milpCounterexampleProblem := by
    simpa [milpCounterexampleProblem] using
      defaultC0_gt_inv milpCounterexampleProblem (i := ()) (k := ())
        (by simp [milpCounterexampleProblem])
  have hA : milpCoeffA milpCounterexampleProblem
      (defaultC0 milpCounterexampleProblem) () () = 1 := by
    simpa [milpCounterexampleProblem] using
      milpCoeffA_defaultC0_eq_inv milpCounterexampleProblem (i := ()) (k := ())
        (by simp [milpCounterexampleProblem])
  have hC1 : defaultC1 milpCounterexampleProblem (defaultC0 milpCounterexampleProblem) = 2 := by
    rw [defaultC1_def]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hA]
    rw [milpCounterexampleProblem]; norm_num
  rw [isHeterogeneousMILPFeasible_iff]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    Finset.erase_singleton, Finset.sum_empty, hA, hC1, Nat.cast_one, mul_one, zero_add, add_zero,
    sub_self, mul_zero]
  simp only [milpCounterexampleProblem, Digraph.bot_adj]
  refine ⟨fun _ ↦ ht, fun _ _ h ↦ h.elim, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    fun _ _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num, fun _ ↦ trivial, fun _ _ ↦ ?_,
    fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl, le_trans zero_le_one ht,
    fun _ _ ↦ ⟨.inr trivial, .inr trivial, .inr trivial⟩, fun _ _ _ ↦ .inr trivial,
    fun _ _ ↦ .inr trivial⟩
  rw [milpCounterexampleProblem] at hC0
  simpa only [sub_self, zero_add] using sub_pos.mpr hC0

/-- Both `milpCounterexampleSol₁` and `milpCounterexampleSol₂` are feasible for `HeterogeneousMILP`
under `defaultC0` and `defaultC1`, yet map to the identical schedule under `milpToSchedule`. -/
theorem milpCounterexampleSol_feasible_and_same_schedule :
    IsHeterogeneousMILPFeasible milpCounterexampleProblem (defaultC0 milpCounterexampleProblem)
      (defaultC1 milpCounterexampleProblem (defaultC0 milpCounterexampleProblem))
      milpCounterexampleSol₁ ∧
    IsHeterogeneousMILPFeasible milpCounterexampleProblem (defaultC0 milpCounterexampleProblem)
      (defaultC1 milpCounterexampleProblem (defaultC0 milpCounterexampleProblem))
      milpCounterexampleSol₂ ∧
    milpToSchedule milpCounterexampleSol₁ () = milpToSchedule milpCounterexampleSol₂ () := by
  refine ⟨?_, ?_, ?_⟩
  · rw [milpCounterexampleSol₁]; exact milpCounterexampleSol_feasible_of_ge_one 1 le_rfl
  · rw [milpCounterexampleSol₂]; exact milpCounterexampleSol_feasible_of_ge_one 2 (by norm_num)
  · ext v
    rw [milpToSchedule_start, milpToSchedule_start, milpCounterexampleSol₁,
      milpCounterexampleSol₂]

/-- Well-formed 2-task, 1-pool instance witnessing non-surjectivity of `milpToSchedule` under
`defaultC1`. -/
def milpGapCounterexampleProblem : Problem (Fin 2) Unit 1 :=
  ⟨⊥, fun _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1⟩

/-- `milpGapCounterexampleProblem` is well-formed. -/
theorem milpGapCounterexampleProblem_isWellFormed : milpGapCounterexampleProblem.IsWellFormed := by
  rw [milpGapCounterexampleProblem]
  exact constProblem_isWellFormed _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Feasible schedule on `milpGapCounterexampleProblem` with an idle gap exceeding `defaultC1`. -/
noncomputable def milpIdleCounterexampleSchedule : Schedule (Fin 2) Unit where
  start v :=
    if v = 0 then 0
    else defaultC1 milpGapCounterexampleProblem (defaultC0 milpGapCounterexampleProblem) + 2
  pool _ := ()

/-- `milpIdleCounterexampleSchedule` is a feasible schedule (`IsFeasibleSchedule`) of
`milpGapCounterexampleProblem`. -/
theorem isFeasibleSchedule_milpIdleCounterexampleSchedule :
    IsFeasibleSchedule milpGapCounterexampleProblem milpIdleCounterexampleSchedule := by
  have hC1_pos :
      0 < defaultC1 milpGapCounterexampleProblem (defaultC0 milpGapCounterexampleProblem) :=
    defaultC1_pos milpGapCounterexampleProblem_isWellFormed
      (defaultC0_pos milpGapCounterexampleProblem)
  rw [isFeasibleSchedule_iff]
  refine ⟨fun u v h ↦ by simp [milpGapCounterexampleProblem, Digraph.bot_adj] at h,
    fun τ _ c l ↦ ?_, fun _ ↦ by simp [milpGapCounterexampleProblem], fun v ↦ ?_⟩
  · have hsub :
        runningTasks milpGapCounterexampleProblem milpIdleCounterexampleSchedule τ c ⊆ {0} ∨
          runningTasks milpGapCounterexampleProblem milpIdleCounterexampleSchedule τ c ⊆ {1} := by
      by_cases hτ : τ < 1
      · refine .inl fun v hv ↦ ?_
        rw [mem_runningTasks, milpIdleCounterexampleSchedule] at hv
        rcases fin2_cases v with rfl | rfl
        · simp
        · exfalso; simp only [Fin.reduceEq, ↓reduceIte] at hv
          exact not_le_of_gt (lt_trans hτ (lt_trans (by norm_num)
            (lt_add_of_pos_left 2 hC1_pos))) hv.2.1
      · refine .inr fun v hv ↦ ?_
        rw [mem_runningTasks, Schedule.endTime_def, Problem.actualTime_def,
          milpIdleCounterexampleSchedule, milpGapCounterexampleProblem] at hv
        rcases fin2_cases v with rfl | rfl
        · exfalso; simp only [div_one, ite_true, zero_add] at hv; exact hτ hv.2.2
        · simp
    rcases hsub with h | h <;>
      · have hsum := Finset.sum_le_sum_of_subset_of_nonneg h fun z _ _ ↦
          milpGapCounterexampleProblem_isWellFormed.demand_nonneg z l
        simpa [milpGapCounterexampleProblem] using hsum
  · rw [milpIdleCounterexampleSchedule]
    rcases fin2_cases v with rfl | rfl
    · simp
    · simp only [Fin.reduceEq, ↓reduceIte]; exact add_nonneg hC1_pos.le (by norm_num)

/-- `milpIdleCounterexampleSchedule` violates `IsBoundedHorizonSchedule` under `defaultC1`. -/
theorem not_isBoundedHorizonSchedule_milpIdleCounterexampleSchedule :
    ¬ IsBoundedHorizonSchedule milpGapCounterexampleProblem
      (defaultC1 milpGapCounterexampleProblem (defaultC0 milpGapCounterexampleProblem))
      milpIdleCounterexampleSchedule := by
  intro hbd; rw [isBoundedHorizonSchedule_iff] at hbd
  have h01 := hbd.2 0 1
  rw [Schedule.endTime_def, Problem.actualTime_def, milpIdleCounterexampleSchedule,
    milpGapCounterexampleProblem] at h01
  simp only [div_one, Fin.reduceEq, ↓reduceIte, zero_add] at h01
  have hlt : defaultC1 milpGapCounterexampleProblem (defaultC0 milpGapCounterexampleProblem) <
      defaultC1 milpGapCounterexampleProblem (defaultC0 milpGapCounterexampleProblem) +
        2 + 1 := by
    rw [add_assoc]; exact lt_add_of_pos_right _ (by norm_num)
  exact not_le_of_gt hlt h01

/-- Counterexample to literal surjectivity in Proposition 6: `milpIdleCounterexampleSchedule` is a
feasible schedule in `X(P)` outside the image of `milpToSchedule` under `defaultC0` and
`defaultC1`. -/
theorem milpIdleCounterexampleSchedule_not_in_image :
    ¬ ∃ z : HeterogeneousMILP (Fin 2) Unit,
      IsHeterogeneousMILPFeasible milpGapCounterexampleProblem
        (defaultC0 milpGapCounterexampleProblem)
        (defaultC1 milpGapCounterexampleProblem (defaultC0 milpGapCounterexampleProblem)) z ∧
      milpToSchedule z () = milpIdleCounterexampleSchedule := by
  rintro ⟨z, hz, heq⟩
  have hC1_pos :
      0 < defaultC1 milpGapCounterexampleProblem (defaultC0 milpGapCounterexampleProblem) :=
    defaultC1_pos milpGapCounterexampleProblem_isWellFormed
      (defaultC0_pos milpGapCounterexampleProblem)
  rw [isHeterogeneousMILPFeasible_iff] at hz
  rcases hz with ⟨_, _, hu_lt, _, _, _, _, _, _, _, _, _, _, _, _, hbin, _, _⟩
  have hu := hu_lt 1 0
  have hs0 : z.s 0 = 0 := by
    simpa [milpToSchedule_start, milpIdleCounterexampleSchedule] using
      congrFun (congrArg Schedule.start heq) 0
  have hs1 : z.s 1 =
      defaultC1 milpGapCounterexampleProblem (defaultC0 milpGapCounterexampleProblem) + 2 := by
    simpa [milpToSchedule_start, milpIdleCounterexampleSchedule] using
      congrFun (congrArg Schedule.start heq) 1
  rw [hs0, hs1, zero_add] at hu
  rcases (hbin 1 0).1 with h0 | h1
  · rw [h0] at hu; simp only [Nat.cast_zero, mul_zero] at hu
    exact not_lt_of_gt (add_pos hC1_pos (by norm_num)) hu
  · rw [h1] at hu; simp only [Nat.cast_one, mul_one] at hu
    exact not_lt_of_ge (le_add_of_nonneg_right (by norm_num)) hu

end DiscrepancyMILP

section DiscrepancyLocalSearch

variable {V C : Type*} {r : ℕ}

/-- Well-formed 2-task, 2-pool DAG instance with edge `0 → 1` (`1` is the unique sink). -/
def sinkCounterexampleProblem : Problem (Fin 2) (Fin 2) 1 :=
  ⟨⟨fun u v ↦ u = 0 ∧ v = 1⟩, fun _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1⟩

/-- `sinkCounterexampleProblem` is well-formed. -/
theorem sinkCounterexampleProblem_isWellFormed : sinkCounterexampleProblem.IsWellFormed := by
  rw [Problem.isWellFormed_iff, sinkCounterexampleProblem]
  refine ⟨?_, fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    fun _ _ ↦ by norm_num⟩
  refine Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.refl (Fin 2), fun u v huv ↦ ?_⟩
  rcases huv with ⟨rfl, rfl⟩; decide

/-- Task `1` is a sink of `sinkCounterexampleProblem.dag`. -/
theorem sinkCounterexampleProblem_isSink_one : sinkCounterexampleProblem.dag.IsSink 1 := by
  rw [Digraph.isSink_iff, sinkCounterexampleProblem]; intro w hw; exact absurd hw.1 (by decide)

/-- Initial feasible order placing both tasks `0, 1` on pool `0`. -/
def sinkCounterexampleOrder₀ : ScheduleOrder (Fin 2) (Fin 2) :=
  ⟨fun _ ↦ 0, fun v ↦ if v = 0 then 1 else 2⟩

/-- Target feasible order placing task `0` on pool `0` and sink `1` on pool `1`. -/
def sinkCounterexampleOrder₁ : ScheduleOrder (Fin 2) (Fin 2) :=
  ⟨fun v ↦ if v = 0 then 0 else 1, fun _ ↦ 1⟩

/-- `sinkCounterexampleOrder₀` is a feasible schedule order for `sinkCounterexampleProblem`. -/
theorem sinkCounterexampleOrder₀_isFeasibleOrder :
    IsFeasibleOrder sinkCounterexampleProblem sinkCounterexampleOrder₀ := by
  rw [isFeasibleOrder_iff, isScheduleOrder_iff]
  refine ⟨⟨fun v ↦ ?_, fun c ↦ ?_⟩, ?_⟩
  · rw [isActionCompatible_iff, sinkCounterexampleProblem]
    exact ⟨fun _ ↦ by norm_num, by norm_num⟩
  · revert c; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · have huniv : (Finset.univ.filter fun v : Fin 2 ↦ sinkCounterexampleOrder₀.pool v = 0) =
          Finset.univ := by ext v; simp [sinkCounterexampleOrder₀]
      rw [poolCount_def, huniv, sinkCounterexampleOrder₀]; decide
    · have hemp : (Finset.univ.filter fun v : Fin 2 ↦ sinkCounterexampleOrder₀.pool v = 1) =
          ∅ := by ext v; simp [sinkCounterexampleOrder₀]
      rw [poolCount_def, hemp, sinkCounterexampleOrder₀]; decide
  · refine Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.refl (Fin 2), fun u v huv ↦ ?_⟩
    rw [augmentedDigraph_adj, sinkCounterexampleProblem, poolOrderRel_iff,
      sinkCounterexampleOrder₀] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨_, hr⟩
    · decide
    · rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl <;> simp at hr
      decide

/-- `sinkCounterexampleOrder₁` is a feasible schedule order for `sinkCounterexampleProblem`. -/
theorem sinkCounterexampleOrder₁_isFeasibleOrder :
    IsFeasibleOrder sinkCounterexampleProblem sinkCounterexampleOrder₁ := by
  rw [isFeasibleOrder_iff, isScheduleOrder_iff]
  refine ⟨⟨fun v ↦ ?_, fun c ↦ ?_⟩, ?_⟩
  · rw [isActionCompatible_iff, sinkCounterexampleProblem]
    exact ⟨fun _ ↦ by norm_num, by norm_num⟩
  · revert c; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · have hflt : (Finset.univ.filter fun v : Fin 2 ↦ sinkCounterexampleOrder₁.pool v = 0) =
          {0} := by ext v; rw [sinkCounterexampleOrder₁]; fin_cases v <;> simp
      rw [poolCount_def, hflt, sinkCounterexampleOrder₁]; decide
    · have hflt : (Finset.univ.filter fun v : Fin 2 ↦ sinkCounterexampleOrder₁.pool v = 1) =
          {1} := by ext v; rw [sinkCounterexampleOrder₁]; fin_cases v <;> simp
      rw [poolCount_def, hflt, sinkCounterexampleOrder₁]; decide
  · refine Digraph.isAcyclic_iff_exists_equiv_fin.mpr ⟨Equiv.refl (Fin 2), fun u v huv ↦ ?_⟩
    rw [augmentedDigraph_adj, sinkCounterexampleProblem, poolOrderRel_iff,
      sinkCounterexampleOrder₁] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨_, hr⟩
    · decide
    · simp at hr

/-- Literal Step 1 lifting in Theorem 2 fails to recover `sinkCounterexampleOrder₁`. -/
theorem liftOrder_samePool_ne_sinkCounterexampleOrder₁ :
    liftOrder 1 (sinkCounterexampleOrder₀.pool 1) (restrictOrder sinkCounterexampleOrder₁ 1) ≠
      sinkCounterexampleOrder₁ := by
  intro heq; have hp := congrFun (congrArg ScheduleOrder.pool heq) 1
  rw [liftOrder_pool_self, sinkCounterexampleOrder₀, sinkCounterexampleOrder₁] at hp
  norm_num at hp

/-- Insertion step restricted so that task `v₀` never changes its assigned pool. -/
def SameSinkPoolInsertMove [Fintype V] [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (v₀ : V) (w₁ w₂ : ScheduleOrder V C) : Prop :=
  IsFeasibleOrder P w₂ ∧
    ∃ v c k, (v ≠ v₀ ∨ c = w₁.pool v₀) ∧ IsInsertMove P w₁ v c k ∧ w₂ = insertTask w₁ v c k

lemma sameSinkPoolInsertMove_def [Fintype V] [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (v₀ : V) (w₁ w₂ : ScheduleOrder V C) :
    SameSinkPoolInsertMove P v₀ w₁ w₂ =
      (IsFeasibleOrder P w₂ ∧ ∃ v c k, (v ≠ v₀ ∨ c = w₁.pool v₀) ∧
        IsInsertMove P w₁ v c k ∧ w₂ = insertTask w₁ v c k) := by
  rw [SameSinkPoolInsertMove]

@[simp, grind =] theorem sameSinkPoolInsertMove_iff [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {v₀ : V} {w₁ w₂ : ScheduleOrder V C} :
    SameSinkPoolInsertMove P v₀ w₁ w₂ ↔
      IsFeasibleOrder P w₂ ∧ ∃ v c k, (v ≠ v₀ ∨ c = w₁.pool v₀) ∧
        IsInsertMove P w₁ v c k ∧ w₂ = insertTask w₁ v c k := by
  rw [sameSinkPoolInsertMove_def]

/-- Without cross-pool sink relocation, no `SameSinkPoolInsertMove` chain connects
`sinkCounterexampleOrder₀` to `sinkCounterexampleOrder₁`. -/
theorem sinkCounterexampleOrder₁_not_reachable_without_crossPool_sink :
    ¬ Relation.ReflTransGen (SameSinkPoolInsertMove sinkCounterexampleProblem 1)
      sinkCounterexampleOrder₀ sinkCounterexampleOrder₁ := by
  intro hreach
  have hpool : ∀ w : ScheduleOrder (Fin 2) (Fin 2),
      Relation.ReflTransGen (SameSinkPoolInsertMove sinkCounterexampleProblem 1)
        sinkCounterexampleOrder₀ w → w.pool 1 = 0 := by
    intro w hw
    induction hw with
    | refl => rw [sinkCounterexampleOrder₀]
    | tail _ hstep ih =>
      rcases hstep with ⟨_, v, c, k, hfix, _, rfl⟩
      rw [insertTask_pool]; split_ifs with hv
      · subst hv; rcases hfix with hne | rfl
        · exact (hne rfl).elim
        · exact ih
      · exact ih
  have hp := hpool sinkCounterexampleOrder₁ hreach
  rw [sinkCounterexampleOrder₁] at hp; norm_num at hp

/-- Cross-pool sink relocation `insertAtPoolEnd sinkCounterexampleOrder₀ 1 1` reaches
`sinkCounterexampleOrder₁` in a single generalized insertion move (`insertNeighborhood`). -/
theorem sinkCounterexampleOrder₁_mem_insertNeighborhood :
    sinkCounterexampleOrder₁ ∈
      insertNeighborhood sinkCounterexampleProblem sinkCounterexampleOrder₀ := by
  have heq : insertAtPoolEnd sinkCounterexampleOrder₀ 1 1 = sinkCounterexampleOrder₁ := by
    have hcnt : poolCount sinkCounterexampleOrder₀ 1 = 0 := by
      have hemp : (Finset.univ.filter fun v : Fin 2 ↦ sinkCounterexampleOrder₀.pool v = 1) =
          ∅ := by ext v; simp [sinkCounterexampleOrder₀]
      rw [poolCount_def, hemp]; rfl
    ext u
    · rw [insertAtPoolEnd_pool, sinkCounterexampleOrder₀, sinkCounterexampleOrder₁]
      fin_cases u <;> simp
    · rw [insertAtPoolEnd_def, insertTask_def, hcnt, sinkCounterexampleOrder₀,
        sinkCounterexampleOrder₁]
      fin_cases u <;> simp
  rw [← heq]
  exact insertAtPoolEnd_mem_insertNeighborhood sinkCounterexampleOrder₀_isFeasibleOrder
    sinkCounterexampleProblem_isSink_one
    (by rw [isActionCompatible_iff, sinkCounterexampleProblem]
        exact ⟨fun _ ↦ by norm_num, by norm_num⟩)

/-- Idle-delayed feasible schedule on `tieBreakCounterexampleProblem` starting both tasks at time
`10`. -/
def idleCounterexampleSchedule : Schedule (Fin 2) Unit := ⟨fun _ ↦ 10, fun _ ↦ ()⟩

/-- `idleCounterexampleSchedule` is a feasible schedule of `tieBreakCounterexampleProblem`. -/
theorem isFeasibleSchedule_idleCounterexampleSchedule :
    IsFeasibleSchedule tieBreakCounterexampleProblem idleCounterexampleSchedule := by
  rw [idleCounterexampleSchedule]
  exact tieBreakCounterexample_isFeasible_of_start _ fun _ ↦ by norm_num

/-- Counterexample to Step 2 (`S_SGS(T(x)) = x`) in Theorem 2: on
`idleCounterexampleSchedule`, `sgsSchedule` strips the idle delay. -/
theorem sgsSchedule_extractOrder_idleCounterexampleSchedule_ne :
    sgsSchedule tieBreakCounterexampleProblem (extractOrder idleCounterexampleSchedule) ≠
      idleCounterexampleSchedule := by
  rw [sgsSchedule_tieBreakCounterexample_eq_zero
    (isFeasibleOrder_extractOrder tieBreakCounterexampleProblem_isWellFormed
      isFeasibleSchedule_idleCounterexampleSchedule)]
  intro heq; have hs := congrFun (congrArg Schedule.start heq) 0
  rw [tieBreakCounterexampleZeroSchedule, idleCounterexampleSchedule] at hs; norm_num at hs

end DiscrepancyLocalSearch

section DiscrepancyAlgorithm3

/-- Well-formed 2-task, 2-pool instance witnessing the multi-pool masking stall in literal
Algorithm 3 (`\label{alg:S_d}`, lines 1229–1236). -/
def alg3CounterexampleProblem : Problem (Fin 2) (Fin 2) 1 :=
  ⟨⊥, fun _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1⟩

/-- `alg3CounterexampleProblem` is well-formed. -/
theorem alg3CounterexampleProblem_isWellFormed : alg3CounterexampleProblem.IsWellFormed := by
  rw [alg3CounterexampleProblem]
  exact constProblem_isWellFormed _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Valid extended action sequence `[.task 0 0, .task 1 0]` assigning both tasks to pool `0`. -/
def alg3CounterexampleSeq : List (ExtendedAction (Fin 2) (Fin 2)) := [.task 0 0, .task 1 0]

/-- `alg3CounterexampleSeq` satisfies `IsExtendedActionSeq alg3CounterexampleProblem`. -/
theorem alg3CounterexampleSeq_isExtendedActionSeq :
    IsExtendedActionSeq alg3CounterexampleProblem alg3CounterexampleSeq := by
  rw [isExtendedActionSeq_iff, alg3CounterexampleSeq]
  refine ⟨fun v c ha ↦ ?_, by decide, by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨fun _ ↦ by simp [alg3CounterexampleProblem], by simp [alg3CounterexampleProblem]⟩

/-- Partial schedule after dispatching `.task 0 0` from `initPartialSchedule defaultPool`. -/
def alg3CounterexampleMidState (defaultPool : Fin 2) : PartialSchedule (Fin 2) (Fin 2) :=
  dispatchStep (initPartialSchedule (V := Fin 2) defaultPool) 0 0

private lemma alg3Counterexample_init_eligible_zero (c₀ : Fin 2) :
    IsDispatchEligible alg3CounterexampleProblem (initPartialSchedule (V := Fin 2) c₀) 0 0 := by
  rw [isDispatchEligible_iff]
  refine ⟨by simp, fun u hadj ↦ ?_, fun l ↦ ?_, by simp [alg3CounterexampleProblem]⟩
  · rw [alg3CounterexampleProblem] at hadj; exact ((Digraph.bot_adj u 0).mp hadj).elim
  · have hemp : partialActiveTasks alg3CounterexampleProblem (initPartialSchedule (V := Fin 2) c₀)
        (initPartialSchedule (V := Fin 2) c₀).tCur 0 = ∅ := by
      ext u; simp [mem_partialActiveTasks]
    rw [hemp, Finset.sum_empty, add_zero, alg3CounterexampleProblem]

private lemma alg3Counterexample_mid_not_eligible_one_zero (c₀ : Fin 2) :
    ¬ IsDispatchEligible alg3CounterexampleProblem (alg3CounterexampleMidState c₀) 1 0 := by
  intro hel; rw [isDispatchEligible_iff] at hel
  have h0_mem : (0 : Fin 2) ∈ partialActiveTasks alg3CounterexampleProblem
      (alg3CounterexampleMidState c₀) (alg3CounterexampleMidState c₀).tCur 0 := by
    rw [mem_partialActiveTasks, alg3CounterexampleMidState, dispatchStep_done, dispatchStep_tCur,
      dispatchStep_pool, dispatchStep_start, initPartialSchedule_tCur, Problem.actualTime_def,
      alg3CounterexampleProblem]
    simp
  have hcap := hel.2.2.1 0
  have hle := Finset.single_le_sum
    (fun u _ ↦ alg3CounterexampleProblem_isWellFormed.demand_nonneg u 0) h0_mem
  rw [alg3CounterexampleProblem] at hcap hle
  norm_num at hcap hle
  exact hle.ne_empty hcap

private lemma alg3Counterexample_mid_eligible_one_one (c₀ : Fin 2) :
    IsDispatchEligible alg3CounterexampleProblem (alg3CounterexampleMidState c₀) 1 1 := by
  rw [isDispatchEligible_iff]
  refine ⟨by simp [alg3CounterexampleMidState, dispatchStep_done], fun u hadj ↦ ?_, fun l ↦ ?_,
    by simp [alg3CounterexampleProblem]⟩
  · rw [alg3CounterexampleProblem] at hadj; exact ((Digraph.bot_adj u 1).mp hadj).elim
  · have hemp : partialActiveTasks alg3CounterexampleProblem (alg3CounterexampleMidState c₀)
        (alg3CounterexampleMidState c₀).tCur 1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
      rw [mem_partialActiveTasks, alg3CounterexampleMidState, dispatchStep_done,
        dispatchStep_pool] at hu
      rcases Finset.mem_insert.mp hu.1 with rfl | hu0
      · simp at hu
      · simp at hu0
    rw [hemp, Finset.sum_empty, add_zero, alg3CounterexampleProblem]

private lemma alg3Counterexample_mid_hasRunningTask (c₀ : Fin 2) :
    HasRunningTask alg3CounterexampleProblem (alg3CounterexampleMidState c₀) := by
  rw [hasRunningTask_iff]
  refine ⟨0, by simp [alg3CounterexampleMidState, dispatchStep_done], ?_, ?_⟩ <;>
    simp [alg3CounterexampleMidState, Problem.actualTime_def, alg3CounterexampleProblem]

/-- Counterexample to literal Algorithm 3 (`\label{alg:S_d}`, lines 1229–1236): after
dispatching `.task 0 0`, (1) task `1` is eligible on idle pool `1` so not all actions in
`𝒜` are masked (`¬ ∀ v c, ¬ IsDispatchEligible`), yet (2) every remaining action in
`rem = [.task 1 0]` is masked (`eraseFirstPred ... [.task 1 0] = none`), stalling the literal
algorithm; whereas (3) `skipExtendedStep` advances time and `skipExtendedGenMap` outputs a
feasible schedule. -/
theorem alg3Counterexample_literal_stall_and_repaired_feasible (c₀ : Fin 2) :
    skipExtendedStep alg3CounterexampleProblem
        (initPartialSchedule c₀, alg3CounterexampleSeq) =
      (alg3CounterexampleMidState c₀, [.task 1 0]) ∧
    (∃ v c, IsDispatchEligible alg3CounterexampleProblem (alg3CounterexampleMidState c₀) v c) ∧
    eraseFirstPred
      (fun a ↦ @decide
        (IsExtendedActionEligible alg3CounterexampleProblem (alg3CounterexampleMidState c₀) a)
        (Classical.propDecidable _))
      [.task 1 0] = none ∧
    skipExtendedStep alg3CounterexampleProblem (alg3CounterexampleMidState c₀, [.task 1 0]) =
      (advanceStep alg3CounterexampleProblem (alg3CounterexampleMidState c₀), [.task 1 0]) ∧
    IsFeasibleSchedule alg3CounterexampleProblem
      (skipExtendedGenMap alg3CounterexampleProblem alg3CounterexampleSeq) := by
  have hstep0 : skipExtendedStep alg3CounterexampleProblem
      (initPartialSchedule c₀, alg3CounterexampleSeq) =
      (alg3CounterexampleMidState c₀, [.task 1 0]) := by
    have hne0 : (initPartialSchedule (V := Fin 2) c₀).done ≠ Finset.univ := by
      rw [initPartialSchedule_done]
      exact (Finset.Nonempty.ne_empty ⟨(0 : Fin 2), Finset.mem_univ 0⟩).symm
    have helig0 : ∃ v c, IsDispatchEligible alg3CounterexampleProblem
        (initPartialSchedule (V := Fin 2) c₀) v c :=
      ⟨0, 0, alg3Counterexample_init_eligible_zero c₀⟩
    have hdec0 : @decide (IsExtendedActionEligible alg3CounterexampleProblem
        (initPartialSchedule (V := Fin 2) c₀) (.task 0 0)) (Classical.propDecidable _) =
      true := by
      classical
      exact decide_eq_true
        (isExtendedActionEligible_task.mpr (alg3Counterexample_init_eligible_zero c₀))
    rw [skipExtendedStep_def, ite_eq_right hne0]
    rw [ite_eq_left (@decide_eq_true _ (Classical.propDecidable _) helig0)]
    rw [alg3CounterexampleSeq, eraseFirstPred_cons, ite_eq_left hdec0]
    simp [applyExtendedAction_task, alg3CounterexampleMidState]
  have hmid_ne : (alg3CounterexampleMidState c₀).done ≠ Finset.univ := by
    intro h
    have h1 : (1 : Fin 2) ∈ (alg3CounterexampleMidState c₀).done := h ▸ Finset.mem_univ 1
    simp [alg3CounterexampleMidState, dispatchStep_done] at h1
  have hmid_ex : ∃ v c, IsDispatchEligible alg3CounterexampleProblem
      (alg3CounterexampleMidState c₀) v c :=
    ⟨1, 1, alg3Counterexample_mid_eligible_one_one c₀⟩
  have hmid_erase : eraseFirstPred
      (fun a ↦ @decide
        (IsExtendedActionEligible alg3CounterexampleProblem (alg3CounterexampleMidState c₀) a)
        (Classical.propDecidable _))
      [.task 1 0] = none := by
    rw [eraseFirstPred_eq_none_iff]
    intro a ha
    rcases List.mem_singleton.mp ha with rfl
    classical
    exact decide_eq_false fun h ↦
      alg3Counterexample_mid_not_eligible_one_zero c₀ (isExtendedActionEligible_task.mp h)
  have hstep1 : skipExtendedStep alg3CounterexampleProblem
      (alg3CounterexampleMidState c₀, [.task 1 0]) =
      (advanceStep alg3CounterexampleProblem (alg3CounterexampleMidState c₀), [.task 1 0]) := by
    rw [skipExtendedStep_def, ite_eq_right hmid_ne]
    rw [ite_eq_left (@decide_eq_true _ (Classical.propDecidable _) hmid_ex)]
    rw [hmid_erase]
    rw [ite_eq_left (@decide_eq_true _ (Classical.propDecidable _)
      (alg3Counterexample_mid_hasRunningTask c₀))]
  exact ⟨hstep0, hmid_ex, hmid_erase, hstep1,
    isFeasibleSchedule_skipExtendedGenMap alg3CounterexampleProblem_isWellFormed
      alg3CounterexampleSeq_isExtendedActionSeq⟩

end DiscrepancyAlgorithm3

end Papers.arxiv_2603_23249
