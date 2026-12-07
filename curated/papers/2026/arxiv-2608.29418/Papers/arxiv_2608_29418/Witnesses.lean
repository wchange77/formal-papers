module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Scheduling to Maximize Weighted Throughput with an Active-Time Budget", arXiv:2608.29418,
   https://arxiv.org/abs/2608.29418. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29418.IOCHardness
public import Papers.arxiv_2608_29418.LaminarFPT
public import Papers.arxiv_2608_29418.UnboundedApprox
public import Papers.arxiv_2608_29418.UnboundedHardness
import Mathlib.Tactic.FinCases

/-!
# Concrete Non-Degenerate Witnesses Across All Problem Classes

Provides unconditional, non-degenerate ground witnesses certifying joint satisfiability of the
hypotheses and decision languages across all sections of `arXiv:2608.29418`:

* Section 2 (unbounded & general active-time scheduling + `DagMaxDiCut`): `witnessUnboundedOpt`,
  `witnessDag`.
* Section 3 (proper intervals): `witnessProperDecision` with 3 overlapping non-nested jobs,
  `m = 2`, `K = 4`.
* Section 4 (laminar intervals): `witnessLaminarDecision` with 1 outer window containing 2
  disjoint inner windows, `m = 2`, `K = 4`.
* Appendix A (Balanced SAT & `P | ioc, p_j = 1 | C_max`): `witnessBalancedSAT` (the paper's own
  running example from `main.tex:808` with `n = 4`, `k = 3`, `m = 10`, `τ = 12`) and its reduced
  IOC instance `balancedSATToIOC witnessBalancedSAT`.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset Cslib.Logic.PL

/-! ### Section 2 witnesses: unbounded active-time scheduling and `DagMaxDiCut` -/

/-- Non-degenerate unbounded active-time instance with 3 overlapping jobs and budget `K = 4`. -/
def witnessUnboundedOpt : UnboundedOptInstance :=
  ⟨[⟨0, 3, 2, 10⟩, ⟨1, 4, 2, 15⟩, ⟨2, 5, 3, 20⟩], 4⟩

/-- Every job in `witnessUnboundedOpt` has positive processing time. -/
theorem witnessUnboundedOpt_pos :
    ∀ j ∈ witnessUnboundedOpt.jobs, 0 < j.processingTime := by
  intro j hj
  simp only [witnessUnboundedOpt, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl <;> decide

/-- Exact optimal unbounded throughput of `witnessUnboundedOpt` is `45`, achieved by `{1, 2, 3, 4}`,
and `unboundedApproxAlg` returns a feasible solution satisfying Theorem 2's ratio. -/
theorem witnessUnboundedOpt_spec :
    unboundedOptThroughput witnessUnboundedOpt.jobs witnessUnboundedOpt.budget = 45 ∧
    (unboundedApproxAlg witnessUnboundedOpt).toFinset.card ≤ witnessUnboundedOpt.budget ∧
    ((1 - Real.exp (-1 / 8 : ℝ)) / ((Nat.clog 2 witnessUnboundedOpt.budget : ℝ) + 1)) * 45 ≤
      (unboundedThroughput witnessUnboundedOpt.jobs
        (unboundedApproxAlg witnessUnboundedOpt).toFinset : ℝ) := by
  have hopt : unboundedOptThroughput witnessUnboundedOpt.jobs witnessUnboundedOpt.budget = 45 := by
    apply le_antisymm
    · obtain ⟨A, _, hEq⟩ :=
        exists_unbounded_optimal witnessUnboundedOpt.jobs witnessUnboundedOpt.budget
      rw [← hEq, unboundedThroughput_eq_sum]
      calc ∑ i ∈ unboundedCompleted witnessUnboundedOpt.jobs A,
              (witnessUnboundedOpt.jobs[i]).weight
          ≤ ∑ i : Fin witnessUnboundedOpt.jobs.length, (witnessUnboundedOpt.jobs[i]).weight :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = 45 := by
            simp only [witnessUnboundedOpt, List.length_cons, List.length_nil, Nat.reduceAdd]
            rfl
    · let A : Finset ℤ := {1, 2, 3, 4}
      have hA : A.card ≤ witnessUnboundedOpt.budget := by decide
      have hall : unboundedCompleted witnessUnboundedOpt.jobs A = Finset.univ := by
        ext i
        simp only [mem_unboundedCompleted, Finset.mem_univ, iff_true]
        fin_cases i
        · have hsub : ({1, 2} : Finset ℤ) ⊆ A ∩ (witnessUnboundedOpt.jobs[0]).window := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            refine Finset.mem_inter.mpr ⟨by rcases ht with rfl | rfl <;> decide, ?_⟩
            rw [Job.mem_window]; rcases ht with rfl | rfl <;> decide
          exact le_trans (by decide) (Finset.card_le_card hsub)
        · have hsub : ({1, 2} : Finset ℤ) ⊆ A ∩ (witnessUnboundedOpt.jobs[1]).window := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            refine Finset.mem_inter.mpr ⟨by rcases ht with rfl | rfl <;> decide, ?_⟩
            rw [Job.mem_window]; rcases ht with rfl | rfl <;> decide
          exact le_trans (by decide) (Finset.card_le_card hsub)
        · have hsub : ({2, 3, 4} : Finset ℤ) ⊆ A ∩ (witnessUnboundedOpt.jobs[2]).window := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            refine Finset.mem_inter.mpr ⟨by rcases ht with rfl | rfl | rfl <;> decide, ?_⟩
            rw [Job.mem_window]; rcases ht with rfl | rfl | rfl <;> decide
          exact le_trans (by decide) (Finset.card_le_card hsub)
      have hthr : unboundedThroughput witnessUnboundedOpt.jobs A = 45 := by
        rw [unboundedThroughput_eq_sum, hall]
        simp only [witnessUnboundedOpt, List.length_cons, List.length_nil, Nat.reduceAdd]
        rfl
      exact hthr ▸ unboundedThroughput_le_opt hA
  refine ⟨hopt, unboundedApproxAlg_feasible witnessUnboundedOpt, ?_⟩
  have happrox := unboundedApproxAlg_approx witnessUnboundedOpt witnessUnboundedOpt_pos
  rw [hopt] at happrox
  simpa using happrox

/-- Concrete YES witness for `UnboundedActiveTimeDecision` and `ActiveTimeDecision`. -/
theorem witnessUnbounded_and_bounded_mem :
    (⟨witnessUnboundedOpt.jobs, 4, 45⟩ : UnboundedDecisionInstance) ∈ UnboundedActiveTimeDecision ∧
    (⟨⟨witnessUnboundedOpt.jobs, 4, 3⟩, 45⟩ : DecisionInstance) ∈ ActiveTimeDecision := by
  have hopt := witnessUnboundedOpt_spec.1
  rw [mem_unboundedActiveTimeDecision_iff, mem_activeTimeDecision_iff]
  constructor
  · exact le_of_eq hopt.symm
  · have heq := unboundedOptThroughput_eq_optThroughput_of_le
      (jobs := witnessUnboundedOpt.jobs) (budget := 4) (capacity := 3) (by decide)
    exact le_of_eq (heq.symm.trans hopt).symm

/-- Non-degenerate simple topological DAG witness on 3 vertices with 3 forward arcs
and target `2`. -/
def witnessDag : DagMaxDiCutInstance :=
  ⟨3, [(0, 1), (0, 2), (1, 2)], 2⟩

/-- `witnessDag` is a non-degenerate YES instance of `DagMaxDiCut`. -/
theorem witnessDag_mem : witnessDag ∈ DagMaxDiCut := by
  rw [mem_DagMaxDiCut_iff, isSimpleTopoDAG_iff]
  refine ⟨⟨by decide, fun e he ↦ ?_⟩, ?_⟩
  · simp only [witnessDag, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  · calc witnessDag.target = dagCutSize witnessDag.arcs {0} := by rw [dagCutSize_eq]; decide
      _ ≤ maxDagCut witnessDag.numVertices witnessDag.arcs :=
          dagCutSize_le_maxDagCut (by decide)

/-! ### Section 3 witness: proper intervals with `m = 2`, `K = 4` -/

/-- Non-degenerate proper-interval instance with 3 overlapping non-nested jobs
(`m = 2`, `K = 4`). -/
def witnessProperDecision : DecisionInstance :=
  ⟨⟨[⟨0, 2, 2, 10⟩, ⟨1, 3, 2, 12⟩, ⟨2, 4, 2, 15⟩], 4, 2⟩, 37⟩

/-- `witnessProperDecision` is a non-degenerate YES instance of `ProperActiveTimeDecision`. -/
theorem witnessProperDecision_mem : witnessProperDecision ∈ ProperActiveTimeDecision := by
  rw [mem_properActiveTimeDecision_iff]
  have hprop : IsProperFamily witnessProperDecision.inst.jobs := by
    rw [isProperFamily_iff]
    intro i j hss
    have hcard : ∀ k : Fin witnessProperDecision.inst.jobs.length,
        (witnessProperDecision.inst.jobs[k]).window.card = 3 := by
      intro k; rw [Job.card_window_nat]; fin_cases k <;> decide
    have hlt := Finset.card_lt_card hss
    rw [hcard i, hcard j] at hlt; omega
  have hvalid : ∀ j ∈ witnessProperDecision.inst.jobs,
      j.release ≤ j.deadline ∧ 0 < j.processingTime := by
    intro j hj
    simp only [witnessProperDecision, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> decide
  refine ⟨hprop, hvalid, ?_⟩
  let i0 : Fin witnessProperDecision.inst.jobs.length := ⟨0, by decide⟩
  let i1 : Fin witnessProperDecision.inst.jobs.length := ⟨1, by decide⟩
  let i2 : Fin witnessProperDecision.inst.jobs.length := ⟨2, by decide⟩
  let S : Schedule witnessProperDecision.inst.jobs.length :=
    ⟨fun i ↦ match i.val with | 0 => {0, 1} | 1 => {1, 2} | _ => {2, 3}⟩
  have hfeas : S.IsFeasible witnessProperDecision.inst.jobs 4 2 :=
    { in_window := fun i ↦ by
        intro t ht
        rw [Job.mem_window]
        fin_cases i <;>
        · simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> decide
      card_slotJobs_le := fun t ↦ by
        rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨
            (t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 2 ∧ t ≠ 3)) with rfl | rfl | rfl | rfl | ho
        · refine (Finset.card_le_card (t := {i0}) fun i hi ↦ ?_).trans (by simp)
          rw [Schedule.mem_slotJobs] at hi
          fin_cases i <;> simp [S, i0] at hi ⊢
        · refine (Finset.card_le_card (t := {i0, i1}) fun i hi ↦ ?_).trans
            ((Finset.card_insert_le _ _).trans (by simp))
          rw [Schedule.mem_slotJobs] at hi
          fin_cases i <;> simp [S, i0, i1] at hi ⊢
        · refine (Finset.card_le_card (t := {i1, i2}) fun i hi ↦ ?_).trans
            ((Finset.card_insert_le _ _).trans (by simp))
          rw [Schedule.mem_slotJobs] at hi
          fin_cases i <;> simp [S, i1, i2] at hi ⊢
        · refine (Finset.card_le_card (t := {i2}) fun i hi ↦ ?_).trans (by simp)
          rw [Schedule.mem_slotJobs] at hi
          fin_cases i <;> simp [S, i2] at hi ⊢
        · have hemp : S.slotJobs t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
            rw [Schedule.mem_slotJobs] at hi
            fin_cases i <;> simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi <;> omega
          rw [hemp]; simp
      card_activeSlots_le := by
        have hsub : S.activeSlots ⊆ ({0, 1, 2, 3} : Finset ℤ) := by
          intro t ht
          obtain ⟨i, hi⟩ := Schedule.mem_activeSlots.mp ht
          rw [Schedule.mem_slotJobs] at hi
          fin_cases i <;> simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi ⊢ <;> omega
        exact (Finset.card_le_card hsub).trans (by decide) }
  have hall : S.completed witnessProperDecision.inst.jobs = Finset.univ := by
    ext i
    simp only [Schedule.mem_completed, Finset.mem_univ, iff_true]
    fin_cases i <;> simp [S, witnessProperDecision]
  have hthr : S.throughput witnessProperDecision.inst.jobs = 37 := by
    rw [Schedule.throughput_eq_sum, hall]
    simp only [witnessProperDecision, List.length_cons, List.length_nil, Nat.reduceAdd]
    rfl
  exact le_trans (le_of_eq hthr.symm) (S.throughput_le_optThroughput hfeas)

/-! ### Section 4 witness: laminar intervals with `m = 2`, `K = 4` -/

/-- Non-degenerate laminar-interval instance with 1 outer window `[0, 5]` strictly containing 2
disjoint inner windows `[0, 2]` and `[3, 5]` (`m = 2`, `K = 4`). -/
def witnessLaminarDecision : DecisionInstance :=
  ⟨⟨[⟨0, 5, 2, 10⟩, ⟨0, 2, 2, 14⟩, ⟨3, 5, 2, 16⟩], 4, 2⟩, 40⟩

/-- `witnessLaminarDecision` is a non-degenerate YES instance of `LaminarActiveTimeDecision`. -/
theorem witnessLaminarDecision_mem : witnessLaminarDecision ∈ LaminarActiveTimeDecision := by
  rw [mem_laminarActiveTimeDecision_iff]
  have hlam : IsLaminarFamily witnessLaminarDecision.inst.jobs := by
    rw [isLaminarFamily_iff]
    intro i j
    rw [Finset.nestedOrDisjoint_def]
    fin_cases i <;> fin_cases j
    · exact Or.inl Subset.rfl
    · exact Or.inr (Or.inl fun t ht ↦ by
        rw [Job.mem_window] at ht ⊢; change 0 ≤ t ∧ t ≤ 2 at ht; change 0 ≤ t ∧ t ≤ 5; omega)
    · exact Or.inr (Or.inl fun t ht ↦ by
        rw [Job.mem_window] at ht ⊢; change 3 ≤ t ∧ t ≤ 5 at ht; change 0 ≤ t ∧ t ≤ 5; omega)
    · exact Or.inl fun t ht ↦ by
        rw [Job.mem_window] at ht ⊢; change 0 ≤ t ∧ t ≤ 2 at ht; change 0 ≤ t ∧ t ≤ 5; omega
    · exact Or.inl Subset.rfl
    · exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun t h1 h2 ↦ by
        rw [Job.mem_window] at h1 h2
        change 0 ≤ t ∧ t ≤ 2 at h1; change 3 ≤ t ∧ t ≤ 5 at h2; omega))
    · exact Or.inl fun t ht ↦ by
        rw [Job.mem_window] at ht ⊢; change 3 ≤ t ∧ t ≤ 5 at ht; change 0 ≤ t ∧ t ≤ 5; omega
    · exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun t h1 h2 ↦ by
        rw [Job.mem_window] at h1 h2
        change 3 ≤ t ∧ t ≤ 5 at h1; change 0 ≤ t ∧ t ≤ 2 at h2; omega))
    · exact Or.inl Subset.rfl
  have hvalid : ∀ j ∈ witnessLaminarDecision.inst.jobs,
      j.release ≤ j.deadline ∧ 0 < j.processingTime := by
    intro j hj
    simp only [witnessLaminarDecision, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> decide
  refine ⟨hlam, hvalid, ?_⟩
  let i0 : Fin witnessLaminarDecision.inst.jobs.length := ⟨0, by decide⟩
  let i1 : Fin witnessLaminarDecision.inst.jobs.length := ⟨1, by decide⟩
  let i2 : Fin witnessLaminarDecision.inst.jobs.length := ⟨2, by decide⟩
  let S : Schedule witnessLaminarDecision.inst.jobs.length :=
    ⟨fun i ↦ match i.val with | 0 => {0, 3} | 1 => {0, 1} | _ => {3, 4}⟩
  have hfeas : S.IsFeasible witnessLaminarDecision.inst.jobs 4 2 :=
    { in_window := fun i ↦ by
        intro t ht
        rw [Job.mem_window]
        fin_cases i <;>
        · simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl <;> decide
      card_slotJobs_le := fun t ↦ by
        rcases (by omega : t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 4 ∨
            (t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 3 ∧ t ≠ 4)) with rfl | rfl | rfl | rfl | ho
        · refine (Finset.card_le_card (t := {i0, i1}) fun i hi ↦ ?_).trans
            ((Finset.card_insert_le _ _).trans (by simp))
          rw [Schedule.mem_slotJobs] at hi
          fin_cases i <;> simp [S, i0, i1] at hi ⊢
        · refine (Finset.card_le_card (t := {i1}) fun i hi ↦ ?_).trans (by simp)
          rw [Schedule.mem_slotJobs] at hi
          fin_cases i <;> simp [S, i1] at hi ⊢
        · refine (Finset.card_le_card (t := {i0, i2}) fun i hi ↦ ?_).trans
            ((Finset.card_insert_le _ _).trans (by simp))
          rw [Schedule.mem_slotJobs] at hi
          fin_cases i <;> simp [S, i0, i2] at hi ⊢
        · refine (Finset.card_le_card (t := {i2}) fun i hi ↦ ?_).trans (by simp)
          rw [Schedule.mem_slotJobs] at hi
          fin_cases i <;> simp [S, i2] at hi ⊢
        · have hemp : S.slotJobs t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
            rw [Schedule.mem_slotJobs] at hi
            fin_cases i <;> simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi <;> omega
          rw [hemp]; simp
      card_activeSlots_le := by
        have hsub : S.activeSlots ⊆ ({0, 1, 3, 4} : Finset ℤ) := by
          intro t ht
          obtain ⟨i, hi⟩ := Schedule.mem_activeSlots.mp ht
          rw [Schedule.mem_slotJobs] at hi
          fin_cases i <;> simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi ⊢ <;> omega
        exact (Finset.card_le_card hsub).trans (by decide) }
  have hall : S.completed witnessLaminarDecision.inst.jobs = Finset.univ := by
    ext i
    simp only [Schedule.mem_completed, Finset.mem_univ, iff_true]
    fin_cases i <;> simp [S, witnessLaminarDecision]
  have hthr : S.throughput witnessLaminarDecision.inst.jobs = 40 := by
    rw [Schedule.throughput_eq_sum, hall]
    simp only [witnessLaminarDecision, List.length_cons, List.length_nil, Nat.reduceAdd]
    rfl
  exact le_trans (le_of_eq hthr.symm) (S.throughput_le_optThroughput hfeas)

/-! ### Appendix A witness: paper's running Balanced SAT example (`main.tex:808`) and IOC -/

/-- The paper's running Balanced SAT example (`main.tex:808`):
`F(x_0, x_1, x_2, x_3) = (¬x_0 ∨ ¬x_1 ∨ x_2) ∧ (¬x_2 ∨ x_3) ∧ (x_0 ∨ x_2)`. -/
def witnessBalancedSAT : BalancedSATInstance :=
  ⟨4, [[(0, false), (1, false), (2, true)], [(2, false), (3, true)], [(0, true), (2, true)]]⟩

/-- `witnessBalancedSAT` is a non-degenerate YES instance of `BalancedSAT`, and its Appendix A
reduction `balancedSATToIOC witnessBalancedSAT` is a YES instance of `IOCDecision` with
`m = 10` machines and target makespan `τ = 12`. -/
theorem witnessBalancedSAT_and_IOC_mem :
    witnessBalancedSAT ∈ BalancedSAT ∧
    balancedSATToIOC witnessBalancedSAT ∈ IOCDecision ∧
    iocMachines witnessBalancedSAT = 10 ∧
    iocTau witnessBalancedSAT = 12 := by
  have heven : Even witnessBalancedSAT.numVars := ⟨2, rfl⟩
  have hvars : ∀ c ∈ witnessBalancedSAT.clauses, ∀ l ∈ c, l.1 < witnessBalancedSAT.numVars := by
    intro c hc l hl
    simp only [witnessBalancedSAT, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> decide
  have hclLen : ∀ c ∈ witnessBalancedSAT.clauses, c.length ≤ witnessBalancedSAT.numVars := by
    intro c hc
    simp only [witnessBalancedSAT, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  have hmemBS : witnessBalancedSAT ∈ BalancedSAT := by
    rw [mem_balancedSAT_iff]
    refine ⟨heven, hvars, fun v ↦ decide (2 ≤ v), by decide, by decide⟩
  have hmemIOC : balancedSATToIOC witnessBalancedSAT ∈ IOCDecision :=
    (balancedSATToIOC_mem_iff heven hvars hclLen).mpr hmemBS
  refine ⟨hmemBS, hmemIOC, ?_, ?_⟩
  · rw [iocMachines_eq]; rfl
  · rw [iocTau_eq]; rfl

end Papers.arxiv_2608_29418
