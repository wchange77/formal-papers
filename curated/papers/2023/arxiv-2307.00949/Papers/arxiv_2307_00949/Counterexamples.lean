module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunther Bidlingmaier, "Greedy
   Minimum-Energy Scheduling", arXiv:2307.00949, https://arxiv.org/abs/2307.00949. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00949.Realignment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Counterexample Witnesses for Source Formalization Notes (`arXiv:2307.00949`)

This module provides compiling, standard-Lean-axiom counterexample theorems documenting two
repairable discrepancies in the compiled source preprint (`arXiv:2307.00949`):

1. **Unrestricted `lemma:invariant` at `crit(V) = 1` (`main.tex:573` vs. `main.tex:859, 868`)**:
   On `critOneInstance` (`m = 1`, `d = 1`, one job `[0, 1]` of volume `1`), every critical set
   family `C` has `C_1 = {0, 1}` and `V = [0, 1]` with `crit(V) = 1` and `critProc st V = 1`, yet
   slot `0 ∈ C_1 ∩ V` is idle on processor `1` in both `RealignState.init C` and `realign C`
   (`counterexample_invariant_crit_one`). The repaired `lemma_invariant` restricts to valleys with
   `crit(V) ≥ 2`, matching the proof at `main.tex:859, 868`.
2. **Literal internal-valley-only recursion in `alg:real` (`main.tex:543`) vs. `lemma:phi_prop`
   (`main.tex:588`)**:
   Under `literalFill` / `literalRealign` (recursing only over internal valleys `IsValleyOf` of
   `C_{crit(V)}` as written at `main.tex:543`), on `literalFillInstance` (`m = 3`, `d = 6`, 7 jobs)
   every critical set family `C` has `C_3 = {5, 6}` (zero internal valleys) and `C_2 = {1, 5, 6}`.
   Hence `literalRealign C` performs no realignment on `[0, 4]`, leaving busy interval `B = [1, 1]`
   on processor `2` with `crit(B) = 2 ≥ 2` and `φ̂(B) = 1 ≤ 2 - 1`
   (`counterexample_literal_alg_real_phi_prop`). Recursing over all unclosed child valleys
   `childValleys V` (`fill`, `Realignment.lean`) repairs the algorithm and yields `lemma_phi_prop`.

## Main definitions

- `critOneInstance`: 1-processor, 2-slot, 1-job counterexample for `lemma:invariant` at
  `crit(V) = 1`.
- `literalFill`, `literalRealignDown`, `literalRealign`: faithful formalization of literal
  Algorithm 2 (`main.tex:529–546`) recursing only over internal valleys (`IsValleyOf`).
- `literalFillInstance`: 3-processor, 7-slot, 7-job counterexample for literal `alg:real`
  (`main.tex:543`) versus `lemma:phi_prop` (`main.tex:588`).

## Main results

- `counterexample_invariant_crit_one`: disproof of unrestricted Invariant 2 at `crit(V) = 1`.
- `counterexample_literal_alg_real_phi_prop`: disproof of `lemma:phi_prop` under literal
  internal-valley-only recursion.

## References

* Gunther Bidlingmaier, *Greedy Minimum-Energy Scheduling*, `arXiv:2307.00949`.
-/

public section

namespace Papers.arxiv_2307_00949

/-! ### Counterexample 1: `lemma:invariant` at `crit(V) = 1` (`main.tex:573`) -/

/-- 1-processor, 2-slot (`d = 1`), 1-job (`E_0 = [0, 1]`, `p_0 = 1`) instance demonstrating that
Invariant 2 of Lemma `lemma:invariant` (`main.tex:573`) fails when `crit(V) = 1`. -/
abbrev critOneInstance : Instance (Fin 1) where
  numProcs := 1
  numProcs_pos := by omega
  horizon := 1
  turnOnCost := 1
  turnOnCost_nonneg := by norm_num
  release _ := 0
  deadline _ := 1
  procVol _ := 1
  release_le_deadline _ := by omega
  deadline_le_horizon _ := by omega

private def critOneWitnessSched : Schedule critOneInstance where
  assign _ t := if t = (1 : Fin 2) then some (0 : Fin 1) else none

private theorem critOneWitnessSched_feasible : critOneWitnessSched.IsFeasible := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ t j h
    dsimp [critOneWitnessSched] at h
    split_ifs at h with ht
    subst ht
    rw [Instance.mem_execInterval_iff]
    dsimp [critOneInstance]
    change 0 ≤ (1 : Fin 2).val ∧ (1 : Fin 2).val ≤ 1
    decide
  · intro _ k₁ k₂ _ _ _
    exact Subsingleton.elim k₁ k₂
  · intro j
    have hj : j = (0 : Fin 1) := Subsingleton.elim j 0
    subst hj
    rw [Schedule.volJob_eq_card]
    have hfilt : (Finset.univ.filter fun t : Fin 2 ↦ critOneWitnessSched.runsAt 0 t) = {1} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases t
      · constructor
        · rintro ⟨k, hk⟩; fin_cases k; dsimp [critOneWitnessSched] at hk; cases hk
        · intro h; cases h
      · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨0, rfl⟩⟩
    rw [hfilt, Finset.card_singleton]

/-- `critOneInstance` is feasible (scheduling job `0` at slot `1`). -/
theorem critOneInstance_feasible : Schedule.InstanceFeasible critOneInstance :=
  (Schedule.instanceFeasible_iff critOneInstance).mpr
    ⟨critOneWitnessSched, critOneWitnessSched_feasible⟩

private theorem critOne_pltr_busyCounts :
    busyCount (pltrSchedule critOneInstance).busyPattern (0 : Fin 2) = 0 ∧
    busyCount (pltrSchedule critOneInstance).busyPattern (1 : Fin 2) = 1 := by
  have htf := theorem_feasibility critOneInstance critOneInstance_feasible
  have hsum : busyCount (pltrSchedule critOneInstance).busyPattern (0 : Fin 2) +
      busyCount (pltrSchedule critOneInstance).busyPattern (1 : Fin 2) = 1 := by
    have hvol := htf.1.vol_univ
    rw [htf.1.vol_eq_sum_busyCount, Fin.sum_univ_two] at hvol
    have htot : critOneInstance.totalProcVol = 1 := by
      rw [Instance.totalProcVol_eq_sum]
      simp
    simpa [htot] using hvol
  have h0 : busyCount (pltrSchedule critOneInstance).busyPattern (0 : Fin 2) = 0 := by
    by_contra hne
    have hpos : 1 ≤ busyCount (pltrSchedule critOneInstance).busyPattern (0 : Fin 2) := by omega
    have hle1 : busyCount (pltrSchedule critOneInstance).busyPattern (0 : Fin 2) ≤ 1 :=
      busyCount_le _ _
    have heq1 : busyCount (pltrSchedule critOneInstance).busyPattern (0 : Fin 2) = 1 := by omega
    have h1_zero : busyCount (pltrSchedule critOneInstance).busyPattern (1 : Fin 2) = 0 := by omega
    obtain ⟨b1, htight, _, _, _, hge, hlo0, _, hinfeas⟩ :=
      pltr_engagement_bounds critOneInstance critOneInstance_feasible
        (t0 := (0 : Fin 2)) hpos (fun h ↦ absurd h (by decide))
    apply hinfeas
    refine (Schedule.boundedInstanceFeasible_iff ..).mpr
      ⟨critOneWitnessSched, critOneWitnessSched_feasible, fun t ↦ ?_⟩
    fin_cases t
    · have hbc0 : busyCount critOneWitnessSched.busyPattern (0 : Fin 2) = 0 := by
        rw [busyCount_eq_card]
        have : (Finset.univ.filter fun k : Fin 1 ↦
            critOneWitnessSched.busyPattern k (0 : Fin 2) = true) = ∅ := by
          ext k; fin_cases k; simp [Schedule.busyPattern_eq_isSome, critOneWitnessSched]
        rw [this, Finset.card_empty]
      change b1.lo (0 : Fin 2) ≤ busyCount critOneWitnessSched.busyPattern (0 : Fin 2) ∧
        busyCount critOneWitnessSched.busyPattern (0 : Fin 2) ≤
          Function.update b1.hi (0 : Fin 2)
            (busyCount (pltrSchedule critOneInstance).busyPattern (0 : Fin 2) - 1) (0 : Fin 2)
      rw [hbc0, hlo0, Function.update_self, heq1]
      exact ⟨le_rfl, le_rfl⟩
    · have hbc1 : busyCount critOneWitnessSched.busyPattern (1 : Fin 2) = 1 := by
        rw [busyCount_eq_card]
        have : (Finset.univ.filter fun k : Fin 1 ↦
            critOneWitnessSched.busyPattern k (1 : Fin 2) = true) = Finset.univ := by
          ext k; fin_cases k; simp [Schedule.busyPattern_eq_isSome, critOneWitnessSched]
        rw [this, Finset.card_univ, Fintype.card_fin]
      have hlo1 : b1.lo (1 : Fin 2) = 0 := by
        have h1 := (htight.bounds (1 : Fin 2)).1
        have h2 := htf.2.2 (1 : Fin 2)
        omega
      have hhi1 : 1 ≤ b1.hi (1 : Fin 2) := by
        have := hge (1 : Fin 2) (by decide)
        omega
      change b1.lo (1 : Fin 2) ≤ busyCount critOneWitnessSched.busyPattern (1 : Fin 2) ∧
        busyCount critOneWitnessSched.busyPattern (1 : Fin 2) ≤
          Function.update b1.hi (0 : Fin 2)
            (busyCount (pltrSchedule critOneInstance).busyPattern (0 : Fin 2) - 1) (1 : Fin 2)
      rw [hbc1, hlo1, Function.update_of_ne (by decide)]
      exact ⟨by omega, hhi1⟩
  exact ⟨h0, by omega⟩

/-- **Disproof of unrestricted `lemma:invariant` at `crit(V) = 1` (`main.tex:573`)**: on the
feasible instance `critOneInstance`, for every critical set family `C`, the valley
`V = [0, 1]` has `crit(V) = 1` and `critProc st V = 1` (for both `st = RealignState.init C` and
`st = realign C`), yet slot `0 ∈ C_1 ∩ V` is idle on processor `1`, falsifying Invariant 2 when
the hypothesis `2 ≤ crit(V)` (used at `main.tex:859, 868`) is omitted. -/
theorem counterexample_invariant_crit_one :
    Schedule.InstanceFeasible critOneInstance ∧
    Nonempty (CriticalSetFamily critOneInstance) ∧
    ∀ C : CriticalSetFamily critOneInstance,
      let V := TimeInterval.full critOneInstance.horizon
      let st0 := RealignState.init C
      let stF := realign C
      C.IsValley V ∧ C.critInterval V = 1 ∧
      critProc st0 V = 1 ∧
      (0 : Fin 2) ∈ C.set (C.critInterval V) ∩ V.toFinset ∧
      st0.busy (0 : Fin 1) (0 : Fin 2) = false ∧
      stF.busy (0 : Fin 1) (0 : Fin 2) = false := by
  refine ⟨critOneInstance_feasible,
    exists_critical_set_family critOneInstance critOneInstance_feasible, fun C ↦ ?_⟩
  have htf := theorem_feasibility critOneInstance critOneInstance_feasible
  have ⟨hbc0, hbc1⟩ := critOne_pltr_busyCounts
  have hmax : maxBusyCount (pltrSchedule critOneInstance).busyPattern = 1 := by
    apply le_antisymm (maxBusyCount_le _)
    exact (le_maxBusyCount_iff le_rfl).mpr ⟨(1 : Fin 2), by omega⟩
  have h1_eng : IsEngagement ((pltrSchedule critOneInstance).busyPattern (0 : Fin 1))
      (1 : Fin 2) := by
    refine ⟨(htf.2.1.busy_iff_lt_busyCount (0 : Fin 1) (1 : Fin 2)).mpr (by
      change (0 : ℕ) < busyCount _ 1; omega), fun _ ↦ ?_⟩
    exact Bool.eq_false_iff.mpr fun h ↦ by
      have := (htf.2.1.busy_iff_lt_busyCount (0 : Fin 1) (0 : Fin 2)).mp h
      omega
  have h1_mem : (1 : Fin 2) ∈ C.set 1 := C.engagements_mem (0 : Fin 1) (1 : Fin 2) h1_eng
  have h0_mem : (0 : Fin 2) ∈ C.set 1 := by
    by_contra h0_not
    have hset1 : C.set 1 = {(1 : Fin 2)} := by
      ext t
      fin_cases t
      · simp [h0_not]
      · simp [h1_mem]
    have hfv := C.fv_eq_vol 1
    rw [hset1, htf.1.vol_eq_sum_busyCount, Finset.sum_singleton, hbc1] at hfv
    have hfv0 : critOneInstance.fv {(1 : Fin 2)} = 0 := by
      -- Schedule job `0` at slot `0` instead of slot `1`, so `vol_S({1}) = 0`, hence `fv({1}) = 0`.
      let S0 : Schedule critOneInstance :=
        { assign := fun _ t ↦ if t = (0 : Fin 2) then some (0 : Fin 1) else none }
      have hS0 : S0.IsFeasible := by
        refine ⟨?_, fun _ k₁ k₂ _ _ _ ↦ Subsingleton.elim k₁ k₂, fun j ↦ ?_⟩
        · intro _ t j h
          dsimp [S0] at h
          split_ifs at h with ht
          subst ht; rw [Instance.mem_execInterval_iff]; change 0 ≤ 0 ∧ 0 ≤ 1; omega
        · have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          rw [Schedule.volJob_eq_card]
          have hfilt : (Finset.univ.filter fun t : Fin 2 ↦ S0.runsAt 0 t) = {0} := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            fin_cases t
            · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨0, rfl⟩⟩
            · constructor
              · rintro ⟨k, hk⟩; fin_cases k; dsimp [S0] at hk; cases hk
              · intro h; cases h
          rw [hfilt, Finset.card_singleton]
      have hle := hS0.fv_le_vol {(1 : Fin 2)}
      have hvol0 : S0.vol {(1 : Fin 2)} = 0 := by
        rw [hS0.vol_eq_sum_busyCount, Finset.sum_singleton, busyCount_eq_card]
        have : (Finset.univ.filter fun k : Fin 1 ↦ S0.busyPattern k 1 = true) = ∅ := by
          ext k; fin_cases k; simp [Schedule.busyPattern_eq_isSome, S0]
        rw [this, Finset.card_empty]
      omega
    omega
  have hcrit0 : C.crit (0 : Fin 2) = 1 :=
    le_antisymm (le_trans (C.crit_le_maxBusyCount _) (le_of_eq hmax))
      ((C.mem_set_iff_le_crit le_rfl _).mp h0_mem)
  set V := TimeInterval.full critOneInstance.horizon
  have hcritV : C.critInterval V = 1 := by
    rw [C.critInterval_full htf.2.1, hmax]
  have haug0 : augPattern C (0 : Fin 1) (0 : Fin 2) = false := by
    rw [Bool.eq_false_iff]
    intro h
    rcases (augPattern_eq_true_iff C (0 : Fin 1) (0 : Fin 2)).mp h with h1 | ⟨h2, _⟩
    · have := (htf.2.1.busy_iff_lt_busyCount (0 : Fin 1) (0 : Fin 2)).mp h1; omega
    · omega
  have haug1 : augPattern C (0 : Fin 1) (1 : Fin 2) = true := by
    rw [augPattern_eq_true_iff]
    exact Or.inl ((htf.2.1.busy_iff_lt_busyCount (0 : Fin 1) (1 : Fin 2)).mpr (by
      change (0 : ℕ) < busyCount _ 1; omega))
  have hkV0 : critProc (RealignState.init C) V = 1 := by
    apply le_antisymm (critProc_le_numProcs _ _)
    refine le_critProc_of_eligible ⟨⟨le_rfl, le_rfl⟩, by rw [RealignState.init_curProc], ?_,
      ⟨(1 : Fin 2), (1 : Fin 2), le_rfl⟩, ?_, ?_⟩
    · intro U hU
      rw [RealignState.init_closedOn] at hU
      exact absurd hU (Finset.notMem_empty U)
    · refine ⟨fun t ht ↦ ?_, fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩
      · have ht1 : t = (1 : Fin 2) := by
          rw [TimeInterval.mem_toFinset_iff] at ht
          exact le_antisymm ht.2 ht.1
        rw [ht1, RealignState.init_busy]
        exact haug1
      · change (RealignState.init C).busy (0 : Fin 1) (0 : Fin 2) = false
        rw [RealignState.init_busy]
        exact haug0
    · intro t _; rw [TimeInterval.toFinset_full]; exact Finset.mem_univ t
  have hstF0 : (realign C).busy (0 : Fin 1) (0 : Fin 2) = false := by
    have hnot : ∀ j, ∀ U ∈ (realign C).closedOn j, (0 : Fin 2) ∉ U.toFinset := by
      intro j U hU
      have hprops := (lemma_s_real critOneInstance_feasible C).2.closedOn_props j U hU
      intro hmem
      have hlo0 : U.lo.val ≤ (0 : Fin 2).val := ((TimeInterval.mem_toFinset_iff U).mp hmem).1
      have h0v : (0 : Fin 2).val = 0 := rfl
      omega
    rw [← realPattern_eq_realign_busy, realPattern_eq_augPattern_of_not_closed C hnot]
    exact haug0
  refine ⟨C.isValley_full, hcritV, hkV0, ?_, ?_, hstF0⟩
  · rw [hcritV]
    exact Finset.mem_inter.mpr ⟨h0_mem, by rw [TimeInterval.toFinset_full]; exact Finset.mem_univ _⟩
  · rw [RealignState.init_busy]
    exact haug0

/-! ### Counterexample 2: Literal `alg:real` (`main.tex:543`) vs. `lemma:phi_prop` -/

/-- Literal recursive `fill(k, V)` of Algorithm 2 as written at `main.tex:529–546`, recursing
ONLY over internal valleys `V' ⊆ V` of `C_{crit(V)}` (`C.IsValleyOf (C.critInterval V) V'`),
omitting leading/trailing boundary components of `V \ C_{crit(V)}`. -/
noncomputable def literalFill {J : Type*} [Fintype J] {I : Instance J} (C : CriticalSetFamily I)
    (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs)
    (V : TimeInterval I.horizon) (st : RealignState I) : RealignState I := by
  classical
  exact if h2 : 2 ≤ C.critInterval V then
    let st₁ := fillWhile C k hk1 hkm V st
    let children := ((C.childValleys V).filter fun V' ↦
      C.IsValleyOf (C.critInterval V) V' ∧
      V' ∉ st₁.closedOn k ∧ C.critInterval V' < C.critInterval V).toList
    let rec go : (L : List (TimeInterval I.horizon)) →
        (∀ V' ∈ L, C.critInterval V' < C.critInterval V) → RealignState I → RealignState I
      | [], _, acc => acc
      | V' :: Vs, hlt, acc =>
        let acc' := literalFill C k hk1 hkm V' acc
        go Vs (fun W hW ↦ hlt W (List.mem_cons_of_mem V' hW)) acc'
    termination_by L _ _ => (2 * C.critInterval V, L.length)
    decreasing_by
      · exact Prod.Lex.left _ _ (by have := hlt V' (List.mem_cons_self ..); omega)
      · exact Prod.Lex.right _ (Nat.lt_succ_self _)
    go children (fun V' hV' ↦ by
      have hmem := Finset.mem_toList.mp hV'
      exact (Finset.mem_filter.mp hmem).2.2.2) st₁
  else st
termination_by (2 * C.critInterval V + 1, 0)
decreasing_by
  exact Prod.Lex.left _ _ (by omega)

/-- Outer downward processor loop using `literalFill`. -/
noncomputable def literalRealignDown {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) : (k : ℕ) → k ≤ I.numProcs → RealignState I → RealignState I
  | 0, _, st => st
  | k + 1, hkm, st =>
    let stFilled := literalFill C (k + 1) (Nat.succ_pos k) hkm (TimeInterval.full I.horizon) st
    let stNext := finishProc stFilled
    literalRealignDown C k (by omega) stNext

/-- Final state of literal Algorithm 2 (`main.tex:519–559`). -/
noncomputable def literalRealign {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) : RealignState I :=
  literalRealignDown C I.numProcs le_rfl (RealignState.init C)

/-- 3-processor, 7-slot (`d = 6`), 7-job counterexample for literal internal-valley-only recursion
at `main.tex:543`:
- Jobs `0, 1, 2`: `[6, 6]`, volume `1`
- Jobs `3, 4`: `[5, 5]`, volume `1`
- Job `5`: `[1, 1]`, volume `1`
- Job `6`: `[1, 6]`, volume `5` -/
abbrev literalFillInstance : Instance (Fin 7) where
  numProcs := 3
  numProcs_pos := by omega
  horizon := 6
  turnOnCost := 1
  turnOnCost_nonneg := by norm_num
  release j :=
    match j.val with
    | 0 | 1 | 2 => 6
    | 3 | 4 => 5
    | _ => 1
  deadline j :=
    match j.val with
    | 0 | 1 | 2 => 6
    | 3 | 4 => 5
    | 5 => 1
    | _ => 6
  procVol j := if j.val = 6 then 5 else 1
  release_le_deadline j := by fin_cases j <;> decide
  deadline_le_horizon j := by fin_cases j <;> decide

private def literalFillExec (j : Fin 7) : Finset (Fin 7) :=
  match j.val with
  | 0 | 1 | 2 => {6}
  | 3 | 4 => {5}
  | 5 => {1}
  | _ => {1, 2, 3, 4, 5, 6}

private theorem literalFill_execInterval_eq (j : Fin 7) :
    literalFillInstance.execInterval j = literalFillExec j := by
  ext t
  rw [Instance.mem_execInterval_iff]
  fin_cases j <;> fin_cases t <;> simp [literalFillExec]

private def literalFillWitnessSched : Schedule literalFillInstance where
  assign p t :=
    match p.val, t.val with
    | 0, 1 => some 5
    | 1, 1 => some 6
    | 0, 2 => some 6
    | 0, 3 => some 6
    | 0, 4 => some 6
    | 0, 5 => some 3
    | 1, 5 => some 4
    | 2, 5 => some 6
    | 0, 6 => some 0
    | 1, 6 => some 1
    | 2, 6 => some 2
    | _, _ => none

/-- `literalFillInstance` is feasible. -/
theorem literalFillInstance_feasible : Schedule.InstanceFeasible literalFillInstance := by
  refine (Schedule.instanceFeasible_iff literalFillInstance).mpr
    ⟨literalFillWitnessSched, ?_, ?_, ?_⟩
  · intro p t j h
    rw [Instance.mem_execInterval_iff]
    fin_cases p <;> fin_cases t <;> dsimp [literalFillWitnessSched] at h <;> cases h <;> decide
  · intro t k₁ k₂ j h1 h2
    fin_cases t <;> fin_cases k₁ <;> fin_cases k₂ <;>
      dsimp [literalFillWitnessSched] at h1 h2 <;>
      first | rfl | (cases h1; cases h2) | cases h1
  · intro j
    rw [Schedule.volJob_eq_card]
    fin_cases j <;> decide

private def targetVol (t : Fin 7) : ℕ :=
  match t.val with
  | 0 => 0
  | 1 => 2
  | 2 | 3 | 4 => 1
  | _ => 3

/-- Every feasible schedule of `literalFillInstance` has the exact busy-count profile
`(0, 2, 1, 1, 1, 3, 3)`. -/
private theorem literalFill_busyCount_unique {S : Schedule literalFillInstance}
    (hS : S.IsFeasible) (t : Fin 7) :
    busyCount S.busyPattern t = targetVol t := by
  have hsingle : ∀ (j : Fin 7) (s : Fin 7),
      literalFillInstance.execInterval j = {s} → literalFillInstance.procVol j = 1 →
      S.runsAt j s := by
    intro j s hex hp
    have hvol := hS.complete j
    rw [Schedule.volJob_eq_card, hp] at hvol
    have hsub : (Finset.univ.filter fun u : Fin 7 ↦ S.runsAt j u) ⊆ {s} := by
      intro u hu
      rw [← hex]
      obtain ⟨p, hp'⟩ := (Finset.mem_filter.mp hu).2
      exact hS.in_exec p u j hp'
    have heq : (Finset.univ.filter fun u : Fin 7 ↦ S.runsAt j u) = {s} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hvol, Finset.card_singleton])
    have hmem : s ∈ Finset.univ.filter fun u : Fin 7 ↦ S.runsAt j u := by rw [heq]; simp
    exact (Finset.mem_filter.mp hmem).2
  have hr0 : S.runsAt 0 6 := hsingle 0 6 (literalFill_execInterval_eq 0) rfl
  have hr1 : S.runsAt 1 6 := hsingle 1 6 (literalFill_execInterval_eq 1) rfl
  have hr2 : S.runsAt 2 6 := hsingle 2 6 (literalFill_execInterval_eq 2) rfl
  have hr3 : S.runsAt 3 5 := hsingle 3 5 (literalFill_execInterval_eq 3) rfl
  have hr4 : S.runsAt 4 5 := hsingle 4 5 (literalFill_execInterval_eq 4) rfl
  have hr5 : S.runsAt 5 1 := hsingle 5 1 (literalFill_execInterval_eq 5) rfl
  have hcard_eq : ∀ s : Fin 7, busyCount S.busyPattern s =
      (Finset.univ.filter fun j : Fin 7 ↦ S.runsAt j s).card := by
    intro s
    have hv := hS.vol_eq_sum_busyCount {s}
    rw [Finset.sum_singleton, Schedule.vol_eq_sum] at hv
    rw [← hv]
    trans ∑ j : Fin 7, if S.runsAt j s then 1 else 0
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Schedule.volJob_eq_card]
      by_cases hj : S.runsAt j s
      · rw [ite_eq_left hj]
        have : ({s} : Finset (Fin 7)).filter (fun u ↦ S.runsAt j u) = {s} := by
          ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hj⟩⟩
        rw [this, Finset.card_singleton]
      · rw [ite_eq_right hj]
        have : ({s} : Finset (Fin 7)).filter (fun u ↦ S.runsAt j u) = ∅ := by
          ext u; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and]
          rintro rfl; exact hj
        rw [this, Finset.card_empty]
    · rw [Finset.sum_boole, Nat.cast_id]
  have h6_not_at_6 : ¬ S.runsAt 6 6 := by
    intro hr6
    have hsub : ({0, 1, 2, 6} : Finset (Fin 7)) ⊆
        Finset.univ.filter fun j : Fin 7 ↦ S.runsAt j 6 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      rcases hj with rfl | rfl | rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    have heq6 := hcard_eq 6
    have hle3 : busyCount S.busyPattern (6 : Fin 7) ≤ 3 := busyCount_le _ _
    have h4 : ({0, 1, 2, 6} : Finset (Fin 7)).card = 4 := by decide
    omega
  have hr6_set : (Finset.univ.filter fun u : Fin 7 ↦ S.runsAt 6 u) = {1, 2, 3, 4, 5} := by
    have hvol : (Finset.univ.filter fun u : Fin 7 ↦ S.runsAt 6 u).card = 5 := by
      simpa [Schedule.volJob_eq_card] using hS.complete 6
    have hsub : (Finset.univ.filter fun u : Fin 7 ↦ S.runsAt 6 u) ⊆ {1, 2, 3, 4, 5} := by
      intro u hu
      have hru := (Finset.mem_filter.mp hu).2
      have hne6 : u ≠ 6 := fun h ↦ h6_not_at_6 (h ▸ hru)
      obtain ⟨p, hp⟩ := hru
      have hin := hS.in_exec p u 6 hp
      rw [literalFill_execInterval_eq] at hin
      fin_cases u <;> simp_all [literalFillExec]
    refine Finset.eq_of_subset_of_card_le hsub ?_
    have h5 : ({1, 2, 3, 4, 5} : Finset (Fin 7)).card = 5 := by decide
    omega
  have hruns6 : ∀ u : Fin 7, S.runsAt 6 u ↔ u.val ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := by
    intro u
    have := Finset.ext_iff.mp hr6_set u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    rw [this]
    fin_cases u <;> decide
  have hnot_exec : ∀ (j : Fin 7) (u : Fin 7), u ∉ literalFillExec j → ¬ S.runsAt j u := by
    intro j u hnot hrun
    obtain ⟨p, hp⟩ := hrun
    have hin := hS.in_exec p u j hp
    rw [literalFill_execInterval_eq] at hin
    exact hnot hin
  rw [hcard_eq]
  fin_cases t <;> dsimp
  · have : (Finset.univ.filter fun j : Fin 7 ↦ S.runsAt j 0) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact hnot_exec j 0 (by fin_cases j <;> decide)
    rw [this]; rfl
  · have : (Finset.univ.filter fun j : Fin 7 ↦ S.runsAt j 1) = {5, 6} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases j
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hr5⟩
      · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ (hruns6 1).mpr (by decide)⟩
    rw [this]; decide
  · have : (Finset.univ.filter fun j : Fin 7 ↦ S.runsAt j 2) = {6} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases j
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ (hruns6 2).mpr (by decide)⟩
    rw [this]; decide
  · have : (Finset.univ.filter fun j : Fin 7 ↦ S.runsAt j 3) = {6} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases j
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ (hruns6 3).mpr (by decide)⟩
    rw [this]; decide
  · have : (Finset.univ.filter fun j : Fin 7 ↦ S.runsAt j 4) = {6} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases j
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ (hruns6 4).mpr (by decide)⟩
    rw [this]; decide
  · have : (Finset.univ.filter fun j : Fin 7 ↦ S.runsAt j 5) = {3, 4, 6} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases j
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hr3⟩
      · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ hr4⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ (hruns6 5).mpr (by decide)⟩
    rw [this]; decide
  · have : (Finset.univ.filter fun j : Fin 7 ↦ S.runsAt j 6) = {0, 1, 2} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases j
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hr0⟩
      · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ hr1⟩
      · exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ hr2⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h (hnot_exec _ _ (by decide)), fun h ↦ absurd h (by decide)⟩
      · exact ⟨fun h ↦ absurd h h6_not_at_6, fun h ↦ absurd h (by decide)⟩
    rw [this]; decide

private theorem literalFillWitnessSched_feasible : literalFillWitnessSched.IsFeasible := by
  refine ⟨?_, ?_, ?_⟩
  · intro p t j h
    rw [Instance.mem_execInterval_iff]
    fin_cases p <;> fin_cases t <;> dsimp [literalFillWitnessSched] at h <;> cases h <;> decide
  · intro t k₁ k₂ j h1 h2
    fin_cases t <;> fin_cases k₁ <;> fin_cases k₂ <;>
      dsimp [literalFillWitnessSched] at h1 h2 <;>
      first | rfl | (cases h1; cases h2) | cases h1
  · intro j
    rw [Schedule.volJob_eq_card]
    fin_cases j <;> decide

/-- Helper computing `literalFillInstance.fv Q` explicitly via `literalFillExec`. -/
private theorem literalFill_fv_eq (Q : Finset (Fin 7)) :
    literalFillInstance.fv Q =
      ∑ j : Fin 7, (literalFillInstance.procVol j - (literalFillExec j \ Q).card) := by
  have hS := literalFillWitnessSched_feasible
  rw [Instance.fv_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle := hS.fvJob_le_volJob j Q
  have hge := literalFillInstance.procVol_le_card_sdiff_add_fvJob j Q
  rw [Schedule.volJob_eq_card] at hle
  rw [literalFill_execInterval_eq] at hge
  -- Compute `(Q.filter (runsAt j)).card` and `(literalFillExec j \ Q).card` per job.
  have hcase_single : ∀ (s : Fin 7), literalFillExec j = {s} → literalFillInstance.procVol j = 1 →
      (∀ t : Fin 7, literalFillWitnessSched.runsAt j t ↔ t = s) →
      literalFillInstance.fvJob j Q = 1 - (literalFillExec j \ Q).card := by
    intro s hex hp hrun
    have hfilt : (Q.filter fun t : Fin 7 ↦ literalFillWitnessSched.runsAt j t) =
        if s ∈ Q then {s} else ∅ := by
      ext t; simp only [Finset.mem_filter, hrun]
      by_cases hs : s ∈ Q
      · simp only [ite_eq_left hs, Finset.mem_singleton, and_iff_right_iff_imp]
        rintro rfl; exact hs
      · simp only [ite_eq_right hs, Finset.notMem_empty, iff_false, not_and]
        rintro ht rfl; exact hs ht
    rw [hex, hp] at hge
    rw [hfilt] at hle
    by_cases hs : s ∈ Q
    · rw [ite_eq_left hs, Finset.card_singleton] at hle
      have hsd : ({s} : Finset (Fin 7)) \ Q = ∅ := by
        ext t; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty,
          iff_false, not_and, not_not]
        rintro rfl; exact hs
      rw [hsd, Finset.card_empty] at hge
      rw [hex, hsd, Finset.card_empty]
      omega
    · rw [ite_eq_right hs, Finset.card_empty] at hle
      have hsd : ({s} : Finset (Fin 7)) \ Q = {s} := by
        ext t; simp only [Finset.mem_sdiff, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl; exact hs
      rw [hex, hsd, Finset.card_singleton]
      omega
  fin_cases j <;> dsimp
  · exact hcase_single 6 rfl rfl (fun t ↦ by fin_cases t <;> decide)
  · exact hcase_single 6 rfl rfl (fun t ↦ by fin_cases t <;> decide)
  · exact hcase_single 6 rfl rfl (fun t ↦ by fin_cases t <;> decide)
  · exact hcase_single 5 rfl rfl (fun t ↦ by fin_cases t <;> decide)
  · exact hcase_single 5 rfl rfl (fun t ↦ by fin_cases t <;> decide)
  · exact hcase_single 1 rfl rfl (fun t ↦ by fin_cases t <;> decide)
  · -- Job 6: `E_6 = {1,2,3,4,5,6}`, runs on `{1,2,3,4,5}`, `procVol = 5`.
    have hrun6 : ∀ t : Fin 7, literalFillWitnessSched.runsAt 6 t ↔
        t ∈ ({1, 2, 3, 4, 5} : Finset (Fin 7)) := fun t ↦ by fin_cases t <;> decide
    have hfilt6 : (Q.filter fun t : Fin 7 ↦ literalFillWitnessSched.runsAt 6 t) =
        Q ∩ {1, 2, 3, 4, 5} := by
      ext t; simp [hrun6]
    have hadd5 : (Q ∩ ({1, 2, 3, 4, 5} : Finset (Fin 7))).card +
        (({1, 2, 3, 4, 5} : Finset (Fin 7)) \ Q).card = 5 := by
      have h := Finset.card_sdiff_add_card_inter ({1, 2, 3, 4, 5} : Finset (Fin 7)) Q
      have h5 : ({1, 2, 3, 4, 5} : Finset (Fin 7)).card = 5 := by decide
      rw [Finset.inter_comm] at h
      omega
    change literalFillInstance.fvJob 6 Q ≤
      (Q.filter fun t : Fin 7 ↦ literalFillWitnessSched.runsAt 6 t).card at hle
    change 5 ≤ (literalFillExec 6 \ Q).card + literalFillInstance.fvJob 6 Q at hge
    rw [hfilt6] at hle
    by_cases h6 : (6 : Fin 7) ∈ Q
    · have hsd : literalFillExec 6 \ Q = ({1, 2, 3, 4, 5} : Finset (Fin 7)) \ Q := by
        ext t; fin_cases t <;> simp [literalFillExec, h6]
      rw [hsd] at hge ⊢
      change literalFillInstance.fvJob 6 Q = 5 - (({1, 2, 3, 4, 5} : Finset (Fin 7)) \ Q).card
      have hp6 : literalFillInstance.procVol 6 = 5 := rfl
      omega
    · have hsd : literalFillExec 6 \ Q =
          insert (6 : Fin 7) (({1, 2, 3, 4, 5} : Finset (Fin 7)) \ Q) := by
        ext t; fin_cases t <;> simp [literalFillExec, h6]
      have hnot6 : (6 : Fin 7) ∉ ({1, 2, 3, 4, 5} : Finset (Fin 7)) \ Q := by
        simp only [Finset.mem_sdiff]; intro h; exact absurd h.1 (by decide)
      have hsd_card : (literalFillExec 6 \ Q).card =
          (({1, 2, 3, 4, 5} : Finset (Fin 7)) \ Q).card + 1 := by
        rw [hsd, Finset.card_insert_of_notMem hnot6]
      change literalFillInstance.fvJob 6 Q = 5 - (literalFillExec 6 \ Q).card
      by_cases h0 : (Q ∩ ({1, 2, 3, 4, 5} : Finset (Fin 7))).card = 0
      · omega
      · have hne : literalFillInstance.fvJob 6 Q ≠ literalFillWitnessSched.volJob 6 Q := by
          intro heq
          rcases hS.fvJob_eq_volJob_iff.mp heq with hz | hall
          · rw [Schedule.volJob_eq_card, hfilt6] at hz; omega
          · have hmem : (6 : Fin 7) ∈ literalFillInstance.execInterval 6 \ Q := by
              rw [literalFill_execInterval_eq, Finset.mem_sdiff]
              exact ⟨by decide, h6⟩
            have hrun := (hrun6 6).mp (hall 6 hmem)
            exact absurd hrun (by decide)
        rw [Schedule.volJob_eq_card, hfilt6] at hne
        have hp6 : literalFillInstance.procVol 6 = 5 := rfl
        omega

/-- **Disproof of `lemma:phi_prop` under literal `alg:real` (`main.tex:543`)**: on the feasible
instance `literalFillInstance`, for every critical set family `C`, running literal Algorithm 2
(`literalRealign C`, which recurses only over internal valleys `IsValleyOf` per `main.tex:543`)
leaves `B = [1, 1]` as a busy interval on processor `2` (0-indexed `p = 1`) with `crit(B) = 2 ≥ 2`
and `φ̂(B) = 1 ≤ 2 - 1`, contradicting `lemma:phi_prop` (`main.tex:588`). -/
theorem counterexample_literal_alg_real_phi_prop :
    Schedule.InstanceFeasible literalFillInstance ∧
    Nonempty (CriticalSetFamily literalFillInstance) ∧
    ∀ C : CriticalSetFamily literalFillInstance,
      let B : TimeInterval literalFillInstance.horizon := ⟨(1 : Fin 7), (1 : Fin 7), le_rfl⟩
      let p : Fin literalFillInstance.numProcs := (1 : Fin 3)
      IsBusyInterval ((literalRealign C).busy p) B ∧
      2 ≤ C.critInterval B ∧
      ¬ (((p.val + 1 : ℕ) : ℝ) - 1 < literalFillInstance.peakDensity B.toFinset) := by
  refine ⟨literalFillInstance_feasible,
    exists_critical_set_family literalFillInstance literalFillInstance_feasible, fun C ↦ ?_⟩
  have htf := theorem_feasibility literalFillInstance literalFillInstance_feasible
  have hbc : ∀ t : Fin 7, busyCount (pltrSchedule literalFillInstance).busyPattern t =
      targetVol t := literalFill_busyCount_unique htf.1
  have hmax : maxBusyCount (pltrSchedule literalFillInstance).busyPattern = 3 := by
    apply le_antisymm (maxBusyCount_le _)
    have h5 : 3 ≤ busyCount (pltrSchedule literalFillInstance).busyPattern (5 : Fin 7) := by
      rw [hbc 5]; decide
    exact (le_maxBusyCount_iff (k := 3) (by decide)).mpr ⟨(5 : Fin 7), h5⟩
  have hfv56 : literalFillInstance.fv ({5, 6} : Finset (Fin 7)) = 6 := by
    rw [literalFill_fv_eq]; decide
  have hfv5 : literalFillInstance.fv ({5} : Finset (Fin 7)) = 2 := by
    rw [literalFill_fv_eq]; decide
  have hfv15 : literalFillInstance.fv ({1, 5} : Finset (Fin 7)) = 4 := by
    rw [literalFill_fv_eq]; decide
  have hfv6 : literalFillInstance.fv ({6} : Finset (Fin 7)) = 3 := by
    rw [literalFill_fv_eq]; decide
  have hfv1 : literalFillInstance.fv ({1} : Finset (Fin 7)) = 1 := by
    rw [literalFill_fv_eq]; decide
  -- Step 1: Pin down `C.set 3 = {5, 6}`.
  have h5_eng3 : IsEngagement ((pltrSchedule literalFillInstance).busyPattern (2 : Fin 3))
      (5 : Fin 7) := by
    refine ⟨(htf.2.1.busy_iff_lt_busyCount (2 : Fin 3) (5 : Fin 7)).mpr
      (by rw [hbc 5]; decide), fun _ ↦ ?_⟩
    exact Bool.eq_false_iff.mpr fun h ↦ by
      have := (htf.2.1.busy_iff_lt_busyCount (2 : Fin 3) (4 : Fin 7)).mp h
      rw [hbc 4] at this; exact absurd this (by decide)
  have h5_mem3 : (5 : Fin 7) ∈ C.set 3 := C.engagements_mem (2 : Fin 3) (5 : Fin 7) h5_eng3
  have hsub3 : C.set 3 ⊆ ({1, 5, 6} : Finset (Fin 7)) := by
    intro t ht
    have hge := C.vol_ge 3 t ht
    rw [hbc t] at hge
    fin_cases t <;> first | decide | (simp [targetVol] at hge)
  have hset3 : C.set 3 = ({5, 6} : Finset (Fin 7)) := by
    have h6_mem3 : (6 : Fin 7) ∈ C.set 3 := by
      by_contra h6_not
      by_cases h1_in : (1 : Fin 7) ∈ C.set 3
      · have heq : C.set 3 = ({1, 5} : Finset (Fin 7)) := by
          ext t; constructor
          · intro ht
            have := hsub3 ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd ht h6_not
          · intro ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl <;> assumption
        have hfv := C.fv_eq_vol 3
        rw [heq, hfv15, htf.1.vol_eq_sum_busyCount] at hfv
        have hsum : ∑ t ∈ ({1, 5} : Finset (Fin 7)),
            busyCount (pltrSchedule literalFillInstance).busyPattern t = 5 := by
          rw [Finset.sum_pair (by decide), hbc 1, hbc 5]; rfl
        rw [hsum] at hfv
        omega
      · have heq : C.set 3 = ({5} : Finset (Fin 7)) := by
          ext t; constructor
          · intro ht
            have := hsub3 ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl
            · exact absurd ht h1_in
            · rfl
            · exact absurd ht h6_not
          · intro ht; rw [Finset.mem_singleton.mp ht]; exact h5_mem3
        have hfv := C.fv_eq_vol 3
        rw [heq, hfv5, htf.1.vol_eq_sum_busyCount, Finset.sum_singleton, hbc 5] at hfv
        simp [targetVol] at hfv
    have h1_not3 : (1 : Fin 7) ∉ C.set 3 := by
      intro h1_in
      have heq : C.set 3 = ({1, 5, 6} : Finset (Fin 7)) := by
        ext t; constructor
        · exact fun ht ↦ hsub3 ht
        · intro ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> assumption
      have hmax3 :=
        C.density_max 3 (by omega) (by omega) ({5, 6} : Finset (Fin 7)) ?_ ?_ ?_ ?_
      · rw [heq] at hmax3
        have hd56 : literalFillInstance.density ({5, 6} : Finset (Fin 7)) = 3 := by
          rw [Instance.density_eq_div, hfv56]
          have hc : ({5, 6} : Finset (Fin 7)).card = 2 := by decide
          rw [hc]; norm_num
        have hd156 : literalFillInstance.density ({1, 5, 6} : Finset (Fin 7)) = (8 : ℝ) / 3 := by
          rw [Instance.density_eq_div]
          have hfv156 : literalFillInstance.fv ({1, 5, 6} : Finset (Fin 7)) = 8 := by
            have := C.fv_eq_vol 3
            rw [heq, htf.1.vol_eq_sum_busyCount] at this
            rw [this, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
              hbc 1, hbc 5, hbc 6]
            rfl
          have hc : ({1, 5, 6} : Finset (Fin 7)).card = 3 := by decide
          rw [hfv156, hc]; norm_num
        rw [hd56, hd156] at hmax3
        linarith
      · rw [C.eq_empty_of_not_active 4 (by omega)]; exact Finset.empty_subset _
      · intro p t hp heng
        have hp2 : p = (2 : Fin 3) := Fin.ext (by change p.val = 2; omega)
        rw [hp2] at heng
        have ht_true := (htf.2.1.busy_iff_lt_busyCount (2 : Fin 3) t).mp heng.1
        rw [hbc t] at ht_true
        fin_cases t <;> simp [targetVol] at ht_true ⊢
      · rw [hfv56, htf.1.vol_eq_sum_busyCount, Finset.sum_pair (by decide), hbc 5, hbc 6]; rfl
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · rw [hbc 5]; decide
        · rw [hbc 6]; decide
    ext t; constructor
    · intro ht
      have := hsub3 ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl
      · exact absurd ht h1_not3
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
  -- Step 2: Pin down `C.set 2 = {1, 5, 6}` and `C.crit 1 = 2`.
  have h1_eng2 : IsEngagement ((pltrSchedule literalFillInstance).busyPattern (1 : Fin 3))
      (1 : Fin 7) := by
    refine ⟨(htf.2.1.busy_iff_lt_busyCount (1 : Fin 3) (1 : Fin 7)).mpr
      (by rw [hbc 1]; decide), fun _ ↦ ?_⟩
    exact Bool.eq_false_iff.mpr fun h ↦ by
      have := (htf.2.1.busy_iff_lt_busyCount (1 : Fin 3) (0 : Fin 7)).mp h
      rw [hbc 0] at this; exact absurd this (by decide)
  have h1_mem2 : (1 : Fin 7) ∈ C.set 2 := C.engagements_mem (1 : Fin 3) (1 : Fin 7) h1_eng2
  have h156_sub2 : ({1, 5, 6} : Finset (Fin 7)) ⊆ C.set 2 := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact h1_mem2
    · exact C.antitone 2 3 (by omega) (by omega) (by rw [hset3]; simp)
    · exact C.antitone 2 3 (by omega) (by omega) (by rw [hset3]; simp)
  have hfv156 : literalFillInstance.fv ({1, 5, 6} : Finset (Fin 7)) = 8 := by
    rw [literalFill_fv_eq]; decide
  have hset2 : C.set 2 = ({1, 5, 6} : Finset (Fin 7)) := by
    by_contra hne2
    set R := C.set 2 \ ({1, 5, 6} : Finset (Fin 7))
    have hR_ne : R.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hne2
      exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) h156_sub2
    have hR_sub : R ⊆ ({2, 3, 4} : Finset (Fin 7)) := by
      intro t ht
      have ht2 := (Finset.mem_sdiff.mp ht).1
      have hnot := (Finset.mem_sdiff.mp ht).2
      have hge := C.vol_ge 2 t ht2
      rw [hbc t] at hge
      fin_cases t <;> simp_all [targetVol]
    have hdisjR : Disjoint ({1, 5, 6} : Finset (Fin 7)) R := disjoint_sdiff_self_right
    have hunionR : ({1, 5, 6} : Finset (Fin 7)) ∪ R = C.set 2 :=
      Finset.union_sdiff_of_subset h156_sub2
    have hcard2 : (C.set 2).card = 3 + R.card := by
      rw [← hunionR, Finset.card_union_of_disjoint hdisjR]
      have h3 : ({1, 5, 6} : Finset (Fin 7)).card = 3 := by decide
      rw [h3]
    have hvolR : ∑ t ∈ R, busyCount (pltrSchedule literalFillInstance).busyPattern t = R.card := by
      trans ∑ _t ∈ R, 1
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hmem := hR_sub ht
        rw [hbc t]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl <;> rfl
      · simp
    have hvol2 : (pltrSchedule literalFillInstance).vol (C.set 2) = 8 + R.card := by
      rw [htf.1.vol_eq_sum_busyCount, ← hunionR, Finset.sum_union hdisjR, hvolR]
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), hbc 1, hbc 5, hbc 6]
      rfl
    have hmax2 := C.density_max 2 (by omega) (by omega) ({1, 5, 6} : Finset (Fin 7)) ?_ ?_ ?_ ?_
    · rw [Instance.density_eq_div, Instance.density_eq_div, hfv156, C.fv_eq_vol 2, hvol2, hcard2]
        at hmax2
      have h3 : ({1, 5, 6} : Finset (Fin 7)).card = 3 := by decide
      rw [h3] at hmax2
      have hRpos : (1 : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hR_ne.card_pos
      have hpos : (0 : ℝ) < (3 + R.card : ℕ) := by positivity
      rw [div_le_div_iff₀ (by norm_num) hpos] at hmax2
      push_cast at hmax2
      linarith
    · rw [hset3]; decide
    · intro p t hp heng
      have hp1 : p = (1 : Fin 3) := Fin.ext (by change p.val = 1; omega)
      rw [hp1] at heng
      have ht_true := (htf.2.1.busy_iff_lt_busyCount (1 : Fin 3) t).mp heng.1
      rw [hbc t] at ht_true
      fin_cases t <;> simp [targetVol] at ht_true ⊢
    · rw [hfv156, htf.1.vol_eq_sum_busyCount, Finset.sum_insert (by decide),
        Finset.sum_pair (by decide), hbc 1, hbc 5, hbc 6]; rfl
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · rw [hbc 1]; decide
      · rw [hbc 5]; decide
      · rw [hbc 6]; decide
  have hcrit1 : C.crit (1 : Fin 7) = 2 := by
    apply le_antisymm
    · by_contra hgt
      have hmem3 : (1 : Fin 7) ∈ C.set 3 :=
        (C.mem_set_iff_le_crit (by omega) _).mpr (by omega)
      rw [hset3] at hmem3
      exact absurd hmem3 (by decide)
    · exact (C.mem_set_iff_le_crit (by omega) _).mp h1_mem2
  -- Step 3: `augPattern C = (pltrSchedule literalFillInstance).busyPattern`.
  have haug_eq : augPattern C = (pltrSchedule literalFillInstance).busyPattern := by
    ext p t
    rw [Bool.eq_iff_iff, augPattern_eq_true_iff]
    constructor
    · rintro (h | ⟨hcrit2, hvol_eq, _⟩)
      · exact h
      · have ht2 : t ∈ ({1, 5, 6} : Finset (Fin 7)) := by
          rw [← hset2]; exact (C.mem_set_iff_le_crit (by omega) t).mpr hcrit2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht2
        rcases ht2 with rfl | rfl | rfl
        · rw [hbc 1, hcrit1] at hvol_eq; simp [targetVol] at hvol_eq
        · have hc5 : C.crit (5 : Fin 7) = 3 :=
            le_antisymm (le_trans (C.crit_le_maxBusyCount _) (le_of_eq hmax))
              ((C.mem_set_iff_le_crit (by omega) _).mp (by rw [hset3]; simp))
          rw [hbc 5, hc5] at hvol_eq; simp [targetVol] at hvol_eq
        · have hc6 : C.crit (6 : Fin 7) = 3 :=
            le_antisymm (le_trans (C.crit_le_maxBusyCount _) (le_of_eq hmax))
              ((C.mem_set_iff_le_crit (by omega) _).mp (by rw [hset3]; simp))
          rw [hbc 6, hc6] at hvol_eq; simp [targetVol] at hvol_eq
    · exact Or.inl
  -- Step 4: `C.set 3 = {5, 6}` has zero internal valleys (`IsValleyOf 3`), and `T = [0, 6]`
  -- has `critInterval T = 3`, so `literalFill` on `T` makes no closes and no recursive calls.
  set T := TimeInterval.full literalFillInstance.horizon
  have hcritT : C.critInterval T = 3 := by
    rw [C.critInterval_full htf.2.1, hmax]
  have hno_internal : ∀ U : TimeInterval literalFillInstance.horizon, ¬ C.IsValleyOf 3 U := by
    intro U hU
    have hidle := isIdleInterval_iff.mp hU.1
    have hUlo : U.lo.val < 7 := U.lo.isLt
    have hUhi : U.hi.val < 6 := hU.2.2
    have hprev : (⟨U.lo.val - 1, by omega⟩ : Fin 7) ∈ ({5, 6} : Finset (Fin 7)) := by
      rw [← hset3]
      simpa using hidle.2.1 hU.2.1
    have hnext : (⟨U.hi.val + 1, by omega⟩ : Fin 7) ∈ ({5, 6} : Finset (Fin 7)) := by
      rw [← hset3]
      simpa using hidle.2.2 hU.2.2
    have hlo_le : U.lo.val ≤ U.hi.val := U.lo_le_hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hprev hnext
    change U.lo.val - 1 = 5 ∨ U.lo.val - 1 = 6 at hprev
    change U.hi.val + 1 = 5 ∨ U.hi.val + 1 = 6 at hnext
    omega
  have hdens6 : (3 : ℝ) ≤ literalFillInstance.density ({6} : Finset (Fin 7)) := by
    rw [Instance.density_eq_div, hfv6, Finset.card_singleton]
    norm_num
  have hno_low : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ 3) (st : RealignState literalFillInstance),
      st.busy = augPattern C →
      ∀ B : TimeInterval literalFillInstance.horizon, ¬ IsLowDensityBusy C st k hk1 hkm T B := by
    intro k hk1 hkm st hstB B hbad
    have hbad' := isLowDensityBusy_iff.mp hbad
    obtain ⟨t, htB, htc⟩ := C.exists_mem_crit_eq_critInterval B
    have ht_mem3 : t ∈ C.set 3 :=
      (C.mem_set_iff_le_crit (by omega) t).mpr (by rw [htc, hbad'.2.2.1, hcritT])
    rw [hset3] at ht_mem3
    have h6_in_B : (6 : Fin 7) ∈ B.toFinset := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht_mem3
      rcases ht_mem3 with rfl | rfl
      · by_contra h6_not
        have hhi5 : B.hi = (5 : Fin 7) := by
          have h1 : (5 : ℕ) ≤ B.hi.val := ((TimeInterval.mem_toFinset_iff B).mp htB).2
          have h2 : B.hi.val < 7 := B.hi.isLt
          apply Fin.ext
          change B.hi.val = 5
          by_contra hne
          have hhi6 : B.hi.val = 6 := by omega
          have hlo5 : B.lo.val ≤ 5 := ((TimeInterval.mem_toFinset_iff B).mp htB).1
          exact h6_not ((TimeInterval.mem_toFinset_iff B).mpr
            ⟨show B.lo.val ≤ 6 by omega, show (6 : ℕ) ≤ B.hi.val by omega⟩)
        have hfalse := hbad'.1.2.2 (by rw [hhi5]; decide)
        have hk3 : k - 1 < 3 := by omega
        have htrue : st.busy ⟨k - 1, hk3⟩ ⟨B.hi.val + 1, by rw [hhi5]; decide⟩ = true := by
          rw [hstB, haug_eq]
          have hfin : (⟨B.hi.val + 1, by rw [hhi5]; decide⟩ : Fin 7) = (6 : Fin 7) :=
            Fin.ext (by simp [hhi5])
          rw [hfin]
          exact (htf.2.1.busy_iff_lt_busyCount ⟨k - 1, hk3⟩ (6 : Fin 7)).mpr
            (by rw [hbc 6]; simp [targetVol]; omega)
        rw [hfalse] at htrue
        exact absurd htrue (by decide)
      · exact htB
    have hpd : (3 : ℝ) ≤ literalFillInstance.peakDensity B.toFinset :=
      le_trans hdens6 (literalFillInstance.density_le_peakDensity
        (Q' := ({6} : Finset (Fin 7))) (Finset.singleton_subset_iff.mpr h6_in_B))
    have hbad_pd := hbad'.2.2.2
    have hk_real : (k : ℝ) ≤ 3 := by exact_mod_cast hkm
    linarith
  have hlit_noop : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ 3) (st : RealignState literalFillInstance),
      st.busy = augPattern C →
      (literalFill C k hk1 hkm T st).busy = augPattern C := by
    intro k hk1 hkm st hstB
    rw [literalFill.eq_1]
    have h2T : 2 ≤ C.critInterval T := by omega
    rw [dite_eq_left h2T]
    dsimp only
    have hfw_eq : fillWhile C k hk1 hkm T st = st :=
      fillWhile_eq_self_of_not_exists (hno_low k hk1 hkm st hstB)
    have hch_empty : ((C.childValleys T).filter fun V' ↦
        C.IsValleyOf (C.critInterval T) V' ∧
        V' ∉ (fillWhile C k hk1 hkm T st).closedOn k ∧
        C.critInterval V' < C.critInterval T).toList = [] := by
      rw [Finset.toList_eq_nil, Finset.eq_empty_iff_forall_notMem]
      intro U hU
      have hUof := (Finset.mem_filter.mp hU).2.1
      rw [hcritT] at hUof
      exact hno_internal U hUof
    have hgo_nil : ∀ (L : List (TimeInterval literalFillInstance.horizon))
        (hlt : ∀ V' ∈ L, C.critInterval V' < C.critInterval T)
        (acc : RealignState literalFillInstance),
        L = [] → literalFill.go C k hk1 hkm T L hlt acc = acc := by
      intro L hlt acc hL
      subst hL
      rw [literalFill.go.eq_1]
    rw [hgo_nil _ _ _ hch_empty, hfw_eq, hstB]
  -- Hence `(literalRealign C).busy = (pltrSchedule literalFillInstance).busyPattern`.
  have hreal_eq : (literalRealign C).busy = (pltrSchedule literalFillInstance).busyPattern := by
    have hdown : ∀ (k : ℕ) (hkm : k ≤ 3) (st : RealignState literalFillInstance),
        st.busy = augPattern C → (literalRealignDown C k hkm st).busy = augPattern C := by
      intro k
      induction k with
      | zero => intro _ st hst; exact hst
      | succ k ih =>
        intro hkm st hst
        dsimp only [literalRealignDown]
        refine ih (by omega) _ ?_
        rw [finishProc_busy]
        exact hlit_noop (k + 1) (Nat.succ_pos k) hkm st hst
    have := hdown 3 le_rfl (RealignState.init C) (RealignState.init_busy C)
    simpa only [literalRealign, haug_eq] using this
  -- Verify `B = [1, 1]` on processor `p = 1` (1-indexed 2) violates `lemma:phi_prop`.
  let B : TimeInterval literalFillInstance.horizon := ⟨(1 : Fin 7), (1 : Fin 7), le_rfl⟩
  let p : Fin literalFillInstance.numProcs := (1 : Fin 3)
  refine ⟨?_, ?_, ?_⟩
  · rw [hreal_eq]
    refine ⟨fun t ht ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · have ht1 : t = (1 : Fin 7) := by
        rw [TimeInterval.mem_toFinset_iff] at ht; exact le_antisymm ht.2 ht.1
      rw [ht1]
      exact (htf.2.1.busy_iff_lt_busyCount p (1 : Fin 7)).mpr (by rw [hbc 1]; decide)
    · exact Bool.eq_false_iff.mpr fun h ↦ by
        have := (htf.2.1.busy_iff_lt_busyCount p (0 : Fin 7)).mp h
        rw [hbc 0] at this; exact absurd this (by decide)
    · exact Bool.eq_false_iff.mpr fun h ↦ by
        have := (htf.2.1.busy_iff_lt_busyCount p (2 : Fin 7)).mp h
        rw [hbc 2] at this; exact absurd this (by decide)
  · have hle : C.crit (1 : Fin 7) ≤ C.critInterval B :=
      C.crit_le_critInterval B.lo_mem_toFinset
    change 2 ≤ C.critInterval B
    omega
  · have hB_set : B.toFinset = ({1} : Finset (Fin 7)) := by
      ext t; rw [TimeInterval.mem_toFinset_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
    have hp_val : ((p.val + 1 : ℕ) : ℝ) - 1 = 1 := by norm_num [p]
    rw [hp_val, hB_set]
    intro hlt
    obtain ⟨Q', hQ'sub, hQ'ne, hQ'gt⟩ :=
      literalFillInstance.exists_subset_density_gt_of_lt_peakDensity (by norm_num) hlt
    rcases Finset.subset_singleton_iff.mp hQ'sub with rfl | rfl
    · exact Finset.not_nonempty_empty hQ'ne
    · rw [Instance.density_eq_div, hfv1, Finset.card_singleton] at hQ'gt
      norm_num at hQ'gt

/-- Non-vacuity witness for `lemma_invariant`: on `literalFillInstance`, at
`st = RealignState.init C`, `IsRealignStep C st` holds, `V = TimeInterval.full 6` is a valley
with `crit(V) = 3 ≥ 2` and `critProc st V ≥ 1`, and `lemma_invariant` yields Invariants 1–3
non-vacuously. -/
example :
    ∃ (C : CriticalSetFamily literalFillInstance) (st : RealignState literalFillInstance)
      (V : TimeInterval literalFillInstance.horizon),
      IsRealignStep C st ∧ C.IsValley V ∧ 2 ≤ C.critInterval V ∧ 1 ≤ critProc st V ∧
      Invariant1 C st ∧ Invariant2 C st ∧ Invariant3 C st := by
  obtain ⟨C⟩ := exists_critical_set_family literalFillInstance literalFillInstance_feasible
  have htf := theorem_feasibility literalFillInstance literalFillInstance_feasible
  have hbc := literalFill_busyCount_unique htf.1
  let st := RealignState.init C
  let V := TimeInterval.full literalFillInstance.horizon
  have hst : IsRealignStep C st := isRealignStep_init C
  have hcritV : 2 ≤ C.critInterval V := by
    have hmax : 3 ≤ maxBusyCount (pltrSchedule literalFillInstance).busyPattern :=
      (le_maxBusyCount_iff (k := 3) (by decide)).mpr ⟨(5 : Fin 7), by rw [hbc 5]; decide⟩
    rw [C.critInterval_full htf.2.1]; omega
  let B : TimeInterval literalFillInstance.horizon := ⟨(5 : Fin 7), (6 : Fin 7), by decide⟩
  have hB : IsBusyInterval (st.busy (2 : Fin 3)) B := by
    refine ⟨fun t ht ↦ ?_, fun _ ↦ ?_, fun h ↦ by simp [B] at h⟩
    · rw [TimeInterval.mem_toFinset_iff] at ht
      have h56 : t = (5 : Fin 7) ∨ t = (6 : Fin 7) := by
        fin_cases t <;> simp_all [B, Fin.le_def]
      simp only [st, RealignState.init_busy, augPattern_eq_true_iff]
      rcases h56 with rfl | rfl
      · exact Or.inl ((htf.2.1.busy_iff_lt_busyCount (2 : Fin 3) (5 : Fin 7)).mpr
          (by rw [hbc 5]; decide))
      · exact Or.inl ((htf.2.1.busy_iff_lt_busyCount (2 : Fin 3) (6 : Fin 7)).mpr
          (by rw [hbc 6]; decide))
    · simp only [st, RealignState.init_busy]
      have h4 : ∀ h, (⟨B.lo.val - 1, h⟩ : Fin 7) = (4 : Fin 7) :=
        fun _ ↦ Fin.ext (by simp [B])
      rw [h4 _, Bool.eq_false_iff]; intro h
      rw [augPattern_eq_true_iff] at h
      rcases h with h | ⟨_, _, heq⟩
      · have := (htf.2.1.busy_iff_lt_busyCount (2 : Fin 3) (4 : Fin 7)).mp h
        rw [hbc 4] at this; exact absurd this (by decide)
      · have hcrit4 := C.crit_sub_one_le_busyCount (4 : Fin 7)
        rw [hbc 4, ← heq] at hcrit4
        exact absurd hcrit4 (by decide)
  have hkV : 1 ≤ critProc st V :=
    le_trans (by decide) (le_critProc_of_eligible (k := 3) ⟨⟨by decide, by decide⟩,
      by simp [st, RealignState.init_curProc],
      fun _ h ↦ by simp [st, RealignState.init_closedOn] at h,
      B, hB, fun s _ ↦ by simp [V]⟩)
  exact ⟨C, st, V, hst, C.isValley_full, hcritV, hkV,
    lemma_invariant literalFillInstance_feasible C hst⟩

attribute [nolint defsWithUnderscore]
  critOneInstance literalFillInstance literalRealignDown literalFill literalRealign

end Papers.arxiv_2307_00949

end
