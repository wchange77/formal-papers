module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susumu Nishimura, "Schlegel Diagram and
   Optimizable Immediate Snapshot Protocol", arXiv:1711.07135, https://arxiv.org/abs/1711.07135.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_07135.Renaming
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Algorithm 5 Counterexamples and Joint 3-Process Protocol Witnesses

This module pairs with `Renaming.lean` to provide:

1. **Formalization-note counterexamples to the literal off-by-one guards in Algorithm 5**
   (`algo:IISrenam`, `main.tex`, lines 1592--1643):
   * `literalAlgo5_collision_round1`: concrete asynchronous execution reaching `IIS(1, 1)` where
     the literal `d = 1` guards (`main.tex`, lines 1599 and 1612) assign name `0` to both
     process `0` and process `1`.
   * `literalAlgo5_collision_iter2`: concrete 2-iteration execution reaching `IIS(2, 1)` where
     the literal `k = 2 ∧ d = 1` guards (`main.tex`, lines 1618 and 1635) assign name `3` to
     both process `1` and process `2`.
   * `literalAlgo5_post_increment_k_mismatch`: verification that after `WOScan(1, 1)` updates
     `v_1 ← (1, {0, 1})` and calls `IIS(2, 2)`, the literal `k = 1` guard (`main.tex`, line
     1613) fails to fire even though `δ(π⁻¹(v_1)) = {(1, 1)}`.
2. **Joint non-vacuity witnesses** on genuine 3-process asynchronous read/write executions for
   `th_ISprotocol`, `isPrimeOutputs_isImmediateSnapshot`, `th_IIS`, `iis_solves_coloredTask`,
   `optIIS_sound`, and `optIIS_solves_coloredTask`.

## References

* Susumu Nishimura, *"Schlegel Diagram and Optimizable Immediate Snapshot Protocol"*,
  `arXiv:1711.07135`, Section 4.1.
-/

namespace Papers.arxiv_1711_07135

open Finset PreAbstractSimplicialComplex
open Cslib.Distributed.SetAgreement

public section

section CounterexamplesAndWitnesses

local instance instNonemptyStepViewWitness {P V : Type*} [Nonempty P] :
    Nonempty (StepView P V) :=
  ⟨⟨Classical.arbitrary P, ∅⟩⟩

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

/-- Literal early-decision guards printed in Algorithm 5 (`algo:IISrenam`, `main.tex`,
lines 1592--1643), indexed by `k = k_paper - 1` and round `d`.

This faithfully reproduces both off-by-one typos in `main.tex`:
1. testing `d = 1` instead of `d = 0` (lines 1599, 1600, 1612, 1618, 1630, 1635);
2. testing pre-increment `k_paper = 1` / `k_paper = 2` (lines 1613, 1614, 1616, 1631, 1633)
   despite `v_i ← u; IIS(k + 1, n)` incrementing `k` before the recursive call. -/
def literalAlgo5Guard :
    (k : ℕ) → (d : ℕ) → IterChVertex (Fin 3) (Fin 3) k → Option (Fin 3 × Fin 5)
  | 0, d, v =>
    match v with
    | 0 => if d = 1 then some (0, 0) else none
    | 1 => if d = 1 then some (1, 0) else none
    | 2 => if d = 1 then some (2, 0) else none
  | 1, d, v =>
    -- Here `k_paper = k + 1 = 2` (after `v_i ← u; IIS(1 + 1, 2)`).
    match v.proc with
    | 0 =>
      if v = v0all then some (0, 4)
      else if d = 1 then some (0, 2)
      else none
    | 1 =>
      -- Lines 1612--1614 test `k_paper = 1`; line 1618 tests `k_paper = 2 ∧ d = 1`.
      if d = 1 then some (1, 3) else none
    | 2 =>
      -- Lines 1630--1631 test `k_paper = 1`; line 1635 tests `k_paper = 2 ∧ d = 1`.
      if d = 1 then some (2, 3) else none
  | 2, _, _ => none
  | _ + 3, _, _ => none

/-- Helper: event list where a list of processes `ps` writes and collects concurrently in
round `2` (`d = 2`) with no events in rounds `0, 1`. -/
private def round2OnlyEvents (ps : List (Fin 3)) : List (Fin 3 × RWEvent (Fin 3)) :=
  (ps.map fun p => ((2 : Fin 3), RWEvent.write p)) ++
    (ps.flatMap fun p => [(0 : Fin 3), 1, 2].map fun q => ((2 : Fin 3), RWEvent.read p q))

/-- Helper: valid `ISPrimeExec` on `Fin 3` in which `ps` runs concurrently in round `2`. -/
private def round2OnlyExec {V : Type} [DecidableEq V] (inp : Fin 3 → V)
    (ps : List (Fin 3)) (hnodup : ps.Nodup) : ISPrimeExec (Fin 3) V 2 inp where
  events := round2OnlyEvents ps
  write_once := fun d r => by
    have hproj_ne : d ≠ 2 →
        (round2OnlyEvents ps).filterMap
          (fun re => if re.1 = d then some re.2 else none) = [] := by
      intro hd
      rw [List.filterMap_eq_nil_iff]
      rintro ⟨a, b⟩ hmem
      simp only [round2OnlyEvents, List.mem_append, List.mem_map, List.mem_flatMap] at hmem
      have ha : a = 2 := by
        rcases hmem with ⟨_, -, h0⟩ | ⟨_, -, _, -, h0⟩
        · exact (Prod.mk.inj h0).1.symm
        · exact (Prod.mk.inj h0).1.symm
      simp [ha, hd.symm]
    by_cases hd : d = 2
    · subst hd
      have hproj : (round2OnlyEvents ps).filterMap
          (fun re => if re.1 = 2 then some re.2 else none) =
          ps.map RWEvent.write ++
            ps.flatMap (fun p => [(0 : Fin 3), 1, 2].map (RWEvent.read p)) := by
        simp [round2OnlyEvents, List.filterMap_append, List.filterMap_map, List.filterMap_flatMap]
      rw [hproj, List.count_append]
      have hno : (ps.flatMap (fun p => [(0 : Fin 3), 1, 2].map (RWEvent.read p))).count
          (RWEvent.write r) = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        simp only [List.mem_flatMap, List.mem_map] at hmem
        obtain ⟨_, -, _, -, h0⟩ := hmem
        cases h0
      rw [hno, add_zero]
      have hcnt : ∀ l : List (Fin 3),
          (l.map RWEvent.write).count (RWEvent.write r) = l.count r := fun l => by
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.count_cons, RWEvent.write.injEq, beq_iff_eq]
          rw [ih]
      rw [hcnt ps]
      exact List.nodup_iff_count_le_one.mp hnodup r
    · rw [hproj_ne hd]
      simp
  write_before_read := fun d r s tr₁ tr₂ hEq => by
    by_cases hd : d = 2
    · subst hd
      have hproj : (round2OnlyEvents ps).filterMap
          (fun re => if re.1 = 2 then some re.2 else none) =
          ps.map RWEvent.write ++
            ps.flatMap (fun p => [(0 : Fin 3), 1, 2].map (RWEvent.read p)) := by
        simp [round2OnlyEvents, List.filterMap_append, List.filterMap_map, List.filterMap_flatMap]
      rw [hproj] at hEq
      have hr_in : r ∈ ps := by
        have hmem : RWEvent.read r s ∈ ps.map RWEvent.write ++
            ps.flatMap (fun p => [(0 : Fin 3), 1, 2].map (RWEvent.read p)) := by
          rw [hEq]; simp
        rcases List.mem_append.mp hmem with hW | hR
        · obtain ⟨_, -, h0⟩ := List.mem_map.mp hW; cases h0
        · simp only [List.mem_flatMap, List.mem_map] at hR
          obtain ⟨p, hp, _, -, h0⟩ := hR
          cases h0
          exact hp
      have hlen : ps.length ≤ tr₁.length := by
        by_contra hlt
        have hlt' : tr₁.length < (ps.map RWEvent.write).length := by simp; omega
        have hg := congrArg (fun l => l[tr₁.length]?) hEq
        rw [List.getElem?_append_left hlt'] at hg
        have hR : (tr₁ ++ RWEvent.read r s :: tr₂)[tr₁.length]? =
            some (RWEvent.read r s) := by simp
        rw [hR] at hg
        have hmem := List.mem_of_getElem? hg
        obtain ⟨_, -, h0⟩ := List.mem_map.mp hmem
        cases h0
      have htake : tr₁.take (ps.map RWEvent.write).length = ps.map RWEvent.write := by
        have ht := congrArg (List.take (ps.map RWEvent.write).length) hEq
        have hle' : (ps.map RWEvent.write).length ≤ tr₁.length := by simp; omega
        rw [List.take_left, List.take_append_of_le_length hle'] at ht
        exact ht.symm
      have hwr_in : RWEvent.write r ∈ ps.map RWEvent.write := List.mem_map_of_mem hr_in
      rw [← htake] at hwr_in
      exact List.mem_of_mem_take hwr_in
    · exfalso
      have hmem : (d, RWEvent.read r s) ∈ round2OnlyEvents ps := by
        have h1 : RWEvent.read r s ∈ (round2OnlyEvents ps).filterMap
            (fun re => if re.1 = d then some re.2 else none) := by
          rw [hEq]; simp
        rw [List.mem_filterMap] at h1
        obtain ⟨⟨d', e'⟩, hmemE, hif⟩ := h1
        split_ifs at hif with hd'
        subst hd'
        cases Option.some.inj hif
        exact hmemE
      simp only [round2OnlyEvents, List.mem_append, List.mem_map, List.mem_flatMap] at hmem
      rcases hmem with ⟨_, -, h0⟩ | ⟨_, -, _, -, h0⟩
      · exact hd (Prod.mk.inj h0).1.symm
      · exact hd (Prod.mk.inj h0).1.symm
  enter_round := fun d hd e he => by
    exfalso
    simp only [round2OnlyEvents, List.mem_append, List.mem_map, List.mem_flatMap] at he
    rcases he with ⟨_, -, h0⟩ | ⟨_, -, _, -, h0⟩
    · have hval := congrArg Fin.val (Prod.mk.inj h0).1
      simp at hval
      omega
    · have hval := congrArg Fin.val (Prod.mk.inj h0).1
      simp at hval
      omega

private theorem round2OnlyExec_proj2 {V : Type} [DecidableEq V] (inp : Fin 3 → V)
    (ps : List (Fin 3)) (hnodup : ps.Nodup) :
    (round2OnlyExec inp ps hnodup).projEvents 2 =
      ps.map RWEvent.write ++
        ps.flatMap (fun p => [(0 : Fin 3), 1, 2].map (RWEvent.read p)) := by
  rw [(round2OnlyExec inp ps hnodup).projEvents_eq 2]
  simp [round2OnlyExec, round2OnlyEvents, List.filterMap_append, List.filterMap_map,
    List.filterMap_flatMap]

private theorem round2OnlyExec_completed {V : Type} [DecidableEq V] (inp : Fin 3 → V)
    (ps : List (Fin 3)) (hnodup : ps.Nodup) {p : Fin 3} (hp : p ∈ ps) :
    p ∈ (round2OnlyExec inp ps hnodup).roundCompleted 2 := by
  rw [(round2OnlyExec inp ps hnodup).mem_roundCompleted_iff, round2OnlyExec_proj2]
  refine ⟨List.mem_append_left _ (List.mem_map_of_mem hp), fun q => ?_⟩
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, ?_⟩)
  fin_cases q <;> simp

private theorem round2OnlyExec_view {V : Type} [DecidableEq V] (inp : Fin 3 → V)
    (ps : List (Fin 3)) (hnodup : ps.Nodup) {p : Fin 3} (hp : p ∈ ps) :
    (round2OnlyExec inp ps hnodup).roundView 2 p = ps.toFinset.image inp := by
  rw [(round2OnlyExec inp ps hnodup).roundView_eq_collected, round2OnlyExec_proj2]
  ext v
  rw [mem_collected_rwRun_iff]
  constructor
  · rintro ⟨q, tr₁, tr₂, htr, hwr, rfl⟩
    have hq_mem : RWEvent.write q ∈ ps.map RWEvent.write ++
        ps.flatMap (fun p => [(0 : Fin 3), 1, 2].map (RWEvent.read p)) := by
      rw [htr]; exact List.mem_append_left _ hwr
    rcases List.mem_append.mp hq_mem with hW | hR
    · obtain ⟨q', hq', hEq⟩ := List.mem_map.mp hW
      cases hEq
      exact Finset.mem_image.mpr ⟨q, List.mem_toFinset.mpr hq', rfl⟩
    · simp only [List.mem_flatMap, List.mem_map] at hR
      obtain ⟨_, -, _, -, h0⟩ := hR
      cases h0
  · intro hv
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    have hq_ps : q ∈ ps := List.mem_toFinset.mp hq
    have hrd_mem : RWEvent.read p q ∈
        ps.flatMap (fun r => [(0 : Fin 3), 1, 2].map (RWEvent.read r)) := by
      refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
      fin_cases q <;> simp
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hrd_mem
    refine ⟨q, ps.map RWEvent.write ++ l₁, l₂, ?_,
      List.mem_append_left _ (List.mem_map_of_mem hq_ps), rfl⟩
    rw [hl, List.append_assoc]

/-- **Counterexample 1 to literal Algorithm 5 (`main.tex`, lines 1599 and 1612)**:
in a genuine asynchronous execution where process `2` crashes before iteration `1` and processes
`0` and `1` both complete `WOScan(1, 2)` seeing `{0, 1}` (size `2 ≠ 3`), both processes reach
`IIS(1, 1)` (`k = 0, d = 1`) with `v_0 = 0` and `v_1 = 1`. The literal `d = 1` guards return
name `0` for BOTH processes, violating renaming (`{(0, 0), (1, 0)} ∉ renamingOutput`). -/
theorem literalAlgo5_collision_round1 :
    ∃ E : ISPrimeExec (Fin 3) (Fin 3) 2 id,
      (0 : Fin 3) ∈ E.roundParticipants 1 ∧
      (1 : Fin 3) ∈ E.roundParticipants 1 ∧
      literalAlgo5Guard 0 1 (0 : Fin 3) = some (0, 0) ∧
      literalAlgo5Guard 0 1 (1 : Fin 3) = some (1, 0) ∧
      ({(0, 0), (1, 0)} : Finset (Fin 3 × Fin 5)) ∉ renamingOutput := by
  let E := round2OnlyExec (id : Fin 3 → Fin 3) [0, 1] (by decide)
  have h0c : (0 : Fin 3) ∈ E.roundCompleted 2 :=
    round2OnlyExec_completed id [0, 1] (by decide) (by simp)
  have h1c : (1 : Fin 3) ∈ E.roundCompleted 2 :=
    round2OnlyExec_completed id [0, 1] (by decide) (by simp)
  have h0v : E.roundView 2 0 = {0, 1} := by
    rw [round2OnlyExec_view id [0, 1] (by decide) (by simp)]; decide
  have h1v : E.roundView 2 1 = {0, 1} := by
    rw [round2OnlyExec_view id [0, 1] (by decide) (by simp)]; decide
  refine ⟨E, ?_, ?_, rfl, rfl, ?_⟩
  · exact (E.mem_roundParticipants_of_lt (d := 1) (by decide)).mpr
      ⟨h0c, by change (E.roundView 2 0).card ≠ 3; rw [h0v]; decide⟩
  · exact (E.mem_roundParticipants_of_lt (d := 1) (by decide)).mpr
      ⟨h1c, by change (E.roundView 2 1).card ≠ 3; rw [h1v]; decide⟩
  · intro hmem
    have hname := (mem_renamingOutput_iff.mp hmem).2.2
    have heq := hname.eq_of_color_eq (Finset.mem_insert_self (0, 0) _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self (1, 0))) rfl
    exact absurd heq (by decide)

/-- Synchronous 3-process round-2 execution of `IS'(2)` on `Fin 3` with input `id`. -/
private def st0All : ISPrimeExec (Fin 3) (Fin 3) 2 id :=
  round2OnlyExec (id : Fin 3 → Fin 3) [0, 1, 2] (by decide)

/-- Every process outputs `(p, univ)` in `st0All`. -/
private theorem st0All_outputOf? (p : Fin 3) :
    st0All.outputOf? p = some ⟨p, Finset.univ⟩ := by
  have hpin : p ∈ ([0, 1, 2] : List (Fin 3)) := by fin_cases p <;> simp
  have hpc := round2OnlyExec_completed id [0, 1, 2] (by decide) hpin
  have hpv : st0All.roundView 2 p = Finset.univ := by
    rw [st0All, round2OnlyExec_view id [0, 1, 2] (by decide) hpin]
    decide
  exact st0All.outputOf?_eq_some_iff.mpr
    ⟨2, st0All.decidedAt_iff.mpr ⟨hpc, by rw [hpv]; decide⟩, by rw [hpv]⟩

/-- Level-1 input assignment `p ↦ (p, univ)` produced by `st0All`. -/
private def inp1All : Fin 3 → IterChVertex (Fin 3) (Fin 3) 1 :=
  fun p => ⟨p, Finset.univ⟩

/-- Assemble a 2-iteration `IISExec` whose first stage is `st0All` and whose second stage is
any `ISPrimeExec` on `inp1All`. -/
private def mkTwoStageExec
    (st1 : ISPrimeExec (Fin 3) (IterChVertex (Fin 3) (Fin 3) 1) 2 inp1All) :
    IISExec (Fin 3) (Fin 3) 2 2 id where
  stageInput := fun k => match k with | ⟨0, _⟩ => id | ⟨1, _⟩ => inp1All
  stage := fun k => match k with | ⟨0, _⟩ => st0All | ⟨1, _⟩ => st1
  input_zero := fun _ _ => rfl
  input_succ_of_decided := fun k hk p w hw => by
    have hk0 : k = 0 := by omega
    subst hk0
    have hw' : st0All.outputOf? p = some w := hw
    rw [st0All_outputOf? p] at hw'
    change inp1All p = w
    exact Option.some.inj hw'
  stage_active := fun k hk _ e _ => by
    have hk0 : k = 0 := by omega
    subst hk0
    change (st0All.outputOf? e.actor).isSome = true
    rw [st0All_outputOf? e.actor]
    rfl
  stageInput_proc := fun k hk _ => by
    have hk0 : k = 0 := by omega
    subst hk0
    rfl

/-- **Counterexample 2 to literal Algorithm 5 (`main.tex`, lines 1618 and 1635)**:
in a genuine 2-iteration execution where all three processes complete `WOScan(1, 2)` concurrently
(reaching iteration 2 with `v_0 = (0, {0,1,2})`, `v_1 = (1, {0,1,2})`, `v_2 = (2, {0,1,2})`),
process `0` decides `4` early and stops, and processes `1` and `2` both complete `WOScan(2, 2)`
seeing `{v1all, v2all}` (size `2 ≠ 3`), both processes reach `IIS(2, 1)` (`k = 1, d = 1`).
The literal `k = 2 ∧ d = 1` guards return name `3` for BOTH processes, violating renaming
(`{(1, 3), (2, 3)} ∉ renamingOutput`). -/
theorem literalAlgo5_collision_iter2 :
    ∃ E : IISExec (Fin 3) (Fin 3) 2 2 id,
      E.vertexAt 1 (by omega) 1 = v1all ∧
      E.vertexAt 1 (by omega) 2 = v2all ∧
      (1 : Fin 3) ∈ (E.stage ⟨1, by omega⟩).roundParticipants 1 ∧
      (2 : Fin 3) ∈ (E.stage ⟨1, by omega⟩).roundParticipants 1 ∧
      literalAlgo5Guard 1 1 v1all = some (1, 3) ∧
      literalAlgo5Guard 1 1 v2all = some (2, 3) ∧
      ({(1, 3), (2, 3)} : Finset (Fin 3 × Fin 5)) ∉ renamingOutput := by
  let st1 := round2OnlyExec inp1All [1, 2] (by decide)
  let E := mkTwoStageExec st1
  have h1c : (1 : Fin 3) ∈ st1.roundCompleted 2 :=
    round2OnlyExec_completed inp1All [1, 2] (by decide) (by simp)
  have h2c : (2 : Fin 3) ∈ st1.roundCompleted 2 :=
    round2OnlyExec_completed inp1All [1, 2] (by decide) (by simp)
  have h1v : st1.roundView 2 1 = {v1all, v2all} := by
    rw [round2OnlyExec_view inp1All [1, 2] (by decide) (by simp), v1all_eq, v2all_eq]
    ext x; simp [inp1All]
  have h2v : st1.roundView 2 2 = {v1all, v2all} := by
    rw [round2OnlyExec_view inp1All [1, 2] (by decide) (by simp), v1all_eq, v2all_eq]
    ext x; simp [inp1All]
  refine ⟨E, E.vertexAt_succ_of_outputOf? (j := 0) (by omega) (st0All_outputOf? 1),
    E.vertexAt_succ_of_outputOf? (j := 0) (by omega) (st0All_outputOf? 2), ?_, ?_, rfl, rfl, ?_⟩
  · exact (st1.mem_roundParticipants_of_lt (d := 1) (by decide)).mpr
      ⟨h1c, by change (st1.roundView 2 1).card ≠ 3; rw [h1v, Finset.card_pair (by decide)]; decide⟩
  · exact (st1.mem_roundParticipants_of_lt (d := 1) (by decide)).mpr
      ⟨h2c, by change (st1.roundView 2 2).card ≠ 3; rw [h2v, Finset.card_pair (by decide)]; decide⟩
  · intro hmem
    have hname := (mem_renamingOutput_iff.mp hmem).2.2
    have heq := hname.eq_of_color_eq (Finset.mem_insert_self (1, 3) _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self (2, 3))) rfl
    exact absurd heq (by decide)

/-- **Pre-increment `k` mismatch in literal Algorithm 5 (`main.tex`, line 1613)**:
after `WOScan(1, 1)` returns `v_1 = (1, {0, 1})` and recursively invokes `IIS(2, 2)`
(`k = 1, d = 2`), the exact descendant image is already the singleton `{(1, 1)}` (matching
`specializedRenamingGuard 1 2`), whereas `literalAlgo5Guard 1 2` returns `none` because line
1613 checks `k = 1` instead of `k = 2`. -/
theorem literalAlgo5_post_increment_k_mismatch :
    let v : IterChVertex (Fin 3) (Fin 3) 1 := ⟨1, {0, 1}⟩
    literalAlgo5Guard 1 2 v = none ∧
    specializedRenamingGuard 1 2 v = some (1, 1) ∧
    renamingDecision '' descendants id renamingInput 2 1 2 (by omega) v = {(1, 1)} := by
  let v : IterChVertex (Fin 3) (Fin 3) 1 := ⟨1, {0, 1}⟩
  have hv_mem : ({v} : Finset (IterChVertex (Fin 3) (Fin 3) 1)) ∈
      iterChromaticSubdiv id 1 renamingInput :=
    singleton_mem_ch1 (by decide)
  have hspec : specializedRenamingGuard 1 2 v = some (1, 1) :=
    specializedRenamingGuard_pair_gt 2 (by decide : (0 : Fin 3) < 1)
  exact ⟨rfl, hspec,
    (specializedRenamingGuard_iff_descendants 1 (by omega) 2 v (1, 1) hv_mem).mp hspec⟩

/-! ### Joint Non-Vacuity Witnesses for All Main Protocol Theorems -/

/-- **Joint witness for `th_ISprotocol`, `roundSchlegel_simplex`, and
`isPrimeOutputs_isImmediateSnapshot`**: a concrete crash-free 3-process execution of `IS'(2)`
with all 3 processes deciding synchronously in round `2` (`d = 2`), producing the central facet
`{(0, {0,1,2}), (1, {0,1,2}), (2, {0,1,2})} ∈ Ch(Δ²)`. -/
theorem witness_ISPrime_3proc :
    ∃ E : ISPrimeExec (Fin 3) (Fin 3) 2 id,
      isPrimeOutputs E = {v0all, v1all, v2all} ∧
      isPrimeOutputs E ∈ chromaticSubdiv (id : Fin 3 → Fin 3) renamingInput ∧
      IsImmediateSnapshot (simplexSnapshot (id : Fin 3 → Fin 3) (isPrimeOutputs E)) := by
  let E := round2OnlyExec (id : Fin 3 → Fin 3) [0, 1, 2] (by decide)
  have hout : ∀ p : Fin 3, E.outputOf? p = some ⟨p, Finset.univ⟩ := by
    intro p
    have hpin : p ∈ ([0, 1, 2] : List (Fin 3)) := by fin_cases p <;> simp
    have hpc := round2OnlyExec_completed id [0, 1, 2] (by decide) hpin
    have hpv : E.roundView 2 p = Finset.univ := by
      rw [round2OnlyExec_view id [0, 1, 2] (by decide) hpin]
      decide
    exact E.outputOf?_eq_some_iff.mpr
      ⟨2, E.decidedAt_iff.mpr ⟨hpc, by rw [hpv]; decide⟩, by rw [hpv]⟩
  have hset : isPrimeOutputs E = {v0all, v1all, v2all} := by
    ext w
    rw [mem_isPrimeOutputs_iff_outputOf? E, hout w.proc]
    simp only [Option.some.injEq, Finset.mem_insert, Finset.mem_singleton]
    rcases fin3_cases w.proc with hp | hp | hp
    · constructor
      · intro h; left; exact h.symm.trans (StepView.ext hp rfl)
      · rintro (rfl | rfl | rfl)
        · exact StepView.ext hp.symm rfl
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
    · constructor
      · intro h; right; left; exact h.symm.trans (StepView.ext hp rfl)
      · rintro (rfl | rfl | rfl)
        · exact absurd hp (by decide)
        · exact StepView.ext hp.symm rfl
        · exact absurd hp (by decide)
    · constructor
      · intro h; right; right; exact h.symm.trans (StepView.ext hp rfl)
      · rintro (rfl | rfl | rfl)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact StepView.ext hp.symm rfl
  have hmem : isPrimeOutputs E ∈ chromaticSubdiv (id : Fin 3 → Fin 3) renamingInput := by
    have h := th_ISprotocol (color := id) (by simp) (fun _ => rfl) E
      (hset ▸ Finset.insert_nonempty _ _)
    rw [renamingInput_eq]
    simpa using h
  have his : IsImmediateSnapshot (simplexSnapshot (id : Fin 3 → Fin 3) (isPrimeOutputs E)) := by
    refine isPrimeOutputs_isImmediateSnapshot (color := id) (by simp) (fun _ => rfl) E fun p => ?_
    refine ⟨⟨p, Finset.univ⟩, (mem_isPrimeOutputs_iff_outputOf? E).mpr (hout p), rfl⟩
  exact ⟨E, hset, hmem, his⟩

/-- **Joint witness for `th_IIS` and `iis_solves_coloredTask`**: a concrete 3-process
2-iteration execution of Algorithm 3 (`IIS`) on `renamingTask` where all 3 processes run
synchronously in both iterations, outputting the valid 3-process renaming simplex
`{(0, 4), (1, 2), (2, 1)} ∈ renamingTask.carrierMap univ`. -/
theorem witness_IIS_renaming_3proc :
    ∃ E : IISExec (Fin 3) (Fin 3) 2 2 id,
      E.decidedOutputs renamingDecision = {(0, 4), (1, 2), (2, 1)} ∧
      E.decidedOutputs renamingDecision ∈
        renamingTask.carrierMap (Finset.univ : Finset (Fin 3)) := by
  let st1 := round2OnlyExec inp1All [0, 1, 2] (by decide)
  let s1 : Finset (IterChVertex (Fin 3) (Fin 3) 1) := {v0all, v1all, v2all}
  have hs1_eq : (([0, 1, 2] : List (Fin 3)).toFinset).image inp1All = s1 := by
    ext x; simp [s1, inp1All, v0all_eq, v1all_eq, v2all_eq]
  have hs1_card : s1.card = 3 := by
    have h1 : v0all ∉ ({v1all, v2all} : Finset _) := by decide
    have h2 : v1all ≠ v2all := by decide
    simp [s1, Finset.card_insert_of_notMem h1, Finset.card_pair h2]
  have hst1_out : ∀ p : Fin 3, st1.outputOf? p = some ⟨p, s1⟩ := by
    intro p
    have hpin : p ∈ ([0, 1, 2] : List (Fin 3)) := by fin_cases p <;> simp
    have hpc := round2OnlyExec_completed inp1All [0, 1, 2] (by decide) hpin
    have hpv : st1.roundView 2 p = s1 := by
      rw [round2OnlyExec_view inp1All [0, 1, 2] (by decide) hpin, hs1_eq]
    exact st1.outputOf?_eq_some_iff.mpr
      ⟨2, st1.decidedAt_iff.mpr ⟨hpc, by rw [hpv, hs1_card]; decide⟩, by rw [hpv]⟩
  let E := mkTwoStageExec st1
  have hs1_chr : IsChromaticSimplex (iterChColor id) s1 := by
    refine isChromaticSimplex_iff.mpr fun x hx y hy hxy => ?_
    simp only [s1, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · rfl
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · rfl
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · rfl
  have hdec0 : renamingDecision ⟨0, s1⟩ = (0, 4) := by
    have hp : chromaticParent (iterChColor id)
        (⟨0, s1⟩ : IterChVertex (Fin 3) (Fin 3) 2) = v0all :=
      chromaticParent_eq_of_mem hs1_chr (by simp [s1]) rfl
    exact Prod.ext rfl (renamingName_of_parent_v0all hp)
  have hdec1 : renamingDecision ⟨1, s1⟩ = (1, 2) := by
    have hp : chromaticParent (iterChColor id)
        (⟨1, s1⟩ : IterChVertex (Fin 3) (Fin 3) 2) = v1all :=
      chromaticParent_eq_of_mem hs1_chr (by simp [s1]) rfl
    exact Prod.ext rfl (renamingName_of_both_proc1 hp ⟨by simp [s1], by simp [s1]⟩ rfl)
  have hdec2 : renamingDecision ⟨2, s1⟩ = (2, 1) := by
    have hp : chromaticParent (iterChColor id)
        (⟨2, s1⟩ : IterChVertex (Fin 3) (Fin 3) 2) = v2all :=
      chromaticParent_eq_of_mem hs1_chr (by simp [s1]) rfl
    exact Prod.ext rfl (renamingName_of_both_proc2 hp ⟨by simp [s1], by simp [s1]⟩ rfl)
  have hout_eq : E.decidedOutputs renamingDecision = {(0, 4), (1, 2), (2, 1)} := by
    ext y
    rw [E.decidedOutputs_eq, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwo : st1.outputOf? w.proc = some w := by
        have h := (E.mem_outputs_iff_outputOf? (color := id) (fun _ => rfl)).mp hw
        rwa [E.outputOf?_succ] at h
      rw [hst1_out w.proc] at hwo
      have hwEq : w = ⟨w.proc, s1⟩ := (Option.some.inj hwo).symm
      rcases fin3_cases w.proc with hp | hp | hp
      · rw [hwEq, hp, hdec0]; simp
      · rw [hwEq, hp, hdec1]; simp
      · rw [hwEq, hp, hdec2]; simp
    · intro hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · refine ⟨⟨0, s1⟩, (E.mem_outputs_iff_outputOf? (color := id) (fun _ => rfl)).mpr ?_, hdec0⟩
        rw [E.outputOf?_succ]; exact hst1_out 0
      · refine ⟨⟨1, s1⟩, (E.mem_outputs_iff_outputOf? (color := id) (fun _ => rfl)).mpr ?_, hdec1⟩
        rw [E.outputOf?_succ]; exact hst1_out 1
      · refine ⟨⟨2, s1⟩, (E.mem_outputs_iff_outputOf? (color := id) (fun _ => rfl)).mpr ?_, hdec2⟩
        rw [E.outputOf?_succ]; exact hst1_out 2
  have hσ : (Finset.univ.image (id : Fin 3 → Fin 3)) ∈ renamingTask.input := by
    rw [renamingTask_input]
    exact mem_simplex.mpr ⟨by simp, by simp⟩
  have hsol := iis_solves_coloredTask renamingDecision_isDecisionMap (by simp)
    (fun _ => by rw [renamingTask_colorIn]; rfl) hσ E (hout_eq ▸ Finset.insert_nonempty _ _)
  exact ⟨E, hout_eq, by simpa using hsol⟩

/-- **Joint witness for `optIIS_sound` and `optIIS_solves_coloredTask`**: a concrete 3-process
execution of Algorithm 4 (`algo:IISgenopt`) on `renamingTask` where all 3 processes complete
iteration 1 synchronously, process `0` decides `(0, 4)` early at `(k = 1, d = 2)` performing
**zero** shared-memory operations in iteration 2, and processes `1` and `2` finish iteration 2,
yielding a 3-process valid renaming output simplex in `renamingTask.carrierMap univ`. -/
theorem witness_OptIIS_renaming_3proc :
    ∃ O : OptIISExec (Fin 3) (Fin 3) (Fin 3 × Fin 5) 2 2 id renamingTask.colorIn
        renamingTask.input renamingDecision,
      O.decided = Finset.univ ∧
      O.stopIter 0 = 1 ∧
      O.decision 0 = (0, 4) ∧
      (∀ d : Fin 3, ∀ e : RWEvent (Fin 3),
        (d, e) ∈ (O.exec.stage ⟨1, by omega⟩).events → e.actor ≠ 0) ∧
      O.outputs.card = 3 ∧
      O.outputs ∈ renamingTask.carrierMap (Finset.univ : Finset (Fin 3)) := by
  let st1_r2 := round2OnlyExec inp1All [1, 2] (by decide)
  have h1c : (1 : Fin 3) ∈ st1_r2.roundCompleted 2 :=
    round2OnlyExec_completed inp1All [1, 2] (by decide) (by simp)
  have h2c : (2 : Fin 3) ∈ st1_r2.roundCompleted 2 :=
    round2OnlyExec_completed inp1All [1, 2] (by decide) (by simp)
  have h1v : st1_r2.roundView 2 1 = {v1all, v2all} := by
    rw [round2OnlyExec_view inp1All [1, 2] (by decide) (by simp), v1all_eq, v2all_eq]
    ext x; simp [inp1All]
  have h2v : st1_r2.roundView 2 2 = {v1all, v2all} := by
    rw [round2OnlyExec_view inp1All [1, 2] (by decide) (by simp), v1all_eq, v2all_eq]
    ext x; simp [inp1All]
  have h1elig : (1 : Fin 3) ∈ st1_r2.roundParticipants 1 :=
    (st1_r2.mem_roundParticipants_of_lt (d := 1) (by decide)).mpr
      ⟨h1c, by
        change (st1_r2.roundView 2 1).card ≠ 3
        rw [h1v, Finset.card_pair (by decide)]; decide⟩
  have h2elig : (2 : Fin 3) ∈ st1_r2.roundParticipants 1 :=
    (st1_r2.mem_roundParticipants_of_lt (d := 1) (by decide)).mpr
      ⟨h2c, by
        change (st1_r2.roundView 2 2).card ≠ 3
        rw [h2v, Finset.card_pair (by decide)]; decide⟩
  have hno_r01 : ∀ d' : Fin 3, d'.1 ≤ 1 → ∀ e ∈ st1_r2.projEvents d', False := by
    intro d' hd' e he
    have hmem := st1_r2.mem_projEvents_iff.mp he
    simp only [st1_r2, round2OnlyExec, round2OnlyEvents, List.mem_append, List.mem_map,
      List.mem_flatMap] at hmem
    rcases hmem with ⟨_, -, h0⟩ | ⟨_, -, _, -, h0⟩
    · have hval := congrArg Fin.val (Prod.mk.inj h0).1; simp at hval; omega
    · have hval := congrArg Fin.val (Prod.mk.inj h0).1; simp at hval; omega
  have hno0_r2 : ∀ d' : Fin 3, ∀ e : RWEvent (Fin 3),
      (d', e) ∈ st1_r2.events → e.actor ≠ 0 := by
    intro d' e he
    simp only [st1_r2, round2OnlyExec, round2OnlyEvents, List.mem_append, List.mem_map,
      List.mem_flatMap] at he
    rcases he with ⟨p, hp, h0⟩ | ⟨p, hp, _, -, h0⟩
    · cases (Prod.mk.inj h0).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> decide
    · cases (Prod.mk.inj h0).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rw [RWEvent.actor_read] <;> decide
  obtain ⟨st1_1, w1, hw1_out, -, -, -, hevs1, hother1⟩ :=
    st1_r2.exists_finishFrom (color := iterChColor id) (by simp) (fun _ => rfl) 1 1 (by omega)
      h1elig (fun d' hd' e he => (hno_r01 d' hd' e he).elim)
  have h2elig1 : (2 : Fin 3) ∈ st1_1.roundParticipants 1 := by
    rw [st1_1.mem_roundParticipants_of_lt (d := 1) (by decide)]
    change 2 ∈ st1_1.roundCompleted 2 ∧ (st1_1.roundView 2 2).card ≠ 3
    rw [(hother1 2 (by decide) 2).1, (hother1 2 (by decide) 2).2]
    exact (st1_r2.mem_roundParticipants_of_lt (d := 1) (by decide)).mp h2elig
  have h2fresh1 : ∀ d' : Fin 3, d'.1 ≤ 1 → ∀ e ∈ st1_1.projEvents d', e.actor ≠ 2 := by
    intro d' hd' e he
    rcases hevs1 d' e (st1_1.mem_projEvents_iff.mp he) with hprev | hact
    · exact (hno_r01 d' hd' e (st1_r2.mem_projEvents_iff.mpr hprev)).elim
    · rw [hact]; decide
  obtain ⟨st1_2, w2, hw2_out, -, -, -, hevs2, hother2⟩ :=
    st1_1.exists_finishFrom (color := iterChColor id) (by simp) (fun _ => rfl) 2 1 (by omega)
      h2elig1 h2fresh1
  have hno0_st1 : ∀ d' : Fin 3, ∀ e : RWEvent (Fin 3),
      (d', e) ∈ st1_2.events → e.actor ≠ 0 := by
    intro d' e he
    rcases hevs2 d' e he with h1 | h2
    · rcases hevs1 d' e h1 with hr2 | h1'
      · exact hno0_r2 d' e hr2
      · rw [h1']; decide
    · rw [h2]; decide
  have hw1_out2 : st1_2.outputOf? 1 = some w1 := by
    obtain ⟨d, hdec, hwDef⟩ := st1_1.outputOf?_eq_some_iff.mp hw1_out
    obtain ⟨hc, hcard⟩ := st1_1.decidedAt_iff.mp hdec
    have hc' : (1 : Fin 3) ∈ st1_2.roundCompleted d := (hother2 1 (by decide) d).1.mpr hc
    have hv' : st1_2.roundView d 1 = st1_1.roundView d 1 := (hother2 1 (by decide) d).2
    exact st1_2.outputOf?_eq_some_iff.mpr
      ⟨d, st1_2.decidedAt_iff.mpr ⟨hc', hv' ▸ hcard⟩, hv' ▸ hwDef⟩
  let E := mkTwoStageExec st1_2
  let stopIter : Fin 3 → ℕ := fun p => if p = 0 then 1 else 2
  let decision : Fin 3 → Fin 3 × Fin 5 := fun p =>
    match p with
    | 0 => (0, 4)
    | 1 => renamingDecision w1
    | 2 => renamingDecision w2
  have hsing_ch2 : ∀ w : IterChVertex (Fin 3) (Fin 3) 2, st1_2.outputOf? w.proc = some w →
      ({w} : Finset (IterChVertex (Fin 3) (Fin 3) 2)) ∈
        iterChromaticSubdiv id 2 renamingInput := by
    intro w hw
    have hw_out : w ∈ E.outputs := by
      refine (E.mem_outputs_iff_outputOf? (color := id) (fun _ => rfl)).mpr ?_
      rw [E.outputOf?_succ]
      exact hw
    rw [E.outputs_eq_stageOutputs] at hw_out
    have hmem := E.stageOutputs_mem (color := id) (by simp) (fun _ => rfl) 2 le_rfl ⟨w, hw_out⟩
    have himg : Finset.univ.image (fun x : Fin 3 => x) = Finset.univ := by simp
    rw [himg] at hmem
    exact ((iterChromaticSubdiv id 2 renamingInput).isRelLowerSet_faces hmem).2
      (Finset.singleton_subset_iff.mpr hw_out) (Finset.singleton_nonempty w)
  have hw1_proc : w1.proc = 1 := by
    obtain ⟨_, -, hDef⟩ := st1_1.outputOf?_eq_some_iff.mp hw1_out; rw [hDef]
  have hw2_proc : w2.proc = 2 := by
    obtain ⟨_, -, hDef⟩ := st1_2.outputOf?_eq_some_iff.mp hw2_out; rw [hDef]
  let O : OptIISExec (Fin 3) (Fin 3) (Fin 3 × Fin 5) 2 2 id renamingTask.colorIn
      renamingTask.input renamingDecision :=
    { exec := E
      decided := Finset.univ
      decision := decision
      stopIter := stopIter
      stopRound := fun _ => 2
      stopIter_le := fun p _ => by fin_cases p <;> simp [stopIter]
      stopRound_le := fun _ _ => le_rfl
      reached_prev := fun p _ j hj => by
        fin_cases p
        · have hj0 : j = 0 := by simp [stopIter] at hj; omega
          subst hj0
          change (st0All.outputOf? 0).isSome = true
          rw [st0All_outputOf? 0]; rfl
        · have hj1 : j = 1 := by simp [stopIter] at hj; omega
          subst hj1
          change (st1_2.outputOf? 1).isSome = true
          rw [hw1_out2]; rfl
        · have hj1 : j = 1 := by simp [stopIter] at hj; omega
          subst hj1
          change (st1_2.outputOf? 2).isSome = true
          rw [hw2_out]; rfl
      reached_round := fun p _ hlt => by
        fin_cases p
        · exact (E.stage ⟨1, hlt⟩).mem_roundParticipants_top 0
        · simp [stopIter] at hlt
        · simp [stopIter] at hlt
      stopped_cur := fun p _ hlt d' _ e he => by
        fin_cases p
        · exact hno0_st1 d' e ((E.stage ⟨1, hlt⟩).mem_projEvents_iff.mp he)
        · simp [stopIter] at hlt
        · simp [stopIter] at hlt
      stopped_later := fun p _ k' hk' => by
        fin_cases p
        · have : k'.1 < 2 := k'.2; simp [stopIter] at hk'; omega
        · have : k'.1 < 2 := k'.2; simp [stopIter] at hk'; omega
        · have : k'.1 < 2 := k'.2; simp [stopIter] at hk'; omega
      early_guard := fun p _ => by
        rw [renamingTask_colorIn, renamingTask_input]
        fin_cases p
        · change renamingDecision '' descendants id renamingInput 2 1 2 (by omega)
            (E.vertexAt 1 (by omega) 0) = {(0, 4)}
          rw [E.vertexAt_succ_of_outputOf? (j := 0) (by omega) (st0All_outputOf? 0)]
          exact (specializedRenamingGuard_iff_descendants 1 (by omega) 2 v0all (0, 4)
            (singleton_mem_ch1 (Finset.mem_univ _))).mp (specializedRenamingGuard_v0all 2)
        · change renamingDecision '' descendants id renamingInput 2 2 2 le_rfl
            (E.vertexAt 2 le_rfl 1) = {renamingDecision w1}
          rw [E.vertexAt_succ_of_outputOf? (j := 1) le_rfl hw1_out2]
          exact (specializedRenamingGuard_iff_descendants 2 le_rfl 2 w1
            (renamingDecision w1) (hsing_ch2 w1 (hw1_proc.symm ▸ hw1_out2))).mp rfl
        · change renamingDecision '' descendants id renamingInput 2 2 2 le_rfl
            (E.vertexAt 2 le_rfl 2) = {renamingDecision w2}
          rw [E.vertexAt_succ_of_outputOf? (j := 1) le_rfl hw2_out]
          exact (specializedRenamingGuard_iff_descendants 2 le_rfl 2 w2
            (renamingDecision w2) (hsing_ch2 w2 (hw2_proc.symm ▸ hw2_out))).mp rfl }
  have hσ : (Finset.univ.image (id : Fin 3 → Fin 3)) ∈ renamingTask.input := by
    rw [renamingTask_input]
    exact mem_simplex.mpr ⟨by simp, by simp⟩
  have hne : O.outputs.Nonempty := by
    rw [O.outputs_eq]
    exact ⟨(0, 4), Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hsol : O.outputs ∈ renamingTask.carrierMap (Finset.univ : Finset (Fin 3)) := by
    simpa using optIIS_solves_coloredTask renamingDecision_isDecisionMap (by simp)
      (fun _ => by rw [renamingTask_colorIn]; rfl) hσ O hne
  have hcard3 : O.outputs.card = 3 := by
    have hinj : Function.Injective decision := by
      intro p₁ p₂ heq
      have hfst : (decision p₁).1 = (decision p₂).1 := congrArg Prod.fst heq
      have hcol_d : ∀ p : Fin 3, (decision p).1 = p := fun p => by
        fin_cases p
        · rfl
        · exact hw1_proc
        · exact hw2_proc
      rw [hcol_d p₁, hcol_d p₂] at hfst
      exact hfst
    rw [O.outputs_eq]
    change (Finset.univ.image decision).card = 3
    rw [Finset.card_image_of_injective _ hinj]
    simp
  exact ⟨O, rfl, rfl, rfl, hno0_st1, hcard3, hsol⟩

end CounterexamplesAndWitnesses

end

end Papers.arxiv_1711_07135
