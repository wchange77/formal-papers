module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anherutowa Calvo, Dante K. Calvo,
   "Chronology as a Consistency Invariant in Composable Information Systems", arXiv:2601.03330,
   https://arxiv.org/abs/2601.03330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2601_03330.Defs

import Papers.arxiv_2601_03330.SoundResults

/-!
# Examples and Standing-Hypothesis Non-Vacuity Witnesses (`arXiv:2601.03330`)

This module formalizes the concrete examples and non-vacuity witness for Anherutowa Calvo and
Dante K. Calvo, *"Chronology as a Consistency Invariant in Composable Information Systems"*
(`arXiv:2601.03330`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Example 1 (`main.tex:388-397`)**: Two-site commuting tightening system `example1System`
  with independent events `e₁ ⊥ e₂`, diamond, empty chronology, and global consistency.
- **Standing-hypothesis non-vacuity witness (`standing_hypotheses_nonvacuity`)**: A finite
  6-world, 2-site, 3-event measured system `acyclicStrongSystem` simultaneously satisfying
  positive σ-finite measure, monotone tightening, non-vacuous diamond, measured global
  consistency, literal and strengthened branch determinacy, nontrivial acyclic strong influence
  `0 ⇒ 1`, strict partial order `Chronology`, a real-valued order-preserving clock, and strict
  information-clock increase.
- **Example 2 (`main.tex:400-419`)**: The literal cycle gadget `example2System`, proving
  `example2_not_monotoneTightening`, `example2_not_strongInfluence_ab`,
  `example2_not_strongInfluence_on_zero`, and `example2_not_globalConsistency`.
-/

public section

namespace Papers.arxiv_2601_03330

open MeasureTheory Set

/-! ### Example 1: Two-site tightening with commuting independent events (`main.tex:388-397`) -/

section Example1

private def ex1SetFst : Set (Bool × Bool) := {ω | ω.1 = false}

private def ex1SetSnd : Set (Bool × Bool) := {ω | ω.2 = false}

private def ex1Event1 : LocalEvent (Bool × Bool) (Fin 2) where
  support := {0}
  update R :=
    { record := fun i ↦ if i = 0 then R.record 0 ∩ ex1SetFst else R.record i
      measurable := fun _ ↦ (Set.toFinite _).measurableSet }
  local_eq R i hi := by
    have hne : i ≠ 0 := by simpa using hi
    simp [hne]

private def ex1Event2 : LocalEvent (Bool × Bool) (Fin 2) where
  support := {1}
  update R :=
    { record := fun i ↦ if i = 1 then R.record 1 ∩ ex1SetSnd else R.record i
      measurable := fun _ ↦ (Set.toFinite _).measurableSet }
  local_eq R i hi := by
    have hne : i ≠ 1 := by simpa using hi
    simp [hne]

/-- **Example 1 (`main.tex:388-397`)**: Two-site tightening system on `Ω = {0,1}²` with
independent events `e₁` (event `0`, tightening site `0` to `ω.1 = false`) and `e₂` (event `1`,
tightening site `1` to `ω.2 = false`). -/
def example1System : InformationSystem (Bool × Bool) (Fin 2) (Fin 2) where
  initial :=
    { record := fun _ ↦ Set.univ
      measurable := fun _ ↦ MeasurableSet.univ }
  event e := if e = 0 then ex1Event1 else ex1Event2

/-- Both events in Example 1 satisfy monotone tightening (`main.tex:391-394`). -/
theorem example1_monotoneTightening : example1System.IsMonotoneTightening := by
  rw [InformationSystem.isMonotoneTightening_iff]
  intro e
  rw [LocalEvent.isMonotoneTightening_iff]
  intro R i hi
  fin_cases e
  · have hi0 : i = 0 := by simpa [example1System, ex1Event1] using hi
    subst hi0
    simp [example1System, ex1Event1]
  · have hi1 : i = 1 := by simpa [example1System, ex1Event2] using hi
    subst hi1
    simp [example1System, ex1Event2]

/-- The two events in Example 1 are independent (`e₁ ⊥ e₂`, `main.tex:395`). -/
theorem example1_independent : example1System.Independent 0 1 := by
  rw [InformationSystem.independent_iff]
  simp [example1System, ex1Event1, ex1Event2]

/-- Example 1 satisfies the diamond property (`main.tex:395`). -/
theorem example1_hasDiamond : example1System.HasDiamond := by
  rw [InformationSystem.hasDiamond_iff]
  intro R _ e f hind
  rw [InformationSystem.independent_iff] at hind
  fin_cases e <;> fin_cases f
  · simp [example1System, ex1Event1] at hind
  · ext i ω
    fin_cases i <;> simp [example1System, ex1Event1, ex1Event2]
  · ext i ω
    fin_cases i <;> simp [example1System, ex1Event1, ex1Event2]
  · simp [example1System, ex1Event2] at hind

/-- Example 1 has no strong-influence edges and empty chronology (`main.tex:395`). -/
theorem example1_no_strongInfluence :
    (∀ e f, ¬ example1System.StrongInfluence e f) ∧
    (∀ e f, ¬ example1System.Chronology e f) := by
  have hno : ∀ e f, ¬ example1System.StrongInfluence e f := by
    intro e f hsf
    fin_cases e <;> fin_cases f
    · exact example1System.strongInfluence_irrefl example1_monotoneTightening.onReachable 0 hsf
    · exact example1System.strongInfluence_not_independent hsf example1_independent
    · exact example1System.strongInfluence_not_independent hsf example1_independent.symm
    · exact example1System.strongInfluence_irrefl example1_monotoneTightening.onReachable 1 hsf
  refine ⟨hno, ?_⟩
  intro e f hcf
  rw [InformationSystem.chronology_iff_transGen] at hcf
  cases hcf with
  | single h => exact hno _ _ h
  | tail _ h => exact hno _ _ h

/-- Example 1 has no weak-influence edges between distinct events (`main.tex:395`). -/
theorem example1_no_weakInfluence_of_ne {e f : Fin 2} (hne : e ≠ f) :
    ¬ example1System.WeakInfluence e f := by
  intro hwf
  fin_cases e <;> fin_cases f
  · exact hne rfl
  · exact example1System.weakInfluence_not_independent hwf example1_independent
  · exact example1System.weakInfluence_not_independent hwf example1_independent.symm
  · exact hne rfl

/-- Example 1 satisfies both set-theoretic and measured global consistency from the unconstrained
initial state (`main.tex:396`). -/
theorem example1_globalConsistency :
    example1System.GlobalConsistency ∧
    example1System.MeasuredGlobalConsistency Measure.count := by
  have hgs : example1System.GlobalConsistency := by
    rw [InformationSystem.globalConsistency_iff]
    intro R hR
    rw [InformationSystem.isReachable_iff] at hR
    rcases hR with ⟨w, rfl⟩
    rw [isGloballyConsistent_iff]
    refine ⟨(false, false), ?_⟩
    have hinv : ∀ u : List (Fin 2),
        (false, false) ∈ feasibleSet (example1System.execSeq u example1System.initial) := by
      intro u
      induction u using List.reverseRecOn with
      | nil =>
        simp [example1System, mem_feasibleSet]
      | append_singleton u e ih =>
        rw [mem_feasibleSet] at ih
        rw [InformationSystem.execSeq_append, InformationSystem.execSeq_cons,
          InformationSystem.execSeq_nil, mem_feasibleSet]
        intro i
        have h0 : (false, false) ∈ (example1System.execSeq u example1System.initial).record 0 :=
          ih 0
        have h1 : (false, false) ∈ (example1System.execSeq u example1System.initial).record 1 :=
          ih 1
        fin_cases e <;> fin_cases i
        · exact ⟨h0, rfl⟩
        · exact h1
        · exact h0
        · exact ⟨h1, rfl⟩
    exact hinv w
  exact ⟨hgs, example1System.measuredGlobalConsistency_count_iff.mpr hgs⟩

/-- Example 1 satisfies unrestricted branch determinacy (both set-theoretic and measured),
since it admits no strong influence. -/
theorem example1_hasUnrestrictedBranchDeterminacy :
    example1System.HasUnrestrictedBranchDeterminacy ∧
    example1System.HasMeasuredUnrestrictedBranchDeterminacy Measure.count := by
  constructor
  · rw [InformationSystem.hasUnrestrictedBranchDeterminacy_iff]
    intro e f R i B hsat
    exact False.elim (example1_no_strongInfluence.1 e f
      ((InformationSystem.strongInfluence_iff _).mpr ⟨R, i, B, hsat⟩))
  · rw [InformationSystem.hasMeasuredUnrestrictedBranchDeterminacy_iff]
    intro e f R i B hsat
    have hsat' :=
      (example1System.isMeasuredStrongInfluenceAt_count_iff (e := e) (f := f) (R := R)
        (i := i) (B := B)).mp hsat
    exact False.elim (example1_no_strongInfluence.1 e f
      ((InformationSystem.strongInfluence_iff _).mpr ⟨R, i, B, hsat'⟩))

end Example1

/-! ### Standing-hypothesis non-vacuity witness (acyclic strong influence) -/

section NonVacuityWitness

private abbrev AcycWorld := Fin 3 × Bool

private def aS0 : Set AcycWorld := {ω | ω.1 = 0}

private def aS01 : Set AcycWorld := {ω | ω.1 = 0 ∨ ω.1 = 1}

private def aS02 : Set AcycWorld := {ω | ω.1 = 0 ∨ ω.1 = 2}

private def aS1 : Set AcycWorld := {ω | ω.1 = 1}

private def aSfalse : Set AcycWorld := {ω | ω.2 = false}

private theorem aS0_ne_univ : aS0 ≠ Set.univ := by
  intro h
  have hmem : ((1 : Fin 3), false) ∈ aS0 := by rw [h]; trivial
  simp [aS0] at hmem

private theorem aS01_ne_univ : aS01 ≠ Set.univ := by
  intro h
  have hmem : ((2 : Fin 3), false) ∈ aS01 := by rw [h]; trivial
  simp [aS01] at hmem

private theorem aS02_ne_univ : aS02 ≠ Set.univ := by
  intro h
  have hmem : ((1 : Fin 3), false) ∈ aS02 := by rw [h]; trivial
  simp [aS02] at hmem

private theorem aS1_ne_univ : aS1 ≠ Set.univ := by
  intro h
  have hmem : ((0 : Fin 3), false) ∈ aS1 := by rw [h]; trivial
  simp [aS1] at hmem

private theorem aS0_ne_aS01 : aS0 ≠ aS01 := by
  intro h
  have hmem : ((1 : Fin 3), false) ∈ aS0 := by rw [h]; simp [aS01]
  simp [aS0] at hmem

private theorem aS02_ne_aS01 : aS02 ≠ aS01 := by
  intro h
  have hmem : ((2 : Fin 3), false) ∈ aS01 := by rw [← h]; simp [aS02]
  simp [aS01] at hmem

private theorem aS1_ne_aS01 : aS1 ≠ aS01 := by
  intro h
  have hmem : ((0 : Fin 3), false) ∈ aS1 := by rw [h]; simp [aS01]
  simp [aS1] at hmem

private noncomputable def aStepB (S : Set AcycWorld) : Set AcycWorld := by
  classical
  exact if S = Set.univ then aS02 else if S = aS01 then aS1 else S

private theorem aStepB_univ : aStepB Set.univ = aS02 := by
  classical simp [aStepB]

private theorem aStepB_aS01 : aStepB aS01 = aS1 := by
  classical simp [aStepB, aS01_ne_univ]

private theorem aStepB_aS02 : aStepB aS02 = aS02 := by
  classical simp [aStepB, aS02_ne_univ, aS02_ne_aS01]

private theorem aStepB_aS1 : aStepB aS1 = aS1 := by
  classical simp [aStepB, aS1_ne_univ, aS1_ne_aS01]

private theorem aStepB_aS0 : aStepB aS0 = aS0 := by
  classical simp [aStepB, aS0_ne_univ, aS0_ne_aS01]

private theorem aStepB_subset (S : Set AcycWorld) : aStepB S ⊆ S := by
  classical
  unfold aStepB
  split_ifs with h1 h2
  · rw [h1]; exact Set.subset_univ _
  · rw [h2]; intro ω hω; exact Or.inr hω
  · exact Subset.rfl

private def acycEventA : LocalEvent AcycWorld (Fin 2) where
  support := {0}
  update R :=
    { record := fun i ↦ if i = 0 then R.record 0 ∩ aS01 else R.record i
      measurable := fun _ ↦ (Set.toFinite _).measurableSet }
  local_eq R i hi := by
    have hne : i ≠ 0 := by simpa using hi
    simp [hne]

private noncomputable def acycEventB : LocalEvent AcycWorld (Fin 2) where
  support := {0}
  update R :=
    { record := fun i ↦ if i = 0 then aStepB (R.record 0) else R.record i
      measurable := fun _ ↦ (Set.toFinite _).measurableSet }
  local_eq R i hi := by
    have hne : i ≠ 0 := by simpa using hi
    simp [hne]

private def acycEventC : LocalEvent AcycWorld (Fin 2) where
  support := {1}
  update R :=
    { record := fun i ↦ if i = 1 then R.record 1 ∩ aSfalse else R.record i
      measurable := fun _ ↦ (Set.toFinite _).measurableSet }
  local_eq R i hi := by
    have hne : i ≠ 1 := by simpa using hi
    simp [hne]

/-- A non-degenerate 6-world, 2-site, 3-event composable information system with an acyclic
nontrivial strong-influence edge `0 ⇒ 1`, independent event `2` (`0 ⊥ 2`, `1 ⊥ 2`), monotone
tightening, diamond, measured GS, and strengthened BD. -/
noncomputable def acyclicStrongSystem : InformationSystem (Fin 3 × Bool) (Fin 2) (Fin 3) where
  initial :=
    { record := fun _ ↦ Set.univ
      measurable := fun _ ↦ MeasurableSet.univ }
  event e :=
    if e = 0 then acycEventA
    else if e = 1 then acycEventB
    else acycEventC

private theorem acyclicStrong_monotoneTightening :
    acyclicStrongSystem.IsMonotoneTightening := by
  rw [InformationSystem.isMonotoneTightening_iff]
  intro e
  rw [LocalEvent.isMonotoneTightening_iff]
  intro R i hi
  fin_cases e
  · have hi0 : i = 0 := by simpa [acyclicStrongSystem, acycEventA] using hi
    subst hi0
    simp [acyclicStrongSystem, acycEventA]
  · have hi0 : i = 0 := by simpa [acyclicStrongSystem, acycEventB] using hi
    subst hi0
    simpa [acyclicStrongSystem, acycEventB] using aStepB_subset (R.record 0)
  · have hi1 : i = 1 := by simpa [acyclicStrongSystem, acycEventC] using hi
    subst hi1
    simp [acyclicStrongSystem, acycEventC]

private theorem acyc_update_0_0 (R : RecordState (Fin 3 × Bool) (Fin 2)) :
    ((acyclicStrongSystem.event 0).update R).record 0 = R.record 0 ∩ aS01 := rfl

private theorem acyc_update_0_1 (R : RecordState (Fin 3 × Bool) (Fin 2)) :
    ((acyclicStrongSystem.event 0).update R).record 1 = R.record 1 := rfl

private theorem acyc_update_1_0 (R : RecordState (Fin 3 × Bool) (Fin 2)) :
    ((acyclicStrongSystem.event 1).update R).record 0 = aStepB (R.record 0) := rfl

private theorem acyc_update_1_1 (R : RecordState (Fin 3 × Bool) (Fin 2)) :
    ((acyclicStrongSystem.event 1).update R).record 1 = R.record 1 := rfl

private theorem acyc_update_2_0 (R : RecordState (Fin 3 × Bool) (Fin 2)) :
    ((acyclicStrongSystem.event 2).update R).record 0 = R.record 0 := rfl

private theorem acyc_update_2_1 (R : RecordState (Fin 3 × Bool) (Fin 2)) :
    ((acyclicStrongSystem.event 2).update R).record 1 = R.record 1 ∩ aSfalse := rfl

private theorem acyclicStrong_hasDiamond : acyclicStrongSystem.HasDiamond := by
  rw [InformationSystem.hasDiamond_iff]
  intro R _ e f hind
  rw [InformationSystem.independent_iff] at hind
  fin_cases e <;> fin_cases f <;>
    first
    | (simp [acyclicStrongSystem, acycEventA, acycEventB, acycEventC] at hind; done)
    | (ext i ω; fin_cases i <;>
        simp [acyclicStrongSystem, acycEventA, acycEventB, acycEventC])

private theorem aS02_inter_aS01 : aS02 ∩ aS01 = aS0 := by
  ext ω
  simp only [Set.mem_inter_iff, aS02, aS01, aS0, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact h1
    · exact h1
    · exact h2
    · exfalso; omega
  · intro h0
    exact ⟨Or.inl h0, Or.inl h0⟩

private theorem aS1_inter_aS01 : aS1 ∩ aS01 = aS1 := by
  ext ω
  simp only [Set.mem_inter_iff, aS1, aS01, Set.mem_ofPred_eq]
  tauto

private theorem aS0_inter_aS01 : aS0 ∩ aS01 = aS0 := by
  ext ω
  simp only [Set.mem_inter_iff, aS0, aS01, Set.mem_ofPred_eq]
  tauto

private theorem acyclicStrong_reachable_cases (w : List (Fin 3)) :
    let R := acyclicStrongSystem.execSeq w acyclicStrongSystem.initial
    (R.record 0 = Set.univ ∨ R.record 0 = aS01 ∨ R.record 0 = aS02 ∨
      R.record 0 = aS1 ∨ R.record 0 = aS0) ∧
    (R.record 1 = Set.univ ∨ R.record 1 = aSfalse) := by
  induction w using List.reverseRecOn with
  | nil => simp [acyclicStrongSystem]
  | append_singleton w e ih =>
    rcases ih with ⟨h0, h1⟩
    dsimp only
    rw [InformationSystem.execSeq_append, InformationSystem.execSeq_cons,
      InformationSystem.execSeq_nil]
    fin_cases e
    · have h0' : ((acyclicStrongSystem.event ((fun i ↦ i) ⟨0, by decide⟩)).update
          (acyclicStrongSystem.execSeq w acyclicStrongSystem.initial)).record 0 =
          (acyclicStrongSystem.execSeq w acyclicStrongSystem.initial).record 0 ∩ aS01 := rfl
      have h1' : ((acyclicStrongSystem.event ((fun i ↦ i) ⟨0, by decide⟩)).update
          (acyclicStrongSystem.execSeq w acyclicStrongSystem.initial)).record 1 =
          (acyclicStrongSystem.execSeq w acyclicStrongSystem.initial).record 1 := rfl
      rw [h0', h1']
      refine ⟨?_, h1⟩
      rcases h0 with h | h | h | h | h
      · rw [h, Set.univ_inter]; exact Or.inr (Or.inl rfl)
      · rw [h, Set.inter_self]; exact Or.inr (Or.inl rfl)
      · rw [h, aS02_inter_aS01]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · rw [h, aS1_inter_aS01]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [h, aS0_inter_aS01]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · have h0' : ((acyclicStrongSystem.event ((fun i ↦ i) ⟨1, by decide⟩)).update
          (acyclicStrongSystem.execSeq w acyclicStrongSystem.initial)).record 0 =
          aStepB ((acyclicStrongSystem.execSeq w acyclicStrongSystem.initial).record 0) := rfl
      have h1' : ((acyclicStrongSystem.event ((fun i ↦ i) ⟨1, by decide⟩)).update
          (acyclicStrongSystem.execSeq w acyclicStrongSystem.initial)).record 1 =
          (acyclicStrongSystem.execSeq w acyclicStrongSystem.initial).record 1 := rfl
      rw [h0', h1']
      refine ⟨?_, h1⟩
      rcases h0 with h | h | h | h | h
      · rw [h, aStepB_univ]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [h, aStepB_aS01]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [h, aStepB_aS02]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [h, aStepB_aS1]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [h, aStepB_aS0]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · have h0' : ((acyclicStrongSystem.event ((fun i ↦ i) ⟨2, by decide⟩)).update
          (acyclicStrongSystem.execSeq w acyclicStrongSystem.initial)).record 0 =
          (acyclicStrongSystem.execSeq w acyclicStrongSystem.initial).record 0 := rfl
      have h1' : ((acyclicStrongSystem.event ((fun i ↦ i) ⟨2, by decide⟩)).update
          (acyclicStrongSystem.execSeq w acyclicStrongSystem.initial)).record 1 =
          (acyclicStrongSystem.execSeq w acyclicStrongSystem.initial).record 1 ∩ aSfalse := rfl
      rw [h0', h1']
      refine ⟨h0, ?_⟩
      rcases h1 with h | h
      · rw [h, Set.univ_inter]; exact Or.inr rfl
      · rw [h, Set.inter_self]; exact Or.inr rfl

private theorem acyclicStrong_globalConsistency : acyclicStrongSystem.GlobalConsistency := by
  rw [InformationSystem.globalConsistency_iff]
  intro R hR
  rw [InformationSystem.isReachable_iff] at hR
  rcases hR with ⟨w, rfl⟩
  rw [isGloballyConsistent_iff]
  rcases acyclicStrong_reachable_cases w with ⟨h0, h1⟩
  have h1_mem : ∀ x : Fin 3, (x, false) ∈
      (acyclicStrongSystem.execSeq w acyclicStrongSystem.initial).record 1 := by
    intro x
    rcases h1 with h | h <;> simp [h, aSfalse]
  rcases h0 with h | h | h | h | h
  · refine ⟨(0, false), mem_feasibleSet.mpr fun i ↦ ?_⟩
    fin_cases i
    · simp [h]
    · exact h1_mem 0
  · refine ⟨(0, false), mem_feasibleSet.mpr fun i ↦ ?_⟩
    fin_cases i
    · simp [h, aS01]
    · exact h1_mem 0
  · refine ⟨(0, false), mem_feasibleSet.mpr fun i ↦ ?_⟩
    fin_cases i
    · simp [h, aS02]
    · exact h1_mem 0
  · refine ⟨(1, false), mem_feasibleSet.mpr fun i ↦ ?_⟩
    fin_cases i
    · simp [h, aS1]
    · exact h1_mem 1
  · refine ⟨(0, false), mem_feasibleSet.mpr fun i ↦ ?_⟩
    fin_cases i
    · simp [h, aS0]
    · exact h1_mem 0

private theorem acyclicStrong_site0_of_not_mem_one (w : List (Fin 3)) (h1 : (1 : Fin 3) ∉ w) :
    ((0 : Fin 3) ∉ w →
      (acyclicStrongSystem.execSeq w acyclicStrongSystem.initial).record 0 = Set.univ) ∧
    ((0 : Fin 3) ∈ w →
      (acyclicStrongSystem.execSeq w acyclicStrongSystem.initial).record 0 = aS01) := by
  induction w using List.reverseRecOn with
  | nil => simp [acyclicStrongSystem]
  | append_singleton w e ih =>
    have h1w : (1 : Fin 3) ∉ w := fun hw ↦ h1 (List.mem_append_left _ hw)
    rcases ih h1w with ⟨h0out, h0in⟩
    rw [InformationSystem.execSeq_append, InformationSystem.execSeq_cons,
      InformationSystem.execSeq_nil]
    fin_cases e
    · constructor
      · intro h0; exfalso; exact h0 (by simp)
      · intro _
        change ((acyclicStrongSystem.event 0).update _).record 0 = aS01
        rw [acyc_update_0_0]
        by_cases h0w : (0 : Fin 3) ∈ w
        · rw [h0in h0w, Set.inter_self]
        · rw [h0out h0w, Set.univ_inter]
    · exfalso; exact h1 (by simp)
    · constructor
      · intro h0
        have h0w : (0 : Fin 3) ∉ w := fun hw ↦ h0 (List.mem_append_left _ hw)
        change ((acyclicStrongSystem.event 2).update _).record 0 = Set.univ
        rw [acyc_update_2_0]
        exact h0out h0w
      · intro h0
        have h0w : (0 : Fin 3) ∈ w := by
          simp only [List.mem_append, List.mem_singleton] at h0
          rcases h0 with hw | heq
          · exact hw
          · exact absurd heq (by decide)
        change ((acyclicStrongSystem.event 2).update _).record 0 = aS01
        rw [acyc_update_2_0]
        exact h0in h0w

private theorem acyclicStrong_witness_class {e f : Fin 3}
    {R : RecordState (Fin 3 × Bool) (Fin 2)} {i : Fin 2} {B : Set (Fin 3 × Bool)}
    (hsat : acyclicStrongSystem.IsStrongInfluenceAt e f R i B) :
    i = 0 ∧ R.record 0 = Set.univ ∧ e = 0 ∧ f = 1 := by
  have hsat' := hsat
  rw [InformationSystem.isStrongInfluenceAt_iff, isExclusiveBranchPair_iff] at hsat'
  rcases hsat' with ⟨hR, hie, hif, _, hdisj, _, hne1⟩
  have hne_ef : e ≠ f := by
    intro heq; subst heq
    exact acyclicStrongSystem.strongInfluence_irrefl
      acyclicStrong_monotoneTightening.onReachable e
      ((InformationSystem.strongInfluence_iff _).mpr ⟨R, i, B, hsat⟩)
  have hcases : i = 0 ∧ ((e = 0 ∧ f = 1) ∨ (e = 1 ∧ f = 0)) := by
    fin_cases e <;> fin_cases f <;> fin_cases i <;>
      simp [acyclicStrongSystem, acycEventA, acycEventB, acycEventC] at hie hif hne_ef ⊢
  rcases hcases with ⟨rfl, hef⟩
  rw [InformationSystem.isReachable_iff] at hR
  rcases hR with ⟨w, rfl⟩
  rcases acyclicStrong_reachable_cases w with ⟨h0, _⟩
  let Rw := acyclicStrongSystem.execSeq w acyclicStrongSystem.initial
  change Rw.record 0 = Set.univ ∨ Rw.record 0 = aS01 ∨ Rw.record 0 = aS02 ∨
      Rw.record 0 = aS1 ∨ Rw.record 0 = aS0 at h0
  rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨rfl, ?_, rfl, rfl⟩
    rcases h0 with h | h | h | h | h
    · exact h
    · exfalso
      rcases hne1 with ⟨ω, hω⟩
      have hω0 : ω ∈ acyclicStrongSystem.branchZero 1 Rw 0 B := by
        rw [InformationSystem.mem_branchZero, acyc_update_1_0, h]
        rw [InformationSystem.mem_branchOne, acyc_update_1_0, acyc_update_0_0, h,
          Set.inter_self] at hω
        exact hω
      have hmem : ω ∈ acyclicStrongSystem.branchZero 1 Rw 0 B ∩
          acyclicStrongSystem.branchOne 0 1 Rw 0 B := ⟨hω0, hω⟩
      rw [hdisj] at hmem; exact hmem
    · exfalso
      rcases hne1 with ⟨ω, hω⟩
      have hω' : ω ∈ aS0 ∧ ω ∈ B := by
        rw [InformationSystem.mem_branchOne, acyc_update_1_0, acyc_update_0_0, h,
          aS02_inter_aS01, aStepB_aS0] at hω
        exact hω
      have hω0 : ω ∈ acyclicStrongSystem.branchZero 1 Rw 0 B := by
        rw [InformationSystem.mem_branchZero, acyc_update_1_0, h, aStepB_aS02]
        exact ⟨Or.inl hω'.1, hω'.2⟩
      have hmem : ω ∈ acyclicStrongSystem.branchZero 1 Rw 0 B ∩
          acyclicStrongSystem.branchOne 0 1 Rw 0 B := ⟨hω0, hω⟩
      rw [hdisj] at hmem; exact hmem
    · exfalso
      rcases hne1 with ⟨ω, hω⟩
      have hω0 : ω ∈ acyclicStrongSystem.branchZero 1 Rw 0 B := by
        rw [InformationSystem.mem_branchZero, acyc_update_1_0, h]
        rw [InformationSystem.mem_branchOne, acyc_update_1_0, acyc_update_0_0, h,
          aS1_inter_aS01] at hω
        exact hω
      have hmem : ω ∈ acyclicStrongSystem.branchZero 1 Rw 0 B ∩
          acyclicStrongSystem.branchOne 0 1 Rw 0 B := ⟨hω0, hω⟩
      rw [hdisj] at hmem; exact hmem
    · exfalso
      rcases hne1 with ⟨ω, hω⟩
      have hω0 : ω ∈ acyclicStrongSystem.branchZero 1 Rw 0 B := by
        rw [InformationSystem.mem_branchZero, acyc_update_1_0, h]
        rw [InformationSystem.mem_branchOne, acyc_update_1_0, acyc_update_0_0, h,
          aS0_inter_aS01] at hω
        exact hω
      have hmem : ω ∈ acyclicStrongSystem.branchZero 1 Rw 0 B ∩
          acyclicStrongSystem.branchOne 0 1 Rw 0 B := ⟨hω0, hω⟩
      rw [hdisj] at hmem; exact hmem
  · exfalso
    rcases hne1 with ⟨ω, hω⟩
    have hsub : ((acyclicStrongSystem.event 1).update Rw).record 0 ⊆ Rw.record 0 :=
      (acyclicStrongSystem.event 1).update_record_subset
        ((InformationSystem.isMonotoneTightening_iff _).mp acyclicStrong_monotoneTightening 1) _ 0
    have hω0 : ω ∈ acyclicStrongSystem.branchZero 0 Rw 0 B := by
      rw [InformationSystem.mem_branchZero, acyc_update_0_0]
      rw [InformationSystem.mem_branchOne, acyc_update_0_0] at hω
      exact ⟨⟨hsub hω.1.1, hω.1.2⟩, hω.2⟩
    have hmem : ω ∈ acyclicStrongSystem.branchZero 0 Rw 0 B ∩
        acyclicStrongSystem.branchOne 1 0 Rw 0 B := ⟨hω0, hω⟩
    rw [hdisj] at hmem
    exact hmem

/-- **Standing-hypothesis non-vacuity witness**: Exhibits a concrete non-degenerate finite
measured composable information system (`acyclicStrongSystem`) simultaneously satisfying all
standing hypotheses (positive σ-finite measure, monotone local tightening, non-vacuous diamond,
set-theoretic and measured GS, literal and strengthened BD) with a nontrivial acyclic
strong-influence edge `0 ⇒ 1`, strict partial order `Chronology`, real-valued clock `t : E → ℝ`,
and strictly increasing canonical information clock `I(R)`. -/
theorem standing_hypotheses_nonvacuity :
    0 < (Measure.count : Measure (Fin 3 × Bool)) Set.univ ∧
    acyclicStrongSystem.IsMonotoneTightening ∧
    acyclicStrongSystem.HasDiamond ∧
    acyclicStrongSystem.Independent 0 2 ∧
    acyclicStrongSystem.GlobalConsistency ∧
    acyclicStrongSystem.MeasuredGlobalConsistency Measure.count ∧
    acyclicStrongSystem.HasBranchDeterminacy ∧
    acyclicStrongSystem.HasMeasuredBranchDeterminacy Measure.count ∧
    acyclicStrongSystem.HasStrongBranchDeterminacy ∧
    acyclicStrongSystem.HasMeasuredStrongBranchDeterminacy Measure.count ∧
    acyclicStrongSystem.StrongInfluence 0 1 ∧
    acyclicStrongSystem.MeasuredStrongInfluence Measure.count 0 1 ∧
    ¬ acyclicStrongSystem.HasStrongCycle ∧
    IsStrictOrder (Fin 3) acyclicStrongSystem.Chronology ∧
    (∃ t : Fin 3 → ℝ, ∀ e f, acyclicStrongSystem.Chronology e f → t e < t f) ∧
    informationContent (Measure.count : Measure (Fin 3 × Bool)) acyclicStrongSystem.initial <
      informationContent (Measure.count : Measure (Fin 3 × Bool))
        ((acyclicStrongSystem.event 0).update acyclicStrongSystem.initial) := by
  have hsbd : acyclicStrongSystem.HasStrongBranchDeterminacy := by
    rw [InformationSystem.hasStrongBranchDeterminacy_iff]
    intro e f R i B hsat
    rcases acyclicStrong_witness_class hsat with ⟨rfl, hR0, rfl, rfl⟩
    rw [InformationSystem.isStrongBranchDeterminateAt_iff]
    intro h hf
    rcases acyclicStrong_site0_of_not_mem_one h hf with ⟨hout, hin⟩
    constructor
    · intro h0
      rw [InformationSystem.branchZero_eq_inter, InformationSystem.branchZero_eq_inter,
        acyc_update_1_0, acyc_update_1_0, hout h0, hR0]
    · intro h0
      rw [InformationSystem.branchZero_eq_inter, InformationSystem.branchOne_eq_inter,
        acyc_update_1_0, acyc_update_1_0, acyc_update_0_0, hin h0, hR0, Set.univ_inter]
  have hab : acyclicStrongSystem.StrongInfluence 0 1 := by
    rw [InformationSystem.strongInfluence_iff]
    refine ⟨acyclicStrongSystem.initial, 0, Set.univ, ?_⟩
    rw [InformationSystem.isStrongInfluenceAt_iff, isExclusiveBranchPair_iff]
    refine ⟨acyclicStrongSystem.isReachable_initial,
      by simp [acyclicStrongSystem, acycEventA],
      by simp [acyclicStrongSystem, acycEventB],
      MeasurableSet.univ, ?_, ?_, ?_⟩
    · ext ω
      simp [InformationSystem.mem_branchZero, InformationSystem.mem_branchOne,
        acyclicStrongSystem, acycEventA, acycEventB, aStepB_univ, aStepB_aS01, aS02, aS1]
      omega
    · refine ⟨(0, false), ?_⟩
      simp [InformationSystem.mem_branchZero, acyclicStrongSystem, acycEventB, aStepB_univ, aS02]
    · refine ⟨(1, false), ?_⟩
      simp [InformationSystem.mem_branchOne, acyclicStrongSystem, acycEventA, acycEventB,
        aStepB_aS01, aS1]
  have hchron_eq : ∀ e f, acyclicStrongSystem.Chronology e f → e = 0 ∧ f = 1 := by
    intro e f hcf
    rw [InformationSystem.chronology_iff_transGen] at hcf
    induction hcf with
    | single h =>
      rw [InformationSystem.strongInfluence_iff] at h
      rcases h with ⟨R, i, B, hsat⟩
      rcases acyclicStrong_witness_class hsat with ⟨_, _, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    | tail _ hbc ih =>
      rw [InformationSystem.strongInfluence_iff] at hbc
      rcases hbc with ⟨R, i, B, hsat⟩
      rcases acyclicStrong_witness_class hsat with ⟨_, _, h1, _⟩
      exact absurd (ih.2.symm.trans h1) (by decide)
  have hno_cyc : ¬ acyclicStrongSystem.HasStrongCycle := by
    rw [acyclicStrongSystem.hasStrongCycle_iff_exists_chronology_self
      acyclicStrong_monotoneTightening.onReachable]
    rintro ⟨e, he⟩
    have h := hchron_eq e e he
    exact absurd (h.1.symm.trans h.2) (by decide)
  have hstrict : IsStrictOrder (Fin 3) acyclicStrongSystem.Chronology :=
    (acyclicStrongSystem.chronology_isStrictOrder_iff_not_hasStrongCycle
      acyclicStrong_monotoneTightening.onReachable).mpr hno_cyc
  have hind02 : acyclicStrongSystem.Independent 0 2 := by
    rw [InformationSystem.independent_iff]
    simp [acyclicStrongSystem, acycEventA, acycEventC]
  have hclock_lt :
      informationContent (Measure.count : Measure (Fin 3 × Bool)) acyclicStrongSystem.initial <
      informationContent (Measure.count : Measure (Fin 3 × Bool))
        ((acyclicStrongSystem.event 0).update acyclicStrongSystem.initial) := by
    refine (acyclicStrongSystem.theorem_information_clock_monotone Measure.count 0
      ((InformationSystem.isMonotoneTightening_iff _).mp acyclicStrong_monotoneTightening 0)
      acyclicStrongSystem.initial).2 ?_
    have hS0 : feasibleSet acyclicStrongSystem.initial = (Finset.univ : Finset (Fin 3 × Bool)) := by
      ext ω
      simp [mem_feasibleSet, acyclicStrongSystem]
    let fS1 : Finset (Fin 3 × Bool) :=
      Finset.univ.filter (fun ω : Fin 3 × Bool ↦ ω.1 = 0 ∨ ω.1 = 1)
    have hS1 : feasibleSet ((acyclicStrongSystem.event 0).update acyclicStrongSystem.initial) =
        (fS1 : Set (Fin 3 × Bool)) := by
      ext ω
      simp only [mem_feasibleSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, fS1]
      constructor
      · intro h
        have h0 := h 0
        rw [acyc_update_0_0] at h0
        exact h0.2
      · intro h i
        fin_cases i
        · change ω ∈ Set.univ ∩ aS01
          exact ⟨trivial, h⟩
        · change ω ∈ Set.univ
          trivial
    rw [hS0, hS1, Measure.count_apply_finset, Measure.count_apply_finset]
    exact Nat.cast_lt.mpr (by decide : fS1.card < (Finset.univ : Finset (Fin 3 × Bool)).card)
  exact ⟨(InformationSystem.count_pos_iff_nonempty (Set.univ : Set (Fin 3 × Bool))).mpr
      ⟨(0, false), trivial⟩,
    acyclicStrong_monotoneTightening,
    acyclicStrong_hasDiamond,
    hind02,
    acyclicStrong_globalConsistency,
    acyclicStrongSystem.measuredGlobalConsistency_count_iff.mpr acyclicStrong_globalConsistency,
    acyclicStrong_hasDiamond.hasBranchDeterminacy,
    acyclicStrong_hasDiamond.hasMeasuredBranchDeterminacy Measure.count,
    hsbd,
    acyclicStrongSystem.hasMeasuredStrongBranchDeterminacy_count_iff.mpr hsbd,
    hab,
    acyclicStrongSystem.measuredStrongInfluence_count_iff.mpr hab,
    hno_cyc,
    hstrict,
    ⟨fun e ↦ (e.1 : ℝ), fun e f hcf ↦ by
      rcases hchron_eq e f hcf with ⟨rfl, rfl⟩
      simp⟩,
    hclock_lt⟩

end NonVacuityWitness

/-! ### Example 2: Literal cycle gadget (`main.tex:400-419`) and formal refutation -/

section Example2

private noncomputable def ex2StepA (S : Set Bool) : Set Bool := by
  classical
  exact if S = Set.univ then {false}
    else if S = {false} then {true}
    else if S = {true} then {true}
    else ∅

private noncomputable def ex2StepB (S : Set Bool) : Set Bool := by
  classical
  exact if S = Set.univ then {false}
    else if S = {false} then ∅
    else if S = {true} then {true}
    else ∅

private theorem bool_false_ne_univ : ({false} : Set Bool) ≠ Set.univ := by
  intro h
  have hmem : true ∈ ({false} : Set Bool) := by rw [h]; trivial
  simp at hmem

private theorem bool_true_ne_univ : ({true} : Set Bool) ≠ Set.univ := by
  intro h
  have hmem : false ∈ ({true} : Set Bool) := by rw [h]; trivial
  simp at hmem

private theorem bool_true_ne_false : ({true} : Set Bool) ≠ ({false} : Set Bool) := by
  intro h
  have hmem : true ∈ ({false} : Set Bool) := by rw [← h]; simp
  simp at hmem

private theorem bool_empty_ne_univ : (∅ : Set Bool) ≠ Set.univ := by
  intro h
  have hmem : false ∈ (∅ : Set Bool) := by rw [h]; trivial
  exact hmem

private theorem bool_empty_ne_false : (∅ : Set Bool) ≠ ({false} : Set Bool) := by
  intro h
  have hmem : false ∈ (∅ : Set Bool) := by rw [h]; simp
  exact hmem

private theorem bool_empty_ne_true : (∅ : Set Bool) ≠ ({true} : Set Bool) := by
  intro h
  have hmem : true ∈ (∅ : Set Bool) := by rw [h]; simp
  exact hmem

private theorem bool_set_cases (S : Set Bool) :
    S = Set.univ ∨ S = {false} ∨ S = {true} ∨ S = ∅ := by
  by_cases hf : false ∈ S <;> by_cases ht : true ∈ S
  · left; ext b; cases b <;> simp [hf, ht]
  · right; left; ext b; cases b <;> simp [hf, ht]
  · right; right; left; ext b; cases b <;> simp [hf, ht]
  · right; right; right; ext b; cases b <;> simp [hf, ht]

private theorem ex2StepA_univ : ex2StepA Set.univ = {false} := by
  classical
  unfold ex2StepA
  rw [ite_eq_left rfl]

private theorem ex2StepA_false : ex2StepA {false} = {true} := by
  classical
  unfold ex2StepA
  rw [ite_eq_right bool_false_ne_univ, ite_eq_left rfl]

private theorem ex2StepA_true : ex2StepA {true} = {true} := by
  classical
  unfold ex2StepA
  rw [ite_eq_right bool_true_ne_univ, ite_eq_right bool_true_ne_false, ite_eq_left rfl]

private theorem ex2StepA_empty : ex2StepA ∅ = ∅ := by
  classical
  unfold ex2StepA
  rw [ite_eq_right bool_empty_ne_univ, ite_eq_right bool_empty_ne_false,
    ite_eq_right bool_empty_ne_true]

private theorem ex2StepB_univ : ex2StepB Set.univ = {false} := by
  classical
  unfold ex2StepB
  rw [ite_eq_left rfl]

private theorem ex2StepB_false : ex2StepB {false} = ∅ := by
  classical
  unfold ex2StepB
  rw [ite_eq_right bool_false_ne_univ, ite_eq_left rfl]

private theorem ex2StepB_true : ex2StepB {true} = {true} := by
  classical
  unfold ex2StepB
  rw [ite_eq_right bool_true_ne_univ, ite_eq_right bool_true_ne_false, ite_eq_left rfl]

private theorem ex2StepB_empty : ex2StepB ∅ = ∅ := by
  classical
  unfold ex2StepB
  rw [ite_eq_right bool_empty_ne_univ, ite_eq_right bool_empty_ne_false,
    ite_eq_right bool_empty_ne_true]

private noncomputable def ex2EventA : LocalEvent Bool (Fin 1) where
  support := {0}
  update R :=
    { record := fun _ ↦ ex2StepA (R.record 0)
      measurable := fun _ ↦ (Set.toFinite _).measurableSet }
  local_eq _ i hi := by
    fin_cases i
    exact False.elim (hi (by simp))

private noncomputable def ex2EventB : LocalEvent Bool (Fin 1) where
  support := {0}
  update R :=
    { record := fun _ ↦ ex2StepB (R.record 0)
      measurable := fun _ ↦ (Set.toFinite _).measurableSet }
  local_eq _ i hi := by
    fin_cases i
    exact False.elim (hi (by simp))

/-- **Example 2 (`main.tex:400-419`)**: The literal single-site, two-world (`Ω = {0,1}` encoded
as `Bool` with `false = 0, true = 1`) cycle gadget with events `a` (`0`) and `b` (`1`). -/
noncomputable def example2System : InformationSystem Bool (Fin 1) (Fin 2) where
  initial :=
    { record := fun _ ↦ Set.univ
      measurable := fun _ ↦ MeasurableSet.univ }
  event e := if e = 0 then ex2EventA else ex2EventB

/-- **Refutation of Example 2 monotone-tightening claim (`main.tex:418`)**: Event `a` (`0`) is
*not* a monotone tightening, even on reachable states, because `{0} = (U_a(Ω))_1` is reachable
and `(U_a({0}))_1 = {1} ⊈ {0}`. -/
theorem example2_not_monotoneTightening :
    ¬ example2System.IsMonotoneTightening ∧ ¬ example2System.IsMonotoneTighteningOnReachable := by
  have hnot_reach : ¬ example2System.IsMonotoneTighteningOnReachable := by
    intro hmono
    rw [InformationSystem.isMonotoneTighteningOnReachable_iff] at hmono
    let R1 := (example2System.event 0).update example2System.initial
    have hR1 : example2System.IsReachable R1 := example2System.isReachable_initial.update 0
    have hsub := hmono 0 R1 hR1 0 (by simp [example2System, ex2EventA])
    have hR1_eq : R1.record 0 = {false} := by
      change ex2StepA Set.univ = {false}
      exact ex2StepA_univ
    have hR2_eq : ((example2System.event 0).update R1).record 0 = {true} := by
      change ex2StepA (R1.record 0) = {true}
      rw [hR1_eq, ex2StepA_false]
    have hmem : true ∈ ((example2System.event 0).update R1).record 0 := by
      rw [hR2_eq]
      exact Set.mem_singleton true
    have hcontra := hsub hmem
    rw [hR1_eq] at hcontra
    simp at hcontra
  exact ⟨fun h ↦ hnot_reach h.onReachable, hnot_reach⟩

/-- **Refutation of Example 2 strong-influence claim `a ⇒ b` (`main.tex:418`)**: In the literal
Example 2 system, `a ⇒ b` (`0 ⇒ 1`) fails for *every* reachable state `R` and *every*
observable `B ⊆ {0, 1}` (in both set-theoretic and measured senses). -/
theorem example2_not_strongInfluence_ab :
    ¬ example2System.StrongInfluence 0 1 ∧
    ¬ example2System.MeasuredStrongInfluence Measure.count 0 1 := by
  have hnot : ¬ example2System.StrongInfluence 0 1 := by
    intro hsf
    rw [InformationSystem.strongInfluence_iff] at hsf
    rcases hsf with ⟨R, i, B, hsat⟩
    rw [InformationSystem.isStrongInfluenceAt_iff, isExclusiveBranchPair_iff] at hsat
    rcases hsat with ⟨_, _, _, _, hdisj, hne0, hne1⟩
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    rcases bool_set_cases (R.record 0) with h | h | h | h
    · rcases hne1 with ⟨ω, hω⟩
      rw [InformationSystem.mem_branchOne] at hω
      have h1 : ((example2System.event 1).update
          ((example2System.event 0).update R)).record 0 = ∅ := by
        change ex2StepB (ex2StepA (R.record 0)) = ∅
        rw [h, ex2StepA_univ, ex2StepB_false]
      rw [h1] at hω
      exact hω.1
    · rcases hne0 with ⟨ω, hω⟩
      rw [InformationSystem.mem_branchZero] at hω
      have h0 : ((example2System.event 1).update R).record 0 = ∅ := by
        change ex2StepB (R.record 0) = ∅
        rw [h, ex2StepB_false]
      rw [h0] at hω
      exact hω.1
    · rcases hne0 with ⟨ω, hω⟩
      have h0 : ((example2System.event 1).update R).record 0 = {true} := by
        change ex2StepB (R.record 0) = {true}
        rw [h, ex2StepB_true]
      have h1 : ((example2System.event 1).update ((example2System.event 0).update R)).record 0 =
          {true} := by
        change ex2StepB (ex2StepA (R.record 0)) = {true}
        rw [h, ex2StepA_true, ex2StepB_true]
      have hω1 : ω ∈ example2System.branchOne 0 1 R 0 B := by
        rw [InformationSystem.mem_branchOne, h1]
        rw [InformationSystem.mem_branchZero, h0] at hω
        exact hω
      have hmem : ω ∈ example2System.branchZero 1 R 0 B ∩ example2System.branchOne 0 1 R 0 B :=
        ⟨hω, hω1⟩
      rw [hdisj] at hmem
      exact hmem
    · rcases hne0 with ⟨ω, hω⟩
      rw [InformationSystem.mem_branchZero] at hω
      have h0 : ((example2System.event 1).update R).record 0 = ∅ := by
        change ex2StepB (R.record 0) = ∅
        rw [h, ex2StepB_empty]
      rw [h0] at hω
      exact hω.1
  exact ⟨hnot, fun h ↦ hnot (example2System.measuredStrongInfluence_count_iff.mp h)⟩

/-- **Refutation of Example 2 observable `B = {0}` claim (`main.tex:418`)**: No pair of events
in Example 2 has a strong-influence witness on `B = {0}` (`{false}`), because two nonempty
subsets of the singleton `{0}` cannot be disjoint. -/
theorem example2_not_strongInfluence_on_zero (e f : Fin 2) (R : RecordState Bool (Fin 1)) :
    ¬ example2System.IsStrongInfluenceAt e f R 0 {false} ∧
    ¬ example2System.IsMeasuredStrongInfluenceAt Measure.count e f R 0 {false} := by
  have hnot : ¬ example2System.IsStrongInfluenceAt e f R 0 {false} := by
    intro hsat
    rw [InformationSystem.isStrongInfluenceAt_iff, isExclusiveBranchPair_iff] at hsat
    rcases hsat with ⟨_, _, _, _, hdisj, ⟨ω₀, hω₀⟩, ⟨ω₁, hω₁⟩⟩
    have h0eq : ω₀ = false := by
      have h := (InformationSystem.mem_branchZero example2System).mp hω₀
      simpa using h.2
    have h1eq : ω₁ = false := by
      have h := (InformationSystem.mem_branchOne example2System).mp hω₁
      simpa using h.2
    subst h0eq
    subst h1eq
    have hmem : false ∈ example2System.branchZero f R 0 {false} ∩
        example2System.branchOne e f R 0 {false} := ⟨hω₀, hω₁⟩
    rw [hdisj] at hmem
    exact hmem
  exact ⟨hnot, fun h ↦ hnot (example2System.isMeasuredStrongInfluenceAt_count_iff.mp h)⟩

/-- Executing `[a, b]` from the initial state in Example 2 reaches the empty feasible set,
confirming that global consistency (GS) fails (`main.tex:418`). -/
theorem example2_not_globalConsistency :
    ¬ example2System.GlobalConsistency ∧
    ¬ example2System.MeasuredGlobalConsistency Measure.count := by
  have hnot : ¬ example2System.GlobalConsistency := by
    intro hgs
    rw [InformationSystem.globalConsistency_iff] at hgs
    let R2 := example2System.execSeq [0, 1] example2System.initial
    have hR2 : example2System.IsReachable R2 :=
      (InformationSystem.isReachable_iff _).mpr ⟨[0, 1], rfl⟩
    have hcons := hgs R2 hR2
    rw [isGloballyConsistent_iff] at hcons
    rcases hcons with ⟨ω, hω⟩
    rw [mem_feasibleSet] at hω
    have h0 := hω 0
    have hR2_eq : R2.record 0 = ∅ := by
      dsimp only [R2]
      rw [InformationSystem.execSeq_cons, InformationSystem.execSeq_cons,
        InformationSystem.execSeq_nil]
      change ex2StepB (ex2StepA Set.univ) = ∅
      rw [ex2StepA_univ, ex2StepB_false]
    rw [hR2_eq] at h0
    exact h0
  exact ⟨hnot, fun h ↦ hnot h.globalConsistency⟩

end Example2

end Papers.arxiv_2601_03330

end
