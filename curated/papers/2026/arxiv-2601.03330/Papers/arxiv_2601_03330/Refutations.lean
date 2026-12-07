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
# Formal Refutations of Lemma 1, Lemma 2, Theorem 1, and Theorem 5 (`arXiv:2601.03330`)

This module proves compiling counterexamples and literal disproof theorems under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) for four compiled claims of Anherutowa
Calvo and Dante K. Calvo, *"Chronology as a Consistency Invariant in Composable Information
Systems"* (`arXiv:2601.03330`):

- **Lemma 1 (`lem:binaryweak`, `main.tex:251-263`)**: `lemma1CounterexampleSystem` and
  `refute_binary_witness_weakInfluence`.
- **Lemma 2 (`lem:cycle_inconsistent`, `main.tex:266-274`)**: `cycleCounterexampleSystem` and
  `refute_cycle_inconsistent`.
- **Theorem 1 (`thm:chronology`, `main.tex:297-310`)**: `refute_chronology_from_consistency`.
- **Theorem 5 (`thm:taxonomy`, `main.tex:371-383`)**: `refute_escape_taxonomy`.
-/

public section

namespace Papers.arxiv_2601_03330

open MeasureTheory Set

/-! ### Refutation of Lemma 1 (`lem:binaryweak`, `main.tex:251-263`) -/

section Lemma1Refutation

private def lem1SetFst : Set (Bool × Bool) := {ω | ω.1 = false}

private def lem1SetSnd : Set (Bool × Bool) := {ω | ω.2 = false}

private def lem1EventEF : LocalEvent (Bool × Bool) (Fin 2) where
  support := {0}
  update R :=
    { record := fun i ↦ if i = 0 then R.record 0 ∩ lem1SetFst else R.record i
      measurable := fun _ ↦ (Set.toFinite _).measurableSet }
  local_eq R i hi := by
    have hne : i ≠ 0 := by simpa using hi
    simp [hne]

private def lem1EventC : LocalEvent (Bool × Bool) (Fin 2) where
  support := {1}
  update R :=
    { record := fun i ↦ if i = 1 then R.record 1 ∩ lem1SetSnd else R.record i
      measurable := fun _ ↦ (Set.toFinite _).measurableSet }
  local_eq R i hi := by
    have hne : i ≠ 1 := by simpa using hi
    simp [hne]

/-- Counterexample system to literal Lemma 1 (`lem:binaryweak`, `main.tex:251-263`):
events `0` (`e`) and `1` (`f`) both intersect site `0` with `{ω | ω.1 = false}`, while event `2`
(`c`) tightens site `1` independently so that even the diamond axiom is non-vacuous. -/
def lemma1CounterexampleSystem : InformationSystem (Bool × Bool) (Fin 2) (Fin 3) where
  initial :=
    { record := fun _ ↦ Set.univ
      measurable := fun _ ↦ MeasurableSet.univ }
  event e := if e = 2 then lem1EventC else lem1EventEF

private theorem lemma1_monotoneTightening : lemma1CounterexampleSystem.IsMonotoneTightening := by
  rw [InformationSystem.isMonotoneTightening_iff]
  intro e
  rw [LocalEvent.isMonotoneTightening_iff]
  intro R i hi
  fin_cases e
  · have hi0 : i = 0 := by simpa [lemma1CounterexampleSystem, lem1EventEF] using hi
    subst hi0
    simp [lemma1CounterexampleSystem, lem1EventEF]
  · have hi0 : i = 0 := by simpa [lemma1CounterexampleSystem, lem1EventEF] using hi
    subst hi0
    simp [lemma1CounterexampleSystem, lem1EventEF]
  · have hi1 : i = 1 := by simpa [lemma1CounterexampleSystem, lem1EventC] using hi
    subst hi1
    simp [lemma1CounterexampleSystem, lem1EventC]

private theorem lemma1_hasDiamond : lemma1CounterexampleSystem.HasDiamond := by
  rw [InformationSystem.hasDiamond_iff]
  intro R _ e f hind
  rw [InformationSystem.independent_iff] at hind
  fin_cases e <;> fin_cases f <;>
    first
    | (simp [lemma1CounterexampleSystem, lem1EventEF, lem1EventC] at hind; done)
    | (ext i ω; fin_cases i <;> simp [lemma1CounterexampleSystem, lem1EventEF, lem1EventC])

private theorem lemma1_globalConsistency : lemma1CounterexampleSystem.GlobalConsistency := by
  rw [InformationSystem.globalConsistency_iff]
  intro R hR
  rw [InformationSystem.isReachable_iff] at hR
  rcases hR with ⟨w, rfl⟩
  rw [isGloballyConsistent_iff]
  refine ⟨(false, false), ?_⟩
  have hinv : ∀ u : List (Fin 3),
      (false, false) ∈
        feasibleSet (lemma1CounterexampleSystem.execSeq u lemma1CounterexampleSystem.initial) := by
    intro u
    induction u using List.reverseRecOn with
    | nil => simp [lemma1CounterexampleSystem, mem_feasibleSet]
    | append_singleton u e ih =>
      rw [mem_feasibleSet] at ih
      rw [InformationSystem.execSeq_append, InformationSystem.execSeq_cons,
        InformationSystem.execSeq_nil, mem_feasibleSet]
      intro i
      have h0 : (false, false) ∈
          (lemma1CounterexampleSystem.execSeq u lemma1CounterexampleSystem.initial).record 0 := ih 0
      have h1 : (false, false) ∈
          (lemma1CounterexampleSystem.execSeq u lemma1CounterexampleSystem.initial).record 1 := ih 1
      fin_cases e <;> fin_cases i
      · exact ⟨h0, rfl⟩
      · exact h1
      · exact ⟨h0, rfl⟩
      · exact h1
      · exact h0
      · exact ⟨h1, rfl⟩
  exact hinv w

private theorem lemma1_no_strongInfluence :
    ∀ e f R i B, ¬ lemma1CounterexampleSystem.IsStrongInfluenceAt e f R i B := by
  intro e f R i B hsat
  rw [InformationSystem.isStrongInfluenceAt_iff, isExclusiveBranchPair_iff] at hsat
  rcases hsat with ⟨_, hie, hif, _, hdisj, hne0, _⟩
  have heq : lemma1CounterexampleSystem.branchZero f R i B =
      lemma1CounterexampleSystem.branchOne e f R i B := by
    ext ω
    simp only [InformationSystem.mem_branchZero, InformationSystem.mem_branchOne]
    fin_cases e <;> fin_cases f <;> fin_cases i <;>
      simp [lemma1CounterexampleSystem, lem1EventEF, lem1EventC] at hie hif ⊢
  rw [← heq, Set.inter_self] at hdisj
  rcases hne0 with ⟨ω, hω⟩
  rw [hdisj] at hω
  exact hω

/-- **Disproof of Lemma 1 (`lem:binaryweak`, `main.tex:251-263`)**: Under all standing hypotheses
(positive σ-finite measure, monotone local tightening, non-vacuous diamond, measured global
consistency, and both literal and strengthened branch determinacy), measured weak influence
`e → f` between distinct events `e ≠ f` does *not* imply the existence of a reachable state `R`,
shared site `i`, and measurable observable `B` with positive-measure post-`f` symmetric
difference `((U_f(R))_i ∩ B) ∆ ((U_f(U_e(R)))_i ∩ B)`. -/
theorem refute_binary_witness_weakInfluence :
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
        (ι : Type) [Fintype ι] (E : Type) [Fintype E]
        (sys : InformationSystem Ω ι E) (e f : E),
        0 < μ Set.univ →
        sys.IsMonotoneTightening →
        sys.HasDiamond →
        (∃ a b, sys.Independent a b) →
        sys.GlobalConsistency →
        sys.MeasuredGlobalConsistency μ →
        sys.HasBranchDeterminacy →
        sys.HasMeasuredBranchDeterminacy μ →
        sys.HasStrongBranchDeterminacy →
        sys.HasMeasuredStrongBranchDeterminacy μ →
        e ≠ f →
        sys.MeasuredWeakInfluence μ e f →
        ∃ R i B, sys.IsReachable R ∧ i ∈ (sys.event e).support ∧
          i ∈ (sys.event f).support ∧ MeasurableSet B ∧
          0 < μ (symmDiff (sys.branchZero f R i B) (sys.branchOne e f R i B))) := by
  intro hclaim
  have hind : ∃ a b, lemma1CounterexampleSystem.Independent a b := by
    refine ⟨0, 2, ?_⟩
    rw [InformationSystem.independent_iff]
    simp [lemma1CounterexampleSystem, lem1EventEF, lem1EventC]
  have hsbd : lemma1CounterexampleSystem.HasStrongBranchDeterminacy := by
    rw [InformationSystem.hasStrongBranchDeterminacy_iff]
    intro a b R i B hsat
    exact False.elim (lemma1_no_strongInfluence a b R i B hsat)
  have hweak : lemma1CounterexampleSystem.MeasuredWeakInfluence Measure.count 0 1 := by
    rw [InformationSystem.measuredWeakInfluence_iff]
    refine ⟨lemma1CounterexampleSystem.initial, lemma1CounterexampleSystem.isReachable_initial,
      0, by simp [lemma1CounterexampleSystem, lem1EventEF],
      by simp [lemma1CounterexampleSystem, lem1EventEF], ?_⟩
    rw [InformationSystem.count_pos_iff_nonempty]
    refine ⟨(true, false), ?_⟩
    rw [Set.mem_symmDiff]
    refine Or.inr ⟨?_, ?_⟩
    · simp [InformationSystem.mem_writeEffect, lemma1CounterexampleSystem, lem1EventEF, lem1SetFst]
    · simp [InformationSystem.mem_writeEffect, lemma1CounterexampleSystem, lem1EventEF, lem1SetFst]
  rcases hclaim (Bool × Bool) Measure.count (Fin 2) (Fin 3) lemma1CounterexampleSystem 0 1
    ((InformationSystem.count_pos_iff_nonempty (Set.univ : Set (Bool × Bool))).mpr
      ⟨(false, false), trivial⟩)
    lemma1_monotoneTightening lemma1_hasDiamond hind
    lemma1_globalConsistency
    (lemma1CounterexampleSystem.measuredGlobalConsistency_count_iff.mpr lemma1_globalConsistency)
    lemma1_hasDiamond.hasBranchDeterminacy
    (lemma1_hasDiamond.hasMeasuredBranchDeterminacy Measure.count)
    hsbd
    (lemma1CounterexampleSystem.hasMeasuredStrongBranchDeterminacy_count_iff.mpr hsbd)
    (by decide) hweak with ⟨R, i, B, _, _, _, _, hpos⟩
  have heq : lemma1CounterexampleSystem.branchZero 1 R i B =
      lemma1CounterexampleSystem.branchOne 0 1 R i B := by
    ext ω
    simp only [InformationSystem.mem_branchZero, InformationSystem.mem_branchOne]
    fin_cases i <;> simp [lemma1CounterexampleSystem, lem1EventEF]
  rw [heq, symmDiff_self, Set.bot_eq_empty, measure_empty] at hpos
  exact lt_irrefl 0 hpos

end Lemma1Refutation

/-! ### 6-world counterexample to Lemma 2, Theorem 1, and Theorem 5 -/

section CycleRefutation

private abbrev World6 := Fin 3 × Bool

private def wS01 : Set World6 := {ω | ω.1 = 0 ∨ ω.1 = 1}

private def wS02 : Set World6 := {ω | ω.1 = 0 ∨ ω.1 = 2}

private def wS1 : Set World6 := {ω | ω.1 = 1}

private def wS2 : Set World6 := {ω | ω.1 = 2}

private def wSfalse : Set World6 := {ω | ω.2 = false}

private theorem wS01_ne_univ : wS01 ≠ Set.univ := by
  intro h
  have hmem : ((2 : Fin 3), false) ∈ wS01 := by rw [h]; trivial
  simp [wS01] at hmem

private theorem wS02_ne_univ : wS02 ≠ Set.univ := by
  intro h
  have hmem : ((1 : Fin 3), false) ∈ wS02 := by rw [h]; trivial
  simp [wS02] at hmem

private theorem wS1_ne_univ : wS1 ≠ Set.univ := by
  intro h
  have hmem : ((0 : Fin 3), false) ∈ wS1 := by rw [h]; trivial
  simp [wS1] at hmem

private theorem wS2_ne_univ : wS2 ≠ Set.univ := by
  intro h
  have hmem : ((0 : Fin 3), false) ∈ wS2 := by rw [h]; trivial
  simp [wS2] at hmem

private theorem wS01_ne_wS02 : wS01 ≠ wS02 := by
  intro h
  have hmem : ((1 : Fin 3), false) ∈ wS02 := by rw [← h]; simp [wS01]
  simp [wS02] at hmem

private theorem wS1_ne_wS02 : wS1 ≠ wS02 := by
  intro h
  have hmem : ((1 : Fin 3), false) ∈ wS02 := by rw [← h]; simp [wS1]
  simp [wS02] at hmem

private theorem wS2_ne_wS01 : wS2 ≠ wS01 := by
  intro h
  have hmem : ((2 : Fin 3), false) ∈ wS01 := by rw [← h]; simp [wS2]
  simp [wS01] at hmem

private theorem wS1_ne_wS01 : wS1 ≠ wS01 := by
  intro h
  have hmem : ((0 : Fin 3), false) ∈ wS1 := by rw [h]; simp [wS01]
  simp [wS1] at hmem

private theorem wS2_ne_wS02 : wS2 ≠ wS02 := by
  intro h
  have hmem : ((0 : Fin 3), false) ∈ wS2 := by rw [h]; simp [wS02]
  simp [wS2] at hmem

private noncomputable def stepA (S : Set World6) : Set World6 := by
  classical
  exact if S = Set.univ then wS01 else if S = wS02 then wS2 else S

private noncomputable def stepB (S : Set World6) : Set World6 := by
  classical
  exact if S = Set.univ then wS02 else if S = wS01 then wS1 else S

private theorem stepA_univ : stepA Set.univ = wS01 := by
  classical simp [stepA]

private theorem stepA_wS01 : stepA wS01 = wS01 := by
  classical simp [stepA, wS01_ne_univ, wS01_ne_wS02]

private theorem stepA_wS02 : stepA wS02 = wS2 := by
  classical simp [stepA, wS02_ne_univ]

private theorem stepA_wS1 : stepA wS1 = wS1 := by
  classical simp [stepA, wS1_ne_univ, wS1_ne_wS02]

private theorem stepA_wS2 : stepA wS2 = wS2 := by
  classical simp [stepA, wS2_ne_univ, wS2_ne_wS02]

private theorem stepB_univ : stepB Set.univ = wS02 := by
  classical simp [stepB]

private theorem stepB_wS02 : stepB wS02 = wS02 := by
  classical simp [stepB, wS02_ne_univ, wS01_ne_wS02.symm]

private theorem stepB_wS01 : stepB wS01 = wS1 := by
  classical simp [stepB, wS01_ne_univ]

private theorem stepB_wS1 : stepB wS1 = wS1 := by
  classical simp [stepB, wS1_ne_univ, wS1_ne_wS01]

private theorem stepB_wS2 : stepB wS2 = wS2 := by
  classical simp [stepB, wS2_ne_univ, wS2_ne_wS01]

private theorem stepA_subset (S : Set World6) : stepA S ⊆ S := by
  classical
  unfold stepA
  split_ifs with h1 h2
  · rw [h1]; exact Set.subset_univ _
  · rw [h2]; intro ω hω; exact Or.inr hω
  · exact Subset.rfl

private theorem stepB_subset (S : Set World6) : stepB S ⊆ S := by
  classical
  unfold stepB
  split_ifs with h1 h2
  · rw [h1]; exact Set.subset_univ _
  · rw [h2]; intro ω hω; exact Or.inr hω
  · exact Subset.rfl

private noncomputable def cycEventA : LocalEvent World6 (Fin 2) where
  support := {0}
  update R :=
    { record := fun i ↦ if i = 0 then stepA (R.record 0) else R.record i
      measurable := fun _ ↦ (Set.toFinite _).measurableSet }
  local_eq R i hi := by
    have hne : i ≠ 0 := by simpa using hi
    simp [hne]

private noncomputable def cycEventB : LocalEvent World6 (Fin 2) where
  support := {0}
  update R :=
    { record := fun i ↦ if i = 0 then stepB (R.record 0) else R.record i
      measurable := fun _ ↦ (Set.toFinite _).measurableSet }
  local_eq R i hi := by
    have hne : i ≠ 0 := by simpa using hi
    simp [hne]

private def cycEventC : LocalEvent World6 (Fin 2) where
  support := {1}
  update R :=
    { record := fun i ↦ if i = 1 then R.record 1 ∩ wSfalse else R.record i
      measurable := fun _ ↦ (Set.toFinite _).measurableSet }
  local_eq R i hi := by
    have hne : i ≠ 1 := by simpa using hi
    simp [hne]

/-- The 6-world, 2-site, 3-event counterexample system to Lemma 2 (`lem:cycle_inconsistent`),
Theorem 1 (`thm:chronology`), and Theorem 5 (`thm:taxonomy`). Events `0` (`a`) and `1` (`b`)
act on site `0` with exclusive branching `0 ⇒ 1 ⇒ 0`, while event `2` (`c`) acts independently
on site `1`. -/
noncomputable def cycleCounterexampleSystem : InformationSystem (Fin 3 × Bool) (Fin 2) (Fin 3) where
  initial :=
    { record := fun _ ↦ Set.univ
      measurable := fun _ ↦ MeasurableSet.univ }
  event e :=
    if e = 0 then cycEventA
    else if e = 1 then cycEventB
    else cycEventC

/-- All events of `cycleCounterexampleSystem` satisfy monotone tightening. -/
theorem cycleCounterexample_monotoneTightening :
    cycleCounterexampleSystem.IsMonotoneTightening := by
  rw [InformationSystem.isMonotoneTightening_iff]
  intro e
  rw [LocalEvent.isMonotoneTightening_iff]
  intro R i hi
  fin_cases e
  · have hi0 : i = 0 := by simpa [cycleCounterexampleSystem, cycEventA] using hi
    subst hi0
    simpa [cycleCounterexampleSystem, cycEventA] using stepA_subset (R.record 0)
  · have hi0 : i = 0 := by simpa [cycleCounterexampleSystem, cycEventB] using hi
    subst hi0
    simpa [cycleCounterexampleSystem, cycEventB] using stepB_subset (R.record 0)
  · have hi1 : i = 1 := by simpa [cycleCounterexampleSystem, cycEventC] using hi
    subst hi1
    simp [cycleCounterexampleSystem, cycEventC]

/-- `cycleCounterexampleSystem` has non-vacuous independent event pairs (`0 ⊥ 2` and `1 ⊥ 2`). -/
theorem cycleCounterexample_independent :
    cycleCounterexampleSystem.Independent 0 2 ∧ cycleCounterexampleSystem.Independent 1 2 := by
  constructor <;>
    (rw [InformationSystem.independent_iff];
     simp [cycleCounterexampleSystem, cycEventA, cycEventB, cycEventC])

private theorem cyc_update_0_0 (R : RecordState World6 (Fin 2)) :
    ((cycleCounterexampleSystem.event 0).update R).record 0 = stepA (R.record 0) := rfl

private theorem cyc_update_0_1 (R : RecordState World6 (Fin 2)) :
    ((cycleCounterexampleSystem.event 0).update R).record 1 = R.record 1 := rfl

private theorem cyc_update_1_0 (R : RecordState World6 (Fin 2)) :
    ((cycleCounterexampleSystem.event 1).update R).record 0 = stepB (R.record 0) := rfl

private theorem cyc_update_1_1 (R : RecordState World6 (Fin 2)) :
    ((cycleCounterexampleSystem.event 1).update R).record 1 = R.record 1 := rfl

private theorem cyc_update_2_0 (R : RecordState World6 (Fin 2)) :
    ((cycleCounterexampleSystem.event 2).update R).record 0 = R.record 0 := rfl

private theorem cyc_update_2_1 (R : RecordState World6 (Fin 2)) :
    ((cycleCounterexampleSystem.event 2).update R).record 1 = R.record 1 ∩ wSfalse := rfl

/-- `cycleCounterexampleSystem` satisfies the diamond property. -/
theorem cycleCounterexample_hasDiamond : cycleCounterexampleSystem.HasDiamond := by
  rw [InformationSystem.hasDiamond_iff]
  intro R _ e f hind
  rw [InformationSystem.independent_iff] at hind
  fin_cases e <;> fin_cases f <;>
    first
    | (simp [cycleCounterexampleSystem, cycEventA, cycEventB, cycEventC] at hind; done)
    | (ext i ω; fin_cases i <;>
        simp [cycleCounterexampleSystem, cycEventA, cycEventB, cycEventC])

private theorem cycleCounterexample_reachable_cases (w : List (Fin 3)) :
    let R := cycleCounterexampleSystem.execSeq w cycleCounterexampleSystem.initial
    (R.record 0 = Set.univ ∨ R.record 0 = wS01 ∨ R.record 0 = wS02 ∨
      R.record 0 = wS1 ∨ R.record 0 = wS2) ∧
    (R.record 1 = Set.univ ∨ R.record 1 = wSfalse) := by
  induction w using List.reverseRecOn with
  | nil => simp [cycleCounterexampleSystem]
  | append_singleton w e ih =>
    rcases ih with ⟨h0, h1⟩
    dsimp only
    rw [InformationSystem.execSeq_append, InformationSystem.execSeq_cons,
      InformationSystem.execSeq_nil]
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by fin_cases e <;> simp) with rfl | rfl | rfl
    · rw [cyc_update_0_0, cyc_update_0_1]
      refine ⟨?_, h1⟩
      rcases h0 with h | h | h | h | h
      · rw [h, stepA_univ]; exact Or.inr (Or.inl rfl)
      · rw [h, stepA_wS01]; exact Or.inr (Or.inl rfl)
      · rw [h, stepA_wS02]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · rw [h, stepA_wS1]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [h, stepA_wS2]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rw [cyc_update_1_0, cyc_update_1_1]
      refine ⟨?_, h1⟩
      rcases h0 with h | h | h | h | h
      · rw [h, stepB_univ]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [h, stepB_wS01]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [h, stepB_wS02]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [h, stepB_wS1]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [h, stepB_wS2]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rw [cyc_update_2_0, cyc_update_2_1]
      refine ⟨h0, ?_⟩
      rcases h1 with h | h
      · rw [h, Set.univ_inter]; exact Or.inr rfl
      · rw [h, Set.inter_self]; exact Or.inr rfl

/-- `cycleCounterexampleSystem` satisfies both set-theoretic and measured global consistency
(GS). -/
theorem cycleCounterexample_globalConsistency :
    cycleCounterexampleSystem.GlobalConsistency ∧
    cycleCounterexampleSystem.MeasuredGlobalConsistency Measure.count := by
  have hgs : cycleCounterexampleSystem.GlobalConsistency := by
    rw [InformationSystem.globalConsistency_iff]
    intro R hR
    rw [InformationSystem.isReachable_iff] at hR
    rcases hR with ⟨w, rfl⟩
    rw [isGloballyConsistent_iff]
    rcases cycleCounterexample_reachable_cases w with ⟨h0, h1⟩
    have h1_mem : ∀ x : Fin 3, (x, false) ∈
        (cycleCounterexampleSystem.execSeq w cycleCounterexampleSystem.initial).record 1 := by
      intro x
      rcases h1 with h | h <;> simp [h, wSfalse]
    rcases h0 with h | h | h | h | h
    · refine ⟨(0, false), mem_feasibleSet.mpr fun i ↦ ?_⟩
      fin_cases i
      · simp [h]
      · exact h1_mem 0
    · refine ⟨(0, false), mem_feasibleSet.mpr fun i ↦ ?_⟩
      fin_cases i
      · simp [h, wS01]
      · exact h1_mem 0
    · refine ⟨(0, false), mem_feasibleSet.mpr fun i ↦ ?_⟩
      fin_cases i
      · simp [h, wS02]
      · exact h1_mem 0
    · refine ⟨(1, false), mem_feasibleSet.mpr fun i ↦ ?_⟩
      fin_cases i
      · simp [h, wS1]
      · exact h1_mem 1
    · refine ⟨(2, false), mem_feasibleSet.mpr fun i ↦ ?_⟩
      fin_cases i
      · simp [h, wS2]
      · exact h1_mem 2
  exact ⟨hgs, cycleCounterexampleSystem.measuredGlobalConsistency_count_iff.mpr hgs⟩

private theorem cycleCounterexample_site0_of_not_mem_one (w : List (Fin 3)) (h1 : (1 : Fin 3) ∉ w) :
    ((0 : Fin 3) ∉ w →
      (cycleCounterexampleSystem.execSeq w cycleCounterexampleSystem.initial).record 0 =
        Set.univ) ∧
    ((0 : Fin 3) ∈ w →
      (cycleCounterexampleSystem.execSeq w cycleCounterexampleSystem.initial).record 0 = wS01) := by
  induction w using List.reverseRecOn with
  | nil => simp [cycleCounterexampleSystem]
  | append_singleton w e ih =>
    have h1w : (1 : Fin 3) ∉ w := fun hw ↦ h1 (List.mem_append_left _ hw)
    rcases ih h1w with ⟨h0out, h0in⟩
    rw [InformationSystem.execSeq_append, InformationSystem.execSeq_cons,
      InformationSystem.execSeq_nil]
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by fin_cases e <;> simp) with rfl | rfl | rfl
    · constructor
      · intro h0; exfalso; exact h0 (by simp)
      · intro _
        rw [cyc_update_0_0]
        by_cases h0w : (0 : Fin 3) ∈ w
        · rw [h0in h0w, stepA_wS01]
        · rw [h0out h0w, stepA_univ]
    · exfalso; exact h1 (by simp)
    · rw [cyc_update_2_0]
      constructor
      · intro h0
        have h0w : (0 : Fin 3) ∉ w := fun hw ↦ h0 (List.mem_append_left _ hw)
        exact h0out h0w
      · intro h0
        have h0w : (0 : Fin 3) ∈ w := by
          simp only [List.mem_append, List.mem_singleton] at h0
          rcases h0 with hw | heq
          · exact hw
          · exact absurd heq (by decide)
        exact h0in h0w

private theorem cycleCounterexample_site0_of_not_mem_zero (w : List (Fin 3))
    (h0 : (0 : Fin 3) ∉ w) :
    ((1 : Fin 3) ∉ w →
      (cycleCounterexampleSystem.execSeq w cycleCounterexampleSystem.initial).record 0 =
        Set.univ) ∧
    ((1 : Fin 3) ∈ w →
      (cycleCounterexampleSystem.execSeq w cycleCounterexampleSystem.initial).record 0 = wS02) := by
  induction w using List.reverseRecOn with
  | nil => simp [cycleCounterexampleSystem]
  | append_singleton w e ih =>
    have h0w : (0 : Fin 3) ∉ w := fun hw ↦ h0 (List.mem_append_left _ hw)
    rcases ih h0w with ⟨h1out, h1in⟩
    rw [InformationSystem.execSeq_append, InformationSystem.execSeq_cons,
      InformationSystem.execSeq_nil]
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by fin_cases e <;> simp) with rfl | rfl | rfl
    · exfalso; exact h0 (by simp)
    · constructor
      · intro h1; exfalso; exact h1 (by simp)
      · intro _
        rw [cyc_update_1_0]
        by_cases h1w : (1 : Fin 3) ∈ w
        · rw [h1in h1w, stepB_wS02]
        · rw [h1out h1w, stepB_univ]
    · rw [cyc_update_2_0]
      constructor
      · intro h1
        have h1w : (1 : Fin 3) ∉ w := fun hw ↦ h1 (List.mem_append_left _ hw)
        exact h1out h1w
      · intro h1
        have h1w : (1 : Fin 3) ∈ w := by
          simp only [List.mem_append, List.mem_singleton] at h1
          rcases h1 with hw | heq
          · exact hw
          · exact absurd heq (by decide)
        exact h1in h1w

private theorem cycleCounterexample_witness_class {e f : Fin 3} {R : RecordState World6 (Fin 2)}
    {i : Fin 2} {B : Set World6}
    (hsat : cycleCounterexampleSystem.IsStrongInfluenceAt e f R i B) :
    i = 0 ∧ R.record 0 = Set.univ ∧ ((e = 0 ∧ f = 1) ∨ (e = 1 ∧ f = 0)) := by
  have hsat' := hsat
  rw [InformationSystem.isStrongInfluenceAt_iff, isExclusiveBranchPair_iff] at hsat'
  rcases hsat' with ⟨hR, hie, hif, _, hdisj, _, hne1⟩
  have hne_ef : e ≠ f := by
    intro heq
    subst heq
    exact cycleCounterexampleSystem.strongInfluence_irrefl
      cycleCounterexample_monotoneTightening.onReachable e
      ((InformationSystem.strongInfluence_iff _).mpr ⟨R, i, B, hsat⟩)
  have hcases : i = 0 ∧ ((e = 0 ∧ f = 1) ∨ (e = 1 ∧ f = 0)) := by
    fin_cases e <;> fin_cases f <;> fin_cases i <;>
      simp [cycleCounterexampleSystem, cycEventA, cycEventB, cycEventC] at hie hif hne_ef ⊢
  rcases hcases with ⟨rfl, hef⟩
  rw [InformationSystem.isReachable_iff] at hR
  rcases hR with ⟨w, rfl⟩
  rcases cycleCounterexample_reachable_cases w with ⟨h0, _⟩
  refine ⟨rfl, ?_, hef⟩
  set Rw := cycleCounterexampleSystem.execSeq w cycleCounterexampleSystem.initial
  rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h0 with h | h | h | h | h
    · exact h
    · exfalso
      rcases hne1 with ⟨ω, hω⟩
      have hmem : ω ∈ cycleCounterexampleSystem.branchZero 1 Rw 0 B ∩
          cycleCounterexampleSystem.branchOne 0 1 Rw 0 B := by
        refine ⟨?_, hω⟩
        rw [InformationSystem.mem_branchZero, cyc_update_1_0, h]
        rw [InformationSystem.mem_branchOne, cyc_update_1_0, cyc_update_0_0, h, stepA_wS01] at hω
        exact hω
      rw [hdisj] at hmem; exact hmem
    · exfalso
      rcases hne1 with ⟨ω, hω⟩
      have hmem : ω ∈ cycleCounterexampleSystem.branchZero 1 Rw 0 B ∩
          cycleCounterexampleSystem.branchOne 0 1 Rw 0 B := by
        refine ⟨?_, hω⟩
        rw [InformationSystem.mem_branchZero, cyc_update_1_0, h, stepB_wS02]
        rw [InformationSystem.mem_branchOne, cyc_update_1_0, cyc_update_0_0, h,
          stepA_wS02, stepB_wS2] at hω
        exact ⟨Or.inr hω.1, hω.2⟩
      rw [hdisj] at hmem; exact hmem
    · exfalso
      rcases hne1 with ⟨ω, hω⟩
      have hmem : ω ∈ cycleCounterexampleSystem.branchZero 1 Rw 0 B ∩
          cycleCounterexampleSystem.branchOne 0 1 Rw 0 B := by
        refine ⟨?_, hω⟩
        rw [InformationSystem.mem_branchZero, cyc_update_1_0, h]
        rw [InformationSystem.mem_branchOne, cyc_update_1_0, cyc_update_0_0, h, stepA_wS1] at hω
        exact hω
      rw [hdisj] at hmem; exact hmem
    · exfalso
      rcases hne1 with ⟨ω, hω⟩
      have hmem : ω ∈ cycleCounterexampleSystem.branchZero 1 Rw 0 B ∩
          cycleCounterexampleSystem.branchOne 0 1 Rw 0 B := by
        refine ⟨?_, hω⟩
        rw [InformationSystem.mem_branchZero, cyc_update_1_0, h]
        rw [InformationSystem.mem_branchOne, cyc_update_1_0, cyc_update_0_0, h, stepA_wS2] at hω
        exact hω
      rw [hdisj] at hmem; exact hmem
  · rcases h0 with h | h | h | h | h
    · exact h
    · exfalso
      rcases hne1 with ⟨ω, hω⟩
      have hmem : ω ∈ cycleCounterexampleSystem.branchZero 0 Rw 0 B ∩
          cycleCounterexampleSystem.branchOne 1 0 Rw 0 B := by
        refine ⟨?_, hω⟩
        rw [InformationSystem.mem_branchZero, cyc_update_0_0, h, stepA_wS01]
        rw [InformationSystem.mem_branchOne, cyc_update_0_0, cyc_update_1_0, h,
          stepB_wS01, stepA_wS1] at hω
        exact ⟨Or.inr hω.1, hω.2⟩
      rw [hdisj] at hmem; exact hmem
    · exfalso
      rcases hne1 with ⟨ω, hω⟩
      have hmem : ω ∈ cycleCounterexampleSystem.branchZero 0 Rw 0 B ∩
          cycleCounterexampleSystem.branchOne 1 0 Rw 0 B := by
        refine ⟨?_, hω⟩
        rw [InformationSystem.mem_branchZero, cyc_update_0_0, h]
        rw [InformationSystem.mem_branchOne, cyc_update_0_0, cyc_update_1_0, h, stepB_wS02] at hω
        exact hω
      rw [hdisj] at hmem; exact hmem
    · exfalso
      rcases hne1 with ⟨ω, hω⟩
      have hmem : ω ∈ cycleCounterexampleSystem.branchZero 0 Rw 0 B ∩
          cycleCounterexampleSystem.branchOne 1 0 Rw 0 B := by
        refine ⟨?_, hω⟩
        rw [InformationSystem.mem_branchZero, cyc_update_0_0, h]
        rw [InformationSystem.mem_branchOne, cyc_update_0_0, cyc_update_1_0, h, stepB_wS1] at hω
        exact hω
      rw [hdisj] at hmem; exact hmem
    · exfalso
      rcases hne1 with ⟨ω, hω⟩
      have hmem : ω ∈ cycleCounterexampleSystem.branchZero 0 Rw 0 B ∩
          cycleCounterexampleSystem.branchOne 1 0 Rw 0 B := by
        refine ⟨?_, hω⟩
        rw [InformationSystem.mem_branchZero, cyc_update_0_0, h]
        rw [InformationSystem.mem_branchOne, cyc_update_0_0, cyc_update_1_0, h, stepB_wS2] at hω
        exact hω
      rw [hdisj] at hmem; exact hmem

/-- `cycleCounterexampleSystem` satisfies strengthened first-execution branch determinacy (in both
set-theoretic and measured settings), in addition to literal trace-equivalence branch
determinacy. -/
theorem cycleCounterexample_hasStrongBranchDeterminacy :
    cycleCounterexampleSystem.HasStrongBranchDeterminacy ∧
    cycleCounterexampleSystem.HasMeasuredStrongBranchDeterminacy Measure.count := by
  have hsbd : cycleCounterexampleSystem.HasStrongBranchDeterminacy := by
    rw [InformationSystem.hasStrongBranchDeterminacy_iff]
    intro e f R i B hsat
    rcases cycleCounterexample_witness_class hsat with ⟨rfl, hR0, hef⟩
    rw [InformationSystem.isStrongBranchDeterminateAt_iff]
    intro h hf
    rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases cycleCounterexample_site0_of_not_mem_one h hf with ⟨hout, hin⟩
      constructor
      · intro h0
        rw [InformationSystem.branchZero_eq_inter, InformationSystem.branchZero_eq_inter,
          cyc_update_1_0, cyc_update_1_0, hout h0, hR0]
      · intro h0
        rw [InformationSystem.branchZero_eq_inter, InformationSystem.branchOne_eq_inter,
          cyc_update_1_0, cyc_update_1_0, cyc_update_0_0, hin h0, hR0, stepA_univ]
    · rcases cycleCounterexample_site0_of_not_mem_zero h hf with ⟨hout, hin⟩
      constructor
      · intro h1
        rw [InformationSystem.branchZero_eq_inter, InformationSystem.branchZero_eq_inter,
          cyc_update_0_0, cyc_update_0_0, hout h1, hR0]
      · intro h1
        rw [InformationSystem.branchZero_eq_inter, InformationSystem.branchOne_eq_inter,
          cyc_update_0_0, cyc_update_0_0, cyc_update_1_0, hin h1, hR0, stepB_univ]
  exact ⟨hsbd, cycleCounterexampleSystem.hasMeasuredStrongBranchDeterminacy_count_iff.mpr hsbd⟩

/-- `cycleCounterexampleSystem` admits a strong-influence 2-cycle `0 ⇒ 1 ⇒ 0` (both set-theoretic
and measured). -/
theorem cycleCounterexample_hasStrongCycle :
    cycleCounterexampleSystem.StrongInfluence 0 1 ∧
    cycleCounterexampleSystem.StrongInfluence 1 0 ∧
    cycleCounterexampleSystem.HasStrongCycle ∧
    cycleCounterexampleSystem.HasMeasuredStrongCycle Measure.count := by
  have hab : cycleCounterexampleSystem.StrongInfluence 0 1 := by
    rw [InformationSystem.strongInfluence_iff]
    refine ⟨cycleCounterexampleSystem.initial, 0, Set.univ, ?_⟩
    rw [InformationSystem.isStrongInfluenceAt_iff, isExclusiveBranchPair_iff]
    refine ⟨cycleCounterexampleSystem.isReachable_initial,
      by simp [cycleCounterexampleSystem, cycEventA],
      by simp [cycleCounterexampleSystem, cycEventB],
      MeasurableSet.univ, ?_, ?_, ?_⟩
    · ext ω
      simp only [Set.mem_inter_iff, InformationSystem.mem_branchZero,
        InformationSystem.mem_branchOne, Set.mem_empty_iff_false, iff_false, not_and]
      rw [cyc_update_1_0, cyc_update_1_0, cyc_update_0_0]
      have hinit : cycleCounterexampleSystem.initial.record 0 = Set.univ := rfl
      rw [hinit, stepA_univ, stepB_univ, stepB_wS01]
      simp only [wS02, wS1, Set.mem_ofPred_eq, Set.mem_univ, and_true]
      omega
    · refine ⟨(0, false), ?_⟩
      rw [InformationSystem.mem_branchZero, cyc_update_1_0]
      have hinit : cycleCounterexampleSystem.initial.record 0 = Set.univ := rfl
      rw [hinit, stepB_univ]
      simp [wS02]
    · refine ⟨(1, false), ?_⟩
      rw [InformationSystem.mem_branchOne, cyc_update_1_0, cyc_update_0_0]
      have hinit : cycleCounterexampleSystem.initial.record 0 = Set.univ := rfl
      rw [hinit, stepA_univ, stepB_wS01]
      simp [wS1]
  have hba : cycleCounterexampleSystem.StrongInfluence 1 0 := by
    rw [InformationSystem.strongInfluence_iff]
    refine ⟨cycleCounterexampleSystem.initial, 0, Set.univ, ?_⟩
    rw [InformationSystem.isStrongInfluenceAt_iff, isExclusiveBranchPair_iff]
    refine ⟨cycleCounterexampleSystem.isReachable_initial,
      by simp [cycleCounterexampleSystem, cycEventB],
      by simp [cycleCounterexampleSystem, cycEventA],
      MeasurableSet.univ, ?_, ?_, ?_⟩
    · ext ω
      simp only [Set.mem_inter_iff, InformationSystem.mem_branchZero,
        InformationSystem.mem_branchOne, Set.mem_empty_iff_false, iff_false, not_and]
      rw [cyc_update_0_0, cyc_update_0_0, cyc_update_1_0]
      have hinit : cycleCounterexampleSystem.initial.record 0 = Set.univ := rfl
      rw [hinit, stepB_univ, stepA_univ, stepA_wS02]
      simp only [wS01, wS2, Set.mem_ofPred_eq, Set.mem_univ, and_true]
      omega
    · refine ⟨(0, false), ?_⟩
      rw [InformationSystem.mem_branchZero, cyc_update_0_0]
      have hinit : cycleCounterexampleSystem.initial.record 0 = Set.univ := rfl
      rw [hinit, stepA_univ]
      simp [wS01]
    · refine ⟨(2, false), ?_⟩
      rw [InformationSystem.mem_branchOne, cyc_update_0_0, cyc_update_1_0]
      have hinit : cycleCounterexampleSystem.initial.record 0 = Set.univ := rfl
      rw [hinit, stepB_univ, stepA_wS02]
      simp [wS2]
  have hcyc : cycleCounterexampleSystem.HasStrongCycle := by
    rw [InformationSystem.hasStrongCycle_iff]
    refine ⟨2, le_rfl, fun j ↦ if j.1 = 0 then 0 else 1, ?_⟩
    intro j
    fin_cases j
    · simpa using hab
    · simpa using hba
  exact ⟨hab, hba, hcyc, cycleCounterexampleSystem.hasMeasuredStrongCycle_count_iff.mpr hcyc⟩

/-- **Disproof of Lemma 2 (`lem:cycle_inconsistent`, `main.tex:266-274`)**: Monotone tightening,
non-vacuous diamond, both set-theoretic and measured global consistency invariance (GS), and
both literal and strengthened first-execution branch determinacy (BD) do *not* rule out a
strong-influence cycle (in either the set-theoretic or measured setting). -/
theorem refute_cycle_inconsistent :
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
        (ι : Type) [Fintype ι] (E : Type) [Fintype E]
        (sys : InformationSystem Ω ι E),
        0 < μ Set.univ →
        sys.IsMonotoneTightening →
        sys.HasDiamond →
        (∃ a b, sys.Independent a b) →
        sys.GlobalConsistency →
        sys.MeasuredGlobalConsistency μ →
        sys.HasBranchDeterminacy →
        sys.HasMeasuredBranchDeterminacy μ →
        sys.HasStrongBranchDeterminacy →
        sys.HasMeasuredStrongBranchDeterminacy μ →
        ¬ sys.HasStrongCycle ∧ ¬ sys.HasMeasuredStrongCycle μ) := by
  intro hclaim
  have hres := hclaim World6 Measure.count (Fin 2) (Fin 3) cycleCounterexampleSystem
    ((InformationSystem.count_pos_iff_nonempty (Set.univ : Set World6)).mpr ⟨(0, false), trivial⟩)
    cycleCounterexample_monotoneTightening
    cycleCounterexample_hasDiamond
    ⟨0, 2, cycleCounterexample_independent.1⟩
    cycleCounterexample_globalConsistency.1
    cycleCounterexample_globalConsistency.2
    cycleCounterexample_hasDiamond.hasBranchDeterminacy
    (cycleCounterexample_hasDiamond.hasMeasuredBranchDeterminacy Measure.count)
    cycleCounterexample_hasStrongBranchDeterminacy.1
    cycleCounterexample_hasStrongBranchDeterminacy.2
  exact hres.1 cycleCounterexample_hasStrongCycle.2.2.1

/-- **Disproof of Theorem 1 (`thm:chronology`, `main.tex:297-310`)**: The four hypotheses of
Theorem 1 (monotone local tightening, non-vacuous diamond, set-theoretic and measured GS, and
both literal and strengthened BD) do *not* force acyclicity of strong influence, nor that
`Chronology` / `MeasuredChronology` is a strict partial order, nor the existence of a
real-valued order-preserving function `t : E → ℝ`. -/
theorem refute_chronology_from_consistency :
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
        (ι : Type) [Fintype ι] (E : Type) [Fintype E]
        (sys : InformationSystem Ω ι E),
        0 < μ Set.univ →
        sys.IsMonotoneTightening →
        sys.HasDiamond →
        (∃ a b, sys.Independent a b) →
        sys.GlobalConsistency →
        sys.MeasuredGlobalConsistency μ →
        sys.HasBranchDeterminacy →
        sys.HasMeasuredBranchDeterminacy μ →
        sys.HasStrongBranchDeterminacy →
        sys.HasMeasuredStrongBranchDeterminacy μ →
        (¬ sys.HasStrongCycle) ∨
        IsStrictOrder E sys.Chronology ∨
        IsStrictOrder E (sys.MeasuredChronology μ) ∨
        (∃ t : E → ℝ, ∀ e f, sys.Chronology e f → t e < t f) ∨
        (∃ t : E → ℝ, ∀ e f, sys.MeasuredChronology μ e f → t e < t f)) := by
  intro hclaim
  have hself : cycleCounterexampleSystem.Chronology 0 0 :=
    (InformationSystem.Chronology.single cycleCounterexample_hasStrongCycle.1).trans
      (InformationSystem.Chronology.single cycleCounterexample_hasStrongCycle.2.1)
  have hmself : cycleCounterexampleSystem.MeasuredChronology Measure.count 0 0 :=
    cycleCounterexampleSystem.measuredChronology_count_iff.mpr hself
  have hres := hclaim World6 Measure.count (Fin 2) (Fin 3) cycleCounterexampleSystem
    ((InformationSystem.count_pos_iff_nonempty (Set.univ : Set World6)).mpr ⟨(0, false), trivial⟩)
    cycleCounterexample_monotoneTightening
    cycleCounterexample_hasDiamond
    ⟨0, 2, cycleCounterexample_independent.1⟩
    cycleCounterexample_globalConsistency.1
    cycleCounterexample_globalConsistency.2
    cycleCounterexample_hasDiamond.hasBranchDeterminacy
    (cycleCounterexample_hasDiamond.hasMeasuredBranchDeterminacy Measure.count)
    cycleCounterexample_hasStrongBranchDeterminacy.1
    cycleCounterexample_hasStrongBranchDeterminacy.2
  rcases hres with hacyc | hst | hmst | ⟨t, ht⟩ | ⟨t, ht⟩
  · exact hacyc cycleCounterexample_hasStrongCycle.2.2.1
  · exact hst.irrefl 0 hself
  · exact hmst.irrefl 0 hmself
  · exact lt_irrefl (t 0) (ht 0 0 hself)
  · exact lt_irrefl (t 0) (ht 0 0 hmself)

/-- **Disproof of Theorem 5 (`thm:taxonomy`, `main.tex:371-383`)**: A model admitting a
strong-influence cycle (in both set-theoretic and measured senses) without global inconsistency
need *not* violate any of (1) global consistency (GS), (2) diamond, (3) monotone information
writing, or (4) branch determinacy (literal or strengthened). -/
theorem refute_escape_taxonomy :
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
        (ι : Type) [Fintype ι] (E : Type) [Fintype E]
        (sys : InformationSystem Ω ι E),
        0 < μ Set.univ →
        sys.HasStrongCycle →
        sys.HasMeasuredStrongCycle μ →
        ¬ sys.GlobalConsistency ∨
        ¬ sys.MeasuredGlobalConsistency μ ∨
        ¬ sys.HasDiamond ∨
        ¬ sys.IsMonotoneTightening ∨
        ¬ sys.IsMonotoneTighteningOnReachable ∨
        ¬ sys.HasBranchDeterminacy ∨
        ¬ sys.HasMeasuredBranchDeterminacy μ ∨
        ¬ sys.HasStrongBranchDeterminacy ∨
        ¬ sys.HasMeasuredStrongBranchDeterminacy μ) := by
  intro hclaim
  have hres := hclaim World6 Measure.count (Fin 2) (Fin 3) cycleCounterexampleSystem
    ((InformationSystem.count_pos_iff_nonempty (Set.univ : Set World6)).mpr ⟨(0, false), trivial⟩)
    cycleCounterexample_hasStrongCycle.2.2.1
    cycleCounterexample_hasStrongCycle.2.2.2
  rcases hres with h | h | h | h | h | h | h | h | h
  · exact h cycleCounterexample_globalConsistency.1
  · exact h cycleCounterexample_globalConsistency.2
  · exact h cycleCounterexample_hasDiamond
  · exact h cycleCounterexample_monotoneTightening
  · exact h cycleCounterexample_monotoneTightening.onReachable
  · exact h cycleCounterexample_hasDiamond.hasBranchDeterminacy
  · exact h (cycleCounterexample_hasDiamond.hasMeasuredBranchDeterminacy Measure.count)
  · exact h cycleCounterexample_hasStrongBranchDeterminacy.1
  · exact h cycleCounterexample_hasStrongBranchDeterminacy.2

end CycleRefutation

end Papers.arxiv_2601_03330

end
