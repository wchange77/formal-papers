module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Karol Pokorski,
   "Sublinear Dynamic Interval Scheduling (on one or multiple machines)", arXiv:2203.14310,
   https://arxiv.org/abs/2203.14310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14310.Combined
public import Papers.arxiv_2203_14310.OneMachineSqrtAlg
public import Papers.arxiv_2203_14310.WeightedLowerBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Joint-Hypothesis Witnesses (`arXiv:2203.14310`)

This module provides unconditional, concrete, non-degenerate witnesses exercising the main
theorems and structures of the formalization on intended-domain objects:

- `sampleIntervals`: a 6-interval distinct-endpoint instance on `ℕ` with both active and inactive
  intervals, strictly separating `optISPlus 1 = 3 < optISPlus 2 = 4 < optISPlus 3 = 5`, executed
  end-to-end through `theorem_sqrtlog_client`, `theorem_n13_client`, `theorem_n12_two_client`,
  `theorem_multi_machine_client`, and `theorem_combined`.
- `sampleGraph`: a 4-vertex symmetric weighted complete graph with non-uniform edge weights in
  `[1, 10]` exercising `cliqueToLayeredCycle`, `cliqueToDwisClient`, `thm_minweightkcyclehard`,
  and `theorem_dwis_lower_bound` (instantiated unconditionally on `linearQueryDwisImpl`).

## Main definitions

- `sampleIntervals`, `sampleDisClient`, `sampleGraph`.

## Main results

- `sampleIntervals_distinct`, `sampleIntervals_optISPlus_values`.
- `witness_sqrtlog_client`, `witness_n13_client`, `witness_n12_two_client`,
  `witness_multi_machine_client`, `witness_combined`.
- `witness_appendixB_clique_cycle_dwis`, `witness_linearQueryDwis_no_sublinear`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section DisWitnesses

/-- Six concrete `ℕ`-intervals with 12 pairwise distinct endpoints `{1, ..., 12}`:
`I₁ = (1, 5)`, `I₂ = (2, 6)`, `I₃ = (3, 7)`, `I₄ = (4, 12)` (inactive: strictly contains `I₅, I₆`),
`I₅ = (8, 9)`, `I₆ = (10, 11)`. -/
@[expose] def sampleI₁ : Interval ℕ := ⟨1, 5, by omega⟩
/-- Second concrete witness interval `(2, 6)`. -/
@[expose] def sampleI₂ : Interval ℕ := ⟨2, 6, by omega⟩
/-- Third concrete witness interval `(3, 7)`. -/
@[expose] def sampleI₃ : Interval ℕ := ⟨3, 7, by omega⟩
/-- Fourth concrete witness interval `(4, 12)` (inactive). -/
@[expose] def sampleI₄ : Interval ℕ := ⟨4, 12, by omega⟩
/-- Fifth concrete witness interval `(8, 9)`. -/
@[expose] def sampleI₅ : Interval ℕ := ⟨8, 9, by omega⟩
/-- Sixth concrete witness interval `(10, 11)`. -/
@[expose] def sampleI₆ : Interval ℕ := ⟨10, 11, by omega⟩

/-- Concrete 6-interval instance with 12 pairwise distinct endpoints. -/
@[expose] def sampleIntervals : Finset (Interval ℕ) :=
  {sampleI₁, sampleI₂, sampleI₃, sampleI₄, sampleI₅, sampleI₆}

private theorem interval_ne_of_start {I J : Interval ℕ} (h : I.start ≠ J.start) : I ≠ J :=
  fun heq => h (congrArg Interval.start heq)

theorem sampleIntervals_card : sampleIntervals.card = 6 := by
  have h56 : sampleI₅ ∉ ({sampleI₆} : Finset (Interval ℕ)) := by
    simp only [Finset.mem_singleton]
    exact interval_ne_of_start (by simp [sampleI₅, sampleI₆])
  have h45 : sampleI₄ ∉ ({sampleI₅, sampleI₆} : Finset (Interval ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨interval_ne_of_start (by simp [sampleI₄, sampleI₅]),
      interval_ne_of_start (by simp [sampleI₄, sampleI₆])⟩
  have h34 : sampleI₃ ∉ ({sampleI₄, sampleI₅, sampleI₆} : Finset (Interval ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨interval_ne_of_start (by simp [sampleI₃, sampleI₄]),
      interval_ne_of_start (by simp [sampleI₃, sampleI₅]),
      interval_ne_of_start (by simp [sampleI₃, sampleI₆])⟩
  have h23 : sampleI₂ ∉ ({sampleI₃, sampleI₄, sampleI₅, sampleI₆} : Finset (Interval ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨interval_ne_of_start (by simp [sampleI₂, sampleI₃]),
      interval_ne_of_start (by simp [sampleI₂, sampleI₄]),
      interval_ne_of_start (by simp [sampleI₂, sampleI₅]),
      interval_ne_of_start (by simp [sampleI₂, sampleI₆])⟩
  have h12 : sampleI₁ ∉
      ({sampleI₂, sampleI₃, sampleI₄, sampleI₅, sampleI₆} : Finset (Interval ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨interval_ne_of_start (by simp [sampleI₁, sampleI₂]),
      interval_ne_of_start (by simp [sampleI₁, sampleI₃]),
      interval_ne_of_start (by simp [sampleI₁, sampleI₄]),
      interval_ne_of_start (by simp [sampleI₁, sampleI₅]),
      interval_ne_of_start (by simp [sampleI₁, sampleI₆])⟩
  rw [sampleIntervals, Finset.card_insert_of_notMem h12, Finset.card_insert_of_notMem h23,
    Finset.card_insert_of_notMem h34, Finset.card_insert_of_notMem h45,
    Finset.card_insert_of_notMem h56, Finset.card_singleton]

theorem sampleIntervals_distinct : DistinctEndpoints sampleIntervals := by
  refine ⟨?_, ?_, ?_⟩
  · intro I hI J hJ hst
    simp only [sampleIntervals, Finset.mem_insert, Finset.mem_singleton] at hI hJ
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sampleI₁, sampleI₂, sampleI₃, sampleI₄, sampleI₅, sampleI₆] at hst ⊢
  · intro I hI J hJ hfn
    simp only [sampleIntervals, Finset.mem_insert, Finset.mem_singleton] at hI hJ
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sampleI₁, sampleI₂, sampleI₃, sampleI₄, sampleI₅, sampleI₆] at hfn ⊢
  · intro I hI J hJ hsf
    simp only [sampleIntervals, Finset.mem_insert, Finset.mem_singleton] at hI hJ
    rcases hI with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sampleI₁, sampleI₂, sampleI₃, sampleI₄, sampleI₅, sampleI₆] at hsf

/-- `sampleI₄` is genuinely inactive in `sampleIntervals` while `sampleI₁` is active. -/
theorem sampleIntervals_active_inactive :
    IsActive sampleIntervals sampleI₁ ∧ ¬ IsActive sampleIntervals sampleI₄ := by
  constructor
  · refine ⟨by simp [sampleIntervals], fun J hJ hne hcont => ?_⟩
    simp only [sampleIntervals, Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne rfl
    all_goals
      simp only [containedIn_iff, sampleI₁, sampleI₂, sampleI₃, sampleI₄, sampleI₅,
        sampleI₆] at hcont
      omega
  · intro hact
    have hcont : ContainedIn sampleI₅ sampleI₄ := by
      simp [containedIn_iff, sampleI₅, sampleI₄]
    have hne : sampleI₅ ≠ sampleI₄ := interval_ne_of_start (by simp [sampleI₅, sampleI₄])
    exact hact.2 sampleI₅ (by simp [sampleIntervals]) hne hcont

private theorem card_pair_56 : ({sampleI₅, sampleI₆} : Finset (Interval ℕ)).card = 2 := by
  have h56 : sampleI₅ ∉ ({sampleI₆} : Finset (Interval ℕ)) := by
    simp only [Finset.mem_singleton]
    exact interval_ne_of_start (by simp [sampleI₅, sampleI₆])
  rw [Finset.card_insert_of_notMem h56, Finset.card_singleton]

private theorem card_triple_156 :
    ({sampleI₁, sampleI₅, sampleI₆} : Finset (Interval ℕ)).card = 3 := by
  have h1 : sampleI₁ ∉ ({sampleI₅, sampleI₆} : Finset (Interval ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨interval_ne_of_start (by simp [sampleI₁, sampleI₅]),
      interval_ne_of_start (by simp [sampleI₁, sampleI₆])⟩
  rw [Finset.card_insert_of_notMem h1, card_pair_56]

/-- Exact multi-machine optima on `sampleIntervals`: `optISPlus 1 = 3`, `optISPlus 2 = 4`,
`optISPlus 3 = 5`. -/
theorem sampleIntervals_optISPlus_values :
    optISPlus 1 sampleIntervals = 3 ∧
    optISPlus 2 sampleIntervals = 4 ∧
    optISPlus 3 sampleIntervals = 5 := by
  have hcomp156 : IsCompatibleSet ({sampleI₁, sampleI₅, sampleI₆} : Finset (Interval ℕ)) := by
    intro I hI J hJ hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hI hJ
    rcases hI with rfl | rfl | rfl <;> rcases hJ with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl (by simp [sampleI₁, sampleI₅])
    · exact Or.inl (by simp [sampleI₁, sampleI₆])
    · exact Or.inr (by simp [sampleI₁, sampleI₅])
    · exact absurd rfl hne
    · exact Or.inl (by simp [sampleI₅, sampleI₆])
    · exact Or.inr (by simp [sampleI₁, sampleI₆])
    · exact Or.inr (by simp [sampleI₅, sampleI₆])
    · exact absurd rfl hne
  have h1 : optISPlus 1 sampleIntervals = 3 := by
    rw [optISPlus_one_eq_optIS]
    have hlb : 3 ≤ optIS sampleIntervals := by
      have hsub : ({sampleI₁, sampleI₅, sampleI₆} : Finset (Interval ℕ)) ⊆ sampleIntervals := by
        intro I hI; simp only [Finset.mem_insert, Finset.mem_singleton] at hI
        rcases hI with rfl | rfl | rfl <;> simp [sampleIntervals]
      rw [← card_triple_156]
      exact card_le_optIS hsub hcomp156
    have hub : optIS sampleIntervals ≤ 3 := by
      obtain ⟨T, hTS, hTc, hTcard⟩ := exists_isCompatibleSet_card_eq_optIS sampleIntervals
      rw [← hTcard]
      let clique4 : Finset (Interval ℕ) := {sampleI₁, sampleI₂, sampleI₃, sampleI₄}
      have hT_c4 : (T ∩ clique4).card ≤ 1 := by
        rw [Finset.card_le_one_iff]
        intro A B hA hB
        rw [Finset.mem_inter] at hA hB
        by_contra hne
        have hcomp := hTc hA.1 hB.1 hne
        simp only [clique4, Finset.mem_insert, Finset.mem_singleton] at hA hB
        rcases hA.2 with rfl | rfl | rfl | rfl <;> rcases hB.2 with rfl | rfl | rfl | rfl <;>
          simp [compatible_iff, sampleI₁, sampleI₂, sampleI₃, sampleI₄] at hcomp
      have hT_rest : (T \ clique4).card ≤ 2 := by
        have hsub : T \ clique4 ⊆ ({sampleI₅, sampleI₆} : Finset (Interval ℕ)) := by
          intro I hI
          rw [Finset.mem_sdiff] at hI
          have hI' := hTS hI.1
          simp only [sampleIntervals, Finset.mem_insert, Finset.mem_singleton] at hI'
          rcases hI' with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd (by simp [clique4]) hI.2
          · exact absurd (by simp [clique4]) hI.2
          · exact absurd (by simp [clique4]) hI.2
          · exact absurd (by simp [clique4]) hI.2
          · simp
          · simp
        exact le_trans (Finset.card_le_card hsub) (by rw [card_pair_56])
      have hsplit : (T ∩ clique4).card + (T \ clique4).card = T.card :=
        Finset.card_inter_add_card_sdiff T clique4
      omega
    omega
  have h2 : optISPlus 2 sampleIntervals = 4 := by
    apply le_antisymm
    · obtain ⟨sched, hsched, hsz⟩ := exists_isMultiSchedule_size_eq_optISPlus 2 sampleIntervals
      rw [← hsz, multiScheduleSize_eq_sum, Fin.sum_univ_two]
      let clique4 : Finset (Interval ℕ) := {sampleI₁, sampleI₂, sampleI₃, sampleI₄}
      have hm_c4 : ∀ j : Fin 2, (sched j ∩ clique4).card ≤ 1 := by
        intro j
        rw [Finset.card_le_one_iff]
        intro A B hA hB
        rw [Finset.mem_inter] at hA hB
        by_contra hne
        have hcomp := hsched.2.1 j hA.1 hB.1 hne
        simp only [clique4, Finset.mem_insert, Finset.mem_singleton] at hA hB
        rcases hA.2 with rfl | rfl | rfl | rfl <;> rcases hB.2 with rfl | rfl | rfl | rfl <;>
          simp [compatible_iff, sampleI₁, sampleI₂, sampleI₃, sampleI₄] at hcomp
      have hdisj : Disjoint (sched 0 \ clique4) (sched 1 \ clique4) :=
        (hsched.2.2 (by decide)).mono Finset.sdiff_subset Finset.sdiff_subset
      have hrest_sub : (sched 0 \ clique4) ∪ (sched 1 \ clique4) ⊆
          ({sampleI₅, sampleI₆} : Finset (Interval ℕ)) := by
        intro I hI
        rw [Finset.mem_union] at hI
        have hmem : I ∈ sampleIntervals ∧ I ∉ clique4 := by
          rcases hI with h | h <;> rw [Finset.mem_sdiff] at h
          · exact ⟨hsched.1 0 h.1, h.2⟩
          · exact ⟨hsched.1 1 h.1, h.2⟩
        simp only [sampleIntervals, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem.1 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (by simp [clique4]) hmem.2
        · exact absurd (by simp [clique4]) hmem.2
        · exact absurd (by simp [clique4]) hmem.2
        · exact absurd (by simp [clique4]) hmem.2
        · simp
        · simp
      have hrest_sum : (sched 0 \ clique4).card + (sched 1 \ clique4).card ≤ 2 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact le_trans (Finset.card_le_card hrest_sub) (by rw [card_pair_56])
      have hs0 := Finset.card_inter_add_card_sdiff (sched 0) clique4
      have hs1 := Finset.card_inter_add_card_sdiff (sched 1) clique4
      have hc0 := hm_c4 0
      have hc1 := hm_c4 1
      omega
    · let sched : Fin 2 → Finset (Interval ℕ) := fun j =>
        if j.1 = 0 then {sampleI₁, sampleI₅, sampleI₆} else {sampleI₂}
      have hsched : IsMultiSchedule 2 sampleIntervals sched := by
        refine ⟨?_, ?_, ?_⟩
        · intro j; fin_cases j <;> intro I hI
          · simp only [sched, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hI
            rcases hI with rfl | rfl | rfl <;> simp [sampleIntervals]
          · simp only [sched, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hI
            rw [hI]; simp [sampleIntervals]
        · intro j; fin_cases j
          · simpa [sched] using hcomp156
          · intro I hI J hJ hne
            simp only [sched, one_ne_zero, ↓reduceIte, Finset.mem_coe,
              Finset.mem_singleton] at hI hJ
            exact absurd (hI.trans hJ.symm) hne
        · intro i j hij
          have hd01 :
              Disjoint ({sampleI₁, sampleI₅, sampleI₆} : Finset (Interval ℕ)) {sampleI₂} := by
            rw [Finset.disjoint_left]
            intro I hI h2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hI h2
            rw [h2] at hI
            rcases hI with h | h | h <;>
              exact interval_ne_of_start (by simp [sampleI₁, sampleI₂, sampleI₅, sampleI₆]) h
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · simpa [sched] using hd01
          · simpa [sched] using hd01.symm
          · exact absurd rfl hij
      have hsz : multiScheduleSize sched = 4 := by
        simp only [multiScheduleSize_eq_sum, Fin.sum_univ_two, sched, Fin.val_zero, ↓reduceIte,
          Fin.val_one, one_ne_zero, card_triple_156, Finset.card_singleton]
      rw [← hsz]
      exact multiScheduleSize_le_optISPlus hsched
  have h3 : optISPlus 3 sampleIntervals = 5 := by
    apply le_antisymm
    · obtain ⟨sched, hsched, hsz⟩ := exists_isMultiSchedule_size_eq_optISPlus 3 sampleIntervals
      rw [← hsz, multiScheduleSize_eq_sum, Fin.sum_univ_three]
      let clique4 : Finset (Interval ℕ) := {sampleI₁, sampleI₂, sampleI₃, sampleI₄}
      have hm_c4 : ∀ j : Fin 3, (sched j ∩ clique4).card ≤ 1 := by
        intro j
        rw [Finset.card_le_one_iff]
        intro A B hA hB
        rw [Finset.mem_inter] at hA hB
        by_contra hne
        have hcomp := hsched.2.1 j hA.1 hB.1 hne
        simp only [clique4, Finset.mem_insert, Finset.mem_singleton] at hA hB
        rcases hA.2 with rfl | rfl | rfl | rfl <;> rcases hB.2 with rfl | rfl | rfl | rfl <;>
          simp [compatible_iff, sampleI₁, sampleI₂, sampleI₃, sampleI₄] at hcomp
      have hdisj01 : Disjoint (sched 0 \ clique4) (sched 1 \ clique4) :=
        (hsched.2.2 (by decide)).mono Finset.sdiff_subset Finset.sdiff_subset
      have hdisj012 : Disjoint ((sched 0 \ clique4) ∪ (sched 1 \ clique4)) (sched 2 \ clique4) := by
        rw [Finset.disjoint_union_left]
        exact ⟨(hsched.2.2 (by decide)).mono Finset.sdiff_subset Finset.sdiff_subset,
          (hsched.2.2 (by decide)).mono Finset.sdiff_subset Finset.sdiff_subset⟩
      have hrest_sub : ((sched 0 \ clique4) ∪ (sched 1 \ clique4)) ∪ (sched 2 \ clique4) ⊆
          ({sampleI₅, sampleI₆} : Finset (Interval ℕ)) := by
        intro I hI
        rw [Finset.mem_union, Finset.mem_union] at hI
        have hmem : I ∈ sampleIntervals ∧ I ∉ clique4 := by
          rcases hI with (h | h) | h <;> rw [Finset.mem_sdiff] at h
          · exact ⟨hsched.1 0 h.1, h.2⟩
          · exact ⟨hsched.1 1 h.1, h.2⟩
          · exact ⟨hsched.1 2 h.1, h.2⟩
        simp only [sampleIntervals, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem.1 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (by simp [clique4]) hmem.2
        · exact absurd (by simp [clique4]) hmem.2
        · exact absurd (by simp [clique4]) hmem.2
        · exact absurd (by simp [clique4]) hmem.2
        · simp
        · simp
      have hrest_sum : (sched 0 \ clique4).card + (sched 1 \ clique4).card +
          (sched 2 \ clique4).card ≤ 2 := by
        rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj012]
        exact le_trans (Finset.card_le_card hrest_sub) (by rw [card_pair_56])
      have hs0 := Finset.card_inter_add_card_sdiff (sched 0) clique4
      have hs1 := Finset.card_inter_add_card_sdiff (sched 1) clique4
      have hs2 := Finset.card_inter_add_card_sdiff (sched 2) clique4
      have hc0 := hm_c4 0; have hc1 := hm_c4 1; have hc2 := hm_c4 2
      omega
    · let sched : Fin 3 → Finset (Interval ℕ) := fun j =>
        if j.1 = 0 then {sampleI₁, sampleI₅, sampleI₆}
        else if j.1 = 1 then {sampleI₂}
        else {sampleI₃}
      have hsched : IsMultiSchedule 3 sampleIntervals sched := by
        refine ⟨?_, ?_, ?_⟩
        · intro j; fin_cases j <;> intro I hI
          · simp only [sched, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hI
            rcases hI with rfl | rfl | rfl <;> simp [sampleIntervals]
          · simp only [sched, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hI
            rw [hI]; simp [sampleIntervals]
          · simp only [sched, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff,
              Finset.mem_singleton] at hI
            rw [hI]; simp [sampleIntervals]
        · intro j; fin_cases j
          · simpa [sched] using hcomp156
          · intro I hI J hJ hne
            simp only [sched, one_ne_zero, ↓reduceIte, Finset.mem_coe,
              Finset.mem_singleton] at hI hJ
            exact absurd (hI.trans hJ.symm) hne
          · intro I hI J hJ hne
            simp only [sched, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Finset.mem_coe,
              Finset.mem_singleton] at hI hJ
            exact absurd (hI.trans hJ.symm) hne
        · intro i j hij
          have hd01 :
              Disjoint ({sampleI₁, sampleI₅, sampleI₆} : Finset (Interval ℕ)) {sampleI₂} := by
            rw [Finset.disjoint_left]
            intro I hI h2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hI h2
            rw [h2] at hI
            rcases hI with h | h | h <;>
              exact interval_ne_of_start (by simp [sampleI₁, sampleI₂, sampleI₅, sampleI₆]) h
          have hd02 :
              Disjoint ({sampleI₁, sampleI₅, sampleI₆} : Finset (Interval ℕ)) {sampleI₃} := by
            rw [Finset.disjoint_left]
            intro I hI h3
            simp only [Finset.mem_insert, Finset.mem_singleton] at hI h3
            rw [h3] at hI
            rcases hI with h | h | h <;>
              exact interval_ne_of_start (by simp [sampleI₁, sampleI₃, sampleI₅, sampleI₆]) h
          have hd12 : Disjoint ({sampleI₂} : Finset (Interval ℕ)) {sampleI₃} := by
            rw [Finset.disjoint_singleton]
            exact interval_ne_of_start (by simp [sampleI₂, sampleI₃])
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · simpa [sched] using hd01
          · simpa [sched] using hd02
          · simpa [sched] using hd01.symm
          · exact absurd rfl hij
          · simpa [sched] using hd12
          · simpa [sched] using hd02.symm
          · simpa [sched] using hd12.symm
          · exact absurd rfl hij
      have hsz : multiScheduleSize sched = 5 := by
        simp only [multiScheduleSize_eq_sum, Fin.sum_univ_three, sched, Fin.val_zero, ↓reduceIte,
          Fin.val_one, one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
          card_triple_156, Finset.card_singleton]
      rw [← hsz]
      exact multiScheduleSize_le_optISPlus hsched
  exact ⟨h1, h2, h3⟩

/-- Concrete adaptive client inserting all 6 intervals of `sampleIntervals` and querying
`optISPlus m`. -/
@[expose] def sampleDisClient (m : ℕ) : (disSpec ℕ m).Client ℕ :=
  PFunctor.FreeM.liftBind (DisOp.insert sampleI₁) fun _ =>
    PFunctor.FreeM.liftBind (DisOp.insert sampleI₂) fun _ =>
      PFunctor.FreeM.liftBind (DisOp.insert sampleI₃) fun _ =>
        PFunctor.FreeM.liftBind (DisOp.insert sampleI₄) fun _ =>
          PFunctor.FreeM.liftBind (DisOp.insert sampleI₅) fun _ =>
            PFunctor.FreeM.liftBind (DisOp.insert sampleI₆) fun _ =>
              PFunctor.FreeM.liftBind DisOp.query fun ans =>
                PFunctor.FreeM.pure ans

private theorem reverse_sampleIntervals_eq :
    ({sampleI₆, sampleI₅, sampleI₄, sampleI₃, sampleI₂, sampleI₁} : Finset (Interval ℕ)) =
      sampleIntervals := by
  ext I
  simp only [sampleIntervals, Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem sampleDisClient_valid (m : ℕ) :
    (disSpec ℕ m).ValidHistory ∅ ((disSpec ℕ m).clientHistory ∅ (sampleDisClient m)) := by
  have hsub : ∀ T : Finset (Interval ℕ), T ⊆ sampleIntervals → DistinctEndpoints T :=
    fun T hT => sampleIntervals_distinct.subset hT
  have h1 : ({sampleI₁} : Finset (Interval ℕ)) ⊆ sampleIntervals := by
    intro I hI; simp only [Finset.mem_singleton] at hI; rw [hI]; simp [sampleIntervals]
  have h2 : ({sampleI₂, sampleI₁} : Finset (Interval ℕ)) ⊆ sampleIntervals := by
    intro I hI; simp only [Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> simp [sampleIntervals]
  have h3 : ({sampleI₃, sampleI₂, sampleI₁} : Finset (Interval ℕ)) ⊆ sampleIntervals := by
    intro I hI; simp only [Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl <;> simp [sampleIntervals]
  have h4 : ({sampleI₄, sampleI₃, sampleI₂, sampleI₁} : Finset (Interval ℕ)) ⊆ sampleIntervals := by
    intro I hI; simp only [Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl <;> simp [sampleIntervals]
  have h5 : ({sampleI₅, sampleI₄, sampleI₃, sampleI₂, sampleI₁} : Finset (Interval ℕ)) ⊆
      sampleIntervals := by
    intro I hI; simp only [Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl | rfl <;> simp [sampleIntervals]
  refine ⟨hsub _ h1, hsub _ h2, hsub _ h3, hsub _ h4, hsub _ h5, ?_, ?_, trivial⟩
  · change DistinctEndpoints {sampleI₆, sampleI₅, sampleI₄, sampleI₃, sampleI₂, sampleI₁}
    rw [reverse_sampleIntervals_eq]; exact sampleIntervals_distinct
  · change DistinctEndpoints {sampleI₆, sampleI₅, sampleI₄, sampleI₃, sampleI₂, sampleI₁}
    rw [reverse_sampleIntervals_eq]; exact sampleIntervals_distinct

private theorem sampleDisClient_result (m : ℕ) :
    (disSpec ℕ m).clientResult ∅ (sampleDisClient m) = optISPlus m sampleIntervals := by
  change optISPlus m {sampleI₆, sampleI₅, sampleI₄, sampleI₃, sampleI₂, sampleI₁} = _
  rw [reverse_sampleIntervals_eq]

/-- Non-vacuity witness for Appendix A (`theorem_sqrtlog_client`) on `sampleIntervals`
(`opt = 3`). -/
theorem witness_sqrtlog_client :
    ∃ c' traces,
      Executes (Execution.ofStep (sqrtDisStep (α := ℕ))) (sampleDisClient 1)
        SqrtDisState.empty 3 c' traces ∧
      total id traces ≤
        (disSpec ℕ 1).totalCost sqrtDisCharge ∅
          ((disSpec ℕ 1).clientHistory ∅ (sampleDisClient 1)) + 420 := by
  obtain ⟨c', traces, hexec, _, hcost⟩ :=
    theorem_sqrtlog_client (α := ℕ) (sampleDisClient 1) (sampleDisClient_valid 1)
  rw [sampleDisClient_result 1, sampleIntervals_optISPlus_values.1] at hexec
  exact ⟨c', traces, hexec, hcost⟩

/-- Non-vacuity witness for Section 2 (`theorem_n13_client`) on `sampleIntervals` (`opt = 3`). -/
theorem witness_n13_client :
    ∃ c' traces,
      Executes (Execution.ofStep (cubeRootDisStep (α := ℕ))) (sampleDisClient 1)
        CubeRootDisState.empty 3 c' traces ∧
      total id traces ≤
        (disSpec ℕ 1).totalCost cubeDisCharge ∅
          ((disSpec ℕ 1).clientHistory ∅ (sampleDisClient 1)) := by
  obtain ⟨c', traces, hexec, _, hcost⟩ :=
    theorem_n13_client (α := ℕ) (sampleDisClient 1) (sampleDisClient_valid 1)
  rw [sampleDisClient_result 1, sampleIntervals_optISPlus_values.1] at hexec
  exact ⟨c', traces, hexec, hcost⟩

/-- Non-vacuity witness for Section 3.1 (`theorem_n12_two_client`) on `sampleIntervals`
(`opt = 4`). -/
theorem witness_n12_two_client :
    ∃ c' traces,
      Executes (Execution.ofStep (twoMachineDisStep (α := ℕ))) (sampleDisClient 2)
        TwoMachineDisState.empty 4 c' traces ∧
      total id traces ≤
        (disSpec ℕ 2).totalCost twoDisCharge ∅
          ((disSpec ℕ 2).clientHistory ∅ (sampleDisClient 2)) := by
  obtain ⟨c', traces, hexec, _, hcost⟩ :=
    theorem_n12_two_client (α := ℕ) (sampleDisClient 2) (sampleDisClient_valid 2)
  rw [sampleDisClient_result 2, sampleIntervals_optISPlus_values.2.1] at hexec
  exact ⟨c', traces, hexec, hcost⟩

/-- Non-vacuity witness for Section 3.2 (`theorem_multi_machine_client`, `m = 3`) on
`sampleIntervals` (`opt = 5`). -/
theorem witness_multi_machine_client :
    ∃ c' traces,
      Executes (Execution.ofStep (generalDisStep (α := ℕ) (m := 3) (by omega)))
        (sampleDisClient 3) (GeneralDisState.empty (m := 3) (by omega)) 5 c' traces ∧
      total id traces ≤
        (disSpec ℕ 3).totalCost (generalDisCharge 3) ∅
          ((disSpec ℕ 3).clientHistory ∅ (sampleDisClient 3)) := by
  obtain ⟨c', traces, hexec, _, hcost⟩ :=
    theorem_multi_machine_client (α := ℕ) (m := 3) (by omega)
      (sampleDisClient 3) (sampleDisClient_valid 3)
  rw [sampleDisClient_result 3, sampleIntervals_optISPlus_values.2.2] at hexec
  exact ⟨c', traces, hexec, hcost⟩

/-- Non-vacuity witness for Theorem 1 (`theorem_combined`) executing `sampleDisClient` across all
three regimes `m = 1, 2, 3` with exact answers `3, 4, 5`. -/
theorem witness_combined :
    ∀ m ∈ ({1, 2, 3} : Finset ℕ),
      ∃ (C : ℕ) (State : Type)
        (step : State → (o : DisOp ℕ) → StepResult State ℕ o.Result)
        (init c' : State) (traces : List ℕ),
        Executes (Execution.ofStep step) (sampleDisClient m) init
          (optISPlus m sampleIntervals) c' traces ∧
        total id traces ≤
          (disSpec ℕ m).totalCost (fun S _ => combinedDisBound m C S.card) ∅
            ((disSpec ℕ m).clientHistory ∅ (sampleDisClient m)) := by
  intro m hm
  have hm1 : 1 ≤ m := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> omega
  obtain ⟨C, State, step, init, impl, pot, hinit, hpot0, hAmort⟩ := theorem_combined (α := ℕ) m hm1
  obtain ⟨c', traces, hexec, _, hbound⟩ :=
    hAmort.exists_executes (sampleDisClient m) hinit (sampleDisClient_valid m)
  rw [sampleDisClient_result m] at hexec
  rw [hpot0, Nat.add_zero] at hbound
  exact ⟨C, State, step, init, c', traces, hexec, le_trans (Nat.le_add_right _ _) hbound⟩

end DisWitnesses

section WeightedLowerBoundWitnesses

/-- Concrete 4-vertex symmetric weighted complete graph with edge weights in `[1, 10]`:
triangle `{0, 1, 2}` has weights `1, 2, 3` (total `6`), and edges incident to `3` have weights
`5, 6, 7`. -/
@[expose] def sampleGraph : WeightedCompleteGraph 4 where
  w u v :=
    if u = v then 0
    else if u.1 = 3 ∨ v.1 = 3 then 5 + min u.1 v.1
    else if (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) then 1
    else if (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0) then 2
    else 3
  symm u v := by
    fin_cases u <;> fin_cases v <;> decide

theorem sampleGraph_weightBound : sampleGraph.weightBound 10 := by
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp_all [sampleGraph]

theorem sampleGraph_minWeight3Clique : minWeightKClique 3 sampleGraph = some 6 := by
  decide

/-- Concrete end-to-end Appendix B witness: on `sampleGraph` (`n = 4`, `ℓ = 1`, `k = 3`, `W = 10`),
`cliqueToLayeredCycle` produces a 12-vertex, 36-edge 3-circle layered graph with minimum 3-cycle
weight `6`, and `cliqueToDwisClient` returns `some 6` on `dwisSpec`. -/
theorem witness_appendixB_clique_cycle_dwis :
    (cliqueToLayeredCycle 1 le_rfl sampleGraph).numVertices = 12 ∧
    (cliqueToLayeredCycle 1 le_rfl sampleGraph).numEdges = 36 ∧
    minWeightLayeredCycle (cliqueToLayeredCycle 1 le_rfl sampleGraph) = some 6 ∧
    dwisSpec.clientResult emptyDwisState (cliqueToDwisClient 1 le_rfl 10 sampleGraph) = some 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cliqueToLayeredCycle_numVertices]; norm_num
  · rw [cliqueToLayeredCycle_numEdges]; norm_num
  · rw [cliqueToLayeredCycle_minWeight, sampleGraph_minWeight3Clique]
  · rw [cliqueToDwisClient_correct le_rfl sampleGraph_weightBound, sampleGraph_minWeight3Clique]

/-- Concrete unconditional instantiation of `theorem_dwis_lower_bound` on `linearQueryDwisImpl`:
`linearQueryDwisImpl` cannot achieve `O(n ^ (1 - ε))` amortized cost for any `ε > 0`, `C₀ ≥ 0`,
and zero-initial potential. -/
theorem witness_linearQueryDwis_no_sublinear :
    ∀ (ε C₀ : ℝ), 0 < ε → 0 ≤ C₀ →
      ∀ (pot : DwisState → DwisState → ℕ), pot emptyDwisState emptyDwisState = 0 →
        ¬ Amortized linearQueryDwisImpl id pot
            (fun st _ => Nat.ceil (C₀ * ((st.intervals.card + 1 : ℕ) : ℝ) ^ (1 - ε))) :=
  theorem_dwis_lower_bound linearQueryDwisImpl emptyDwisState rfl
    linearQueryDwisImpl_satisfies_bound

end WeightedLowerBoundWitnesses

end Papers.arxiv_2203_14310
