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

public import Papers.arxiv_2608_29418.LaminarSound
import Mathlib.Tactic.Linarith

/-!
# Section 4: Completeness & Exactness of the Laminar-Interval DP (Theorem 4)

Proves completeness (`optThroughput_le_laminarDP`), exactness (`laminarDP_eq_optThroughput`),
and table-size bounds (`length_le_choose_of_capProfiles`) for the bottom-up laminar dynamic
program from `arXiv:2608.29418`, Section 4 (`main.tex:692–741`).

## Main results

* `optThroughput_le_laminarDP`: every feasible schedule on a laminar family is reproduced bottom-up
  by the DP, so `optThroughput jobs K m ≤ laminarDP jobs K m`.
* `laminarDP_eq_optThroughput`: exact optimality `laminarDP jobs K m = optThroughput jobs K m` on
  every laminar interval family with nonempty windows and positive processing times.
* `length_le_choose_of_capProfiles`: duplicate-free table size bound `C(K + m + 1, m + 1)`.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset
open scoped List

private lemma mem_activeSlots_iff' {n : ℕ} {S : Schedule n} {t : ℤ} :
    t ∈ S.activeSlots ↔ ∃ i : Fin n, t ∈ S.slots i := by
  simp [Schedule.mem_activeSlots, Finset.Nonempty, Schedule.mem_slotJobs]

private lemma foldl_max_profile_ge (l : List (List ℕ × ℕ)) (init : ℕ) :
    init ≤ l.foldl (fun best p ↦ max best p.2) init ∧
    ∀ p ∈ l, p.2 ≤ l.foldl (fun best p ↦ max best p.2) init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max init x.2)
    refine ⟨(le_max_left _ _).trans h1, fun p hp ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact (le_max_right _ _).trans h1
    · exact h2 p hp'

private lemma isNormalized_cases' {jobs : List Job} {S : Schedule jobs.length}
    (hnorm : S.IsNormalized jobs) (i : Fin jobs.length) :
    (S.slots i).card = 0 ∨ (S.slots i).card = (jobs[i]).processingTime := by
  have h := (Schedule.isNormalized_iff.mp hnorm) i
  by_cases hc : i ∈ S.completed jobs
  · right; simpa [hc] using h
  · left; have hemp : S.slots i = ∅ := by simpa [hc] using h
    simp [hemp]

/-! ### Residual-capacity histogram & restriction helpers -/

private noncomputable def residHist {n : ℕ} (m : ℕ) (A : Finset ℤ) (S : Schedule n) : List ℕ :=
  by
    classical
    exact (List.range (m + 1)).map fun c ↦ (A.filter fun t ↦ m - (S.slotJobs t).card = c).card

private lemma length_residHist {n : ℕ} (m : ℕ) (A : Finset ℤ) (S : Schedule n) :
    (residHist m A S).length = m + 1 := by
  classical simp [residHist]

private lemma getD_residHist {n : ℕ} (m : ℕ) (A : Finset ℤ) (S : Schedule n)
    {c : ℕ} (hc : c ≤ m) :
    (residHist m A S).getD c 0 =
      (A.filter fun t ↦ m - (S.slotJobs t).card = c).card := by
  classical
  unfold residHist
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp

private lemma sum_residHist {n : ℕ} {m : ℕ} (A : Finset ℤ) {S : Schedule n}
    (hcap : ∀ t : ℤ, (S.slotJobs t).card ≤ m) :
    (residHist m A S).sum = A.card := by
  classical
  unfold residHist
  have hsum : (((List.range (m + 1)).map fun c ↦
      (A.filter fun t ↦ m - (S.slotJobs t).card = c).card).sum) =
      ∑ c ∈ Finset.range (m + 1), (A.filter fun t ↦ m - (S.slotJobs t).card = c).card := by
    rw [← List.sum_toFinset _ List.nodup_range]
    congr 1; ext c; simp
  rw [hsum]
  have hcard := Finset.card_eq_sum_card_fiberwise (s := A) (t := Finset.range (m + 1))
    (f := fun t ↦ m - (S.slotJobs t).card) fun t _ ↦ by
      simp only [Finset.mem_coe, Finset.mem_range]; have := hcap t; omega
  exact hcard.symm

private lemma getElem_eq_getD_nat {l : List ℕ} {c : ℕ} (hc : c < l.length) :
    l[c] = l.getD c 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]

private def nodeJobIndices (jobs : List Job) (W : List (ℤ × ℤ)) (K u : ℕ) :
    List (Fin jobs.length) :=
  (List.finRange jobs.length).filter fun i ↦
    decide ((jobs[i]).processingTime ≤ K) &&
    decide (((jobs[i]).release, (jobs[i]).deadline) = W.getD u (0, 0))

private def subtreeJobs (jobs : List Job) (W : List (ℤ × ℤ)) (K u : ℕ) :
    Finset (Fin jobs.length) :=
  Finset.univ.filter fun i ↦
    (jobs[i]).processingTime ≤ K ∧ (jobs[i]).window ⊆ winFinset (W.getD u (0, 0))

private lemma nodeJobs_eq_map (jobs : List Job) (W : List (ℤ × ℤ)) (K u : ℕ) :
    (jobs.filter fun j ↦ decide (j.processingTime ≤ K) &&
      decide ((j.release, j.deadline) = W.getD u (0, 0))) =
    (nodeJobIndices jobs W K u).map fun i ↦ jobs[i] := by
  unfold nodeJobIndices
  have hmap : (List.finRange jobs.length).map (fun i ↦ jobs[i]) = jobs := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp
  conv_lhs => rw [← hmap]
  rw [List.filter_map]
  rfl

private def restrictSchedule {n : ℕ} (S : Schedule n) (Jset : Finset (Fin n)) : Schedule n :=
  ⟨fun i ↦ if i ∈ Jset then S.slots i else ∅⟩

private lemma restrictSchedule_slotJobs_le {n : ℕ} (S : Schedule n) (Jset : Finset (Fin n))
    (t : ℤ) : ((restrictSchedule S Jset).slotJobs t).card ≤ (S.slotJobs t).card := by
  refine Finset.card_le_card fun i hi ↦ ?_
  have := Schedule.mem_slotJobs.mp hi
  dsimp only [restrictSchedule] at this
  split_ifs at this
  · exact Schedule.mem_slotJobs.mpr this
  · simp at this

private lemma mem_combineProfileTables_of_mem {K : ℕ} {t₁ t₂ : List (List ℕ × ℕ)}
    {h₁ h₂ : List ℕ} {w₁ w₂ : ℕ}
    (h1 : (h₁, w₁) ∈ t₁) (h2 : (h₂, w₂) ∈ t₂) (hsum : h₁.sum + h₂.sum ≤ K) :
    ∃ w', (addProfiles h₁ h₂, w') ∈ combineProfileTables K t₁ t₂ ∧ w₁ + w₂ ≤ w' := by
  rw [combineProfileTables_eq]
  exact exists_ge_mem_mergeProfileTable <|
    List.mem_flatMap.mpr ⟨(h₁, w₁), h1,
      List.mem_map.mpr ⟨(h₂, w₂), List.mem_filter.mpr ⟨h2, decide_eq_true hsum⟩, rfl⟩⟩

private lemma mem_stepLaminarJob_accept {j : Job} {tbl : List (List ℕ × ℕ)}
    {h a : List ℕ} {w : ℕ}
    (he : (h, w) ∈ tbl) (ha : a ∈ boundedAllocLists h.tail j.processingTime) :
    ∃ w', (applyAlloc h a, w') ∈ stepLaminarJob j tbl ∧ w + j.weight ≤ w' := by
  rw [stepLaminarJob_eq]
  exact exists_ge_mem_mergeProfileTable <|
    List.mem_append_right tbl (List.mem_flatMap.mpr ⟨(h, w), he, List.mem_map.mpr ⟨a, ha, rfl⟩⟩)

private lemma residHist_empty_restrict {n : ℕ} (m : ℕ) (A : Finset ℤ) (S : Schedule n) :
    emptySlotProfile m A.card = residHist m A (restrictSchedule S ∅) := by
  classical
  have hspec := emptySlotProfile_spec m A.card
  have hSslot : ∀ t, (restrictSchedule S ∅).slotJobs t = ∅ := fun t ↦ by
    ext i; simp [Schedule.mem_slotJobs, restrictSchedule]
  refine List.ext_getElem (by rw [hspec.1, length_residHist]) fun c hc1 hc2 ↦ ?_
  have hcm : c ≤ m := by rw [hspec.1] at hc1; omega
  rw [getElem_eq_getD_nat hc1, getElem_eq_getD_nat hc2, hspec.2.2 c hcm, getD_residHist m _ _ hcm]
  by_cases hcm' : c = m
  · subst hcm'; simp [hSslot]
  · have hne : m ≠ c := Ne.symm hcm'
    simp [hcm', hSslot, hne]

private lemma throughput_empty_restrict {jobs : List Job}
    (hpos : ∀ j ∈ jobs, 0 < j.processingTime) (S : Schedule jobs.length) :
    (restrictSchedule S ∅).throughput jobs = 0 := by
  rw [Schedule.throughput_eq_sum]
  have hemp : (restrictSchedule S ∅).completed jobs = ∅ := by
    ext i
    simp only [Schedule.mem_completed, restrictSchedule, Finset.notMem_empty,
      ↓reduceIte, Finset.card_empty, iff_false]
    have := hpos _ (List.getElem_mem i.isLt)
    simp only [Fin.getElem_fin] at this ⊢; omega
  simp [hemp]

private lemma residHist_union_restrict {n : ℕ} {m' : ℕ} {Astar : Finset ℤ} {S : Schedule n}
    {D₁ D₂ : Finset ℤ} {J₁ J₂ : Finset (Fin n)}
    (hDdisj : Disjoint D₁ D₂)
    (hJ₁D : ∀ i ∈ J₁, S.slots i ⊆ D₁) (hJ₂D : ∀ i ∈ J₂, S.slots i ⊆ D₂) :
    addProfiles
      (residHist m' (Astar ∩ D₁) (restrictSchedule S J₁))
      (residHist m' (Astar ∩ D₂) (restrictSchedule S J₂)) =
    residHist m' (Astar ∩ (D₁ ∪ D₂)) (restrictSchedule S (J₁ ∪ J₂)) := by
  classical
  have hAdisj : Disjoint (Astar ∩ D₁) (Astar ∩ D₂) :=
    hDdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hadd := addProfiles_spec
    ((length_residHist m' (Astar ∩ D₁) (restrictSchedule S J₁)).trans
      (length_residHist m' (Astar ∩ D₂) (restrictSchedule S J₂)).symm)
  refine List.ext_getElem (by rw [hadd.1, length_residHist, length_residHist]) fun c hc1 hc2 ↦ ?_
  have hcm : c ≤ m' := by rw [hadd.1, length_residHist] at hc1; omega
  rw [getElem_eq_getD_nat hc1, getElem_eq_getD_nat hc2,
    hadd.2.2 c (by rw [length_residHist]; omega),
    getD_residHist _ _ _ hcm, getD_residHist _ _ _ hcm, getD_residHist _ _ _ hcm]
  have hslot1 : ∀ t ∈ D₁, (restrictSchedule S (J₁ ∪ J₂)).slotJobs t =
      (restrictSchedule S J₁).slotJobs t := by
    intro t ht1; ext i; simp only [Schedule.mem_slotJobs, restrictSchedule]
    by_cases hi1 : i ∈ J₁
    · simp [hi1]
    · by_cases hi2 : i ∈ J₂
      · simp only [Finset.mem_union, hi1, hi2, or_true, ↓reduceIte, Finset.notMem_empty, iff_false]
        intro hti; exact Finset.disjoint_left.mp hDdisj ht1 (hJ₂D i hi2 hti)
      · simp [hi1, hi2]
  have hslot2 : ∀ t ∈ D₂, (restrictSchedule S (J₁ ∪ J₂)).slotJobs t =
      (restrictSchedule S J₂).slotJobs t := by
    intro t ht2; ext i; simp only [Schedule.mem_slotJobs, restrictSchedule]
    by_cases hi2 : i ∈ J₂
    · simp [hi2]
    · by_cases hi1 : i ∈ J₁
      · simp only [Finset.mem_union, hi1, hi2, true_or, ↓reduceIte, Finset.notMem_empty, iff_false]
        intro hti; exact Finset.disjoint_left.mp hDdisj (hJ₁D i hi1 hti) ht2
      · simp [hi1, hi2]
  have hfilt : ((Astar ∩ (D₁ ∪ D₂)).filter
      fun t ↦ m' - ((restrictSchedule S (J₁ ∪ J₂)).slotJobs t).card = c) =
      ((Astar ∩ D₁).filter fun t ↦ m' - ((restrictSchedule S J₁).slotJobs t).card = c) ∪
      ((Astar ∩ D₂).filter fun t ↦ m' - ((restrictSchedule S J₂).slotJobs t).card = c) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨⟨htA, ht1 | ht2⟩, hrem⟩
      · left; exact ⟨⟨htA, ht1⟩, by rwa [← hslot1 t ht1]⟩
      · right; exact ⟨⟨htA, ht2⟩, by rwa [← hslot2 t ht2]⟩
    · rintro (⟨⟨htA, ht1⟩, hrem⟩ | ⟨⟨htA, ht2⟩, hrem⟩)
      · exact ⟨⟨htA, Or.inl ht1⟩, by rwa [hslot1 t ht1]⟩
      · exact ⟨⟨htA, Or.inr ht2⟩, by rwa [hslot2 t ht2]⟩
  rw [hfilt, Finset.card_union_of_disjoint
    (hAdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

private lemma throughput_union_restrict {jobs : List Job}
    (hpos : ∀ j ∈ jobs, 0 < j.processingTime) (S : Schedule jobs.length)
    {J₁ J₂ : Finset (Fin jobs.length)} (hJdisj : Disjoint J₁ J₂) :
    (restrictSchedule S (J₁ ∪ J₂)).throughput jobs =
      (restrictSchedule S J₁).throughput jobs + (restrictSchedule S J₂).throughput jobs := by
  have hcomp : ∀ (J : Finset (Fin jobs.length)),
      (restrictSchedule S J).completed jobs = S.completed jobs ∩ J := by
    intro J; ext i
    simp only [Schedule.mem_completed, Finset.mem_inter, restrictSchedule]
    by_cases hi : i ∈ J
    · simp [hi]
    · have hp := hpos _ (List.getElem_mem i.isLt)
      simp only [hi, ↓reduceIte, Finset.card_empty, and_false, iff_false]
      simp only [Fin.getElem_fin] at hp ⊢; omega
  rw [Schedule.throughput_eq_sum, Schedule.throughput_eq_sum, Schedule.throughput_eq_sum,
    hcomp, hcomp, hcomp, Finset.inter_union_distrib_left,
    Finset.sum_union (hJdisj.mono Finset.inter_subset_right Finset.inter_subset_right)]

/-- Single-job completeness step for `stepLaminarJob`: given a normalized feasible schedule `S`
whose previous restriction `Jprev` is dominated by `(residHist m' Au Sprev, w₁) ∈ tbl`, adding
job `i ∉ Jprev` with `S.slots i ⊆ Au` produces an entry in `stepLaminarJob jobs[i] tbl` dominating
the restriction to `insert i Jprev`. -/
private lemma stepLaminarJob_complete {jobs : List Job} {K m' : ℕ}
    (hm'pos : 0 < m') (hpos : ∀ j ∈ jobs, 0 < j.processingTime)
    {S : Schedule jobs.length} (hSfeas : S.IsFeasible jobs K m') (hSnorm : S.IsNormalized jobs)
    {Au : Finset ℤ} {Jprev : Finset (Fin jobs.length)} {i : Fin jobs.length}
    (hi_not : i ∉ Jprev) (hT_sub_Au : S.slots i ⊆ Au)
    {tbl : List (List ℕ × ℕ)} {w₁ : ℕ}
    (hw₁_mem : (residHist m' Au (restrictSchedule S Jprev), w₁) ∈ tbl)
    (hw₁_ge : (restrictSchedule S Jprev).throughput jobs ≤ w₁) :
    ∃ w', (residHist m' Au (restrictSchedule S (insert i Jprev)), w') ∈
        stepLaminarJob jobs[i] tbl ∧
      (restrictSchedule S (insert i Jprev)).throughput jobs ≤ w' := by
  classical
  have htail_get : ∀ (l : List ℕ) (c : ℕ) (h1 : c < l.tail.length) (h2 : c + 1 < l.length),
      l.tail[c] = l[c + 1] := fun l c _ h2 ↦ by
    cases l with
    | nil => simp at h2
    | cons _ _ => rfl
  rcases isNormalized_cases' hSnorm i with h0 | hdone
  · rw [stepLaminarJob_eq]
    have hzero : S.slots i = ∅ := Finset.card_eq_zero.mp h0
    have hSeq : restrictSchedule S (insert i Jprev) = restrictSchedule S Jprev := by
      ext k t
      simp only [restrictSchedule]
      by_cases hki : k = i
      · subst hki; simp [hi_not, hzero]
      · simp [hki]
    rw [hSeq]
    obtain ⟨w', hw'_mem, hw'_ge⟩ :=
      exists_ge_mem_mergeProfileTable (List.mem_append_left _ hw₁_mem)
    exact ⟨w', hw'_mem, hw₁_ge.trans hw'_ge⟩
  · set T := S.slots i
    set Sprev := restrictSchedule S Jprev
    set Snext := restrictSchedule S (insert i Jprev)
    have hSnext_slot : ∀ t, Snext.slotJobs t =
        if t ∈ T then insert i (Sprev.slotJobs t) else Sprev.slotJobs t := by
      intro t; ext k; simp only [Schedule.mem_slotJobs, Snext, Sprev, restrictSchedule]
      by_cases hki : k = i
      · subst hki; by_cases ht : t ∈ T <;> simp [ht, hi_not, T]
      · by_cases ht : t ∈ T <;> simp [hki, ht]
    have hi_not_prev : ∀ t, i ∉ Sprev.slotJobs t := fun t ht ↦ by
      have := Schedule.mem_slotJobs.mp ht
      simp [Sprev, restrictSchedule, hi_not] at this
    have hSnext_card : ∀ t,
        (Snext.slotJobs t).card = (Sprev.slotJobs t).card + if t ∈ T then 1 else 0 := by
      intro t; rw [hSnext_slot t]
      split_ifs with ht
      · rw [Finset.card_insert_of_notMem (hi_not_prev t)]
      · omega
    have hT_rem_pos : ∀ t ∈ T, 1 ≤ m' - (Sprev.slotJobs t).card := by
      intro t ht
      have h1 := (restrictSchedule_slotJobs_le S (insert i Jprev) t).trans
        (hSfeas.card_slotJobs_le t)
      rw [hSnext_card t] at h1; simp only [ht, ↓reduceIte] at h1; omega
    let B : ℕ → Finset ℤ := fun c ↦ Au.filter fun t ↦ m' - (Sprev.slotJobs t).card = c
    let a : List ℕ := (List.range m').map fun c ↦ (T ∩ B (c + 1)).card
    have ha_mem : a ∈ boundedAllocLists (residHist m' Au Sprev).tail (jobs[i]).processingTime := by
      rw [mem_boundedAllocLists_iff]
      have htl : (residHist m' Au Sprev).tail.length = m' := by simp [length_residHist]
      refine ⟨by simp [a, htl], fun c hc1 hc2 ↦ ?_, ?_⟩
      · have hcm : c < m' := by simpa [a] using hc1
        have ha_c : a[c] = (T ∩ B (c + 1)).card := by simp [a]
        have hr_c : (residHist m' Au Sprev).tail[c] = (B (c + 1)).card := by
          rw [htail_get (residHist m' Au Sprev) c hc2 (by rw [length_residHist]; omega),
            getElem_eq_getD_nat (by rw [length_residHist]; omega),
            getD_residHist m' Au Sprev (by omega)]
        rw [ha_c, hr_c]
        exact Finset.card_le_card Finset.inter_subset_right
      · have hsum_eq : a.sum = ∑ c ∈ Finset.range m', (T ∩ B (c + 1)).card := by
          unfold a; rw [← List.sum_toFinset _ List.nodup_range]
          congr 1; ext c; simp
        rw [hsum_eq, ← hdone]
        have hfib := Finset.card_eq_sum_card_fiberwise (s := T)
          (t := Finset.range m') (f := fun t ↦ m' - (Sprev.slotJobs t).card - 1)
          fun t ht ↦ by
            simp only [Finset.mem_coe, Finset.mem_range]
            have := hT_rem_pos t ht; omega
        rw [hfib]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        congr 1; ext t
        simp only [Finset.mem_inter, Finset.mem_filter, B]
        constructor
        · rintro ⟨htT, _, hrem⟩; exact ⟨htT, by omega⟩
        · rintro ⟨htT, hrem⟩
          have hpos_r := hT_rem_pos t htT
          exact ⟨htT, ⟨hT_sub_Au htT, by omega⟩⟩
    have happ_eq : applyAlloc (residHist m' Au Sprev) a = residHist m' Au Snext := by
      have hle_a : ∀ c < m', a.getD c 0 ≤ (residHist m' Au Sprev).getD (c + 1) 0 := by
        intro c hc
        rw [getD_residHist m' Au Sprev (by omega)]
        simp only [a, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hc, Option.map_some, Option.getD_some]
        exact Finset.card_le_card Finset.inter_subset_right
      have happ := applyAlloc_spec (length_residHist m' Au Sprev) (by simp [a]) hle_a
      refine List.ext_getElem (by rw [happ.1, length_residHist]) fun c hc1 hc2 ↦ ?_
      have hcm : c ≤ m' := by rw [happ.1] at hc1; omega
      rw [getElem_eq_getD_nat hc1, getElem_eq_getD_nat hc2, getD_residHist m' Au Snext hcm]
      cases c with
      | zero =>
        rw [happ.2.2.1, getD_residHist m' Au Sprev (Nat.zero_le _)]
        have ha0 : a.getD 0 0 = (T ∩ B 1).card := by
          simp [a, List.getD_eq_getElem?_getD, hm'pos]
        rw [ha0]
        have hfilt : (Au.filter fun t ↦ m' - (Snext.slotJobs t).card = 0) =
            B 0 ∪ (T ∩ B 1) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, B]
          constructor
          · rintro ⟨htA, hrem⟩
            rw [hSnext_card t] at hrem
            by_cases htT : t ∈ T
            · right; simp only [htT, ↓reduceIte] at hrem
              have := hT_rem_pos t htT; exact ⟨htT, htA, by omega⟩
            · left; simp only [htT, ↓reduceIte, add_zero] at hrem; exact ⟨htA, hrem⟩
          · rintro (⟨htA, hrem⟩ | ⟨htT, htA, hrem⟩)
            · have hnot : t ∉ T := fun htT ↦ by have := hT_rem_pos t htT; omega
              refine ⟨htA, ?_⟩; rw [hSnext_card t]; simp [hnot, hrem]
            · refine ⟨htA, ?_⟩; rw [hSnext_card t]; simp only [htT, ↓reduceIte]; omega
        rw [hfilt, Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]; intro t ht0 ht1
        have h1 := (Finset.mem_filter.mp ht0).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp ht1).2).2; omega
      | succ c' =>
        rw [happ.2.2.2 (c' + 1) (Nat.succ_pos _) hcm, Nat.add_sub_cancel,
          getD_residHist m' Au Sprev hcm]
        have hac' : a.getD c' 0 = (T ∩ B (c' + 1)).card := by
          simp [a, List.getD_eq_getElem?_getD, show c' < m' by omega]
        rw [hac']
        by_cases hlt : c' + 1 < m'
        · have hac1 : a.getD (c' + 1) 0 = (T ∩ B (c' + 2)).card := by
            simp [a, List.getD_eq_getElem?_getD, hlt]
          rw [hac1]
          have hfilt : (Au.filter fun t ↦ m' - (Snext.slotJobs t).card = c' + 1) =
              (B (c' + 1) \ (T ∩ B (c' + 1))) ∪ (T ∩ B (c' + 2)) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
              Finset.mem_inter, B]
            constructor
            · rintro ⟨htA, hrem⟩
              rw [hSnext_card t] at hrem
              by_cases htT : t ∈ T
              · right; simp only [htT, ↓reduceIte] at hrem
                have := hT_rem_pos t htT; exact ⟨htT, htA, by omega⟩
              · left; simp only [htT, ↓reduceIte, add_zero] at hrem
                exact ⟨⟨htA, hrem⟩, fun h ↦ htT h.1⟩
            · rintro (⟨⟨htA, hrem⟩, hnot⟩ | ⟨htT, htA, hrem⟩)
              · have hnotT : t ∉ T := fun htT ↦ hnot ⟨htT, htA, hrem⟩
                refine ⟨htA, ?_⟩; rw [hSnext_card t]; simp [hnotT, hrem]
              · refine ⟨htA, ?_⟩; rw [hSnext_card t]; simp only [htT, ↓reduceIte]; omega
          have hdisj : Disjoint (B (c' + 1) \ (T ∩ B (c' + 1))) (T ∩ B (c' + 2)) := by
            rw [Finset.disjoint_left]; intro t h1 h2
            have ha1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
            have ha2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2; omega
          rw [hfilt, Finset.card_union_of_disjoint hdisj,
            Finset.card_sdiff_of_subset Finset.inter_subset_right]
        · have hac1 : a.getD (c' + 1) 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [a]; omega)]; rfl
          rw [hac1, add_zero]
          have hfilt : (Au.filter fun t ↦ m' - (Snext.slotJobs t).card = c' + 1) =
              B (c' + 1) \ (T ∩ B (c' + 1)) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, B]
            constructor
            · rintro ⟨htA, hrem⟩
              rw [hSnext_card t] at hrem
              have hnotT : t ∉ T := fun htT ↦ by
                simp only [htT, ↓reduceIte] at hrem; omega
              simp only [hnotT, ↓reduceIte, add_zero] at hrem
              exact ⟨⟨htA, hrem⟩, fun h ↦ hnotT h.1⟩
            · rintro ⟨⟨htA, hrem⟩, hnot⟩
              have hnotT : t ∉ T := fun htT ↦ hnot ⟨htT, htA, hrem⟩
              refine ⟨htA, ?_⟩; rw [hSnext_card t]; simp [hnotT, hrem]
          rw [hfilt, Finset.card_sdiff_of_subset Finset.inter_subset_right]
    obtain ⟨w', hw'_mem, hw'_ge⟩ := mem_stepLaminarJob_accept hw₁_mem ha_mem
    rw [happ_eq] at hw'_mem
    have hthr_next : Snext.throughput jobs = Sprev.throughput jobs + (jobs[i]).weight := by
      have hcomp_eq : Snext.completed jobs = insert i (Sprev.completed jobs) := by
        ext k; simp only [Finset.mem_insert, Schedule.mem_completed, Snext, Sprev, restrictSchedule]
        by_cases hki : k = i
        · subst hki
          simp only [true_or, ↓reduceIte]
          exact ⟨fun _ ↦ trivial, fun _ ↦ by
            simp only [T, Fin.getElem_fin] at hdone ⊢; omega⟩
        · simp [hki]
      have hi_not_c : i ∉ Sprev.completed jobs := by
        rw [Schedule.mem_completed]; simp only [Sprev, restrictSchedule, hi_not,
          ↓reduceIte, Finset.card_empty]
        have := hpos _ (List.getElem_mem i.isLt); simp only [Fin.getElem_fin] at this ⊢; omega
      rw [Schedule.throughput_eq_sum, Schedule.throughput_eq_sum, hcomp_eq,
        Finset.sum_insert hi_not_c, add_comm]
    exact ⟨w', hw'_mem, by omega⟩

/-! ### Bottom-up node completeness, overall completeness, and exactness -/

private lemma laminarNodeTables_complete {jobs : List Job} {K m' : ℕ}
    (hm'pos : 0 < m')
    (hnonempty : ∀ j ∈ jobs, j.release ≤ j.deadline)
    (hpos : ∀ j ∈ jobs, 0 < j.processingTime)
    (hlam : IsLaminarFamily jobs)
    {S : Schedule jobs.length} (hSfeas : S.IsFeasible jobs K m') (hSnorm : S.IsNormalized jobs) :
    ∀ k ≤ (sortedWindows jobs).length, ∀ u < k,
      ∃ v, (residHist m' (S.activeSlots ∩ winFinset ((sortedWindows jobs).getD u (0, 0)))
          (restrictSchedule S (subtreeJobs jobs (sortedWindows jobs) K u)), v) ∈
          (laminarNodeTablesPrefix jobs (sortedWindows jobs) K m' k).getD u [] ∧
        (restrictSchedule S (subtreeJobs jobs (sortedWindows jobs) K u)).throughput jobs ≤ v := by
  classical
  set W := sortedWindows jobs
  set Astar := S.activeSlots
  have hAstar_K : Astar.card ≤ K := hSfeas.card_activeSlots_le
  obtain ⟨hnd, hmemW, hneW, hspanW, hlamW⟩ := sortedWindows_spec hnonempty hlam
  change W.Nodup at hnd
  change ∀ w, w ∈ W ↔ ∃ j ∈ jobs, (j.release, j.deadline) = w at hmemW
  change ∀ w ∈ W, w.1 ≤ w.2 at hneW
  change W.Pairwise (fun a b ↦ a.2 - a.1 ≤ b.2 - b.1) at hspanW
  change ∀ u v : Fin W.length, Finset.NestedOrDisjoint (winFinset W[u]) (winFinset W[v]) at hlamW
  intro k hk
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    intro u hu
    have hlen : (laminarNodeTablesPrefix jobs W K m' k).length = k :=
      length_laminarNodeTablesPrefix jobs W K m' k
    rw [laminarNodeTablesPrefix_succ]
    by_cases huk : u < k
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      exact ih (by omega) u huk
    · have heq : u = k := by omega
      subst heq
      have huW : u < W.length := by omega
      have hget : (laminarNodeTablesPrefix jobs W K m' u ++
          [processLaminarNode jobs W K m'
            (laminarNodeTablesPrefix jobs W K m' u) u]).getD u [] =
          processLaminarNode jobs W K m' (laminarNodeTablesPrefix jobs W K m' u) u := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        simp [hlen]
      rw [hget, processLaminarNode_eq]
      dsimp only
      set initTbl := (List.range (min K (privateCap W u) + 1)).map
        fun a ↦ (emptySlotProfile m' a, 0)
      have hA_priv_card : (Astar ∩ privateSlots W u).card ≤ min K (privateCap W u) := by
        refine le_min ((Finset.card_le_card Finset.inter_subset_left).trans hAstar_K) ?_
        rw [← card_privateSlots_eq hnd hneW hspanW hlamW huW]
        exact Finset.card_le_card Finset.inter_subset_right
      have hinit_mem : (residHist m' (Astar ∩ privateSlots W u) (restrictSchedule S ∅),
          (restrictSchedule S ∅).throughput jobs) ∈ initTbl := by
        rw [throughput_empty_restrict hpos S, ← residHist_empty_restrict m' _ S]
        exact List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le hA_priv_card), rfl⟩
      have hch_nd : (childrenOf W u).Nodup := by
        rw [childrenOf_eq]; exact List.nodup_range.filter _
      have hch_spec : ∀ v ∈ childrenOf W u, v < u ∧ parentOf W v = some u ∧
          winFinset (W.getD v (0, 0)) ⊂ winFinset (W.getD u (0, 0)) := by
        intro v hv
        rw [childrenOf_eq] at hv
        simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hv
        have hvlt : v < W.length := hv.1.trans huW
        have hpar := (parentOf_eq_some_iff hnd hneW hspanW hlamW hvlt u).mp hv.2
        refine ⟨hv.1, hv.2, ?_⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvlt,
          List.getElem?_eq_getElem huW, Option.getD_some]
        exact hpar.2.2.1
      have hch_disj : ∀ v₁ ∈ childrenOf W u, ∀ v₂ ∈ childrenOf W u, v₁ ≠ v₂ →
          Disjoint (winFinset (W.getD v₁ (0, 0))) (winFinset (W.getD v₂ (0, 0))) := by
        intro v₁ hv₁ v₂ hv₂ hne12
        have h1 := hch_spec v₁ hv₁
        have h2 := hch_spec v₂ hv₂
        have hv₁lt : v₁ < W.length := h1.1.trans huW
        have hv₂lt : v₂ < W.length := h2.1.trans huW
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv₁lt,
          List.getElem?_eq_getElem hv₂lt, Option.getD_some]
        exact disjoint_of_parentOf_eq hnd hneW hspanW hlamW hv₁lt hv₂lt hne12
          (h1.2.1.trans h2.2.1.symm)
      have hfold_ch : ∀ (vs : List ℕ), vs.Nodup → (∀ v ∈ vs, v ∈ childrenOf W u) →
          ∃ w, (residHist m'
              (Astar ∩ (privateSlots W u ∪
                vs.toFinset.biUnion fun v ↦ winFinset (W.getD v (0, 0))))
              (restrictSchedule S (vs.toFinset.biUnion fun v ↦ subtreeJobs jobs W K v)), w) ∈
            vs.foldl (fun acc v ↦ combineProfileTables K acc
              ((laminarNodeTablesPrefix jobs W K m' u).getD v [])) initTbl ∧
            (restrictSchedule S
              (vs.toFinset.biUnion fun v ↦ subtreeJobs jobs W K v)).throughput jobs ≤ w := by
        intro vs hvs_nd hvs_sub
        induction vs using List.reverseRecOn with
        | nil => exact ⟨_, by simpa using hinit_mem, le_rfl⟩
        | append_singleton xs v ih_ch =>
          rw [List.nodup_append] at hvs_nd
          have hxs_nd : xs.Nodup := hvs_nd.1
          have hv_not_xs : v ∉ xs := fun hm ↦ hvs_nd.2.2 v hm v (List.mem_singleton_self _) rfl
          have hxs_sub : ∀ w ∈ xs, w ∈ childrenOf W u := fun w hw ↦ hvs_sub w (by simp [hw])
          have hv_ch : v ∈ childrenOf W u := hvs_sub v (by simp)
          obtain ⟨w₁, hw₁_mem, hw₁_ge⟩ := ih_ch hxs_nd hxs_sub
          obtain ⟨w₂, hw₂_mem, hw₂_ge⟩ := ih (by omega) v (hch_spec v hv_ch).1
          set D₁ := privateSlots W u ∪ xs.toFinset.biUnion fun w ↦ winFinset (W.getD w (0, 0))
          set D₂ := winFinset (W.getD v (0, 0))
          set J₁ := xs.toFinset.biUnion fun w ↦ subtreeJobs jobs W K w
          set J₂ := subtreeJobs jobs W K v
          have hDdisj : Disjoint D₁ D₂ := by
            rw [Finset.disjoint_union_left]
            refine ⟨?_, ?_⟩
            · rw [Finset.disjoint_left]; intro t htP htV
              rw [privateSlots_eq] at htP
              exact (Finset.mem_sdiff.mp htP).2
                (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv_ch, htV⟩)
            · rw [Finset.disjoint_biUnion_left]; intro w hw
              exact hch_disj w (hxs_sub w (List.mem_toFinset.mp hw)) v hv_ch
                (fun h ↦ hv_not_xs (h ▸ List.mem_toFinset.mp hw))
          have hJdisj : Disjoint J₁ J₂ := by
            rw [Finset.disjoint_biUnion_left]; intro w hw; rw [Finset.disjoint_left]
            intro i hiw hiv
            have h1 := (Finset.mem_filter.mp hiw).2.2
            have h2 := (Finset.mem_filter.mp hiv).2.2
            have hne_i : (jobs[i]).release ∈ (jobs[i]).window :=
              Job.mem_window.mpr ⟨le_rfl, hnonempty _ (List.getElem_mem i.isLt)⟩
            exact Finset.disjoint_left.mp
              (hch_disj w (hxs_sub w (List.mem_toFinset.mp hw)) v hv_ch
                (fun h ↦ hv_not_xs (h ▸ List.mem_toFinset.mp hw))) (h1 hne_i) (h2 hne_i)
          have hJ₁D : ∀ i ∈ J₁, S.slots i ⊆ D₁ := fun i hi t ht ↦ by
            obtain ⟨w, hw, hiw⟩ := Finset.mem_biUnion.mp hi
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨w, hw, (Finset.mem_filter.mp hiw).2.2 (hSfeas.in_window i ht)⟩)
          have hJ₂D : ∀ i ∈ J₂, S.slots i ⊆ D₂ := fun i hi t ht ↦
            (Finset.mem_filter.mp hi).2.2 (hSfeas.in_window i ht)
          have hsumK : (residHist m' (Astar ∩ D₁) (restrictSchedule S J₁)).sum +
              (residHist m' (Astar ∩ D₂) (restrictSchedule S J₂)).sum ≤ K := by
            rw [sum_residHist _ (fun t ↦ (restrictSchedule_slotJobs_le S J₁ t).trans
              (hSfeas.card_slotJobs_le t)),
              sum_residHist _ (fun t ↦ (restrictSchedule_slotJobs_le S J₂ t).trans
                (hSfeas.card_slotJobs_le t)),
              ← Finset.card_union_of_disjoint
                (hDdisj.mono Finset.inter_subset_right Finset.inter_subset_right)]
            exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
              Finset.inter_subset_left)).trans hAstar_K
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          obtain ⟨w', hw'_mem, hw'_ge⟩ := mem_combineProfileTables_of_mem hw₁_mem hw₂_mem hsumK
          rw [residHist_union_restrict hDdisj hJ₁D hJ₂D] at hw'_mem
          have hDeq : D₁ ∪ D₂ = privateSlots W u ∪
              (xs ++ [v]).toFinset.biUnion fun w ↦ winFinset (W.getD w (0, 0)) := by
            ext t
            simp only [D₁, D₂, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset,
              List.mem_append, List.mem_singleton]
            constructor
            · rintro ((hP | ⟨w, hw, ht⟩) | ht)
              · exact Or.inl hP
              · exact Or.inr ⟨w, Or.inl hw, ht⟩
              · exact Or.inr ⟨v, Or.inr rfl, ht⟩
            · rintro (hP | ⟨w, hw | rfl, ht⟩)
              · exact Or.inl (Or.inl hP)
              · exact Or.inl (Or.inr ⟨w, hw, ht⟩)
              · exact Or.inr ht
          have hJeq : J₁ ∪ J₂ =
              (xs ++ [v]).toFinset.biUnion fun w ↦ subtreeJobs jobs W K w := by
            ext i; simp [J₁, J₂, or_comm]
          rw [hDeq, hJeq] at hw'_mem
          refine ⟨w', hw'_mem, ?_⟩
          rw [← hJeq, throughput_union_restrict hpos S hJdisj]
          omega
      have hD_full : privateSlots W u ∪
          (childrenOf W u).toFinset.biUnion (fun v ↦ winFinset (W.getD v (0, 0))) =
          winFinset (W.getD u (0, 0)) := by
        rw [privateSlots_eq]
        refine Finset.sdiff_union_of_subset fun t ht ↦ ?_
        obtain ⟨v, hv, htv⟩ := Finset.mem_biUnion.mp ht
        exact (hch_spec v (List.mem_toFinset.mp hv)).2.2.subset htv
      set combined := (childrenOf W u).foldl
        (fun acc v ↦ combineProfileTables K acc
          ((laminarNodeTablesPrefix jobs W K m' u).getD v [])) initTbl
      obtain ⟨wC, hwC_mem, hwC_ge⟩ := hfold_ch (childrenOf W u) hch_nd (fun _ h ↦ h)
      rw [hD_full] at hwC_mem
      rw [nodeJobs_eq_map, List.foldl_map]
      have hnj_nd : (nodeJobIndices jobs W K u).Nodup := (List.nodup_finRange _).filter _
      have hnj_spec : ∀ i ∈ nodeJobIndices jobs W K u,
          (jobs[i]).processingTime ≤ K ∧ (jobs[i]).window = winFinset (W.getD u (0, 0)) ∧
          i ∉ (childrenOf W u).toFinset.biUnion fun v ↦ subtreeJobs jobs W K v := by
        intro i hi
        simp only [nodeJobIndices, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq] at hi
        have hwin : (jobs[i]).window = winFinset (W.getD u (0, 0)) := by
          rw [← winFinset_job_eq, hi.2]
        refine ⟨hi.1, hwin, fun hmem ↦ ?_⟩
        obtain ⟨v, hv, hiv⟩ := Finset.mem_biUnion.mp hmem
        have hsub := (Finset.mem_filter.mp hiv).2.2
        rw [hwin] at hsub
        exact (hch_spec v (List.mem_toFinset.mp hv)).2.2.not_subset hsub
      set Au := Astar ∩ winFinset (W.getD u (0, 0))
      set Jch := (childrenOf W u).toFinset.biUnion fun v ↦ subtreeJobs jobs W K v
      have hfold_j : ∀ (js : List (Fin jobs.length)), js.Nodup →
          (∀ i ∈ js, i ∈ nodeJobIndices jobs W K u) →
          ∃ w, (residHist m' Au (restrictSchedule S (js.toFinset ∪ Jch)), w) ∈
            js.foldl (fun acc i ↦ stepLaminarJob jobs[i] acc) combined ∧
            (restrictSchedule S (js.toFinset ∪ Jch)).throughput jobs ≤ w := by
        intro js hjs_nd hjs_sub
        induction js using List.reverseRecOn with
        | nil =>
          refine ⟨wC, ?_, ?_⟩
          · simpa only [List.foldl_nil, List.toFinset_nil, Finset.empty_union] using hwC_mem
          · simpa only [List.toFinset_nil, Finset.empty_union] using hwC_ge
        | append_singleton xs i ih_j =>
          rw [List.nodup_append] at hjs_nd
          have hxs_nd : xs.Nodup := hjs_nd.1
          have hi_not_xs : i ∉ xs := fun hm ↦ hjs_nd.2.2 i hm i (List.mem_singleton_self _) rfl
          have hxs_sub : ∀ j ∈ xs, j ∈ nodeJobIndices jobs W K u :=
            fun j hj ↦ hjs_sub j (by simp [hj])
          have hi_nj : i ∈ nodeJobIndices jobs W K u := hjs_sub i (by simp)
          obtain ⟨w₁, hw₁_mem, hw₁_ge⟩ := ih_j hxs_nd hxs_sub
          have hi_spec := hnj_spec i hi_nj
          set Jprev := xs.toFinset ∪ Jch
          have hi_not : i ∉ Jprev := by simp [Jprev, hi_not_xs, hi_spec.2.2]
          have hT_sub_Au : S.slots i ⊆ Au := fun t ht ↦ Finset.mem_inter.mpr
            ⟨mem_activeSlots_iff'.mpr ⟨i, ht⟩, hi_spec.2.1 ▸ hSfeas.in_window i ht⟩
          have hJeq : (xs ++ [i]).toFinset ∪ Jch = insert i Jprev := by
            ext k; simp only [Jprev, Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
              List.mem_append, List.mem_singleton]; tauto
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hJeq]
          exact stepLaminarJob_complete hm'pos hpos hSfeas hSnorm hi_not hT_sub_Au hw₁_mem hw₁_ge
      have hJ_full : (nodeJobIndices jobs W K u).toFinset ∪ Jch = subtreeJobs jobs W K u := by
        ext i
        simp only [Finset.mem_union, List.mem_toFinset, nodeJobIndices, List.mem_filter,
          List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, Jch,
          Finset.mem_biUnion, subtreeJobs, Finset.mem_filter, Finset.mem_univ]
        constructor
        · rintro (⟨hpK, hweq⟩ | ⟨v, hv, hpK, hsub⟩)
          · exact ⟨hpK, by rw [← winFinset_job_eq, hweq]⟩
          · exact ⟨hpK, hsub.trans (hch_spec v hv).2.2.subset⟩
        · rintro ⟨hpK, hsub⟩
          have hw_mem : ((jobs[i]).release, (jobs[i]).deadline) ∈ W :=
            (hmemW _).mpr ⟨jobs[i], List.getElem_mem i.isLt, rfl⟩
          obtain ⟨w, hwlt, hweq⟩ := List.mem_iff_getElem.mp hw_mem
          by_cases hwu : w = u
          · subst hwu; left; refine ⟨hpK, ?_⟩
            rw [← hweq, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hwlt, Option.getD_some]
          · right
            have hss : winFinset W[w] ⊂ winFinset (W[u]'huW) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨?_, ?_⟩
              · rw [hweq, winFinset_job_eq]
                simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem huW] using hsub
              · intro heq
                have hw1 := hneW _ (List.getElem_mem hwlt)
                have hu1 := hneW _ (List.getElem_mem huW)
                have h1 := mem_winFinset.mp (heq ▸ mem_winFinset.mpr ⟨le_rfl, hw1⟩)
                have h2 := mem_winFinset.mp (heq ▸ mem_winFinset.mpr ⟨hw1, le_rfl⟩)
                have h3 := mem_winFinset.mp (heq.symm ▸ mem_winFinset.mpr ⟨le_rfl, hu1⟩)
                have h4 := mem_winFinset.mp (heq.symm ▸ mem_winFinset.mpr ⟨hu1, le_rfl⟩)
                exact hwu ((List.Nodup.getElem_inj_iff hnd).mp (Prod.ext (by omega) (by omega)))
            obtain ⟨v, hv, hsubv⟩ := exists_child_superset_of_ssubset hnd hneW hspanW hlamW
              huW hwlt hss
            exact ⟨v, hv, hpK, by rwa [← winFinset_job_eq, ← hweq]⟩
      obtain ⟨wF, hwF_mem, hwF_ge⟩ := hfold_j (nodeJobIndices jobs W K u) hnj_nd (fun _ h ↦ h)
      rw [hJ_full] at hwF_mem hwF_ge
      exact ⟨wF, hwF_mem, hwF_ge⟩

/-- **Theorem 4 (Completeness, `main.tex:712–728`)**: On every laminar interval family with
nonempty windows and positive processing times, `laminarDP` achieves at least `optThroughput`. -/
theorem optThroughput_le_laminarDP {jobs : List Job}
    (hnonempty : ∀ j ∈ jobs, j.release ≤ j.deadline)
    (hpos : ∀ j ∈ jobs, 0 < j.processingTime)
    (hlam : IsLaminarFamily jobs) (K m : ℕ) :
    optThroughput jobs K m ≤ laminarDP jobs K m := by
  classical
  set m' := min m jobs.length
  by_cases htriv : m' = 0 ∨ K = 0
  · obtain ⟨S, hSfeas, hSopt⟩ := exists_optimal_schedule jobs K m'
    rw [← optThroughput_min_length jobs K m, ← hSopt, Schedule.throughput_eq_sum]
    have hemp : S.completed jobs = ∅ := by
      ext i
      simp only [Schedule.mem_completed, Finset.notMem_empty, iff_false, not_le]
      have hppos : 0 < (jobs[i.val]).processingTime := hpos _ (List.getElem_mem i.isLt)
      rcases htriv with hm0 | hK0
      · have hzero : S.slots i = ∅ := by
          ext t; simp only [Finset.notMem_empty, iff_false]; intro hti
          have h1 : 1 ≤ (S.slotJobs t).card :=
            Finset.one_le_card.mpr ⟨i, Schedule.mem_slotJobs.mpr hti⟩
          have h2 := hSfeas.card_slotJobs_le t; omega
        simpa [hzero] using hppos
      · have hact0 : S.activeSlots = ∅ :=
          Finset.card_eq_zero.mp (by have := hSfeas.card_activeSlots_le; omega)
        have hzero : S.slots i = ∅ := by
          ext t; simp only [Finset.notMem_empty, iff_false]; intro hti
          have := mem_activeSlots_iff'.mpr ⟨i, hti⟩
          rw [hact0] at this; simp at this
        simpa [hzero] using hppos
    simp [hemp]
  · push Not at htriv
    have hm'pos : 0 < m' := Nat.pos_of_ne_zero htriv.1
    have hKpos : 0 < K := Nat.pos_of_ne_zero htriv.2
    set W := sortedWindows jobs
    obtain ⟨hnd, hmemW, hneW, hspanW, hlamW⟩ := sortedWindows_spec hnonempty hlam
    obtain ⟨S₀, hS₀feas, hS₀opt⟩ := exists_optimal_schedule jobs K m'
    obtain ⟨S, hSfeas, hSnorm, _, _, hSthr⟩ := Schedule.exists_normalized_of_isFeasible hS₀feas
    have hSopt : S.throughput jobs = optThroughput jobs K m := by
      rw [hSthr, hS₀opt, optThroughput_min_length jobs K m]
    set Astar := S.activeSlots
    have hAstar_K : Astar.card ≤ K := hSfeas.card_activeSlots_le
    have hroots_nd : (rootsOf W).Nodup := by
      rw [rootsOf_eq]; exact List.nodup_range.filter _
    have hroots_spec : ∀ r ∈ rootsOf W, r < W.length ∧ parentOf W r = none := by
      intro r hr
      rw [rootsOf_eq] at hr
      simp only [List.mem_filter, List.mem_range, Option.isNone_iff_eq_none] at hr
      exact hr
    have hroots_disj : ∀ r₁ ∈ rootsOf W, ∀ r₂ ∈ rootsOf W, r₁ ≠ r₂ →
        Disjoint (winFinset (W.getD r₁ (0, 0))) (winFinset (W.getD r₂ (0, 0))) := by
      intro r₁ hr₁ r₂ hr₂ hne12
      have h1 := hroots_spec r₁ hr₁
      have h2 := hroots_spec r₂ hr₂
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1.1,
        List.getElem?_eq_getElem h2.1, Option.getD_some]
      exact disjoint_of_parentOf_eq hnd hneW hspanW hlamW h1.1 h2.1 hne12 (h1.2.trans h2.2.symm)
    have hnodes := laminarNodeTables_complete hm'pos hnonempty hpos hlam hSfeas hSnorm
      W.length le_rfl
    have hfold_r : ∀ (rs : List ℕ), rs.Nodup → (∀ r ∈ rs, r ∈ rootsOf W) →
        ∃ w, (residHist m'
            (Astar ∩ (rs.toFinset.biUnion fun r ↦ winFinset (W.getD r (0, 0))))
            (restrictSchedule S (rs.toFinset.biUnion fun r ↦ subtreeJobs jobs W K r)), w) ∈
          rs.foldl (fun acc r ↦ combineProfileTables K acc
            ((laminarNodeTables jobs W K m').getD r [])) [(emptySlotProfile m' 0, 0)] ∧
          (restrictSchedule S
            (rs.toFinset.biUnion fun r ↦ subtreeJobs jobs W K r)).throughput jobs ≤ w := by
      intro rs hrs_nd hrs_sub
      induction rs using List.reverseRecOn with
      | nil =>
        refine ⟨0, ?_, ?_⟩
        · have hhist0 : residHist m' ∅ (restrictSchedule S ∅) = emptySlotProfile m' 0 :=
            (residHist_empty_restrict m' ∅ S).symm
          simp [hhist0]
        · simp [throughput_empty_restrict hpos S]
      | append_singleton xs r ih_r =>
        rw [List.nodup_append] at hrs_nd
        have hxs_nd : xs.Nodup := hrs_nd.1
        have hr_not : r ∉ xs := fun hm ↦ hrs_nd.2.2 r hm r (List.mem_singleton_self _) rfl
        have hxs_sub : ∀ w ∈ xs, w ∈ rootsOf W := fun w hw ↦ hrs_sub w (by simp [hw])
        have hr_rt : r ∈ rootsOf W := hrs_sub r (by simp)
        obtain ⟨w₁, hw₁_mem, hw₁_ge⟩ := ih_r hxs_nd hxs_sub
        obtain ⟨w₂, hw₂_mem, hw₂_ge⟩ := hnodes r (hroots_spec r hr_rt).1
        rw [← laminarNodeTables_eq_prefix] at hw₂_mem
        set D₁ := xs.toFinset.biUnion fun w ↦ winFinset (W.getD w (0, 0))
        set D₂ := winFinset (W.getD r (0, 0))
        set J₁ := xs.toFinset.biUnion fun w ↦ subtreeJobs jobs W K w
        set J₂ := subtreeJobs jobs W K r
        have hDdisj : Disjoint D₁ D₂ := by
          rw [Finset.disjoint_biUnion_left]; intro w hw
          exact hroots_disj w (hxs_sub w (List.mem_toFinset.mp hw)) r hr_rt
            (fun h ↦ hr_not (h ▸ List.mem_toFinset.mp hw))
        have hJdisj : Disjoint J₁ J₂ := by
          rw [Finset.disjoint_biUnion_left]; intro w hw; rw [Finset.disjoint_left]
          intro i hiw hir
          have h1 := (Finset.mem_filter.mp hiw).2.2
          have h2 := (Finset.mem_filter.mp hir).2.2
          have hne_i : (jobs[i]).release ∈ (jobs[i]).window :=
            Job.mem_window.mpr ⟨le_rfl, hnonempty _ (List.getElem_mem i.isLt)⟩
          exact Finset.disjoint_left.mp
            (hroots_disj w (hxs_sub w (List.mem_toFinset.mp hw)) r hr_rt
              (fun h ↦ hr_not (h ▸ List.mem_toFinset.mp hw))) (h1 hne_i) (h2 hne_i)
        have hJ₁D : ∀ i ∈ J₁, S.slots i ⊆ D₁ := fun i hi t ht ↦ by
          obtain ⟨w, hw, hiw⟩ := Finset.mem_biUnion.mp hi
          exact Finset.mem_biUnion.mpr
            ⟨w, hw, (Finset.mem_filter.mp hiw).2.2 (hSfeas.in_window i ht)⟩
        have hJ₂D : ∀ i ∈ J₂, S.slots i ⊆ D₂ := fun i hi t ht ↦
          (Finset.mem_filter.mp hi).2.2 (hSfeas.in_window i ht)
        have hsumK : (residHist m' (Astar ∩ D₁) (restrictSchedule S J₁)).sum +
            (residHist m' (Astar ∩ D₂) (restrictSchedule S J₂)).sum ≤ K := by
          rw [sum_residHist _ (fun t ↦ (restrictSchedule_slotJobs_le S J₁ t).trans
            (hSfeas.card_slotJobs_le t)),
            sum_residHist _ (fun t ↦ (restrictSchedule_slotJobs_le S J₂ t).trans
              (hSfeas.card_slotJobs_le t)),
            ← Finset.card_union_of_disjoint
              (hDdisj.mono Finset.inter_subset_right Finset.inter_subset_right)]
          exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
            Finset.inter_subset_left)).trans hAstar_K
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨w', hw'_mem, hw'_ge⟩ := mem_combineProfileTables_of_mem hw₁_mem hw₂_mem hsumK
        rw [residHist_union_restrict hDdisj hJ₁D hJ₂D] at hw'_mem
        have hDeq : D₁ ∪ D₂ = (xs ++ [r]).toFinset.biUnion fun w ↦ winFinset (W.getD w (0, 0)) := by
          ext t; simp [D₁, D₂, or_comm]
        have hJeq : J₁ ∪ J₂ = (xs ++ [r]).toFinset.biUnion fun w ↦ subtreeJobs jobs W K w := by
          ext i; simp [J₁, J₂, or_comm]
        rw [hDeq, hJeq] at hw'_mem
        refine ⟨w', hw'_mem, ?_⟩
        rw [← hJeq, throughput_union_restrict hpos S hJdisj]
        omega
    obtain ⟨wRoot, hwRoot_mem, hwRoot_ge⟩ := hfold_r (rootsOf W) hroots_nd (fun _ h ↦ h)
    have hcomp_all : (restrictSchedule S
        ((rootsOf W).toFinset.biUnion fun r ↦ subtreeJobs jobs W K r)).completed jobs =
        S.completed jobs := by
      ext i
      simp only [Schedule.mem_completed, restrictSchedule]
      have hmem_of_comp : (jobs[i]).processingTime ≤ (S.slots i).card →
          i ∈ (rootsOf W).toFinset.biUnion fun r ↦ subtreeJobs jobs W K r := by
        intro hge
        have hpK : (jobs[i]).processingTime ≤ K := by
          have hsub : S.slots i ⊆ S.activeSlots := fun t ht ↦ mem_activeSlots_iff'.mpr ⟨i, ht⟩
          exact hge.trans ((Finset.card_le_card hsub).trans hSfeas.card_activeSlots_le)
        have hw_mem : ((jobs[i]).release, (jobs[i]).deadline) ∈ W :=
          (hmemW _).mpr ⟨jobs[i], List.getElem_mem i.isLt, rfl⟩
        obtain ⟨w, hwlt, hweq⟩ := List.mem_iff_getElem.mp hw_mem
        obtain ⟨r, hr, hsubr⟩ := exists_root_superset hnd hneW hspanW hlamW hwlt
        refine Finset.mem_biUnion.mpr ⟨r, List.mem_toFinset.mpr hr, ?_⟩
        simp only [subtreeJobs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hpK, by rwa [← winFinset_job_eq, ← hweq]⟩
      by_cases hi : i ∈ (rootsOf W).toFinset.biUnion fun r ↦ subtreeJobs jobs W K r
      · simp [hi]
      · simp only [hi, ↓reduceIte, Finset.card_empty]
        have hp := hpos _ (List.getElem_mem i.isLt)
        constructor
        · intro h; simp only [Fin.getElem_fin] at hp h; omega
        · intro h; exact absurd (hmem_of_comp h) hi
    have hthr_root : (restrictSchedule S
        ((rootsOf W).toFinset.biUnion fun r ↦ subtreeJobs jobs W K r)).throughput jobs =
        S.throughput jobs := by
      rw [Schedule.throughput_eq_sum, Schedule.throughput_eq_sum, hcomp_all]
    rw [laminarDP_eq_of_pos jobs K m hm'pos hKpos, ← hSopt, ← hthr_root]
    rw [← laminarRootTable_eq] at hwRoot_mem
    exact hwRoot_ge.trans ((foldl_max_profile_ge _ 0).2 _ hwRoot_mem)

/-- **Theorem 4 (Exactness, `main.tex:692–729`)**: On every laminar interval family with nonempty
windows and positive processing times, `laminarDP` computes the exact optimal weighted
throughput. -/
theorem laminarDP_eq_optThroughput {jobs : List Job}
    (hnonempty : ∀ j ∈ jobs, j.release ≤ j.deadline)
    (hpos : ∀ j ∈ jobs, 0 < j.processingTime)
    (hlam : IsLaminarFamily jobs) (K m : ℕ) :
    laminarDP jobs K m = optThroughput jobs K m :=
  le_antisymm (laminarDP_le_optThroughput hnonempty hpos hlam K m)
    (optThroughput_le_laminarDP hnonempty hpos hlam K m)

/-- Every duplicate-free table whose keys lie in `capProfiles K m` has length at most
`Nat.choose (K + m + 1) (m + 1)` (`main.tex:639`). -/
theorem length_le_choose_of_capProfiles {K m : ℕ} {tbl : List (List ℕ × ℕ)}
    (hnd : (tbl.map Prod.fst).Nodup)
    (hvalid : ∀ e ∈ tbl, e.1.length = m + 1 ∧ e.1.sum ≤ K) :
    tbl.length ≤ Nat.choose (K + m + 1) (m + 1) := by
  have hsub : (tbl.map Prod.fst).toFinset ⊆ (capProfiles K m).toFinset := by
    intro h hh
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
    exact List.mem_toFinset.mpr ((mem_capProfiles_iff K m e.1).mpr (hvalid e he))
  calc tbl.length
      = (tbl.map Prod.fst).length := (List.length_map Prod.fst).symm
    _ = (tbl.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (capProfiles K m).toFinset.card := Finset.card_le_card hsub
    _ = (capProfiles K m).length := List.toFinset_card_of_nodup (nodup_capProfiles K m)
    _ = Nat.choose (K + m + 1) (m + 1) := length_capProfiles K m

end Papers.arxiv_2608_29418
