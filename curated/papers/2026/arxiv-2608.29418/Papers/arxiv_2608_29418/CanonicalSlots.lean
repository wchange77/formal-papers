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

public import Papers.arxiv_2608_29418.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Time Slots and Horizon Compression (`lem:canonical_time_slots`)

Formalizes Lemma 1 (`lem:canonical_time_slots`) of `arXiv:2608.29418`, Section 2, together with its
order-preserving schedule-compression extension used in Section 3 (Theorem 3 horizon compression).

## Main definitions

* `jobEndpoints`: release times and deadlines of all jobs.
* `canonicalSlots`: the `O(nK)` candidate time slots
  `C = ⋃_{j ∈ J} ([r_j - K, r_j + K] ∪ [d_j - K, d_j + K])`.

## Main results

* `card_canonicalSlots_le`: `|C| ≤ 2 n (2K + 1)`.
* `exists_activeSet_subset_canonicalSlots` (Lemma 1 / `lem:canonical_time_slots`): every active
  set `A` with `|A| ≤ K` compresses to `A' ⊆ C` with `|A'| ≤ |A|` preserving `|A ∩ W_j|` for all
  jobs.
* `exists_schedule_subset_canonicalSlots`: every bounded-capacity feasible schedule compresses
  order-preservingly onto `C`, preserving feasibility, active slot bound, completed jobs, and
  weighted throughput.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset

/-- The set of release-time and deadline endpoints of all jobs. -/
def jobEndpoints (jobs : List Job) : Finset ℤ :=
  jobs.toFinset.biUnion fun j ↦ {j.release, j.deadline}

/-- The canonical time slots `C = ⋃_{j ∈ J} ([r_j - K, r_j + K] ∪ [d_j - K, d_j + K])`
within distance `K` of release times and deadlines (`lem:canonical_time_slots`). -/
def canonicalSlots (jobs : List Job) (K : ℕ) : Finset ℤ :=
  jobs.toFinset.biUnion fun j ↦
    Finset.Icc (j.release - K) (j.release + K) ∪ Finset.Icc (j.deadline - K) (j.deadline + K)

/-- Membership in `canonicalSlots`. -/
theorem mem_canonicalSlots {jobs : List Job} {K : ℕ} {t : ℤ} :
    t ∈ canonicalSlots jobs K ↔
      ∃ j ∈ jobs,
        (j.release - K ≤ t ∧ t ≤ j.release + K) ∨
        (j.deadline - K ≤ t ∧ t ≤ j.deadline + K) := by
  simp [canonicalSlots]

/-- Every job endpoint lies in `canonicalSlots`. -/
theorem jobEndpoints_subset_canonicalSlots (jobs : List Job) (K : ℕ) :
    jobEndpoints jobs ⊆ canonicalSlots jobs K := by
  intro t ht
  simp only [jobEndpoints, mem_biUnion, List.mem_toFinset, mem_insert, mem_singleton] at ht
  rcases ht with ⟨j, hj, rfl | rfl⟩ <;>
    exact mem_canonicalSlots.mpr ⟨j, hj, by omega⟩

/-- Upper bound `|C| ≤ 2 n (2K + 1) = O(nK)` on the number of canonical time slots. -/
theorem card_canonicalSlots_le (jobs : List Job) (K : ℕ) :
    (canonicalSlots jobs K).card ≤ 2 * jobs.length * (2 * K + 1) := by
  calc (canonicalSlots jobs K).card
      ≤ ∑ j ∈ jobs.toFinset,
          (Finset.Icc (j.release - K) (j.release + K) ∪
            Finset.Icc (j.deadline - K) (j.deadline + K)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ jobs.toFinset, (2 * (2 * K + 1)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 : (Finset.Icc (j.release - K) (j.release + K)).card = 2 * K + 1 := by
          simp [Int.card_Icc]; omega
        have h2 : (Finset.Icc (j.deadline - K) (j.deadline + K)).card = 2 * K + 1 := by
          simp [Int.card_Icc]; omega
        calc (Finset.Icc (j.release - K) (j.release + K) ∪
                Finset.Icc (j.deadline - K) (j.deadline + K)).card
            ≤ (Finset.Icc (j.release - K) (j.release + K)).card +
                (Finset.Icc (j.deadline - K) (j.deadline + K)).card := Finset.card_union_le _ _
          _ = 2 * (2 * K + 1) := by omega
    _ = jobs.toFinset.card * (2 * (2 * K + 1)) := by simp
    _ ≤ jobs.length * (2 * (2 * K + 1)) :=
        Nat.mul_le_mul_right _ jobs.toFinset_card_le
    _ = 2 * jobs.length * (2 * K + 1) := by ring

/-- Order-preserving compression of active slots `A` toward their preceding endpoints in `E`. -/
private def compressSlot (E A : Finset ℤ) (hE : E.Nonempty) (a : ℤ) : ℤ :=
  if h : (E.filter (· ≤ a)).Nonempty then
    let e := (E.filter (· ≤ a)).max' h
    if a ∈ E then a else e + ((A.filter fun x ↦ e < x ∧ x ≤ a).card : ℤ)
  else E.min' hE

private lemma compressSlot_bounds {E A : Finset ℤ} (hE : E.Nonempty) {a : ℤ}
    (ha : E.min' hE ≤ a) :
    ∃ h : (E.filter (· ≤ a)).Nonempty,
      let e := (E.filter (· ≤ a)).max' h
      e ∈ E ∧ e ≤ compressSlot E A hE a ∧ compressSlot E A hE a ≤ a ∧
      (a ∉ E → a ∈ A → e < compressSlot E A hE a) ∧
      (∀ x ∈ E, x ≤ a → x ≤ e) ∧
      compressSlot E A hE a ≤ e + (A.card : ℤ) := by
  have hne : (E.filter (· ≤ a)).Nonempty :=
    ⟨E.min' hE, Finset.mem_filter.mpr ⟨Finset.min'_mem E hE, ha⟩⟩
  refine ⟨hne, ?_⟩
  dsimp only
  set e := (E.filter (· ≤ a)).max' hne with he_def
  have he_mem : e ∈ E.filter (· ≤ a) := Finset.max'_mem _ hne
  have heE : e ∈ E := (Finset.mem_filter.mp he_mem).1
  have hea : e ≤ a := (Finset.mem_filter.mp he_mem).2
  have hmax : ∀ x ∈ E, x ≤ a → x ≤ e := fun x hx hxa ↦
    Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hx, hxa⟩)
  have hcard_le_gap : ((A.filter fun x ↦ e < x ∧ x ≤ a).card : ℤ) ≤ a - e := by
    have hsub : A.filter (fun x ↦ e < x ∧ x ≤ a) ⊆ Finset.Ioc e a := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
      exact hx.2
    have hc : (A.filter fun x ↦ e < x ∧ x ≤ a).card ≤ (Finset.Ioc e a).card :=
      Finset.card_le_card hsub
    have hIoc : ((Finset.Ioc e a).card : ℤ) = a - e := by
      simp only [Int.card_Ioc]; omega
    omega
  have hcard_le_A : (A.filter fun x ↦ e < x ∧ x ≤ a).card ≤ A.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hcs : compressSlot E A hE a =
      if a ∈ E then a else e + ((A.filter fun x ↦ e < x ∧ x ≤ a).card : ℤ) := by
    simp [compressSlot, hne, he_def]
  rw [hcs]
  split_ifs with haE
  · have hea' : a ≤ e := hmax a haE le_rfl
    have heq : e = a := le_antisymm hea hea'
    refine ⟨heE, by omega, le_rfl, fun h ↦ absurd haE h, hmax, by omega⟩
  · refine ⟨heE, by omega, by omega, fun _ haA ↦ ?_, hmax, by omega⟩
    have hlt : e < a := lt_of_le_of_ne hea fun h ↦ haE (h ▸ heE)
    have hpos : 0 < (A.filter fun x ↦ e < x ∧ x ≤ a).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haA, hlt, le_rfl⟩⟩
    omega

private lemma compressSlot_strictMonoOn {E A : Finset ℤ} (hE : E.Nonempty)
    {a b : ℤ} (hbA : b ∈ A) (ha : E.min' hE ≤ a) (hb : E.min' hE ≤ b)
    (hab : a < b) :
    compressSlot E A hE a < compressSlot E A hE b := by
  obtain ⟨hneA, heAE, _, hca_le, _, hmaxA, _⟩ := compressSlot_bounds (A := A) hE ha
  obtain ⟨hneB, heBE, hcb_ge, _, _, hmaxB, _⟩ := compressSlot_bounds (A := A) hE hb
  set eA := (E.filter (· ≤ a)).max' hneA with heA_def
  set eB := (E.filter (· ≤ b)).max' hneB with heB_def
  have heA_le_eB : eA ≤ eB :=
    hmaxB eA heAE ((Finset.mem_filter.mp (Finset.max'_mem _ hneA)).2.trans hab.le)
  by_cases heq : eA = eB
  · have hb_notE : b ∉ E := by
      intro hbE
      have h1 : b ≤ eB := hmaxB b hbE le_rfl
      have h2 : eA ≤ a := (Finset.mem_filter.mp (Finset.max'_mem _ hneA)).2
      omega
    have hcb : compressSlot E A hE b = eB + ((A.filter fun x ↦ eB < x ∧ x ≤ b).card : ℤ) := by
      simp [compressSlot, hneB, hb_notE, heB_def]
    by_cases haE : a ∈ E
    · have hca : compressSlot E A hE a = a := by simp [compressSlot, hneA, haE]
      have hae : a = eA := le_antisymm (hmaxA a haE le_rfl)
        (Finset.mem_filter.mp (Finset.max'_mem _ hneA)).2
      have hpos : 0 < (A.filter fun x ↦ eB < x ∧ x ≤ b).card :=
        Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbA, by omega, le_rfl⟩⟩
      omega
    · have hca : compressSlot E A hE a = eA + ((A.filter fun x ↦ eA < x ∧ x ≤ a).card : ℤ) := by
        simp [compressSlot, hneA, haE, heA_def]
      have hss : A.filter (fun x ↦ eA < x ∧ x ≤ a) ⊂ A.filter (fun x ↦ eB < x ∧ x ≤ b) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx ↦ ?_, fun hEq ↦ ?_⟩
        · simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, by omega, by omega⟩
        · have hmem : b ∈ A.filter (fun x ↦ eB < x ∧ x ≤ b) := by
            simp only [Finset.mem_filter]
            have h2 : eA ≤ a := (Finset.mem_filter.mp (Finset.max'_mem _ hneA)).2
            exact ⟨hbA, by omega, le_rfl⟩
          rw [← hEq] at hmem
          simp only [Finset.mem_filter] at hmem
          omega
      have hlt : (A.filter fun x ↦ eA < x ∧ x ≤ a).card <
          (A.filter fun x ↦ eB < x ∧ x ≤ b).card := Finset.card_lt_card hss
      omega
  · have hlt : eA < eB := lt_of_le_of_ne heA_le_eB heq
    have ha_lt_eB : a < eB := by
      by_contra hnot
      have : eB ≤ a := not_lt.mp hnot
      have : eB ≤ eA := hmaxA eB heBE this
      omega
    omega

private lemma compressSlot_mem_window_iff {E A : Finset ℤ} (hE : E.Nonempty)
    {r d a : ℤ} (hr : r ∈ E) (hd : d ∈ E) (haA : a ∈ A) (ha : E.min' hE ≤ a) :
    (r ≤ compressSlot E A hE a ∧ compressSlot E A hE a ≤ d) ↔ (r ≤ a ∧ a ≤ d) := by
  obtain ⟨hne, _, hge, hle, hgt, hmax, _⟩ := compressSlot_bounds (A := A) hE ha
  set e := (E.filter (· ≤ a)).max' hne
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.trans hle, ?_⟩
    by_contra hda
    have hda' : d < a := not_le.mp hda
    have hde : d ≤ e := hmax d hd hda'.le
    by_cases haE : a ∈ E
    · have hca : compressSlot E A hE a = a := by simp [compressSlot, hne, haE]
      omega
    · have := hgt haE haA
      omega
  · rintro ⟨h1, h2⟩
    have hre : r ≤ e := hmax r hr h1
    exact ⟨hre.trans hge, hle.trans h2⟩

private lemma compressSlot_mem_canonicalSlots {jobs : List Job} {K : ℕ} {A : Finset ℤ}
    (hE : (jobEndpoints jobs).Nonempty) (hAK : A.card ≤ K) {a : ℤ}
    (ha : (jobEndpoints jobs).min' hE ≤ a) :
    compressSlot (jobEndpoints jobs) A hE a ∈ canonicalSlots jobs K := by
  obtain ⟨hne, heE, hge, _, _, _, hup⟩ := compressSlot_bounds (A := A) hE ha
  set e := ((jobEndpoints jobs).filter (· ≤ a)).max' hne
  simp only [jobEndpoints, mem_biUnion, List.mem_toFinset, mem_insert, mem_singleton] at heE
  rcases heE with ⟨j, hj, hrel | hdead⟩
  · rw [hrel] at hge hup
    exact mem_canonicalSlots.mpr ⟨j, hj, Or.inl ⟨by omega, by omega⟩⟩
  · rw [hdead] at hge hup
    exact mem_canonicalSlots.mpr ⟨j, hj, Or.inr ⟨by omega, by omega⟩⟩

/-- **Lemma 1 (`lem:canonical_time_slots`)**: For every active set `A` with `|A| ≤ K`, there
exists an active set `A' ⊆ canonicalSlots jobs K` with `|A'| ≤ |A|` such that every job
completed by `A` is also completed by `A'` (in fact `|A' ∩ W_j| = |A ∩ W_j|` for all `j ∈ J`). -/
theorem exists_activeSet_subset_canonicalSlots (jobs : List Job) (K : ℕ) {A : Finset ℤ}
    (hA : A.card ≤ K) :
    ∃ A' : Finset ℤ,
      A' ⊆ canonicalSlots jobs K ∧
      A'.card ≤ A.card ∧
      (∀ j ∈ jobs, (A' ∩ j.window).card = (A ∩ j.window).card) ∧
      unboundedCompleted jobs A ⊆ unboundedCompleted jobs A' ∧
      unboundedThroughput jobs A' = unboundedThroughput jobs A := by
  classical
  by_cases hE : (jobEndpoints jobs).Nonempty
  · set E := jobEndpoints jobs
    set Ain := A.filter fun a ↦ E.min' hE ≤ a ∧ a ≤ E.max' hE
    let φ : ℤ → ℤ := compressSlot E A hE
    set A' := Ain.image φ
    have hInj : Set.InjOn φ Ain := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Ain, Finset.mem_filter] at hx hy
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact absurd hxy (ne_of_lt (compressSlot_strictMonoOn hE hy.1 hx.2.1 hy.2.1 hlt))
      · rfl
      · exact absurd hxy.symm
          (ne_of_lt (compressSlot_strictMonoOn hE hx.1 hy.2.1 hx.2.1 hgt))
    have hsub : A' ⊆ canonicalSlots jobs K := by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
      exact compressSlot_mem_canonicalSlots hE hA (Finset.mem_filter.mp ha).2.1
    have hcard : A'.card ≤ A.card :=
      (Finset.card_image_le).trans (Finset.card_le_card (Finset.filter_subset _ _))
    have hwin : ∀ j ∈ jobs, (A' ∩ j.window).card = (A ∩ j.window).card := by
      intro j hj
      have hrE : j.release ∈ E :=
        Finset.mem_biUnion.mpr ⟨j, List.mem_toFinset.mpr hj, by simp⟩
      have hdE : j.deadline ∈ E :=
        Finset.mem_biUnion.mpr ⟨j, List.mem_toFinset.mpr hj, by simp⟩
      have hbij : A' ∩ j.window = (A ∩ j.window).image φ := by
        ext t
        simp only [Finset.mem_inter, Finset.mem_image, A', Ain, Finset.mem_filter, Job.mem_window]
        constructor
        · rintro ⟨⟨a, ⟨haA, hlo, _⟩, rfl⟩, htW⟩
          exact ⟨a, ⟨haA, (compressSlot_mem_window_iff hE hrE hdE haA hlo).mp htW⟩, rfl⟩
        · rintro ⟨a, ⟨haA, haW⟩, rfl⟩
          have hlo : E.min' hE ≤ a := (Finset.min'_le E j.release hrE).trans haW.1
          have hhi : a ≤ E.max' hE := haW.2.trans (Finset.le_max' E j.deadline hdE)
          exact ⟨⟨a, ⟨haA, hlo, hhi⟩, rfl⟩,
            (compressSlot_mem_window_iff hE hrE hdE haA hlo).mpr haW⟩
      rw [hbij, Finset.card_image_of_injOn]
      intro x hx y hy hxy
      have hx' : x ∈ (Ain : Set ℤ) := by
        simp only [Finset.mem_coe, Ain, Finset.mem_filter, Finset.mem_inter, Job.mem_window] at hx ⊢
        exact ⟨hx.1, (Finset.min'_le E _ hrE).trans hx.2.1, hx.2.2.trans (Finset.le_max' E _ hdE)⟩
      have hy' : y ∈ (Ain : Set ℤ) := by
        simp only [Finset.mem_coe, Ain, Finset.mem_filter, Finset.mem_inter, Job.mem_window] at hy ⊢
        exact ⟨hy.1, (Finset.min'_le E _ hrE).trans hy.2.1, hy.2.2.trans (Finset.le_max' E _ hdE)⟩
      exact hInj hx' hy' hxy
    have hcomp : unboundedCompleted jobs A' = unboundedCompleted jobs A := by
      ext i
      simp only [mem_unboundedCompleted, hwin (jobs[i]) (List.getElem_mem i.isLt)]
    exact ⟨A', hsub, hcard, hwin, hcomp.symm.subset, unboundedThroughput_congr hcomp⟩
  · have hnil : jobs = [] := by
      cases jobs with
      | nil => rfl
      | cons j _ =>
        exfalso
        exact hE ⟨j.release, by simp [jobEndpoints]⟩
    subst hnil
    refine ⟨∅, Finset.empty_subset _, Nat.zero_le _, fun j hj ↦ by simp at hj,
      fun i ↦ i.elim0, ?_⟩
    simp

/-- Order-preserving schedule compression onto `canonicalSlots` for bounded capacity `m`
(used in Section 3 horizon compression). -/
theorem exists_schedule_subset_canonicalSlots (jobs : List Job) (K m : ℕ)
    {S : Schedule jobs.length} (hS : S.IsFeasible jobs K m) :
    ∃ S' : Schedule jobs.length,
      S'.IsFeasible jobs K m ∧
      S'.activeSlots ⊆ canonicalSlots jobs K ∧
      S'.completed jobs = S.completed jobs ∧
      S'.throughput jobs = S.throughput jobs := by
  classical
  by_cases hE : (jobEndpoints jobs).Nonempty
  · set E := jobEndpoints jobs
    let φ : ℤ → ℤ := compressSlot E S.activeSlots hE
    have hall_lo : ∀ a ∈ S.activeSlots, E.min' hE ≤ a := by
      intro a ha
      rw [Schedule.mem_activeSlots] at ha
      obtain ⟨i, hi⟩ := ha
      have haW : a ∈ (jobs[i]).window := hS.in_window i (Schedule.mem_slotJobs.mp hi)
      have hrE : (jobs[i]).release ∈ E :=
        Finset.mem_biUnion.mpr ⟨jobs[i], List.mem_toFinset.mpr (List.getElem_mem i.isLt), by simp⟩
      exact (Finset.min'_le E _ hrE).trans (Job.mem_window.mp haW).1
    have hInj : Set.InjOn φ S.activeSlots := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe] at hx hy
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact absurd hxy
          (ne_of_lt (compressSlot_strictMonoOn hE hy (hall_lo x hx) (hall_lo y hy) hlt))
      · rfl
      · exact absurd hxy.symm
          (ne_of_lt (compressSlot_strictMonoOn hE hx (hall_lo y hy) (hall_lo x hx) hgt))
    let S' : Schedule jobs.length := ⟨fun i ↦ (S.slots i).image φ⟩
    have hact : S'.activeSlots = S.activeSlots.image φ := by
      ext t
      simp only [Schedule.mem_activeSlots_iff_exists_slots, S', Finset.mem_image]
      constructor
      · rintro ⟨i, a, ha, rfl⟩
        exact ⟨a, ⟨i, ha⟩, rfl⟩
      · rintro ⟨a, ⟨i, ha⟩, rfl⟩
        exact ⟨i, a, ha, rfl⟩
    have hfeas : S'.IsFeasible jobs K m := by
      refine ⟨?_, ?_, ?_⟩
      · intro i t ht
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
        have haW := hS.in_window i ha
        have haAct := S.slots_subset_activeSlots i ha
        have hrE : (jobs[i]).release ∈ E :=
          Finset.mem_biUnion.mpr ⟨jobs[i], List.mem_toFinset.mpr (List.getElem_mem i.isLt), by simp⟩
        have hdE : (jobs[i]).deadline ∈ E :=
          Finset.mem_biUnion.mpr ⟨jobs[i], List.mem_toFinset.mpr (List.getElem_mem i.isLt), by simp⟩
        exact Job.mem_window.mpr
          ((compressSlot_mem_window_iff hE hrE hdE haAct (hall_lo a haAct)).mpr
            (Job.mem_window.mp haW))
      · intro t
        by_cases ht : t ∈ S'.activeSlots
        · rw [hact] at ht
          obtain ⟨a, haAct, rfl⟩ := Finset.mem_image.mp ht
          have hslot : S'.slotJobs (φ a) = S.slotJobs a := by
            ext i
            simp only [Schedule.mem_slotJobs, S', Finset.mem_image]
            constructor
            · rintro ⟨b, hb, hba⟩
              have hbAct := S.slots_subset_activeSlots i hb
              have hEq := hInj hbAct haAct hba
              exact hEq ▸ hb
            · intro ha
              exact ⟨a, ha, rfl⟩
          rw [hslot]
          exact hS.card_slotJobs_le a
        · have hempty : S'.slotJobs t = ∅ := by
            by_contra hne
            exact ht (Schedule.mem_activeSlots.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
          simp [hempty]
      · rw [hact]
        exact Finset.card_image_le.trans hS.card_activeSlots_le
    have hsubC : S'.activeSlots ⊆ canonicalSlots jobs K := by
      rw [hact]
      intro t ht
      obtain ⟨a, haAct, rfl⟩ := Finset.mem_image.mp ht
      exact compressSlot_mem_canonicalSlots hE hS.card_activeSlots_le (hall_lo a haAct)
    have hcomp : S'.completed jobs = S.completed jobs := by
      ext i
      simp only [Schedule.mem_completed, S']
      rw [Finset.card_image_of_injOn
        (hInj.mono fun a ha ↦ S.slots_subset_activeSlots i ha)]
    exact ⟨S', hfeas, hsubC, hcomp, Schedule.throughput_congr hcomp⟩
  · have hnil : jobs = [] := by
      cases jobs with
      | nil => rfl
      | cons j _ =>
        exfalso
        exact hE ⟨j.release, by simp [jobEndpoints]⟩
    subst hnil
    have hcomp : (Schedule.empty 0).completed [] = S.completed [] := by ext i; exact i.elim0
    exact ⟨Schedule.empty 0, Schedule.isFeasible_empty [] K m, by simp, hcomp,
      Schedule.throughput_congr hcomp⟩

end Papers.arxiv_2608_29418
