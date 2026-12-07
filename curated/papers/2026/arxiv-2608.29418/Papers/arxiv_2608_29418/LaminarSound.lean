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

public import Papers.arxiv_2608_29418.LaminarIntervals
import Mathlib.Tactic.Linarith

/-!
# Section 4: Soundness of the Laminar-Interval DP (Theorem 4)

Proves soundness (`laminarDP_le_optThroughput`) via residual-capacity histogram realizations for the
bottom-up laminar dynamic program from `arXiv:2608.29418`, Section 4 (`main.tex:692–741`).

## Main results

* `laminarDP_le_optThroughput`: every table entry realizes a valid active-time schedule, so
  `laminarDP jobs K m ≤ optThroughput jobs K m`.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset
open scoped List

private lemma mem_activeSlots_iff' {n : ℕ} {S : Schedule n} {t : ℤ} :
    t ∈ S.activeSlots ↔ ∃ i : Fin n, t ∈ S.slots i := by
  simp [Schedule.mem_activeSlots, Finset.Nonempty, Schedule.mem_slotJobs]

private lemma foldl_max_profile_le (l : List (List ℕ × ℕ)) (init B : ℕ)
    (hinit : init ≤ B) (hl : ∀ p ∈ l, p.2 ≤ B) :
    l.foldl (fun best p ↦ max best p.2) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (max init x.2) (max_le hinit (hl x List.mem_cons_self))
      fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)

/-! ### Residual-capacity histogram realization invariant -/

/-- Exact residual-capacity histogram of reserved active slot set `A` under schedule `S` with
machine capacity `m`. -/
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

/-- A DP entry `(h, val)` *realizes* domain `D : Finset ℤ` and job set `Jset : Finset (Fin n)` when
there is a reserved active slot set `A ⊆ D` (`|A| ≤ K`) and partial schedule `S` supported on
`(A, Jset)` with exact residual-capacity histogram `h` and weighted throughput `val`. -/
private def RealizesSubtree (jobs : List Job) (K m : ℕ) (D : Finset ℤ)
    (Jset : Finset (Fin jobs.length)) (h : List ℕ) (val : ℕ) : Prop :=
  h.length = m + 1 ∧ h.sum ≤ K ∧
  ∃ (A : Finset ℤ) (S : Schedule jobs.length),
    A ⊆ D ∧ A.card ≤ K ∧
    S.activeSlots ⊆ A ∧
    (∀ i : Fin jobs.length, i ∉ Jset → S.slots i = ∅) ∧
    (∀ i : Fin jobs.length, ∀ t ∈ S.slots i, t ∈ (jobs[i]).window) ∧
    (∀ t : ℤ, (S.slotJobs t).card ≤ m) ∧
    h = residHist m A S ∧
    val = S.throughput jobs

/-- Private-slot initialization realizes `(privateSlots W u, ∅)`. -/
private lemma realizes_init {jobs : List Job} {K m : ℕ} {D : Finset ℤ} {a : ℕ}
    (hpos : ∀ j ∈ jobs, 0 < j.processingTime) (haK : a ≤ K) (haD : a ≤ D.card) :
    RealizesSubtree jobs K m D ∅ (emptySlotProfile m a) 0 := by
  classical
  obtain ⟨A, hAD, hAcard⟩ := Finset.exists_subset_card_eq haD
  let S : Schedule jobs.length := ⟨fun _ ↦ ∅⟩
  have hSslot : ∀ t, S.slotJobs t = ∅ := fun t ↦ by ext i; simp [Schedule.mem_slotJobs, S]
  have hSact : S.activeSlots = ∅ := by ext t; simp [mem_activeSlots_iff', S]
  have hScomp : S.completed jobs = ∅ := by
    ext i; simp only [Schedule.mem_completed, S, Finset.card_empty, Finset.notMem_empty, iff_false]
    have := hpos _ (List.getElem_mem i.isLt); simp only [Fin.getElem_fin] at this ⊢; omega
  have hspec := emptySlotProfile_spec m a
  have hhist : emptySlotProfile m a = residHist m A S := by
    refine List.ext_getElem (by rw [hspec.1, length_residHist]) fun c hc1 hc2 ↦ ?_
    have hcm : c ≤ m := by rw [hspec.1] at hc1; omega
    have hl : (emptySlotProfile m a)[c] = (emptySlotProfile m a).getD c 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc1]
    have hr : (residHist m A S)[c] = (residHist m A S).getD c 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc2]
    rw [hl, hr, hspec.2.2 c hcm, getD_residHist m A S hcm]
    by_cases hcm' : c = m
    · subst hcm'
      simp only [↓reduceIte, hSslot, Finset.card_empty, Nat.sub_zero, Finset.filter_true, hAcard]
    · have hne : m ≠ c := Ne.symm hcm'
      simp [hcm', hSslot, hne]
  refine ⟨hspec.1, by omega, A, S, hAD, by omega, by simp [hSact], fun _ _ ↦ rfl,
    fun _ _ h ↦ by simp [S] at h, fun t ↦ by simp [hSslot], hhist, ?_⟩
  rw [Schedule.throughput_eq_sum, hScomp]; simp

/-- Disjoint union of two realizations realizes the combined domain and job set with summed
profile and summed weight. -/
private lemma realizes_combine {jobs : List Job} {K m : ℕ}
    {D₁ D₂ : Finset ℤ} {J₁ J₂ : Finset (Fin jobs.length)}
    {h₁ h₂ : List ℕ} {v₁ v₂ : ℕ}
    (hDdisj : Disjoint D₁ D₂) (hJdisj : Disjoint J₁ J₂)
    (hsumK : h₁.sum + h₂.sum ≤ K)
    (hr₁ : RealizesSubtree jobs K m D₁ J₁ h₁ v₁)
    (hr₂ : RealizesSubtree jobs K m D₂ J₂ h₂ v₂)
    (hpos : ∀ j ∈ jobs, 0 < j.processingTime) :
    RealizesSubtree jobs K m (D₁ ∪ D₂) (J₁ ∪ J₂) (addProfiles h₁ h₂) (v₁ + v₂) := by
  classical
  rcases hr₁ with ⟨hl₁, _, A₁, S₁, hA₁D, _, hS₁A, hS₁J, hS₁w, hS₁c, hh₁, hv₁⟩
  rcases hr₂ with ⟨hl₂, _, A₂, S₂, hA₂D, _, hS₂A, hS₂J, hS₂w, hS₂c, hh₂, hv₂⟩
  have hAdisj : Disjoint A₁ A₂ := hDdisj.mono hA₁D hA₂D
  let A := A₁ ∪ A₂
  let S : Schedule jobs.length := ⟨fun i ↦ S₁.slots i ∪ S₂.slots i⟩
  have hAcard : A.card = A₁.card + A₂.card := Finset.card_union_of_disjoint hAdisj
  have hsum1 : h₁.sum = A₁.card := hh₁ ▸ sum_residHist A₁ hS₁c
  have hsum2 : h₂.sum = A₂.card := hh₂ ▸ sum_residHist A₂ hS₂c
  have hSslot : ∀ t, S.slotJobs t = S₁.slotJobs t ∪ S₂.slotJobs t := by
    intro t; ext i; simp [Schedule.mem_slotJobs, S]
  have hSslot_left : ∀ t ∈ A₁, S.slotJobs t = S₁.slotJobs t := by
    intro t ht
    rw [hSslot t]
    have hemp : S₂.slotJobs t = ∅ := by
      ext i; simp only [Schedule.mem_slotJobs, Finset.notMem_empty, iff_false]
      intro hti
      exact Finset.disjoint_left.mp hAdisj ht (hS₂A (mem_activeSlots_iff'.mpr ⟨i, hti⟩))
    simp [hemp]
  have hSslot_right : ∀ t ∈ A₂, S.slotJobs t = S₂.slotJobs t := by
    intro t ht
    rw [hSslot t]
    have hemp : S₁.slotJobs t = ∅ := by
      ext i; simp only [Schedule.mem_slotJobs, Finset.notMem_empty, iff_false]
      intro hti
      exact Finset.disjoint_left.mp hAdisj (hS₁A (mem_activeSlots_iff'.mpr ⟨i, hti⟩)) ht
    simp [hemp]
  have hScap : ∀ t : ℤ, (S.slotJobs t).card ≤ m := by
    intro t
    by_cases ht1 : t ∈ A₁
    · rw [hSslot_left t ht1]; exact hS₁c t
    · by_cases ht2 : t ∈ A₂
      · rw [hSslot_right t ht2]; exact hS₂c t
      · have hemp : S.slotJobs t = ∅ := by
          ext i; simp only [Schedule.mem_slotJobs, S, Finset.mem_union, Finset.notMem_empty,
            iff_false, not_or]
          exact ⟨fun h ↦ ht1 (hS₁A (mem_activeSlots_iff'.mpr ⟨i, h⟩)),
            fun h ↦ ht2 (hS₂A (mem_activeSlots_iff'.mpr ⟨i, h⟩))⟩
        simp [hemp]
  have hadd := addProfiles_spec (hl₁.trans hl₂.symm)
  have hhist : addProfiles h₁ h₂ = residHist m A S := by
    refine List.ext_getElem (by rw [hadd.1, hl₁, length_residHist]) fun c hc1 hc2 ↦ ?_
    have hcm : c ≤ m := by rw [hadd.1, hl₁] at hc1; omega
    have hl : (addProfiles h₁ h₂)[c] = (addProfiles h₁ h₂).getD c 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc1]
    have hr : (residHist m A S)[c] = (residHist m A S).getD c 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc2]
    rw [hl, hr, hadd.2.2 c (by omega), hh₁, hh₂, getD_residHist m A₁ S₁ hcm,
      getD_residHist m A₂ S₂ hcm, getD_residHist m A S hcm]
    have hfilt : (A.filter fun t ↦ m - (S.slotJobs t).card = c) =
        (A₁.filter fun t ↦ m - (S₁.slotJobs t).card = c) ∪
        (A₂.filter fun t ↦ m - (S₂.slotJobs t).card = c) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_union, A]
      constructor
      · rintro ⟨ht1 | ht2, heq⟩
        · left; exact ⟨ht1, by rwa [← hSslot_left t ht1]⟩
        · right; exact ⟨ht2, by rwa [← hSslot_right t ht2]⟩
      · rintro (⟨ht1, heq⟩ | ⟨ht2, heq⟩)
        · exact ⟨Or.inl ht1, by rwa [hSslot_left t ht1]⟩
        · exact ⟨Or.inr ht2, by rwa [hSslot_right t ht2]⟩
    rw [hfilt, Finset.card_union_of_disjoint
      (hAdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hcomp_disj : Disjoint (S₁.completed jobs) (S₂.completed jobs) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have hp := hpos _ (List.getElem_mem i.isLt)
    have h1 : i ∈ J₁ := by
      by_contra hn; have h0 := hS₁J i hn
      have hc := Schedule.mem_completed.mp hi1
      simp only [h0, Finset.card_empty, Fin.getElem_fin] at hc hp; omega
    have h2 : i ∈ J₂ := by
      by_contra hn; have h0 := hS₂J i hn
      have hc := Schedule.mem_completed.mp hi2
      simp only [h0, Finset.card_empty, Fin.getElem_fin] at hc hp; omega
    exact Finset.disjoint_left.mp hJdisj h1 h2
  have hcomp_eq : S.completed jobs = S₁.completed jobs ∪ S₂.completed jobs := by
    ext i
    simp only [Finset.mem_union, Schedule.mem_completed, S]
    by_cases hi1 : i ∈ J₁
    · have hi2 : i ∉ J₂ := Finset.disjoint_left.mp hJdisj hi1
      have h0 : S₂.slots i = ∅ := hS₂J i hi2
      have hp := hpos _ (List.getElem_mem i.isLt)
      simp only [h0, Finset.union_empty, Finset.card_empty]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | h)
        · exact h
        · simp only [Fin.getElem_fin] at hp h; omega
    · have h0 : S₁.slots i = ∅ := hS₁J i hi1
      have hp := hpos _ (List.getElem_mem i.isLt)
      simp only [h0, Finset.empty_union, Finset.card_empty]
      constructor
      · intro h; exact Or.inr h
      · rintro (h | h)
        · simp only [Fin.getElem_fin] at hp h; omega
        · exact h
  refine ⟨by rw [hadd.1, hl₁], by rw [hadd.2.1]; exact hsumK, A, S,
    Finset.union_subset_union hA₁D hA₂D, by omega, ?_, ?_, ?_, hScap, hhist, ?_⟩
  · intro t ht
    obtain ⟨i, hi⟩ := mem_activeSlots_iff'.mp ht
    rcases Finset.mem_union.mp hi with h1 | h2
    · exact Finset.mem_union_left _ (hS₁A (mem_activeSlots_iff'.mpr ⟨i, h1⟩))
    · exact Finset.mem_union_right _ (hS₂A (mem_activeSlots_iff'.mpr ⟨i, h2⟩))
  · intro i hi
    simp only [Finset.mem_union, not_or] at hi
    simp [S, hS₁J i hi.1, hS₂J i hi.2]
  · intro i t ht
    rcases Finset.mem_union.mp ht with h1 | h2
    · exact hS₁w i t h1
    · exact hS₂w i t h2
  · rw [hv₁, hv₂, Schedule.throughput_eq_sum, Schedule.throughput_eq_sum,
      Schedule.throughput_eq_sum, hcomp_eq, Finset.sum_union hcomp_disj]

/-- Processing one job `i` whose window equals `D` (with `i ∉ Jset`) preserves `RealizesSubtree`
under `stepLaminarJob jobs[i]`. -/
private lemma realizes_stepJob {jobs : List Job} {K m : ℕ}
    {D : Finset ℤ} {Jset : Finset (Fin jobs.length)} {i : Fin jobs.length}
    (hpos : ∀ j ∈ jobs, 0 < j.processingTime)
    (hiNot : i ∉ Jset) (hiWin : (jobs[i]).window = D)
    {h : List ℕ} {v : ℕ} (hr : RealizesSubtree jobs K m D Jset h v)
    {p : List ℕ × ℕ}
    (hp : p = (h, v) ∨ ∃ a ∈ boundedAllocLists h.tail (jobs[i]).processingTime,
      p = (applyAlloc h a, v + (jobs[i]).weight)) :
    RealizesSubtree jobs K m D (insert i Jset) p.1 p.2 := by
  classical
  rcases hr with ⟨hl, hsumK, A, S, hAD, hAK, hSA, hSJ, hSw, hScap, hh, hv⟩
  rcases hp with rfl | ⟨a, ha, rfl⟩
  · -- Reject job `i`.
    exact ⟨hl, hsumK, A, S, hAD, hAK, hSA,
      fun k hk ↦ hSJ k fun hm ↦ hk (Finset.mem_insert_of_mem hm),
      hSw, hScap, hh, hv⟩
  · -- Accept job `i` via allocation vector `a`.
    obtain ⟨halen, hale, hasum⟩ :=
      (mem_boundedAllocLists_iff h.tail (jobs[i]).processingTime a).mp ha
    have htail_len : h.tail.length = m := by simp [hl]
    have ha_len : a.length = m := halen.trans htail_len
    have hle_getD : ∀ c < m, a.getD c 0 ≤ h.getD (c + 1) 0 := by
      intro c hc
      have h1 := hale c (by omega) (by omega)
      have h2 : h.tail[c]'(by omega) = h[c + 1]'(by omega) := by
        cases h with
        | nil => simp at hl
        | cons _ _ => rfl
      rw [h2] at h1
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show c < a.length by omega),
        List.getElem?_eq_getElem (show c + 1 < h.length by omega)] using h1
    let B : ℕ → Finset ℤ := fun c ↦ A.filter fun t ↦ m - (S.slotJobs t).card = c
    have hBcard : ∀ c ≤ m, (B c).card = h.getD c 0 := by
      intro c hc; rw [hh, getD_residHist m A S hc]
    have hexT : ∀ c : Fin m, ∃ T : Finset ℤ, T ⊆ B (c.val + 1) ∧ T.card = a.getD c.val 0 := by
      intro c
      refine Finset.exists_subset_card_eq ?_
      rw [hBcard (c.val + 1) (by omega)]
      exact hle_getD c.val c.isLt
    choose T hTsub hTcard using hexT
    have hBdisj : ∀ c₁ c₂ : Fin m, c₁ ≠ c₂ → Disjoint (B (c₁.val + 1)) (B (c₂.val + 1)) := by
      intro c₁ c₂ hne
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have h1 := (Finset.mem_filter.mp ht1).2
      have h2 := (Finset.mem_filter.mp ht2).2
      exact hne (Fin.ext (by omega))
    let Tset : Finset ℤ := Finset.univ.biUnion T
    have hTdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) T := by
      intro c₁ _ c₂ _ hne
      exact (hBdisj c₁ c₂ hne).mono (hTsub c₁) (hTsub c₂)
    have hTset_sub_A : Tset ⊆ A := by
      intro t ht
      obtain ⟨c, _, htc⟩ := Finset.mem_biUnion.mp ht
      exact (Finset.mem_filter.mp (hTsub c htc)).1
    have hTset_card : Tset.card = (jobs[i]).processingTime := by
      rw [Finset.card_biUnion hTdisj]
      have hsum_eq : ∑ c : Fin m, (T c).card = a.sum := by
        have h1 : ∑ c : Fin m, (T c).card = ∑ c : Fin m, a.getD c.val 0 :=
          Finset.sum_congr rfl fun c _ ↦ hTcard c
        rw [h1, ← List.sum_ofFn]
        congr 1
        refine List.ext_getElem (by simp [ha_len]) fun c hc1 hc2 ↦ ?_
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc2]
      rw [hsum_eq, hasum]
    let S' : Schedule jobs.length := ⟨fun k ↦ if k = i then Tset else S.slots k⟩
    have hi_not_S : ∀ t, i ∉ S.slotJobs t := by
      intro t hti
      have := Schedule.mem_slotJobs.mp hti
      rw [hSJ i hiNot] at this; simp at this
    have hS'slot : ∀ t, S'.slotJobs t =
      if t ∈ Tset then insert i (S.slotJobs t) else S.slotJobs t := by
      intro t; ext k
      simp only [Schedule.mem_slotJobs, S']
      by_cases ht : t ∈ Tset
      · simp only [ht, ↓reduceIte, Finset.mem_insert]
        by_cases hki : k = i
        · subst hki; simp [ht]
        · simp [hki]
      · simp only [ht, ↓reduceIte]
        by_cases hki : k = i
        · subst hki; simp [ht, hSJ k hiNot]
        · simp [hki]
    have hS'card_slot : ∀ t,
        (S'.slotJobs t).card = (S.slotJobs t).card + if t ∈ Tset then 1 else 0 := by
      intro t
      rw [hS'slot t]
      split_ifs with ht
      · rw [Finset.card_insert_of_notMem (hi_not_S t)]
      · omega
    have hS'cap : ∀ t : ℤ, (S'.slotJobs t).card ≤ m := by
      intro t
      rw [hS'card_slot t]
      split_ifs with ht
      · obtain ⟨c, _, htc⟩ := Finset.mem_biUnion.mp ht
        have hrem := (Finset.mem_filter.mp (hTsub c htc)).2
        have := hScap t; omega
      · have := hScap t; omega
    have happ := applyAlloc_spec hl ha_len hle_getD
    have hT_inter_B : ∀ c : Fin m, Tset ∩ B (c.val + 1) = T c := by
      intro c; ext t
      simp only [Finset.mem_inter, Tset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨c', hc'⟩, htB⟩
        by_cases hcc' : c' = c
        · subst hcc'; exact hc'
        · exact absurd (hTsub c' hc') (Finset.disjoint_right.mp (hBdisj c' c hcc') htB)
      · intro htc; exact ⟨⟨c, htc⟩, hTsub c htc⟩
    have hT_disj_B0 : Disjoint Tset (B 0) := by
      rw [Finset.disjoint_left]
      intro t ht ht0
      obtain ⟨c, _, htc⟩ := Finset.mem_biUnion.mp ht
      have h1 := (Finset.mem_filter.mp (hTsub c htc)).2
      have h2 := (Finset.mem_filter.mp ht0).2
      omega
    have hhist : applyAlloc h a = residHist m A S' := by
      refine List.ext_getElem (by rw [happ.1, length_residHist]) fun c hc1 hc2 ↦ ?_
      have hcm : c ≤ m := by rw [happ.1] at hc1; omega
      have hL : (applyAlloc h a)[c] = (applyAlloc h a).getD c 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc1]
      have hR : (residHist m A S')[c] = (residHist m A S').getD c 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc2]
      rw [hL, hR, getD_residHist m A S' hcm]
      cases c with
      | zero =>
        rw [happ.2.2.1, ← hBcard 0 (Nat.zero_le m)]
        by_cases hm0 : m = 0
        · subst hm0
          have ha0 : a.getD 0 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          have heq : (A.filter fun t ↦ 0 - (S'.slotJobs t).card = 0) = B 0 := by
            ext t; simp [B]
          rw [ha0, add_zero, heq]
        · have hfilt' : (A.filter fun t ↦ m - (S'.slotJobs t).card = 0) =
              B 0 ∪ T ⟨0, by omega⟩ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_union, B]
            constructor
            · rintro ⟨htA, hrem⟩
              rw [hS'card_slot t] at hrem
              by_cases htT : t ∈ Tset
              · right
                have hrem1 : m - (S.slotJobs t).card = 1 := by
                  simp only [htT, ↓reduceIte] at hrem
                  obtain ⟨c', _, hc'⟩ := Finset.mem_biUnion.mp htT
                  have := (Finset.mem_filter.mp (hTsub c' hc')).2
                  have := hScap t; omega
                have : t ∈ Tset ∩ B 1 :=
                  Finset.mem_inter.mpr ⟨htT, Finset.mem_filter.mpr ⟨htA, hrem1⟩⟩
                rwa [hT_inter_B ⟨0, by omega⟩] at this
              · left; simp only [htT, ↓reduceIte, add_zero] at hrem; exact ⟨htA, hrem⟩
            · rintro (⟨htA, hrem⟩ | htT0)
              · have hnot : t ∉ Tset := Finset.disjoint_right.mp hT_disj_B0
                  (Finset.mem_filter.mpr ⟨htA, hrem⟩)
                refine ⟨htA, ?_⟩; rw [hS'card_slot t]; simp [hnot, hrem]
              · have htB1 := Finset.mem_filter.mp (hTsub ⟨0, by omega⟩ htT0)
                dsimp only [B] at htB1
                have htT : t ∈ Tset :=
                  Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, htT0⟩
                refine ⟨htB1.1, ?_⟩
                rw [hS'card_slot t]; simp only [htT, ↓reduceIte]
                have := htB1.2; have := hScap t; omega
          rw [hfilt', Finset.card_union_of_disjoint
            (hT_disj_B0.symm.mono_right (Finset.subset_biUnion_of_mem T (Finset.mem_univ _))),
            hTcard ⟨0, by omega⟩]
      | succ c' =>
        rw [happ.2.2.2 (c' + 1) (Nat.succ_pos _) hcm, Nat.add_sub_cancel,
          ← hBcard (c' + 1) hcm]
        have hdisj_stay_arr : ∀ (S1 S2 : Finset ℤ),
            S1 = B (c' + 1) \ T ⟨c', by omega⟩ →
            (∀ t ∈ S2, t ∈ B (c' + 2)) → Disjoint S1 S2 := by
          intro S1 S2 hS1 hS2
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          rw [hS1] at ht1
          have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht1).1).2
          have h2 := (Finset.mem_filter.mp (hS2 t ht2)).2
          omega
        by_cases hlt : c' + 1 < m
        · have hfilt : (A.filter fun t ↦ m - (S'.slotJobs t).card = c' + 1) =
              (B (c' + 1) \ T ⟨c', by omega⟩) ∪ T ⟨c' + 1, hlt⟩ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, B]
            constructor
            · rintro ⟨htA, hrem⟩
              rw [hS'card_slot t] at hrem
              by_cases htT : t ∈ Tset
              · right
                have hrem2 : m - (S.slotJobs t).card = c' + 2 := by
                  simp only [htT, ↓reduceIte] at hrem
                  obtain ⟨c'', _, hc''⟩ := Finset.mem_biUnion.mp htT
                  have := (Finset.mem_filter.mp (hTsub c'' hc'')).2
                  have := hScap t; omega
                have : t ∈ Tset ∩ B (c' + 2) :=
                  Finset.mem_inter.mpr ⟨htT, Finset.mem_filter.mpr ⟨htA, hrem2⟩⟩
                rwa [hT_inter_B ⟨c' + 1, hlt⟩] at this
              · left
                simp only [htT, ↓reduceIte, add_zero] at hrem
                refine ⟨⟨htA, hrem⟩, fun hmem ↦ htT ?_⟩
                exact Finset.mem_biUnion.mpr ⟨⟨c', by omega⟩, Finset.mem_univ _, hmem⟩
            · rintro (⟨⟨htA, hrem⟩, hnotT⟩ | htArr)
              · have hnot : t ∉ Tset := by
                  intro htT
                  have : t ∈ Tset ∩ B (c' + 1) :=
                    Finset.mem_inter.mpr ⟨htT, Finset.mem_filter.mpr ⟨htA, hrem⟩⟩
                  rw [hT_inter_B ⟨c', by omega⟩] at this
                  exact hnotT this
                refine ⟨htA, ?_⟩; rw [hS'card_slot t]; simp [hnot, hrem]
              · have htB2 := Finset.mem_filter.mp (hTsub ⟨c' + 1, hlt⟩ htArr)
                dsimp only [B] at htB2
                have htT : t ∈ Tset :=
                  Finset.mem_biUnion.mpr ⟨⟨c' + 1, hlt⟩, Finset.mem_univ _, htArr⟩
                refine ⟨htB2.1, ?_⟩
                rw [hS'card_slot t]; simp only [htT, ↓reduceIte]
                have := htB2.2; have := hScap t; omega
          rw [hfilt, Finset.card_union_of_disjoint
            (hdisj_stay_arr _ _ rfl fun t ht ↦ hTsub ⟨c' + 1, hlt⟩ ht),
            Finset.card_sdiff_of_subset (hTsub ⟨c', by omega⟩),
            hTcard ⟨c', by omega⟩, hTcard ⟨c' + 1, hlt⟩]
        · have heqm : c' + 1 = m := by omega
          have ha_m : a.getD (c' + 1) 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          have hfilt : (A.filter fun t ↦ m - (S'.slotJobs t).card = c' + 1) =
              B (c' + 1) \ T ⟨c', by omega⟩ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_sdiff, B]
            constructor
            · rintro ⟨htA, hrem⟩
              rw [hS'card_slot t] at hrem
              have hnot : t ∉ Tset := by
                intro htT; simp only [htT, ↓reduceIte] at hrem; omega
              simp only [hnot, ↓reduceIte, add_zero] at hrem
              exact ⟨⟨htA, hrem⟩, fun hm ↦
                hnot (Finset.mem_biUnion.mpr ⟨⟨c', by omega⟩, Finset.mem_univ _, hm⟩)⟩
            · rintro ⟨⟨htA, hrem⟩, hnotT⟩
              have hnot : t ∉ Tset := by
                intro htT
                have : t ∈ Tset ∩ B (c' + 1) :=
                  Finset.mem_inter.mpr ⟨htT, Finset.mem_filter.mpr ⟨htA, hrem⟩⟩
                rw [hT_inter_B ⟨c', by omega⟩] at this
                exact hnotT this
              refine ⟨htA, ?_⟩; rw [hS'card_slot t]; simp [hnot, hrem]
          rw [hfilt, ha_m, add_zero, Finset.card_sdiff_of_subset (hTsub ⟨c', by omega⟩),
            hTcard ⟨c', by omega⟩]
    have hi_not_comp : i ∉ S.completed jobs := by
      rw [Schedule.mem_completed, hSJ i hiNot, Finset.card_empty]
      have := hpos _ (List.getElem_mem i.isLt); simp only [Fin.getElem_fin] at this ⊢; omega
    have hS'comp : S'.completed jobs = insert i (S.completed jobs) := by
      ext k
      simp only [Finset.mem_insert, Schedule.mem_completed, S']
      by_cases hki : k = i
      · subst hki; simp [hTset_card]
      · simp [hki]
    refine ⟨happ.1, by rw [happ.2.1]; exact hsumK, A, S', hAD, hAK, ?_, ?_, ?_, hS'cap, hhist, ?_⟩
    · intro t ht
      obtain ⟨k, hk⟩ := mem_activeSlots_iff'.mp ht
      dsimp only [S'] at hk
      split_ifs at hk with hki
      · exact hTset_sub_A hk
      · exact hSA (mem_activeSlots_iff'.mpr ⟨k, hk⟩)
    · intro k hk
      simp only [Finset.mem_insert, not_or] at hk
      simp [S', hk.1, hSJ k hk.2]
    · intro k t ht
      dsimp only [S'] at ht
      split_ifs at ht with hki
      · subst hki; rw [hiWin]; exact hAD (hTset_sub_A ht)
      · exact hSw k t ht
    · rw [hv, Schedule.throughput_eq_sum, Schedule.throughput_eq_sum, hS'comp,
        Finset.sum_insert hi_not_comp, add_comm]

/-! ### Subtree job-index partition for laminar forest -/

/-- Job indices belonging directly to node `u` (with `p_j ≤ K`). -/
private def nodeJobIndices (jobs : List Job) (W : List (ℤ × ℤ)) (K u : ℕ) :
    List (Fin jobs.length) :=
  (List.finRange jobs.length).filter fun i ↦
    decide ((jobs[i]).processingTime ≤ K) &&
    decide (((jobs[i]).release, (jobs[i]).deadline) = W.getD u (0, 0))

/-- All job indices (with `p_j ≤ K`) whose window lies inside `W[u]`. -/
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

/-- Soundness invariant on node tables, proved by induction on `k`. -/
private lemma laminarNodeTables_sound {jobs : List Job} {K m : ℕ}
    (hnonempty : ∀ j ∈ jobs, j.release ≤ j.deadline)
    (hpos : ∀ j ∈ jobs, 0 < j.processingTime)
    (hlam : IsLaminarFamily jobs) :
    ∀ k ≤ (sortedWindows jobs).length, ∀ u < k,
      ∀ e ∈ (laminarNodeTablesPrefix jobs (sortedWindows jobs) K m k).getD u [],
        RealizesSubtree jobs K m (winFinset ((sortedWindows jobs).getD u (0, 0)))
          (subtreeJobs jobs (sortedWindows jobs) K u) e.1 e.2 := by
  set W := sortedWindows jobs
  intro k hk
  obtain ⟨hnd, hmemW, hneW, hspanW, hlamW⟩ := sortedWindows_spec hnonempty hlam
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    intro u hu e he
    rw [laminarNodeTablesPrefix_succ] at he
    have hlen : (laminarNodeTablesPrefix jobs W K m k).length = k :=
      length_laminarNodeTablesPrefix jobs W K m k
    by_cases huk : u < k
    · have hget : (laminarNodeTablesPrefix jobs W K m k ++
          [processLaminarNode jobs W K m (laminarNodeTablesPrefix jobs W K m k) k]).getD u [] =
          (laminarNodeTablesPrefix jobs W K m k).getD u [] := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
      rw [hget] at he
      exact ih (by omega) u huk e he
    · have heq : u = k := by omega
      subst heq
      have hget : (laminarNodeTablesPrefix jobs W K m u ++
          [processLaminarNode jobs W K m (laminarNodeTablesPrefix jobs W K m u) u]).getD u [] =
          processLaminarNode jobs W K m (laminarNodeTablesPrefix jobs W K m u) u := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        simp [hlen]
      rw [hget, processLaminarNode_eq] at he
      dsimp only at he
      -- Step 1: initialization realizes `(privateSlots W u, ∅)`.
      set initTbl := (List.range (min K (privateCap W u) + 1)).map fun a ↦ (emptySlotProfile m a, 0)
      have hinit_real : ∀ p ∈ initTbl, RealizesSubtree jobs K m (privateSlots W u) ∅ p.1 p.2 := by
        intro p hp
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
        have hale : a ≤ min K (privateCap W u) := Nat.lt_succ_iff.mp (List.mem_range.mp ha)
        have hcardP : (privateSlots W u).card = privateCap W u :=
          card_privateSlots_eq hnd hneW hspanW hlamW (show u < (sortedWindows jobs).length by
            dsimp only [W] at hk; omega)
        exact realizes_init hpos (hale.trans (Nat.min_le_left _ _))
          (hcardP ▸ hale.trans (Nat.min_le_right _ _))
      -- Step 2: combining children sequentially realizes `(privateSlots ∪ ⋃ child W_v, ⋃ child
      -- J_v)`.
      have hch_nd : (childrenOf W u).Nodup := by
        rw [childrenOf_eq]; exact List.nodup_range.filter _
      have hch_spec : ∀ v ∈ childrenOf W u, v < u ∧ parentOf W v = some u ∧
          winFinset (W.getD v (0, 0)) ⊂ winFinset (W.getD u (0, 0)) := by
        intro v hv
        rw [childrenOf_eq] at hv
        simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hv
        have hvlt : v < W.length := hv.1.trans (by omega)
        have hpar := (parentOf_eq_some_iff hnd hneW hspanW hlamW hvlt u).mp hv.2
        refine ⟨hv.1, hv.2, ?_⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvlt,
          List.getElem?_eq_getElem (show u < W.length by omega), Option.getD_some]
        exact hpar.2.2.1
      have hch_disj : ∀ v₁ ∈ childrenOf W u, ∀ v₂ ∈ childrenOf W u, v₁ ≠ v₂ →
          Disjoint (winFinset (W.getD v₁ (0, 0))) (winFinset (W.getD v₂ (0, 0))) := by
        intro v₁ hv₁ v₂ hv₂ hne12
        have h1 := hch_spec v₁ hv₁
        have h2 := hch_spec v₂ hv₂
        have hv₁lt : v₁ < W.length := h1.1.trans (by omega)
        have hv₂lt : v₂ < W.length := h2.1.trans (by omega)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv₁lt,
          List.getElem?_eq_getElem hv₂lt, Option.getD_some]
        exact disjoint_of_parentOf_eq hnd hneW hspanW hlamW hv₁lt hv₂lt hne12
          (h1.2.1.trans h2.2.1.symm)
      have hfold_ch : ∀ (vs : List ℕ), vs.Nodup → (∀ v ∈ vs, v ∈ childrenOf W u) →
          ∀ p ∈ vs.foldl (fun acc v ↦ combineProfileTables K acc
              ((laminarNodeTablesPrefix jobs W K m u).getD v [])) initTbl,
            RealizesSubtree jobs K m
              (privateSlots W u ∪ vs.toFinset.biUnion fun v ↦ winFinset (W.getD v (0, 0)))
              (vs.toFinset.biUnion fun v ↦ subtreeJobs jobs W K v) p.1 p.2 := by
        intro vs hvs_nd hvs_sub
        induction vs using List.reverseRecOn with
        | nil => simpa using hinit_real
        | append_singleton xs v ih_ch =>
          rw [List.nodup_append] at hvs_nd
          have hxs_nd : xs.Nodup := hvs_nd.1
          have hv_not_xs : v ∉ xs := fun hm ↦ hvs_nd.2.2 v hm v (List.mem_singleton_self _) rfl
          have hxs_sub : ∀ w ∈ xs, w ∈ childrenOf W u := fun w hw ↦ hvs_sub w (by simp [hw])
          have hv_ch : v ∈ childrenOf W u := hvs_sub v (by simp)
          intro p hp
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil, combineProfileTables_eq] at hp
          have hraw := mergeProfileTable_subset hp
          obtain ⟨e₁, he₁, hflat⟩ := List.mem_flatMap.mp hraw
          obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hflat
          obtain ⟨he₂mem, hsumK⟩ := List.mem_filter.mp he₂
          have hr₁ := ih_ch hxs_nd hxs_sub e₁ he₁
          have hv_lt : v < u := (hch_spec v hv_ch).1
          have hr₂ := ih (by omega) v hv_lt e₂ he₂mem
          have hDdisj : Disjoint
              (privateSlots W u ∪ xs.toFinset.biUnion fun w ↦ winFinset (W.getD w (0, 0)))
              (winFinset (W.getD v (0, 0))) := by
            rw [Finset.disjoint_union_left]
            refine ⟨?_, ?_⟩
            · rw [Finset.disjoint_left]
              intro t htP htV
              rw [privateSlots_eq] at htP
              have hnot := (Finset.mem_sdiff.mp htP).2
              exact hnot (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv_ch, htV⟩)
            · rw [Finset.disjoint_biUnion_left]
              intro w hw
              have hne : w ≠ v := fun h ↦ hv_not_xs (h ▸ List.mem_toFinset.mp hw)
              exact hch_disj w (hxs_sub w (List.mem_toFinset.mp hw)) v hv_ch hne
          have hJdisj : Disjoint
              (xs.toFinset.biUnion fun w ↦ subtreeJobs jobs W K w) (subtreeJobs jobs W K v) := by
            rw [Finset.disjoint_biUnion_left]
            intro w hw
            rw [Finset.disjoint_left]
            intro i hiw hiv
            have h1 := (Finset.mem_filter.mp hiw).2.2
            have h2 := (Finset.mem_filter.mp hiv).2.2
            have hne : w ≠ v := fun h ↦ hv_not_xs (h ▸ List.mem_toFinset.mp hw)
            have hne_i : (jobs[i]).release ∈ (jobs[i]).window :=
              Job.mem_window.mpr ⟨le_rfl, hnonempty _ (List.getElem_mem i.isLt)⟩
            exact Finset.disjoint_left.mp
              (hch_disj w (hxs_sub w (List.mem_toFinset.mp hw)) v hv_ch hne) (h1 hne_i) (h2 hne_i)
          have hcomb := realizes_combine hDdisj hJdisj (of_decide_eq_true hsumK) hr₁ hr₂ hpos
          have hDeq : (privateSlots W u ∪ xs.toFinset.biUnion fun w ↦ winFinset (W.getD w (0, 0))) ∪
              winFinset (W.getD v (0, 0)) =
              privateSlots W u ∪
                (xs ++ [v]).toFinset.biUnion fun w ↦ winFinset (W.getD w (0, 0)) := by
            ext t
            simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, List.mem_append,
              List.mem_singleton]
            constructor
            · rintro ((hP | ⟨w, hw, ht⟩) | ht)
              · exact Or.inl hP
              · exact Or.inr ⟨w, Or.inl hw, ht⟩
              · exact Or.inr ⟨v, Or.inr rfl, ht⟩
            · rintro (hP | ⟨w, hw | rfl, ht⟩)
              · exact Or.inl (Or.inl hP)
              · exact Or.inl (Or.inr ⟨w, hw, ht⟩)
              · exact Or.inr ht
          have hJeq : (xs.toFinset.biUnion fun w ↦ subtreeJobs jobs W K w) ∪
              subtreeJobs jobs W K v =
              (xs ++ [v]).toFinset.biUnion fun w ↦ subtreeJobs jobs W K w := by
            ext i; simp [or_comm]
          rwa [hDeq, hJeq] at hcomb
      have hD_full : privateSlots W u ∪
          (childrenOf W u).toFinset.biUnion (fun v ↦ winFinset (W.getD v (0, 0))) =
          winFinset (W.getD u (0, 0)) := by
        rw [privateSlots_eq]
        refine Finset.sdiff_union_of_subset ?_
        intro t ht
        obtain ⟨v, hv, htv⟩ := Finset.mem_biUnion.mp ht
        exact (hch_spec v (List.mem_toFinset.mp hv)).2.2.subset htv
      set combined := (childrenOf W u).foldl
        (fun acc v ↦ combineProfileTables K acc
          ((laminarNodeTablesPrefix jobs W K m u).getD v [])) initTbl
      have hcomb_real : ∀ p ∈ combined,
          RealizesSubtree jobs K m (winFinset (W.getD u (0, 0)))
            ((childrenOf W u).toFinset.biUnion fun v ↦ subtreeJobs jobs W K v) p.1 p.2 := by
        intro p hp
        have := hfold_ch (childrenOf W u) hch_nd (fun _ h ↦ h) p hp
        rwa [hD_full] at this
      -- Step 3: folding over `nodeJobIndices` preserves `RealizesSubtree`.
      rw [nodeJobs_eq_map, List.foldl_map] at he
      have hnj_nd : (nodeJobIndices jobs W K u).Nodup := (List.nodup_finRange _).filter _
      have hnj_spec : ∀ i ∈ nodeJobIndices jobs W K u,
          (jobs[i]).processingTime ≤ K ∧ (jobs[i]).window = winFinset (W.getD u (0, 0)) ∧
          i ∉ (childrenOf W u).toFinset.biUnion fun v ↦ subtreeJobs jobs W K v := by
        intro i hi
        simp only [nodeJobIndices, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq] at hi
        have hwin : (jobs[i]).window = winFinset (W.getD u (0, 0)) := by
          rw [← winFinset_job_eq, hi.2]
        refine ⟨hi.1, hwin, ?_⟩
        intro hmem
        obtain ⟨v, hv, hiv⟩ := Finset.mem_biUnion.mp hmem
        have hsub := (Finset.mem_filter.mp hiv).2.2
        rw [hwin] at hsub
        have hss := (hch_spec v (List.mem_toFinset.mp hv)).2.2
        exact hss.not_subset hsub
      have hfold_j : ∀ (js : List (Fin jobs.length)), js.Nodup →
          (∀ i ∈ js, i ∈ nodeJobIndices jobs W K u) →
          ∀ p ∈ js.foldl (fun acc i ↦ stepLaminarJob jobs[i] acc) combined,
            RealizesSubtree jobs K m (winFinset (W.getD u (0, 0)))
              (js.toFinset ∪ (childrenOf W u).toFinset.biUnion fun v ↦ subtreeJobs jobs W K v)
              p.1 p.2 := by
        intro js hjs_nd hjs_sub
        induction js using List.reverseRecOn with
        | nil => simpa using hcomb_real
        | append_singleton xs i ih_j =>
          rw [List.nodup_append] at hjs_nd
          have hxs_nd : xs.Nodup := hjs_nd.1
          have hi_not_xs : i ∉ xs := fun hm ↦ hjs_nd.2.2 i hm i (List.mem_singleton_self _) rfl
          have hxs_sub : ∀ j ∈ xs, j ∈ nodeJobIndices jobs W K u :=
            fun j hj ↦ hjs_sub j (by simp [hj])
          have hi_nj : i ∈ nodeJobIndices jobs W K u := hjs_sub i (by simp)
          intro p hp
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil, stepLaminarJob_eq] at hp
          have hraw := mergeProfileTable_subset hp
          have hi_spec := hnj_spec i hi_nj
          have hi_not : i ∉ xs.toFinset ∪
              (childrenOf W u).toFinset.biUnion fun v ↦ subtreeJobs jobs W K v := by
            simp [hi_not_xs, hi_spec.2.2]
          have hres : RealizesSubtree jobs K m (winFinset (W.getD u (0, 0)))
              (insert i (xs.toFinset ∪
                (childrenOf W u).toFinset.biUnion fun v ↦ subtreeJobs jobs W K v)) p.1 p.2 := by
            rcases List.mem_append.mp hraw with hrej | hacc
            · exact realizes_stepJob hpos hi_not hi_spec.2.1 (ih_j hxs_nd hxs_sub p hrej)
                (Or.inl rfl)
            · obtain ⟨q, hq, hmap⟩ := List.mem_flatMap.mp hacc
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmap
              exact realizes_stepJob hpos hi_not hi_spec.2.1 (ih_j hxs_nd hxs_sub q hq)
                (Or.inr ⟨a, ha, rfl⟩)
          have hJeq : insert i (xs.toFinset ∪
              (childrenOf W u).toFinset.biUnion fun v ↦ subtreeJobs jobs W K v) =
              (xs ++ [i]).toFinset ∪
                (childrenOf W u).toFinset.biUnion fun v ↦ subtreeJobs jobs W K v := by
            ext k; simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset,
              List.mem_append, List.mem_singleton]; tauto
          rwa [hJeq] at hres
      have hJ_full : (nodeJobIndices jobs W K u).toFinset ∪
          (childrenOf W u).toFinset.biUnion (fun v ↦ subtreeJobs jobs W K v) =
          subtreeJobs jobs W K u := by
        ext i
        simp only [Finset.mem_union, List.mem_toFinset, nodeJobIndices, List.mem_filter,
          List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_biUnion,
          subtreeJobs, Finset.mem_filter, Finset.mem_univ]
        constructor
        · rintro (⟨hpK, hweq⟩ | ⟨v, hv, hpK, hsub⟩)
          · exact ⟨hpK, by rw [← winFinset_job_eq, hweq]⟩
          · exact ⟨hpK, hsub.trans (hch_spec v hv).2.2.subset⟩
        · rintro ⟨hpK, hsub⟩
          have hw_mem : ((jobs[i]).release, (jobs[i]).deadline) ∈ W :=
            (hmemW _).mpr ⟨jobs[i], List.getElem_mem i.isLt, rfl⟩
          obtain ⟨w, hwlt, hweq⟩ := List.mem_iff_getElem.mp hw_mem
          by_cases hwu : w = u
          · subst hwu
            left
            refine ⟨hpK, ?_⟩
            rw [← hweq, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hwlt, Option.getD_some]
          · right
            have hss : winFinset W[w] ⊂ winFinset (W[u]'(by omega)) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨?_, ?_⟩
              · rw [hweq, winFinset_job_eq]
                simpa [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (show u < W.length by omega)] using hsub
              · intro heq
                have hw1 := hneW _ (List.getElem_mem hwlt)
                have hu1 := hneW _ (List.getElem_mem (show u < W.length by omega))
                have h1 := mem_winFinset.mp (heq ▸ mem_winFinset.mpr ⟨le_rfl, hw1⟩)
                have h2 := mem_winFinset.mp (heq ▸ mem_winFinset.mpr ⟨hw1, le_rfl⟩)
                have h3 := mem_winFinset.mp (heq.symm ▸ mem_winFinset.mpr ⟨le_rfl, hu1⟩)
                have h4 := mem_winFinset.mp (heq.symm ▸ mem_winFinset.mpr ⟨hu1, le_rfl⟩)
                dsimp only [W] at h1 h2 h3 h4
                exact hwu ((List.Nodup.getElem_inj_iff hnd).mp (Prod.ext (by omega) (by omega)))
            obtain ⟨v, hv, hsubv⟩ := exists_child_superset_of_ssubset hnd hneW hspanW hlamW
              (show u < W.length by omega) hwlt hss
            refine ⟨v, hv, hpK, ?_⟩
            rwa [← winFinset_job_eq, ← hweq]
      have hres := hfold_j (nodeJobIndices jobs W K u) hnj_nd (fun _ h ↦ h) e he
      rwa [hJ_full] at hres

/-- **Theorem 4 (Soundness, `main.tex:697–710`)**: The Section 4 laminar DP never exceeds the
optimal weighted throughput. -/
theorem laminarDP_le_optThroughput {jobs : List Job}
    (hnonempty : ∀ j ∈ jobs, j.release ≤ j.deadline)
    (hpos : ∀ j ∈ jobs, 0 < j.processingTime)
    (hlam : IsLaminarFamily jobs) (K m : ℕ) :
    laminarDP jobs K m ≤ optThroughput jobs K m := by
  by_cases htriv : min m jobs.length = 0 ∨ K = 0
  · rw [laminarDP_eq_zero_of_zero jobs K m htriv]; exact Nat.zero_le _
  · push Not at htriv
    have hmpos : 0 < min m jobs.length := Nat.pos_of_ne_zero htriv.1
    have hKpos : 0 < K := Nat.pos_of_ne_zero htriv.2
    rw [laminarDP_eq_of_pos jobs K m hmpos hKpos, ← optThroughput_min_length jobs K m]
    set m' := min m jobs.length
    set W := sortedWindows jobs
    obtain ⟨hnd, _, hneW, hspanW, hlamW⟩ := sortedWindows_spec hnonempty hlam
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
    have hnodes := laminarNodeTables_sound (K := K) (m := m') hnonempty hpos hlam W.length le_rfl
    have hfold_r : ∀ (rs : List ℕ), rs.Nodup → (∀ r ∈ rs, r ∈ rootsOf W) →
        ∀ p ∈ rs.foldl (fun acc r ↦ combineProfileTables K acc
            ((laminarNodeTables jobs W K m').getD r [])) [(emptySlotProfile m' 0, 0)],
          RealizesSubtree jobs K m'
            (rs.toFinset.biUnion fun r ↦ winFinset (W.getD r (0, 0)))
            (rs.toFinset.biUnion fun r ↦ subtreeJobs jobs W K r) p.1 p.2 := by
      intro rs hrs_nd hrs_sub
      induction rs using List.reverseRecOn with
      | nil =>
        intro p hp
        simp only [List.foldl_nil, List.mem_singleton] at hp; subst hp
        simpa using realizes_init (K := K) (m := m') (D := ∅) hpos (Nat.zero_le _) le_rfl
      | append_singleton xs r ih_r =>
        rw [List.nodup_append] at hrs_nd
        have hxs_nd : xs.Nodup := hrs_nd.1
        have hr_not : r ∉ xs := fun hm ↦ hrs_nd.2.2 r hm r (List.mem_singleton_self _) rfl
        have hxs_sub : ∀ w ∈ xs, w ∈ rootsOf W := fun w hw ↦ hrs_sub w (by simp [hw])
        have hr_rt : r ∈ rootsOf W := hrs_sub r (by simp)
        intro p hp
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, combineProfileTables_eq] at hp
        have hraw := mergeProfileTable_subset hp
        obtain ⟨e₁, he₁, hflat⟩ := List.mem_flatMap.mp hraw
        obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hflat
        obtain ⟨he₂mem, hsumK⟩ := List.mem_filter.mp he₂
        have hr₁ := ih_r hxs_nd hxs_sub e₁ he₁
        rw [laminarNodeTables_eq_prefix] at he₂mem
        have hr₂ := hnodes r (hroots_spec r hr_rt).1 e₂ he₂mem
        have hDdisj : Disjoint
            (xs.toFinset.biUnion fun w ↦ winFinset (W.getD w (0, 0)))
            (winFinset (W.getD r (0, 0))) := by
          rw [Finset.disjoint_biUnion_left]
          intro w hw
          have hne : w ≠ r := fun h ↦ hr_not (h ▸ List.mem_toFinset.mp hw)
          exact hroots_disj w (hxs_sub w (List.mem_toFinset.mp hw)) r hr_rt hne
        have hJdisj : Disjoint
            (xs.toFinset.biUnion fun w ↦ subtreeJobs jobs W K w) (subtreeJobs jobs W K r) := by
          rw [Finset.disjoint_biUnion_left]
          intro w hw
          rw [Finset.disjoint_left]
          intro i hiw hir
          have h1 := (Finset.mem_filter.mp hiw).2.2
          have h2 := (Finset.mem_filter.mp hir).2.2
          have hne : w ≠ r := fun h ↦ hr_not (h ▸ List.mem_toFinset.mp hw)
          have hne_i : (jobs[i]).release ∈ (jobs[i]).window :=
            Job.mem_window.mpr ⟨le_rfl, hnonempty _ (List.getElem_mem i.isLt)⟩
          exact Finset.disjoint_left.mp
            (hroots_disj w (hxs_sub w (List.mem_toFinset.mp hw)) r hr_rt hne) (h1 hne_i) (h2 hne_i)
        have hcomb := realizes_combine hDdisj hJdisj (of_decide_eq_true hsumK) hr₁ hr₂ hpos
        have hDeq : (xs.toFinset.biUnion fun w ↦ winFinset (W.getD w (0, 0))) ∪
            winFinset (W.getD r (0, 0)) =
            (xs ++ [r]).toFinset.biUnion fun w ↦ winFinset (W.getD w (0, 0)) := by
          ext t; simp [or_comm]
        have hJeq : (xs.toFinset.biUnion fun w ↦ subtreeJobs jobs W K w) ∪ subtreeJobs jobs W K r =
            (xs ++ [r]).toFinset.biUnion fun w ↦ subtreeJobs jobs W K w := by
          ext i; simp [or_comm]
        rwa [hDeq, hJeq] at hcomb
    refine foldl_max_profile_le _ 0 _ (Nat.zero_le _) fun entry hentry ↦ ?_
    rw [laminarRootTable_eq] at hentry
    rcases hfold_r (rootsOf W) hroots_nd (fun _ h ↦ h) entry hentry with
      ⟨_, _, A, S, _, hAK, hSA, _, hSw, hScap, _, hSval⟩
    have hSfeas : S.IsFeasible jobs K m' :=
      ⟨hSw, hScap, (Finset.card_le_card hSA).trans hAK⟩
    rw [hSval]
    exact Schedule.throughput_le_optThroughput hSfeas


end Papers.arxiv_2608_29418
