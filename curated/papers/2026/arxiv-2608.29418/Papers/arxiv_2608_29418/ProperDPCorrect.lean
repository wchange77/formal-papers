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

public import Papers.arxiv_2608_29418.ProperDP
import Mathlib.Tactic.Linarith

/-!
# Section 3: Exact Soundness & Completeness of the Proper-Interval DP (Theorem 3)

Proves soundness (`properDP_le_optThroughput`), state-validity bounds (`properDPTablePrefix_valid`),
completeness (`optThroughput_le_properDP`), and exactness (`properDP_eq_optThroughput`) of the
Section 3 dynamic program from `arXiv:2608.29418` (`main.tex:577–600`), combining Lemmas 1, 5, 6,
7, and 8.

## Main results

* `properDPTablePrefix_valid`: every reachable state `(st, val)` in `properDPTablePrefix` satisfies
  strictly sorted `carried` of length `≤ 2m - 1`, `cut ≤ n`, `usedBudget ≤ K`, and `p.1 < n`,
  `0 < p.2 ≤ K` for every carried job `p`.
* `properDP_le_optThroughput`: soundness of `properDP`.
* `optThroughput_le_properDP`: completeness of `properDP` on proper interval families.
* `properDP_eq_optThroughput`: exact optimality `properDP jobs K m = optThroughput jobs K m`.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset
open scoped List

private lemma foldl_max_snd_ge (l : List (ProperDPState × ℕ)) (init : ℕ) :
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

private lemma foldl_max_snd_le (l : List (ProperDPState × ℕ)) (init B : ℕ)
    (hinit : init ≤ B) (hl : ∀ p ∈ l, p.2 ≤ B) :
    l.foldl (fun best p ↦ max best p.2) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (max init x.2) (max_le hinit (hl x List.mem_cons_self))
      fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)

private lemma isNormalized_cases {jobs : List Job} {S : Schedule jobs.length}
    (hnorm : S.IsNormalized jobs) (i : Fin jobs.length) :
    (S.slots i).card = 0 ∨ (S.slots i).card = (jobs[i]).processingTime := by
  have h := (Schedule.isNormalized_iff.mp hnorm) i
  by_cases hc : i ∈ S.completed jobs
  · right; simpa [hc] using h
  · left; have hemp : S.slots i = ∅ := by simpa [hc] using h
    simp [hemp]

private lemma sublist_filter_of_imp {α : Type*} {p q : α → Bool} {l : List α}
    (h : ∀ a ∈ l, p a = true → q a = true) :
    l.filter p <+ l.filter q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    have ih' := ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha)
    cases hp : p x <;> cases hq : q x
    · exact ih'
    · exact ih'.cons x
    · exact absurd (h x List.mem_cons_self hp) (by simp [hq])
    · exact ih'.cons_cons x

private lemma mem_activeSlots_iff {n : ℕ} {S : Schedule n} {t : ℤ} :
    t ∈ S.activeSlots ↔ ∃ i : Fin n, t ∈ S.slots i := by
  simp [Schedule.mem_activeSlots, Finset.Nonempty, Schedule.mem_slotJobs]

private lemma empty_slotJobs (n : ℕ) (t : ℤ) :
    (⟨fun _ ↦ ∅⟩ : Schedule n).slotJobs t = ∅ := by
  ext i; simp [Schedule.mem_slotJobs]

private lemma empty_activeSlots (n : ℕ) :
    (⟨fun _ ↦ ∅⟩ : Schedule n).activeSlots = ∅ := by
  ext t; simp [mem_activeSlots_iff]

/-! ### Soundness (`properDP_le_optThroughput`) and state-validity invariant -/

/-- Prefix realization invariant for a DP state `(st, val)` after scanning `slots.take k`. -/
private def RealizesPrefix (jobs : List Job) (K m : ℕ) (slots : List ℤ) (k : ℕ)
    (st : ProperDPState) (val : ℕ) : Prop :=
  st.carried.Pairwise (fun a b ↦ a.1 < b.1) ∧
  st.carried.length ≤ 2 * m - 1 ∧
  st.cut ≤ jobs.length ∧
  st.usedBudget ≤ K ∧
  (∀ p ∈ st.carried, p.1 < jobs.length ∧ 0 < p.2 ∧
    p.2 < (jobs.getD p.1 defaultJob).processingTime) ∧
  ∃ S : Schedule jobs.length,
    S.activeSlots ⊆ (slots.take k).toFinset ∧
    (∀ (i : Fin jobs.length) (t : ℤ), t ∈ S.slots i → t ∈ (jobs[i]).window) ∧
    (∀ t : ℤ, (S.slotJobs t).card ≤ m) ∧
    S.activeSlots.card ≤ st.usedBudget ∧
    (∀ i : Fin jobs.length,
      (i.val ∈ st.carried.map Prod.fst → (S.slots i).card = lookupCarried st.carried i.val) ∧
      (i.val ∉ st.carried.map Prod.fst →
        (S.slots i).card = 0 ∨ (S.slots i).card = (jobs[i]).processingTime)) ∧
    (∀ i : Fin jobs.length,
      (S.slots i).Nonempty → i.val ∉ st.carried.map Prod.fst →
      (∃ t ∈ slots.drop k, t ∈ (jobs[i]).window) → i.val < st.cut) ∧
    val = S.throughput jobs

private lemma realizesPrefix_step {jobs : List Job} {K m : ℕ} {slots : List ℤ}
    (hpos : ∀ j ∈ jobs, 0 < j.processingTime)
    (hslots : slots.Pairwise (· < ·))
    {k : ℕ} (hk : k < slots.length)
    {st : ProperDPState} {val : ℕ}
    (hreal : RealizesPrefix jobs K m slots k st val)
    {X : List ℕ} (hXsub : X <+ eligibleAtSlot jobs K slots[k]) (hXlen : X.length ≤ m)
    {st' : ProperDPState} {val' : ℕ}
    (hmem : (st', val') ∈ properStepOne jobs K m (decide (0 < k)) (slots.getD (k - 1) 0)
      slots[k] st val X) :
    RealizesPrefix jobs K m slots (k + 1) st' val' := by
  classical
  set t := slots[k]
  set n := jobs.length
  rcases hreal with ⟨hsort, hclen, hcut, hbud, hcbnd, S, hSact, hSwin, hScap, hSbud, hSprog,
    hSclosed, hSval⟩
  rw [properStepOne_eq] at hmem
  dsimp only at hmem
  set b' := if X.isEmpty then st.usedBudget else st.usedBudget + 1
  set carriedKeys := st.carried.map Prod.fst
  by_cases hb' : (!decide (b' ≤ K)) = true
  · simp only [hb', ↓reduceIte, List.not_mem_nil] at hmem
  have hb'f : (!decide (b' ≤ K)) = false := Bool.eq_false_iff.mpr hb'
  simp only [hb'f, Bool.false_eq_true, ↓reduceIte] at hmem
  have hb'K : b' ≤ K := of_decide_eq_true (by simpa using hb'f)
  set closedOk := X.all fun j ↦
    carriedKeys.contains j || !decide (0 < k) ||
    !(decide ((jobs.getD j defaultJob).release ≤ slots.getD (k - 1) 0) &&
      decide (slots.getD (k - 1) 0 < (jobs.getD j defaultJob).deadline)) ||
    decide (st.cut ≤ j)
  by_cases hclosed : (!closedOk) = true
  · simp only [hclosed, ↓reduceIte, List.not_mem_nil] at hmem
  simp only [show (!closedOk) = false from Bool.eq_false_iff.mpr hclosed,
    Bool.false_eq_true, ↓reduceIte] at hmem
  have hclosedAll : ∀ j ∈ X,
      carriedKeys.contains j = true ∨ decide (0 < k) = false ∨
      ¬ ((jobs.getD j defaultJob).release ≤ slots.getD (k - 1) 0 ∧
          slots.getD (k - 1) 0 < (jobs.getD j defaultJob).deadline) ∨
      st.cut ≤ j := by
    intro j hj
    have hclTrue : closedOk = true := by simpa using hclosed
    have := List.all_eq_true.mp hclTrue j hj
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at this
    rcases this with (((h1 | h2) | h3) | h4)
    · exact Or.inl h1
    · exact Or.inr (Or.inl (by simpa using h2))
    · exact Or.inr (Or.inr (Or.inl fun ⟨ha, hb⟩ ↦
        absurd ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true ha, decide_eq_true hb⟩)
          (Bool.eq_false_iff.mp h3)))
    · exact Or.inr (Or.inr (Or.inr h4))
  set active := (List.range n).filter fun j ↦ carriedKeys.contains j || X.contains j
  let prog : ℕ → ℕ := fun j ↦ lookupCarried st.carried j + if X.contains j then 1 else 0
  set boundOk := active.all fun j ↦ decide (prog j ≤ (jobs.getD j defaultJob).processingTime)
  by_cases hbound : (!boundOk) = true
  · simp only [hbound, ↓reduceIte, List.not_mem_nil] at hmem
  simp only [show (!boundOk) = false from Bool.eq_false_iff.mpr hbound,
    Bool.false_eq_true, ↓reduceIte] at hmem
  set completed := active.filter fun j ↦ decide (prog j = (jobs.getD j defaultJob).processingTime)
  set unfinished := (active.filter fun j ↦
    decide (0 < prog j) && decide (prog j < (jobs.getD j defaultJob).processingTime)).map
    fun j ↦ (j, prog j)
  set unfinOk := decide (unfinished.length ≤ 2 * m - 1) &&
    unfinished.all fun p ↦ decide (t < (jobs.getD p.1 defaultJob).deadline)
  by_cases hunfin : (!unfinOk) = true
  · simp only [hunfin, ↓reduceIte, List.not_mem_nil] at hmem
  simp only [show (!unfinOk) = false from Bool.eq_false_iff.mpr hunfin,
    Bool.false_eq_true, ↓reduceIte] at hmem
  have hboundAll : ∀ j ∈ active, prog j ≤ (jobs.getD j defaultJob).processingTime := by
    intro j hj
    have hbt : boundOk = true := by simpa using hbound
    exact of_decide_eq_true (List.all_eq_true.mp hbt j hj)
  have hunfin_parts : unfinished.length ≤ 2 * m - 1 ∧
      ∀ p ∈ unfinished, t < (jobs.getD p.1 defaultJob).deadline := by
    have h' : unfinOk = true := by simpa using hunfin
    simp only [unfinOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
    exact h'
  obtain ⟨c', hc'mem, hpairEq⟩ := List.mem_map.mp hmem
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hc'mem
  rcases hc'mem with ⟨hc'lt, hcut_le_c', hcomp_closed⟩
  have hst'Eq : st' = ⟨unfinished, c', b'⟩ := (Prod.mk.inj hpairEq).1.symm
  have hval'Eq : val' = val + (completed.map fun j ↦ (jobs.getD j defaultJob).weight).sum :=
    (Prod.mk.inj hpairEq).2.symm
  subst hst'Eq; subst hval'Eq
  -- Basic properties of `X`: all indices `< n`, eligible at `t`, and duplicate-free.
  have hX_elig : ∀ j ∈ X, j < n ∧ t ∈ (jobs.getD j defaultJob).window := by
    intro j hj
    have he := (mem_eligibleAtSlot_iff jobs K t j).mp (hXsub.subset hj)
    exact ⟨he.1, he.2.1⟩
  have hX_nd : X.Nodup := hXsub.nodup (eligibleAtSlot_spec jobs K t).1
  -- `t` is strictly greater than every slot in `slots.take k`.
  have ht_not_pref : t ∉ (slots.take k).toFinset := by
    intro hmem_pref
    rw [List.mem_toFinset] at hmem_pref
    obtain ⟨r, hr, hrt⟩ := List.mem_iff_getElem.mp hmem_pref
    simp only [List.length_take, List.getElem_take] at hr hrt
    have hlt : slots[r]'(by omega) < slots[k] :=
      List.pairwise_iff_getElem.mp hslots r k (by omega) hk (by omega)
    rw [hrt] at hlt
    exact lt_irrefl t hlt
  have ht_not_S : ∀ i : Fin n, t ∉ S.slots i := fun i hti ↦
    ht_not_pref (hSact (mem_activeSlots_iff.mpr ⟨i, hti⟩))
  -- Key fact: no job `i ∈ X` was already completed in `S`.
  have hX_not_done : ∀ i : Fin n, i.val ∈ X → i.val ∉ carriedKeys → (S.slots i).card = 0 := by
    intro i hiX hinot
    rcases (hSprog i).2 hinot with h0 | hdone
    · exact h0
    · exfalso
      have hppos : 0 < (jobs[i]).processingTime := hpos _ (List.getElem_mem i.isLt)
      have hne : (S.slots i).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨τ, hτ⟩ := hne
      have hτ_pref : τ ∈ slots.take k :=
        List.mem_toFinset.mp (hSact (mem_activeSlots_iff.mpr ⟨i, hτ⟩))
      obtain ⟨r, hr, hrt⟩ := List.mem_iff_getElem.mp hτ_pref
      simp only [List.length_take, List.getElem_take] at hr hrt
      have hkpos : 0 < k := by omega
      have hprev_eq : slots.getD (k - 1) 0 = slots[k - 1]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, show k - 1 < slots.length by omega]
      have hτ_le_prev : τ ≤ slots[k - 1]'(by omega) := by
        rw [← hrt]
        rcases eq_or_lt_of_le (show r ≤ k - 1 by omega) with rfl | hlt
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hslots r (k - 1) (by omega) (by omega) hlt).le
      have hprev_lt_t : slots[k - 1]'(by omega) < t :=
        List.pairwise_iff_getElem.mp hslots (k - 1) k (by omega) hk (by omega)
      have hτ_win : τ ∈ (jobs[i]).window := hSwin i τ hτ
      have ht_win : t ∈ (jobs[i]).window := by
        have := (hX_elig i.val hiX).2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some] at this
        exact this
      have hrel_prev : (jobs.getD i.val defaultJob).release ≤ slots.getD (k - 1) 0 := by
        rw [hprev_eq]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
        exact (Job.mem_window.mp hτ_win).1.trans hτ_le_prev
      have hprev_dead : slots.getD (k - 1) 0 < (jobs.getD i.val defaultJob).deadline := by
        rw [hprev_eq]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
        exact lt_of_lt_of_le hprev_lt_t (Job.mem_window.mp ht_win).2
      have hcut_gt : i.val < st.cut := by
        refine hSclosed i ⟨τ, hτ⟩ hinot ⟨t, ?_, ht_win⟩
        have : t = (slots.drop k)[0]'(by simp; omega) := by simp [t]
        rw [this]; exact List.getElem_mem _
      rcases hclosedAll i.val hiX with hc1 | hc2 | hc3 | hc4
      · exact hinot (by simpa using hc1)
      · simp [hkpos] at hc2
      · exact hc3 ⟨hrel_prev, hprev_dead⟩
      · omega
  -- Build the extended schedule `S'` adding slot `t` to every job `i ∈ X`.
  let S' : Schedule n := ⟨fun i ↦ if i.val ∈ X then insert t (S.slots i) else S.slots i⟩
  have hS'card : ∀ i : Fin n,
      (S'.slots i).card = (S.slots i).card + if i.val ∈ X then 1 else 0 := by
    intro i
    dsimp only [S']
    split_ifs with hiX
    · rw [Finset.card_insert_of_notMem (ht_not_S i)]
    · omega
  have hS'card_active : ∀ i : Fin n, i.val ∈ active → (S'.slots i).card = prog i.val := by
    intro i hiact
    rw [hS'card i]
    dsimp only [prog]
    have hXeq : (if X.contains i.val = true then 1 else 0) = (if i.val ∈ X then 1 else 0) := by
      by_cases h : i.val ∈ X <;> simp [h]
    rw [hXeq]
    by_cases hc : i.val ∈ carriedKeys
    · rw [(hSprog i).1 hc]
    · have hiX : i.val ∈ X := by
        simp only [active, List.mem_filter, Bool.or_eq_true, List.contains_eq_mem,
          decide_eq_true_eq] at hiact
        exact hiact.2.resolve_left hc
      rw [hX_not_done i hiX hc, lookupCarried_eq_zero_of_not_mem hc]
  have hunfin_sort : unfinished.Pairwise fun a b ↦ a.1 < b.1 := by
    have hact_sort : active.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have hfilt_sort : (active.filter fun j ↦
        decide (0 < prog j) && decide (prog j < (jobs.getD j defaultJob).processingTime)).Pairwise
        (· < ·) := hact_sort.filter _
    rw [List.pairwise_map]
    exact hfilt_sort
  have hunfin_keys : ∀ j, j ∈ unfinished.map Prod.fst ↔
      j ∈ active ∧ 0 < prog j ∧ prog j < (jobs.getD j defaultJob).processingTime := by
    intro j
    simp [unfinished, and_assoc]
  have htake_succ : (slots.take (k + 1)).toFinset = insert t (slots.take k).toFinset := by
    ext s
    simp only [List.mem_toFinset, Finset.mem_insert, List.take_succ_eq_append_getElem hk,
      List.mem_append, List.mem_singleton, t]
    tauto
  refine ⟨hunfin_sort, hunfin_parts.1, by dsimp; omega, hb'K, ?_, S', ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    simp only [List.mem_filter, active, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hj
    exact ⟨hj.1.1, hj.2.1, hj.2.2⟩
  · -- Active slots subset of `slots.take (k + 1)`.
    intro s hs
    rw [htake_succ]
    obtain ⟨i, hi⟩ := mem_activeSlots_iff.mp hs
    dsimp only [S'] at hi
    split_ifs at hi with hiX
    · rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hSact (mem_activeSlots_iff.mpr ⟨i, hiS⟩))
    · exact Finset.mem_insert_of_mem (hSact (mem_activeSlots_iff.mpr ⟨i, hi⟩))
  · -- Window feasibility.
    intro i s hs
    dsimp only [S'] at hs
    split_ifs at hs with hiX
    · rcases Finset.mem_insert.mp hs with rfl | hs'
      · have := (hX_elig i.val hiX).2
        simpa [List.getD_eq_getElem?_getD, i.isLt] using this
      · exact hSwin i s hs'
    · exact hSwin i s hs
  · -- Capacity `≤ m`.
    intro s
    by_cases hst : s = t
    · subst hst
      have hsub : (S'.slotJobs t).image Fin.val ⊆ X.toFinset := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        have hi' := Schedule.mem_slotJobs.mp hi
        dsimp only [S'] at hi'
        split_ifs at hi' with hiX
        · exact List.mem_toFinset.mpr hiX
        · exact absurd hi' (ht_not_S i)
      have hcard : (S'.slotJobs t).card = ((S'.slotJobs t).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
      rw [hcard]
      exact ((Finset.card_le_card hsub).trans (List.toFinset_card_le X)).trans hXlen
    · have heq : S'.slotJobs s = S.slotJobs s := by
        ext i
        simp only [Schedule.mem_slotJobs, S']
        split_ifs with hiX
        · simp [hst]
        · rfl
      rw [heq]
      exact hScap s
  · -- Active-time budget.
    by_cases hXe : X = []
    · have hactEq : S'.activeSlots = S.activeSlots := by
        ext s; simp only [mem_activeSlots_iff, S', hXe, List.not_mem_nil, ↓reduceIte]; rfl
      have hb'eq : b' = st.usedBudget := by simp [b', hXe]
      rw [hactEq, hb'eq]
      exact hSbud
    · have hsub : S'.activeSlots ⊆ insert t S.activeSlots := by
        intro s hs
        obtain ⟨i, hi⟩ := mem_activeSlots_iff.mp hs
        dsimp only [S'] at hi
        split_ifs at hi with hiX
        · rcases Finset.mem_insert.mp hi with rfl | hiS
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (mem_activeSlots_iff.mpr ⟨i, hiS⟩)
        · exact Finset.mem_insert_of_mem (mem_activeSlots_iff.mpr ⟨i, hi⟩)
      have hb'eq : b' = st.usedBudget + 1 := by
        have hne : X.isEmpty = false := List.isEmpty_eq_false_iff.mpr hXe
        simp [b', hne]
      rw [hb'eq]
      calc S'.activeSlots.card
          ≤ (insert t S.activeSlots).card := Finset.card_le_card hsub
        _ ≤ S.activeSlots.card + 1 := Finset.card_insert_le _ _
        _ ≤ st.usedBudget + 1 := Nat.add_le_add_right hSbud 1
  · -- Progress tracking invariant.
    intro i
    constructor
    · intro hi_unfin
      have hmem_u : (i.val, prog i.val) ∈ unfinished := by
        obtain ⟨hact, hposp, hltp⟩ := (hunfin_keys i.val).mp hi_unfin
        refine List.mem_map.mpr ⟨i.val, List.mem_filter.mpr ⟨hact, ?_⟩, rfl⟩
        exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hposp, decide_eq_true hltp⟩
      rw [lookupCarried_eq_of_mem hunfin_sort hmem_u]
      exact hS'card_active i ((hunfin_keys i.val).mp hi_unfin).1
    · intro hi_not_unfin
      by_cases hact : i.val ∈ active
      · rw [hS'card_active i hact]
        have hle := hboundAll i.val hact
        have hget : jobs.getD i.val defaultJob = jobs[i] := by
          simp [List.getD_eq_getElem?_getD, i.isLt]
        rw [hget] at hle
        have hnot' : ¬ (0 < prog i.val ∧ prog i.val < (jobs[i]).processingTime) := fun h ↦
          hi_not_unfin ((hunfin_keys i.val).mpr ⟨hact, h.1, by rw [hget]; exact h.2⟩)
        omega
      · have hinotC : i.val ∉ carriedKeys := fun hc ↦ hact <|
          List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, by simp [hc]⟩
        have hinotX : i.val ∉ X := fun hx ↦ hact <|
          List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, by simp [hx]⟩
        have hcardEq : (S'.slots i).card = (S.slots i).card := by
          rw [hS'card i]; simp [hinotX]
        rw [hcardEq]
        exact (hSprog i).2 hinotC
  · -- Closedness invariant at step `k + 1`.
    intro i hi_ne hi_not_unfin ⟨s, hs_drop, hs_win⟩
    have ht_lt_s : t < s := by
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hs_drop
      simp only [List.length_drop, List.getElem_drop] at hr ⊢
      exact List.pairwise_iff_getElem.mp hslots k (k + 1 + r) hk (by omega) (by omega)
    have ht_lt_dead : t < (jobs.getD i.val defaultJob).deadline := by
      have hget : jobs.getD i.val defaultJob = jobs[i] := by
        simp [List.getD_eq_getElem?_getD, i.isLt]
      rw [hget]
      exact lt_of_lt_of_le ht_lt_s (Job.mem_window.mp hs_win).2
    by_cases hact : i.val ∈ active
    · have hget : jobs.getD i.val defaultJob = jobs[i] := by
        simp [List.getD_eq_getElem?_getD, i.isLt]
      have hposp : 0 < prog i.val := by
        have := Finset.card_pos.mpr hi_ne
        rw [hS'card_active i hact] at this
        exact this
      have hle := hboundAll i.val hact
      have hnotlt : ¬ prog i.val < (jobs.getD i.val defaultJob).processingTime := fun hlt ↦
        hi_not_unfin ((hunfin_keys i.val).mpr ⟨hact, hposp, hlt⟩)
      have hcomp : i.val ∈ completed :=
        List.mem_filter.mpr ⟨hact, decide_eq_true (by omega)⟩
      rcases hcomp_closed i.val hcomp with hnotlt' | hltc'
      · exact absurd (decide_eq_true ht_lt_dead) hnotlt'
      · exact hltc'
    · have hinotC : i.val ∉ carriedKeys := fun hc ↦ hact <|
        List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, by simp [hc]⟩
      have hinotX : i.val ∉ X := fun hx ↦ hact <|
        List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, by simp [hx]⟩
      have hi_ne_S : (S.slots i).Nonempty := by simpa [S', hinotX] using hi_ne
      have hs_drop_k : s ∈ slots.drop k := by
        rw [List.drop_eq_getElem_cons hk]
        exact List.mem_cons_of_mem _ hs_drop
      exact lt_of_lt_of_le (hSclosed i hi_ne_S hinotC ⟨s, hs_drop_k, hs_win⟩) hcut_le_c'
  · -- Value exactness: `S'.completed = S.completed ∪ completed` (disjoint).
    have hcomp_nd : completed.Nodup := (List.nodup_range.filter _).filter _
    let Cfin : Finset (Fin n) := Finset.univ.filter fun i ↦ i.val ∈ completed
    have hC_disj : Disjoint (S.completed jobs) Cfin := by
      rw [Finset.disjoint_left]
      intro i hiS hiC
      have hiC' : i.val ∈ completed := (Finset.mem_filter.mp hiC).2
      have hact : i.val ∈ active := (List.mem_filter.mp hiC').1
      have hdoneS : (jobs[i]).processingTime ≤ (S.slots i).card :=
        Schedule.mem_completed.mp hiS
      have hppos : 0 < (jobs[i]).processingTime := hpos _ (List.getElem_mem i.isLt)
      by_cases hc : i.val ∈ carriedKeys
      · obtain ⟨r, hr_mem⟩ : ∃ r, (i.val, r) ∈ st.carried := by
          obtain ⟨⟨a, r⟩, hmem', heq⟩ := List.mem_map.mp hc
          dsimp only at heq; subst heq; exact ⟨r, hmem'⟩
        have hr_lt := (hcbnd _ hr_mem).2.2
        have hget : jobs.getD i.val defaultJob = jobs[i] := by
          simp [List.getD_eq_getElem?_getD, i.isLt]
        rw [hget] at hr_lt
        have hcard := (hSprog i).1 hc
        rw [lookupCarried_eq_of_mem hsort hr_mem] at hcard
        omega
      · have hiX : i.val ∈ X := by
          simp only [active, List.mem_filter, Bool.or_eq_true, List.contains_eq_mem,
            decide_eq_true_eq] at hact
          exact hact.2.resolve_left hc
        have := hX_not_done i hiX hc
        omega
    have hS'_comp : S'.completed jobs = S.completed jobs ∪ Cfin := by
      ext i
      simp only [Finset.mem_union, Cfin, Finset.mem_filter, Finset.mem_univ, true_and,
        Schedule.mem_completed]
      constructor
      · intro hge
        by_cases hact : i.val ∈ active
        · right
          have hle := hboundAll i.val hact
          have hget : jobs.getD i.val defaultJob = jobs[i] := by
            simp [List.getD_eq_getElem?_getD, i.isLt]
          rw [hS'card_active i hact] at hge
          rw [hget] at hle
          have hge' : (jobs[i]).processingTime ≤ prog i.val := by
            simpa only [Fin.getElem_fin] using hge
          exact List.mem_filter.mpr ⟨hact, decide_eq_true (by rw [hget]; omega)⟩
        · left
          have hinotX : i.val ∉ X := fun hx ↦ hact <|
            List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, by simp [hx]⟩
          rw [hS'card i] at hge; simpa [hinotX] using hge
      · rintro (hSge | hiC)
        · rw [hS'card i]; omega
        · have hact : i.val ∈ active := (List.mem_filter.mp hiC).1
          have heq : prog i.val = (jobs.getD i.val defaultJob).processingTime :=
            of_decide_eq_true (List.mem_filter.mp hiC).2
          have hget : jobs.getD i.val defaultJob = jobs[i] := by
            simp [List.getD_eq_getElem?_getD, i.isLt]
          rw [hS'card_active i hact, heq, hget]
    have hC_sum : ∑ i ∈ Cfin, (jobs[i]).weight =
        (completed.map fun j ↦ (jobs.getD j defaultJob).weight).sum := by
      have hcomp_lt : ∀ j ∈ completed, j < n := fun j hj ↦
        List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hj).1).1
      have hC_bij : ∑ i ∈ Cfin, (jobs[i]).weight =
          ∑ j ∈ completed.toFinset, (jobs.getD j defaultJob).weight := by
        refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
        · intro i hi; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
        · intro a _ b _ h; exact Fin.ext h
        · intro j hj
          have hj' := List.mem_toFinset.mp hj
          exact ⟨⟨j, hcomp_lt j hj'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
        · intro i _
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
          rfl
      rw [hC_bij, List.sum_toFinset _ hcomp_nd]
    rw [hSval, Schedule.throughput_eq_sum, Schedule.throughput_eq_sum, hS'_comp,
      Finset.sum_union hC_disj, hC_sum]

/-- Every entry in `properDPTablePrefix` realizes a valid prefix schedule. -/
private lemma properDPTablePrefix_sound {jobs : List Job} {K m : ℕ} {slots : List ℤ}
    (hpos : ∀ j ∈ jobs, 0 < j.processingTime) (hslots : slots.Pairwise (· < ·)) :
    ∀ k ≤ slots.length, ∀ entry ∈ properDPTablePrefix jobs K m slots k,
      RealizesPrefix jobs K m slots k entry.1 entry.2 := by
  intro k hk
  induction k with
  | zero =>
    intro entry hmem
    rw [properDPTablePrefix_zero, List.mem_singleton] at hmem
    subst hmem
    refine ⟨List.Pairwise.nil, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by simp,
      ⟨fun _ ↦ ∅⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs; obtain ⟨i, hi⟩ := mem_activeSlots_iff.mp hs; simp at hi
    · intro _ _ h; simp at h
    · intro s; simp [empty_slotJobs]
    · simp [empty_activeSlots]
    · intro i; exact ⟨by simp, fun _ ↦ Or.inl (by simp)⟩
    · intro i h; simp at h
    · rw [Schedule.throughput_eq_sum]
      have hemp : (⟨fun _ ↦ ∅⟩ : Schedule jobs.length).completed jobs = ∅ := by
        ext i; simp only [Schedule.mem_completed, Finset.card_empty, Finset.notMem_empty, iff_false]
        have := hpos _ (List.getElem_mem i.isLt); simp only [Fin.getElem_fin] at this ⊢; omega
      simp [hemp]
  | succ k ih =>
    intro entry hmem
    rw [properDPTablePrefix_succ _ _ _ _ (by omega), properDPStep_eq] at hmem
    have hraw := mergeMaxTable_subset hmem
    obtain ⟨prev, hprev_mem, hflat⟩ := List.mem_flatMap.mp hraw
    obtain ⟨X, hX_mem, htrans⟩ := List.mem_flatMap.mp hflat
    obtain ⟨hXsub, hXlen⟩ := (mem_sublistsUpTo_iff m _ X).mp hX_mem
    exact realizesPrefix_step hpos hslots (by omega) (ih (by omega) prev hprev_mem)
      hXsub hXlen htrans

/-- State-validity invariant for every reachable entry of `properDPTablePrefix` (used in
`ProperXP.lean` for the `(nK)^{O(m)}` state-space bound). -/
theorem properDPTablePrefix_valid {jobs : List Job} {K m : ℕ} {slots : List ℤ}
    (hpos : ∀ j ∈ jobs, 0 < j.processingTime) (hslots : slots.Pairwise (· < ·))
    {k : ℕ} (hk : k ≤ slots.length) {entry : ProperDPState × ℕ}
    (hmem : entry ∈ properDPTablePrefix jobs K m slots k) :
    entry.1.carried.Pairwise (fun a b ↦ a.1 < b.1) ∧
    entry.1.carried.length ≤ 2 * m - 1 ∧
    entry.1.cut ≤ jobs.length ∧
    entry.1.usedBudget ≤ K ∧
    ∀ p ∈ entry.1.carried, p.1 < jobs.length ∧ 0 < p.2 ∧ p.2 ≤ K := by
  rcases properDPTablePrefix_sound hpos hslots k hk entry hmem with
    ⟨hsort, hclen, hcut, hbud, hcbnd, S, _, _, _, hSbud, hSprog, _, _⟩
  refine ⟨hsort, hclen, hcut, hbud, fun p hp ↦ ?_⟩
  obtain ⟨hp1, hp2pos, _⟩ := hcbnd p hp
  refine ⟨hp1, hp2pos, ?_⟩
  have hkey : p.1 ∈ entry.1.carried.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
  have hcard := (hSprog ⟨p.1, hp1⟩).1 hkey
  rw [lookupCarried_eq_of_mem hsort hp] at hcard
  have hsub : S.slots ⟨p.1, hp1⟩ ⊆ S.activeSlots := fun s hs ↦
    mem_activeSlots_iff.mpr ⟨⟨p.1, hp1⟩, hs⟩
  have hle := ((Finset.card_le_card hsub).trans hSbud).trans hbud
  omega

/-- **Theorem 3 (Soundness, `main.tex:582–588`)**: The Section 3 dynamic program never exceeds the
optimal weighted throughput. -/
theorem properDP_le_optThroughput {jobs : List Job} (hpos : ∀ j ∈ jobs, 0 < j.processingTime)
    (K m : ℕ) :
    properDP jobs K m ≤ optThroughput jobs K m := by
  by_cases htriv : min m jobs.length = 0 ∨ K = 0
  · rw [properDP_eq_zero_of_zero jobs K m htriv]; exact Nat.zero_le _
  · push Not at htriv
    have hmpos : 0 < min m jobs.length := Nat.pos_of_ne_zero htriv.1
    have hKpos : 0 < K := Nat.pos_of_ne_zero htriv.2
    rw [properDP_eq_of_pos jobs K m hmpos hKpos]
    dsimp only
    set m' := min m jobs.length
    set jobs' := sortProperJobs jobs
    set slots := sortedCanonicalSlots jobs' K
    have hperm : jobs'.Perm jobs := by
      dsimp only [jobs']; rw [sortProperJobs_eq]; exact insertSort_perm properLe jobs
    have hpos' : ∀ j ∈ jobs', 0 < j.processingTime := fun j hj ↦ hpos j (hperm.subset hj)
    have hslots := (sortedCanonicalSlots_spec jobs' K).1
    rw [← optThroughput_min_length jobs K m, ← optThroughput_perm hperm K m']
    refine foldl_max_snd_le _ 0 _ (Nat.zero_le _) fun entry hentry ↦ ?_
    simp only [List.mem_filter, List.isEmpty_iff] at hentry
    rw [properDPTable_eq_prefix] at hentry
    have hreal := properDPTablePrefix_sound hpos' hslots slots.length le_rfl entry hentry.1
    rcases hreal with ⟨_, _, _, hbud, _, S, _, hSwin, hScap, hSbud, _, _, hSval⟩
    have hSfeas : S.IsFeasible jobs' K m' := ⟨hSwin, hScap, hSbud.trans hbud⟩
    rw [hSval]
    exact Schedule.throughput_le_optThroughput hSfeas

/-! ### Completeness (`optThroughput_le_properDP`) and Exactness -/

/-- **Theorem 3 (Completeness, `main.tex:590–597`)**: On every proper interval family with
nonempty windows and positive processing times, the Section 3 DP achieves at least the optimal
weighted throughput. -/
theorem optThroughput_le_properDP {jobs : List Job}
    (hnonempty : ∀ j ∈ jobs, j.release ≤ j.deadline)
    (hpos : ∀ j ∈ jobs, 0 < j.processingTime)
    (hproper : IsProperFamily jobs) (K m : ℕ) :
    optThroughput jobs K m ≤ properDP jobs K m := by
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
          ext t
          simp only [Finset.notMem_empty, iff_false]
          intro hti
          have h1 : 1 ≤ (S.slotJobs t).card :=
            Finset.one_le_card.mpr ⟨i, Schedule.mem_slotJobs.mpr hti⟩
          have h2 := hSfeas.card_slotJobs_le t
          omega
        simpa [hzero] using hppos
      · have hact0 : S.activeSlots = ∅ :=
          Finset.card_eq_zero.mp (by have := hSfeas.card_activeSlots_le; omega)
        have hzero : S.slots i = ∅ := by
          ext t
          simp only [Finset.notMem_empty, iff_false]
          intro hti
          have := mem_activeSlots_iff.mpr ⟨i, hti⟩
          rw [hact0] at this; simp at this
        simpa [hzero] using hppos
    simp [hemp]
  · push Not at htriv
    have hm'pos : 0 < m' := Nat.pos_of_ne_zero htriv.1
    have hKpos : 0 < K := Nat.pos_of_ne_zero htriv.2
    set jobs' := sortProperJobs jobs
    set slots := sortedCanonicalSlots jobs' K
    obtain ⟨hperm, hpropOrder⟩ := sortProperJobs_spec hnonempty hproper
    have hpos' : ∀ j ∈ jobs', 0 < j.processingTime := fun j hj ↦ hpos j (hperm.subset hj)
    obtain ⟨hslots_sort₀, hslots_fin⟩ := sortedCanonicalSlots_spec jobs' K
    have hslots_sort : slots.Pairwise (· < ·) := hslots_sort₀
    -- Obtain an optimal, canonical, normalized schedule supported on `slots.toFinset`.
    obtain ⟨S₀, hS₀feas, hS₀opt⟩ := exists_optimal_schedule jobs' K m'
    obtain ⟨S₁, hS₁feas, hS₁sub, _, hS₁thr⟩ :=
      exists_schedule_subset_canonicalSlots jobs' K m' hS₀feas
    obtain ⟨S₂, hS₂feas, hS₂norm, hS₂sub, _, hS₂thr⟩ :=
      Schedule.exists_normalized_of_isFeasible hS₁feas
    obtain ⟨S, hSfeas, hScan, hSact_eq, hScard_eq, _, hSthr⟩ :=
      exists_canonical_schedule_eq hpropOrder hS₂feas
    have hSact_sub : S.activeSlots ⊆ slots.toFinset := by
      rw [hSact_eq, hslots_fin]; exact hS₂sub.trans hS₁sub
    have hSnorm_cases : ∀ i : Fin jobs'.length,
        (S.slots i).card = 0 ∨ (S.slots i).card = (jobs'[i]).processingTime := by
      intro i
      rw [hScard_eq i]
      exact isNormalized_cases hS₂norm i
    have hSopt : S.throughput jobs' = optThroughput jobs K m := by
      rw [hSthr, hS₂thr, hS₁thr, hS₀opt, optThroughput_perm hperm K m',
        optThroughput_min_length jobs K m]
    -- Define the canonical state trajectory `stOf k` and prefix schedule `Spref k`.
    let n := jobs'.length
    let Spref : ℕ → Schedule n := fun k ↦ ⟨fun i ↦ S.slots i ∩ (slots.take k).toFinset⟩
    let bdry : ℕ → ℤ := fun k ↦
      if 0 < k then slots.getD (k - 1) 0 else (slots.headD 0) - 1
    let stOf : ℕ → ProperDPState := fun k ↦
      let carried := ((List.range n).filter fun j ↦
        decide (∃ hj : j < n, 0 < ((Spref k).slots ⟨j, hj⟩).card ∧
          ((Spref k).slots ⟨j, hj⟩).card < (jobs'[j]).processingTime)).map
        fun j ↦ (j, if hj : j < n then ((Spref k).slots ⟨j, hj⟩).card else 0)
      let c := if k = 0 then 0 else canonicalCut jobs' S (bdry k)
      let b := (Spref k).activeSlots.card
      ⟨carried, c, b⟩
    -- Key equivalence: for `k ≤ slots.length`, `t ∈ slots.take k ↔ t ≤ bdry k`.
    have htake_iff : ∀ k ≤ slots.length, ∀ t ∈ slots.toFinset,
        t ∈ (slots.take k).toFinset ↔ t ≤ bdry k := by
      intro k hk t ht
      rw [List.mem_toFinset] at ht ⊢
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ht
      by_cases hk0 : k = 0
      · subst hk0
        have hhead : slots.headD 0 = slots[0]'(by omega) := by
          rw [List.headD_eq_head?, List.head?_eq_getElem?]
          simp [show 0 < slots.length by omega]
        have hle0 : slots[0]'(by omega) ≤ slots[idx] := by
          rcases eq_or_lt_of_le (Nat.zero_le idx) with h0 | hpos0
          · cases h0; exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hslots_sort 0 idx (by omega) hidx hpos0).le
        simp only [List.take_zero, List.not_mem_nil, false_iff, bdry, lt_self_iff_false,
          ↓reduceIte, hhead]
        omega
      · have hkpos : 0 < k := by omega
        have hbdry : bdry k = slots[k - 1]'(by omega) := by
          simp [bdry, hkpos, List.getD_eq_getElem?_getD, show k - 1 < slots.length by omega]
        rw [hbdry]
        constructor
        · intro hmem
          obtain ⟨r, hr, hrt⟩ := List.mem_iff_getElem.mp hmem
          simp only [List.length_take, List.getElem_take] at hr hrt
          have hidx_eq : idx = r := by
            have hnd : slots.Nodup := hslots_sort.imp ne_of_lt
            exact (List.Nodup.getElem_inj_iff hnd).mp hrt.symm
          subst hidx_eq
          rcases eq_or_lt_of_le (show idx ≤ k - 1 by omega) with rfl | hlt
          · exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hslots_sort idx (k - 1)
              (by omega) (by omega) hlt).le
        · intro hle
          have hidx_lt : idx < k := by
            by_contra hge
            have hlt : k - 1 < idx := by omega
            have := List.pairwise_iff_getElem.mp hslots_sort (k - 1) idx (by omega) hidx hlt
            omega
          have : slots[idx] = (slots.take k)[idx]'(by simp; omega) := by simp
          rw [this]; exact List.getElem_mem _
    -- Inductive completeness along the canonical slot horizon.
    have hind : ∀ k ≤ slots.length,
        ∃ v, (stOf k, v) ∈ properDPTablePrefix jobs' K m' slots k ∧
          (Spref k).throughput jobs' ≤ v := by
      intro k hk
      induction k with
      | zero =>
        have hst0 : stOf 0 = ⟨[], 0, 0⟩ := by
          ext <;> simp [stOf, Spref, empty_activeSlots]
        have hthr0 : (Spref 0).throughput jobs' = 0 := by
          rw [Schedule.throughput_eq_sum]
          have hemp : (Spref 0).completed jobs' = ∅ := by
            ext i; simp only [Schedule.mem_completed, Spref, List.take_zero, List.toFinset_nil,
              Finset.inter_empty, Finset.card_empty, Finset.notMem_empty, iff_false]
            have := hpos' _ (List.getElem_mem i.isLt); simp only [Fin.getElem_fin] at this ⊢; omega
          simp [hemp]
        refine ⟨0, ?_, by omega⟩
        rw [properDPTablePrefix_zero, hst0]
        exact List.mem_singleton.mpr rfl
      | succ k ih =>
        obtain ⟨v, hv_mem, hv_ge⟩ := ih (by omega)
        set t := slots[k]'(by omega)
        let X : List ℕ := (List.range n).filter fun j ↦
          decide (∃ hj : j < n, t ∈ S.slots ⟨j, hj⟩)
        have hX_mem_iff : ∀ i : Fin n, i.val ∈ X ↔ t ∈ S.slots i := by
          intro i
          simp only [X, List.mem_filter, List.mem_range, i.isLt, true_and, decide_eq_true_eq]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨trivial, h⟩⟩
        have hX_sub : X <+ eligibleAtSlot jobs' K t := by
          rw [eligibleAtSlot_eq]
          refine sublist_filter_of_imp fun j hj hpred ↦ ?_
          have hjlt : j < n := List.mem_range.mp hj
          obtain ⟨_, htS⟩ := of_decide_eq_true hpred
          have hwin := hSfeas.in_window ⟨j, hjlt⟩ htS
          have hppos := hpos' _ (List.getElem_mem hjlt)
          have hpK : (jobs'[j]).processingTime ≤ K := by
            have hne : (S.slots ⟨j, hjlt⟩).Nonempty := ⟨t, htS⟩
            rcases hSnorm_cases ⟨j, hjlt⟩ with h0 | hdone
            · exact absurd (Finset.card_pos.mpr hne) (by omega)
            · have hsubA : S.slots ⟨j, hjlt⟩ ⊆ S.activeSlots := fun s hs ↦
                mem_activeSlots_iff.mpr ⟨⟨j, hjlt⟩, hs⟩
              exact hdone ▸ (Finset.card_le_card hsubA).trans hSfeas.card_activeSlots_le
          simp only [Bool.and_eq_true, inWindowBool_eq_true_iff, decide_eq_true_eq,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
          exact ⟨⟨hwin, hppos⟩, hpK⟩
        have hX_len : X.length ≤ m' := by
          have hnd : X.Nodup := List.nodup_range.filter _
          rw [← List.toFinset_card_of_nodup hnd]
          have hbij : X.toFinset = (S.slotJobs t).image Fin.val := by
            ext j
            simp only [List.mem_toFinset, Finset.mem_image, Schedule.mem_slotJobs]
            constructor
            · intro hj
              have hjlt : j < n := List.mem_range.mp (List.mem_filter.mp hj).1
              exact ⟨⟨j, hjlt⟩, (hX_mem_iff ⟨j, hjlt⟩).mp hj, rfl⟩
            · rintro ⟨i, hi, rfl⟩
              exact (hX_mem_iff i).mpr hi
          rw [hbij, Finset.card_image_of_injective _ Fin.val_injective]
          exact hSfeas.card_slotJobs_le t
        have htake_succ : (slots.take (k + 1)).toFinset = insert t (slots.take k).toFinset := by
          ext s
          simp only [List.mem_toFinset, Finset.mem_insert,
            List.take_succ_eq_append_getElem (show k < slots.length by omega),
            List.mem_append, List.mem_singleton, t]
          tauto
        have ht_not_pref : t ∉ (slots.take k).toFinset := by
          intro hmem
          rw [List.mem_toFinset] at hmem
          obtain ⟨r, hr, hrt⟩ := List.mem_iff_getElem.mp hmem
          simp only [List.length_take, List.getElem_take] at hr hrt
          have := List.pairwise_iff_getElem.mp hslots_sort r k (by omega) (by omega) (by omega)
          rw [hrt] at this; exact lt_irrefl t this
        have hSpref_succ : ∀ i : Fin n,
            ((Spref (k + 1)).slots i).card =
              ((Spref k).slots i).card + if i.val ∈ X then 1 else 0 := by
          intro i
          simp only [Spref, htake_succ, hX_mem_iff i]
          by_cases hti : t ∈ S.slots i
          · have hnot : t ∉ S.slots i ∩ (slots.take k).toFinset :=
              fun h ↦ ht_not_pref (Finset.mem_inter.mp h).2
            have heq : S.slots i ∩ insert t (slots.take k).toFinset =
                insert t (S.slots i ∩ (slots.take k).toFinset) := by
              ext s; simp only [Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨hs, rfl | h⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hs, h⟩
              · rintro (rfl | ⟨hs, h⟩)
                · exact ⟨hti, Or.inl rfl⟩
                · exact ⟨hs, Or.inr h⟩
            rw [heq, Finset.card_insert_of_notMem hnot]; simp [hti]
          · have heq : S.slots i ∩ insert t (slots.take k).toFinset =
                S.slots i ∩ (slots.take k).toFinset := by
              ext s; simp only [Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨hs, rfl | h⟩
                · exact absurd hs hti
                · exact ⟨hs, h⟩
              · rintro ⟨hs, h⟩; exact ⟨hs, Or.inr h⟩
            rw [heq]; simp [hti]
        -- Show `(stOf (k + 1), v + gain) ∈ properStepOne ... (stOf k) v X`.
        have htrans : (stOf (k + 1),
            v + ((Spref (k + 1)).throughput jobs' - (Spref k).throughput jobs')) ∈
            properStepOne jobs' K m' (decide (0 < k)) (slots.getD (k - 1) 0) t (stOf k) v X := by
          have hst_sort : (stOf k).carried.Pairwise fun a b ↦ a.1 < b.1 := by
            dsimp only [stOf]
            rw [List.pairwise_map]
            exact List.pairwise_lt_range.filter _
          have hcarried_mem : ∀ i : Fin n,
              i.val ∈ (stOf k).carried.map Prod.fst ↔
                0 < ((Spref k).slots i).card ∧
                ((Spref k).slots i).card < (jobs'[i]).processingTime := by
            intro i
            simp only [stOf, List.map_map, List.mem_map, List.mem_filter, List.mem_range,
              decide_eq_true_eq, Function.comp_def]
            constructor
            · rintro ⟨j, ⟨_, _, h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨i.val, ⟨i.isLt, i.isLt, h1, h2⟩, rfl⟩
          have hlookup : ∀ i : Fin n,
              lookupCarried (stOf k).carried i.val =
                if 0 < ((Spref k).slots i).card ∧
                    ((Spref k).slots i).card < (jobs'[i]).processingTime
                then ((Spref k).slots i).card else 0 := by
            intro i
            split_ifs with h
            · refine lookupCarried_eq_of_mem hst_sort ?_
              dsimp only [stOf]
              refine List.mem_map.mpr ⟨i.val, ?_, by simp [i.isLt]⟩
              exact List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt,
                decide_eq_true ⟨i.isLt, h.1, h.2⟩⟩
            · exact lookupCarried_eq_zero_of_not_mem (fun hm ↦ h ((hcarried_mem i).mp hm))
          have hbud_eq : (stOf (k + 1)).usedBudget =
              if X.isEmpty then (stOf k).usedBudget else (stOf k).usedBudget + 1 := by
            dsimp only [stOf]
            have hact_succ : (Spref (k + 1)).activeSlots =
                if X.isEmpty then (Spref k).activeSlots else insert t (Spref k).activeSlots := by
              ext s
              split_ifs with hXe
              · simp only [mem_activeSlots_iff, Spref, htake_succ, Finset.mem_inter,
                  Finset.mem_insert]
                constructor
                · rintro ⟨i, hiS, rfl | htk⟩
                  · have hiX : i.val ∈ X := (hX_mem_iff i).mpr hiS
                    have hnil : X = [] := List.isEmpty_iff.mp hXe
                    rw [hnil] at hiX; simp at hiX
                  · exact ⟨i, hiS, htk⟩
                · rintro ⟨i, hiS, htk⟩; exact ⟨i, hiS, Or.inr htk⟩
              · simp only [Finset.mem_insert, mem_activeSlots_iff, Spref, htake_succ,
                  Finset.mem_inter]
                constructor
                · rintro ⟨i, hiS, rfl | htk⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨i, hiS, htk⟩
                · rintro (rfl | ⟨i, hiS, htk⟩)
                  · have hne : X ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hXe)
                    obtain ⟨j, hjX⟩ := List.exists_mem_of_ne_nil X hne
                    have hjlt : j < n := List.mem_range.mp (List.mem_filter.mp hjX).1
                    exact ⟨⟨j, hjlt⟩, (hX_mem_iff ⟨j, hjlt⟩).mp hjX, Or.inl rfl⟩
                  · exact ⟨i, hiS, Or.inr htk⟩
            rw [hact_succ]
            split_ifs with hXe
            · rfl
            · have ht_not_act : t ∉ (Spref k).activeSlots := fun h ↦ by
                obtain ⟨i, hi⟩ := mem_activeSlots_iff.mp h
                exact ht_not_pref (Finset.mem_inter.mp hi).2
              exact Finset.card_insert_of_notMem ht_not_act
          have hbud_le : (stOf (k + 1)).usedBudget ≤ K := by
            have hsub : (Spref (k + 1)).activeSlots ⊆ S.activeSlots := by
              intro s hs
              obtain ⟨i, hi⟩ := mem_activeSlots_iff.mp hs
              exact mem_activeSlots_iff.mpr ⟨i, (Finset.mem_inter.mp hi).1⟩
            exact (Finset.card_le_card hsub).trans hSfeas.card_activeSlots_le
          have hclosedOk : (X.all fun j ↦
              ((stOf k).carried.map Prod.fst).contains j || !decide (0 < k) ||
              !(decide ((jobs'.getD j defaultJob).release ≤ slots.getD (k - 1) 0) &&
                decide (slots.getD (k - 1) 0 < (jobs'.getD j defaultJob).deadline)) ||
              decide ((stOf k).cut ≤ j)) = true := by
            rw [List.all_eq_true]
            intro j hjX
            have hjlt : j < n := List.mem_range.mp (List.mem_filter.mp hjX).1
            set i : Fin n := ⟨j, hjlt⟩
            have htSi : t ∈ S.slots i := (hX_mem_iff i).mp hjX
            by_cases hc : j ∈ (stOf k).carried.map Prod.fst
            · simp [hc]
            · by_cases hk0 : k = 0
              · simp [hk0]
              · have hkpos : 0 < k := by omega
                have hcut_eq : (stOf k).cut = canonicalCut jobs' S (bdry k) := by
                  simp [stOf, hk0]
                have hicomp : i ∈ S.completed jobs' := by
                  rw [Schedule.mem_completed]
                  rcases hSnorm_cases i with h0 | hdone
                  · exact absurd (Finset.card_pos.mpr ⟨t, htSi⟩) (by omega)
                  · exact hdone.ge
                have hall_gt : ∀ s ∈ S.slots i, bdry k < s := by
                  intro s hs
                  by_contra hle
                  push Not at hle
                  have hs_slots : s ∈ slots.toFinset :=
                    hSact_sub (mem_activeSlots_iff.mpr ⟨i, hs⟩)
                  have hs_pref : s ∈ (slots.take k).toFinset :=
                    (htake_iff k (by omega) s hs_slots).mpr hle
                  have hpos_pref : 0 < ((Spref k).slots i).card :=
                    Finset.card_pos.mpr ⟨s, Finset.mem_inter.mpr ⟨hs, hs_pref⟩⟩
                  have hlt_pref : ((Spref k).slots i).card < (jobs'[i]).processingTime := by
                    have hsub : (Spref k).slots i ⊂ S.slots i := by
                      rw [Finset.ssubset_iff_subset_ne]
                      refine ⟨Finset.inter_subset_left, fun hEq ↦ ?_⟩
                      have : t ∈ (Spref k).slots i := hEq ▸ htSi
                      exact ht_not_pref (Finset.mem_inter.mp this).2
                    have hdone : (S.slots i).card = (jobs'[i]).processingTime := by
                      rcases hSnorm_cases i with h0 | hdone
                      · exact absurd (Finset.card_pos.mpr ⟨t, htSi⟩) (by omega)
                      · exact hdone
                    rw [← hdone]
                    exact Finset.card_lt_card hsub
                  exact hc ((hcarried_mem i).mpr ⟨hpos_pref, hlt_pref⟩)
                have hcut_le : (stOf k).cut ≤ j := by
                  rw [hcut_eq]
                  exact canonicalCut_le_of_gt hpos' hScan hicomp hall_gt
                simp [hcut_le]
          set carriedKeys := (stOf k).carried.map Prod.fst
          set active := (List.range n).filter fun j ↦ carriedKeys.contains j || X.contains j
          let prog : ℕ → ℕ :=
            fun j ↦ lookupCarried (stOf k).carried j + if X.contains j then 1 else 0
          have hprog_eq : ∀ i : Fin n, i.val ∈ active →
              prog i.val = ((Spref (k + 1)).slots i).card := by
            intro i hiact
            rw [hSpref_succ i]
            dsimp only [prog]
            rw [hlookup i]
            have hXeq :
                (if X.contains i.val = true then 1 else 0) = (if i.val ∈ X then 1 else 0) := by
              by_cases h : i.val ∈ X <;> simp [h]
            rw [hXeq]
            by_cases hsp :
                0 < ((Spref k).slots i).card ∧ ((Spref k).slots i).card < (jobs'[i]).processingTime
            · simp only [hsp, and_self, ↓reduceIte]
            · simp only [hsp, ↓reduceIte]
              have hiX : i.val ∈ X := by
                simp only [active, List.mem_filter, Bool.or_eq_true, List.contains_eq_mem,
                  decide_eq_true_eq] at hiact
                exact hiact.2.resolve_left (fun hc ↦ hsp ((hcarried_mem i).mp hc))
              have htSi : t ∈ S.slots i := (hX_mem_iff i).mp hiX
              have hlt : ((Spref k).slots i).card < (jobs'[i]).processingTime := by
                have hsub : (Spref k).slots i ⊂ S.slots i := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨Finset.inter_subset_left, fun hEq ↦ ?_⟩
                  have : t ∈ (Spref k).slots i := hEq ▸ htSi
                  exact ht_not_pref (Finset.mem_inter.mp this).2
                have hdone : (S.slots i).card = (jobs'[i]).processingTime := by
                  rcases hSnorm_cases i with h0 | hdone
                  · exact absurd (Finset.card_pos.mpr ⟨t, htSi⟩) (by omega)
                  · exact hdone
                rw [← hdone]
                exact Finset.card_lt_card hsub
              have hzero : ((Spref k).slots i).card = 0 := by omega
              rw [hzero]
          have hboundOk :
              (active.all fun j ↦ decide (prog j ≤ (jobs'.getD j defaultJob).processingTime)) =
                true := by
            rw [List.all_eq_true]
            intro j hj
            have hjlt : j < n := List.mem_range.mp (List.mem_filter.mp hj).1
            rw [decide_eq_true_eq, hprog_eq ⟨j, hjlt⟩ hj]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
            have hleS : ((Spref (k + 1)).slots ⟨j, hjlt⟩).card ≤ (S.slots ⟨j, hjlt⟩).card :=
              Finset.card_le_card Finset.inter_subset_left
            rcases hSnorm_cases ⟨j, hjlt⟩ with h0 | hdone
            · omega
            · simp only [Fin.getElem_fin] at hdone; omega
          set unfinished := (active.filter fun j ↦
            decide (0 < prog j) && decide (prog j < (jobs'.getD j defaultJob).processingTime)).map
            fun j ↦ (j, prog j)
          have hunfin_eq : unfinished = (stOf (k + 1)).carried := by
            dsimp only [unfinished, stOf]
            have hfilt_eq :
                (active.filter fun j ↦
                  decide (0 < prog j) &&
                    decide (prog j < (jobs'.getD j defaultJob).processingTime)) =
                ((List.range n).filter fun j ↦
                  decide (∃ hj : j < n, 0 < ((Spref (k + 1)).slots ⟨j, hj⟩).card ∧
                    ((Spref (k + 1)).slots ⟨j, hj⟩).card < (jobs'[j]).processingTime)) := by
              rw [List.filter_filter]
              refine List.filter_congr fun j hj ↦ ?_
              have hjlt : j < n := List.mem_range.mp hj
              set i : Fin n := ⟨j, hjlt⟩
              rw [Bool.eq_iff_iff]
              simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
              constructor
              · rintro ⟨⟨h1, h2⟩, hor⟩
                have hiact : j ∈ active := List.mem_filter.mpr ⟨hj, by simp [hor]⟩
                rw [hprog_eq i hiact] at h1 h2
                exact ⟨hjlt, h1, h2⟩
              · rintro ⟨_, h1, h2⟩
                have hor : j ∈ carriedKeys ∨ j ∈ X := by
                  by_cases hiX : j ∈ X
                  · exact Or.inr hiX
                  · left
                    have hcard_eq : ((Spref (k + 1)).slots i).card = ((Spref k).slots i).card := by
                      rw [hSpref_succ i]; simp [i, hiX]
                    rw [hcard_eq] at h1 h2
                    exact (hcarried_mem i).mpr ⟨h1, h2⟩
                have hiact : j ∈ active := List.mem_filter.mpr ⟨hj, by simp [hor]⟩
                rw [hprog_eq i hiact]
                exact ⟨⟨h1, h2⟩, hor⟩
            rw [hfilt_eq]
            refine List.map_congr_left fun j hj ↦ ?_
            have hjlt : j < n := List.mem_range.mp (List.mem_filter.mp hj).1
            have hiact : j ∈ active := by
              have h1 := of_decide_eq_true (List.mem_filter.mp hj).2
              rcases h1 with ⟨_, hpos1, hlt1⟩
              by_cases hiX : j ∈ X
              · exact List.mem_filter.mpr ⟨List.mem_range.mpr hjlt, by simp [hiX]⟩
              · have heq : ((Spref (k + 1)).slots ⟨j, hjlt⟩).card =
                    ((Spref k).slots ⟨j, hjlt⟩).card := by
                  rw [hSpref_succ ⟨j, hjlt⟩]; simp [hiX]
                rw [heq] at hpos1 hlt1
                have hc := (hcarried_mem ⟨j, hjlt⟩).mpr ⟨hpos1, hlt1⟩
                exact List.mem_filter.mpr ⟨List.mem_range.mpr hjlt, by simp [hc]⟩
            simp [hjlt, hprog_eq ⟨j, hjlt⟩ hiact]
          have hbdry_succ : bdry (k + 1) = t := by
            simp [bdry, List.getD_eq_getElem?_getD, show k < slots.length by omega, t]
          have hunfin_split : ∀ p ∈ unfinished,
              ∃ hj : p.1 < n, (⟨p.1, hj⟩ : Fin n) ∈ splitJobs S t := by
            intro p hp
            rw [hunfin_eq] at hp
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
            have hjlt : j < n := List.mem_range.mp (List.mem_filter.mp hj).1
            obtain ⟨_, hpos1, hlt1⟩ := of_decide_eq_true (List.mem_filter.mp hj).2
            refine ⟨hjlt, mem_splitJobs.mpr (isSplitAt_iff.mpr ⟨?_, ?_⟩)⟩
            · obtain ⟨τ, hτ⟩ := Finset.card_pos.mp hpos1
              rcases Finset.mem_inter.mp hτ with ⟨hτS, hτpref⟩
              have hτ_le : τ ≤ t := by
                rw [← hbdry_succ]
                exact (htake_iff (k + 1) hk τ
                  (hSact_sub (mem_activeSlots_iff.mpr ⟨⟨j, hjlt⟩, hτS⟩))).mp hτpref
              exact ⟨τ, hτ_le, Schedule.mem_slotJobs.mpr hτS⟩
            · have hdone : (S.slots ⟨j, hjlt⟩).card = (jobs'[j]).processingTime := by
                rcases hSnorm_cases ⟨j, hjlt⟩ with h0 | hdone
                · have hle : ((Spref (k + 1)).slots ⟨j, hjlt⟩).card ≤ (S.slots ⟨j, hjlt⟩).card :=
                    Finset.card_le_card Finset.inter_subset_left
                  omega
                · exact hdone
              have hne_diff : (S.slots ⟨j, hjlt⟩ \ (Spref (k + 1)).slots ⟨j, hjlt⟩).Nonempty := by
                rw [← Finset.card_pos, Finset.card_sdiff_of_subset Finset.inter_subset_left]
                dsimp only [Spref] at hlt1
                omega
              obtain ⟨τ', hτ'⟩ := hne_diff
              rcases Finset.mem_sdiff.mp hτ' with ⟨hτ'S, hτ'not⟩
              have hτ'not_pref : τ' ∉ (slots.take (k + 1)).toFinset := fun hp' ↦
                hτ'not (Finset.mem_inter.mpr ⟨hτ'S, hp'⟩)
              have hτ'_gt : t < τ' := by
                by_contra hle
                push Not at hle
                rw [← hbdry_succ] at hle
                exact hτ'not_pref ((htake_iff (k + 1) hk τ'
                  (hSact_sub (mem_activeSlots_iff.mpr ⟨⟨j, hjlt⟩, hτ'S⟩))).mpr hle)
              exact ⟨τ', hτ'_gt, Schedule.mem_slotJobs.mpr hτ'S⟩
          have hunfin_len : unfinished.length ≤ 2 * m' - 1 := by
            have hnd : (unfinished.map Prod.fst).Nodup := by
              rw [hunfin_eq]
              have hsort' : (stOf (k + 1)).carried.Pairwise fun a b ↦ a.1 < b.1 := by
                dsimp only [stOf]; rw [List.pairwise_map]; exact List.pairwise_lt_range.filter _
              rw [← List.pairwise_map] at hsort'
              exact hsort'.imp ne_of_lt
            rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd]
            have hsub : (unfinished.map Prod.fst).toFinset ⊆ (splitJobs S t).image Fin.val := by
              intro j hj
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
              obtain ⟨hjlt, hsp⟩ := hunfin_split p hp
              exact Finset.mem_image.mpr ⟨⟨p.1, hjlt⟩, hsp, rfl⟩
            calc (unfinished.map Prod.fst).toFinset.card
                ≤ ((splitJobs S t).image Fin.val).card := Finset.card_le_card hsub
              _ = (splitJobs S t).card := Finset.card_image_of_injective _ Fin.val_injective
              _ ≤ 2 * m' - 1 := card_splitJobs_le hScan hSfeas.card_slotJobs_le t
          have hunfin_live : ∀ p ∈ unfinished, t < (jobs'.getD p.1 defaultJob).deadline := by
            intro p hp
            obtain ⟨hjlt, hsp⟩ := hunfin_split p hp
            obtain ⟨_, ⟨τ', htτ', hτ'S⟩⟩ := isSplitAt_iff.mp (mem_splitJobs.mp hsp)
            have hwin := hSfeas.in_window ⟨p.1, hjlt⟩ (Schedule.mem_slotJobs.mp hτ'S)
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
            exact lt_of_lt_of_le htτ' (Job.mem_window.mp hwin).2
          have hcut_mono : (stOf k).cut ≤ (stOf (k + 1)).cut := by
            dsimp only [stOf]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            split_ifs with hk0
            · exact Nat.zero_le _
            · have hkpos : 0 < k := by omega
              have hle_bdry : bdry k ≤ bdry (k + 1) := by
                rw [hbdry_succ]
                simp only [bdry, hkpos, ↓reduceIte, List.getD_eq_getElem?_getD,
                  show k - 1 < slots.length by omega, List.getElem?_eq_getElem, Option.getD_some]
                exact (List.pairwise_iff_getElem.mp hslots_sort (k - 1) k
                  (by omega) (by omega) (by omega)).le
              exact canonicalCut_mono jobs' S hle_bdry
          have hcut_lt_n1 : (stOf (k + 1)).cut < n + 1 :=
            Nat.lt_succ_of_le (by
              simp only [stOf, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
              exact canonicalCut_le jobs' S (bdry (k + 1)))
          set completed := active.filter fun j ↦
            decide (prog j = (jobs'.getD j defaultJob).processingTime)
          have hcomp_cut : ∀ j ∈ completed, j < (stOf (k + 1)).cut := by
            intro j hj
            have hact : j ∈ active := (List.mem_filter.mp hj).1
            have hjlt : j < n := List.mem_range.mp (List.mem_filter.mp hact).1
            have hprog_done :
                ((Spref (k + 1)).slots ⟨j, hjlt⟩).card = (jobs'[j]).processingTime := by
              rw [← hprog_eq ⟨j, hjlt⟩ hact]
              have hdec := of_decide_eq_true (List.mem_filter.mp hj).2
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt,
                Option.getD_some] at hdec
              exact hdec
            have hicomp : ⟨j, hjlt⟩ ∈ S.completed jobs' := by
              rw [Schedule.mem_completed]
              exact hprog_done.symm.trans_le (Finset.card_le_card Finset.inter_subset_left)
            have hS_eq_pref : S.slots ⟨j, hjlt⟩ = (Spref (k + 1)).slots ⟨j, hjlt⟩ := by
              have hS_card : (S.slots ⟨j, hjlt⟩).card = (jobs'[j]).processingTime := by
                rcases hSnorm_cases ⟨j, hjlt⟩ with h0 | hdone
                · have hp := hpos' _ (List.getElem_mem hjlt)
                  have hle := Finset.card_le_card (Finset.inter_subset_left
                    (s₁ := S.slots ⟨j, hjlt⟩) (s₂ := (slots.take (k + 1)).toFinset))
                  dsimp only [Spref] at hprog_done
                  omega
                · simp only [Fin.getElem_fin] at hdone; exact hdone
              have hle_eq : (S.slots ⟨j, hjlt⟩).card ≤ ((Spref (k + 1)).slots ⟨j, hjlt⟩).card := by
                omega
              exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle_eq).symm
            have hall_le : ∀ s ∈ S.slots ⟨j, hjlt⟩, s ≤ bdry (k + 1) := by
              intro s hs
              rw [hS_eq_pref] at hs
              exact (htake_iff (k + 1) hk s (hSact_sub (mem_activeSlots_iff.mpr
                ⟨⟨j, hjlt⟩, (Finset.mem_inter.mp hs).1⟩))).mp (Finset.mem_inter.mp hs).2
            simp only [stOf, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            exact lt_canonicalCut_of_le hicomp hall_le
          have hgain_eq : (completed.map fun j ↦ (jobs'.getD j defaultJob).weight).sum =
              (Spref (k + 1)).throughput jobs' - (Spref k).throughput jobs' := by
            have hcomp_nd : completed.Nodup := (List.nodup_range.filter _).filter _
            let Cfin : Finset (Fin n) := Finset.univ.filter fun i ↦ i.val ∈ completed
            have hC_sum : ∑ i ∈ Cfin, (jobs'[i]).weight =
                (completed.map fun j ↦ (jobs'.getD j defaultJob).weight).sum := by
              have hcomp_lt : ∀ j ∈ completed, j < n := fun j hj ↦
                List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hj).1).1
              have hbij : ∑ i ∈ Cfin, (jobs'[i]).weight =
                  ∑ j ∈ completed.toFinset, (jobs'.getD j defaultJob).weight := by
                refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
                · intro i hi; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
                · intro a _ b _ h; exact Fin.ext h
                · intro j hj
                  have hj' := List.mem_toFinset.mp hj
                  exact ⟨⟨j, hcomp_lt j hj'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
                · intro i _
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
                  rfl
              rw [hbij, List.sum_toFinset _ hcomp_nd]
            have hsub_comp : (Spref k).completed jobs' ⊆ (Spref (k + 1)).completed jobs' := by
              intro i hi
              rw [Schedule.mem_completed] at hi ⊢
              rw [hSpref_succ i]; omega
            have hdiff_eq : (Spref (k + 1)).completed jobs' \ (Spref k).completed jobs' = Cfin := by
              ext i
              simp only [Finset.mem_sdiff, Schedule.mem_completed, Cfin, Finset.mem_filter,
                Finset.mem_univ, true_and, completed, List.mem_filter, decide_eq_true_eq]
              constructor
              · rintro ⟨hge1, hnot0⟩
                push Not at hnot0
                have hcard_le : ((Spref (k + 1)).slots i).card ≤ (jobs'[i]).processingTime := by
                  have h1 : ((Spref (k + 1)).slots i).card ≤ (S.slots i).card :=
                    Finset.card_le_card Finset.inter_subset_left
                  rcases hSnorm_cases i with h0 | hdone <;> omega
                have hiX : i.val ∈ X := by
                  by_contra hinot
                  rw [hSpref_succ i] at hge1; simp [hinot] at hge1
                  simp only [Fin.getElem_fin] at hge1 hnot0; omega
                have hiact : i.val ∈ active :=
                  List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, by simp [hiX]⟩
                refine ⟨hiact, ?_⟩
                rw [hprog_eq i hiact]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt,
                  Option.getD_some]
                simp only [Fin.getElem_fin] at hge1 hcard_le
                omega
              · rintro ⟨hiact, heq⟩
                rw [hprog_eq i hiact] at heq
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt,
                  Option.getD_some] at heq
                refine ⟨by simpa only [Fin.getElem_fin] using heq.ge, ?_⟩
                intro hge0
                by_cases hc : i.val ∈ carriedKeys
                · have := ((hcarried_mem i).mp hc).2
                  simp only [Fin.getElem_fin] at this hge0; omega
                · have hiX : i.val ∈ X := by
                    simp only [active, List.mem_filter, Bool.or_eq_true, List.contains_eq_mem,
                      decide_eq_true_eq] at hiact
                    exact hiact.2.resolve_left hc
                  have htSi : t ∈ S.slots i := (hX_mem_iff i).mp hiX
                  have hsub : (Spref k).slots i ⊂ S.slots i := by
                    rw [Finset.ssubset_iff_subset_ne]
                    refine ⟨Finset.inter_subset_left, fun hEq ↦ ?_⟩
                    have : t ∈ (Spref k).slots i := hEq ▸ htSi
                    exact ht_not_pref (Finset.mem_inter.mp this).2
                  have hdone : (S.slots i).card = (jobs'[i]).processingTime := by
                    rcases hSnorm_cases i with h0 | hdone
                    · exact absurd (Finset.card_pos.mpr ⟨t, htSi⟩) (by omega)
                    · exact hdone
                  have := Finset.card_lt_card hsub
                  simp only [Fin.getElem_fin] at hdone hge0
                  omega
            rw [← hC_sum, Schedule.throughput_eq_sum, Schedule.throughput_eq_sum, ← hdiff_eq]
            have hadd := Finset.sum_sdiff hsub_comp
              (f := fun i : Fin jobs'.length ↦ (jobs'[i]).weight)
            dsimp only [n] at hadd ⊢
            omega
          -- Assemble membership in `properStepOne`.
          rw [properStepOne_eq]
          dsimp only
          have hb'_ok :
              decide ((if X.isEmpty then (stOf k).usedBudget else (stOf k).usedBudget + 1) ≤ K) =
                true :=
            decide_eq_true (hbud_eq ▸ hbud_le)
          have hunfinOk : (decide (unfinished.length ≤ 2 * m' - 1) &&
              unfinished.all fun p ↦ decide (t < (jobs'.getD p.1 defaultJob).deadline)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
            exact ⟨hunfin_len, hunfin_live⟩
          have hcl' : (X.all fun j ↦
              ((stOf k).carried.map Prod.fst).contains j || !decide (0 < k) ||
              !(decide ((jobs'.getD j defaultJob).release ≤ slots.getD (k - 1) 0) &&
                decide (slots.getD (k - 1) 0 < (jobs'.getD j defaultJob).deadline)) ||
              decide ((stOf k).cut ≤ j)) = true := hclosedOk
          have hbd' : (((List.range jobs'.length).filter fun j ↦
              ((stOf k).carried.map Prod.fst).contains j || X.contains j).all fun j ↦
              decide (lookupCarried (stOf k).carried j + (if X.contains j then 1 else 0) ≤
                (jobs'.getD j defaultJob).processingTime)) = true := hboundOk
          have huf' : (decide (((((List.range jobs'.length).filter fun j ↦
              ((stOf k).carried.map Prod.fst).contains j || X.contains j).filter fun j ↦
              decide (0 < lookupCarried (stOf k).carried j + (if X.contains j then 1 else 0)) &&
              decide (lookupCarried (stOf k).carried j + (if X.contains j then 1 else 0) <
                (jobs'.getD j defaultJob).processingTime)).map fun j ↦
              (j, lookupCarried (stOf k).carried j + (if X.contains j then 1 else 0))).length ≤
              2 * m' - 1) &&
              ((((List.range jobs'.length).filter fun j ↦
                ((stOf k).carried.map Prod.fst).contains j || X.contains j).filter fun j ↦
                decide (0 < lookupCarried (stOf k).carried j + (if X.contains j then 1 else 0)) &&
                decide (lookupCarried (stOf k).carried j + (if X.contains j then 1 else 0) <
                  (jobs'.getD j defaultJob).processingTime)).map fun j ↦
                (j, lookupCarried (stOf k).carried j + (if X.contains j then 1 else 0))).all
                fun p ↦ decide (t < (jobs'.getD p.1 defaultJob).deadline)) = true := hunfinOk
          simp only [hb'_ok, hcl', hbd', huf', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine List.mem_map.mpr ⟨(stOf (k + 1)).cut, ?_, ?_⟩
          · refine List.mem_filter.mpr ⟨List.mem_range.mpr hcut_lt_n1, ?_⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
            exact ⟨hcut_mono, fun j hj ↦ Or.inr (hcomp_cut j hj)⟩
          · refine Prod.ext (ProperDPState.ext hunfin_eq rfl hbud_eq.symm) ?_
            rw [hgain_eq]
        -- Lift through `properDPStep` (`mergeMaxTable`).
        rw [properDPTablePrefix_succ _ _ _ _ (by omega), properDPStep_eq]
        have hraw : (stOf (k + 1),
            v + ((Spref (k + 1)).throughput jobs' - (Spref k).throughput jobs')) ∈
            (properDPTablePrefix jobs' K m' slots k).flatMap fun entry ↦
              (sublistsUpTo m' (eligibleAtSlot jobs' K t)).flatMap fun Y ↦
                properStepOne jobs' K m' (decide (0 < k)) (slots.getD (k - 1) 0) t
                  entry.1 entry.2 Y :=
          List.mem_flatMap.mpr ⟨(stOf k, v), hv_mem,
            List.mem_flatMap.mpr ⟨X, (mem_sublistsUpTo_iff m' _ X).mpr ⟨hX_sub, hX_len⟩, htrans⟩⟩
        obtain ⟨v', hv'_mem, hv'_ge⟩ := exists_ge_mem_mergeMaxTable hraw
        have hmono_thr : (Spref k).throughput jobs' ≤ (Spref (k + 1)).throughput jobs' := by
          rw [Schedule.throughput_eq_sum, Schedule.throughput_eq_sum]
          refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
          rw [Schedule.mem_completed] at hi ⊢
          rw [hSpref_succ i]; omega
        exact ⟨v', hv'_mem, by omega⟩
    -- At `k = slots.length`, `Spref T = S` and `(stOf T).carried = []`.
    obtain ⟨vT, hvT_mem, hvT_ge⟩ := hind slots.length le_rfl
    have hSpref_full : Spref slots.length = S := by
      ext i t
      simp only [Spref, List.take_length, Finset.mem_inter]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hSact_sub (mem_activeSlots_iff.mpr ⟨i, h⟩)⟩⟩
    have hcarried_empty : (stOf slots.length).carried = [] := by
      dsimp only [stOf]
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro j hj
      rw [decide_eq_true_eq]
      rintro ⟨hjlt, hpos1, hlt1⟩
      rw [hSpref_full] at hpos1 hlt1
      rcases hSnorm_cases ⟨j, hjlt⟩ with h0 | hdone
      · omega
      · simp only [Fin.getElem_fin] at hdone; omega
    rw [properDP_eq_of_pos jobs K m hm'pos hKpos]
    dsimp only
    have hin_final : (stOf slots.length, vT) ∈
        (properDPTable jobs' K m' slots).filter fun p ↦ p.1.carried.isEmpty := by
      rw [properDPTable_eq_prefix]
      exact List.mem_filter.mpr ⟨hvT_mem, by simp [hcarried_empty]⟩
    have hle_max := (foldl_max_snd_ge _ 0).2 _ hin_final
    rw [← hSopt, ← hSpref_full]
    exact hvT_ge.trans hle_max

/-- **Theorem 3 (Exactness, `main.tex:577–599`)**: On every proper interval family with nonempty
windows and positive processing times, `properDP` computes the exact optimal weighted throughput. -/
theorem properDP_eq_optThroughput {jobs : List Job}
    (hnonempty : ∀ j ∈ jobs, j.release ≤ j.deadline)
    (hpos : ∀ j ∈ jobs, 0 < j.processingTime)
    (hproper : IsProperFamily jobs) (K m : ℕ) :
    properDP jobs K m = optThroughput jobs K m :=
  le_antisymm (properDP_le_optThroughput hpos K m)
    (optThroughput_le_properDP hnonempty hpos hproper K m)

end Papers.arxiv_2608_29418
