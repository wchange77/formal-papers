module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keerthana Gurushankar, Noah G. Singer,
   Bernardo Subercaseaux, "Latency Guarantees for Caching with Delayed Hits", arXiv:2501.16535,
   https://arxiv.org/abs/2501.16535. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16535.Phases

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Marking and LRU Policy Upper Bounds

This module formalizes Section 3.4 (marking schedules, LRU is marking, cache residency after page
arrival, Lemma `lem:plru-ub:phase`, and Lemma `lem:plru-ub`) of Keerthana Gurushankar,
Noah G. Singer, and Bernardo Subercaseaux, *Latency Guarantees for Caching with Delayed Hits*
(`arXiv:2501.16535`).

## Main definitions

* `Papers.arxiv_2501_16535.phaseLatency`: total latency incurred during phase `i`.
* `Papers.arxiv_2501_16535.superphaseLatency`: total latency incurred during superphase `j`.
* `Papers.arxiv_2501_16535.IsMarking`: marking schedule property (`main.tex:466`).
* `Papers.arxiv_2501_16535.arrivalTime`: cache-arrival time `t_2` of a page first requested at
  time `t_1` (`main.tex:480-483`).

## Main results

* `Papers.arxiv_2501_16535.sum_superphaseLatency_eq_totalLatency`: decomposition
  `∑_{j=1}^m L^j = L` (`main.tex:420-423`).
* `Papers.arxiv_2501_16535.isMarking_of_isLRUSchedule` and `isMarking_lruSchedule`: Lemma
  (`main.tex:468-476`), every LRU schedule is marking.
* `Papers.arxiv_2501_16535.mem_cache_of_marking_ge_arrivalTime`: Lemma (`main.tex:478-494`),
  cache residency for `t' ≥ t_2` in any marking schedule.
* `Papers.arxiv_2501_16535.phaseLatency_le_of_marking` and `phaseLatency_le_lru`:
  **Lemma `lem:plru-ub:phase`** (`main.tex:447-451`), phase latency `≤ k Z min(Z, |P^i|)`.
* `Papers.arxiv_2501_16535.superphaseLatency_le_of_marking` and `superphaseLatency_le_lru`:
  **Lemma `lem:plru-ub`** (`main.tex:427-429`), superphase latency `≤ 4 k Z^2`.
-/

public section

namespace Papers.arxiv_2501_16535

/-- Total latency `∑_{t ∈ P^i} ΔL^(t)` incurred in phase `i` under schedule `e`. -/
def phaseLatency (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) (e : EvictionSchedule n T) (i : ℕ) : ℕ :=
  let I := (phases k r).getD i ⟨0, 0⟩
  ∑ t ∈ Finset.Ico I.start I.stop, (exec Z k r e).latency t

/-- Total latency `∑_{i ∈ Q^j} ∑_{t ∈ P^i} ΔL^(t)` incurred in superphase `j` under schedule `e`
(`main.tex:416-419`). -/
def superphaseLatency (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) (e : EvictionSchedule n T)
    (j : ℕ) : ℕ :=
  let Q := (superphasesOf Z k r).getD j ⟨0, 0⟩
  ∑ i ∈ Finset.Ico Q.start Q.stop, phaseLatency Z k r e i

/-- The latency at any time step `t` in phase `i` is bounded above by `phaseLatency Z k r e i`. -/
theorem latency_le_phaseLatency {Z k n T : ℕ} {r : RequestSeq n T} {e : EvictionSchedule n T}
    {i t : ℕ}
    (ht : t ∈ Finset.Ico ((phases k r).getD i ⟨0, 0⟩).start ((phases k r).getD i ⟨0, 0⟩).stop) :
    (exec Z k r e).latency t ≤ phaseLatency Z k r e i :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ht

/-- The latency of any phase `i` in superphase `j` is bounded above by
`superphaseLatency Z k r e j`. -/
theorem phaseLatency_le_superphaseLatency {Z k n T : ℕ} {r : RequestSeq n T}
    {e : EvictionSchedule n T} {j i : ℕ}
    (hi : i ∈ Finset.Ico ((superphasesOf Z k r).getD j ⟨0, 0⟩).start
      ((superphasesOf Z k r).getD j ⟨0, 0⟩).stop) :
    phaseLatency Z k r e i ≤ superphaseLatency Z k r e j :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi

/-- Summing superphase latencies over all superphases recovers `totalLatency`
(`main.tex:420-423`). -/
theorem sum_superphaseLatency_eq_totalLatency {Z k n T : ℕ} (hZ : 1 ≤ Z) (hk : 1 ≤ k)
    (r : RequestSeq n T) (e : EvictionSchedule n T) :
    ∑ j : Fin (superphasesOf Z k r).length, superphaseLatency Z k r e j.val =
      totalLatency Z k r e := by
  have hQpart := superphasesOf_isContiguousPartition (k := k) hZ r
  have hPpart := phases_isContiguousPartition hk r
  have h1 :
      ∑ j : Fin (superphasesOf Z k r).length, superphaseLatency Z k r e j.val =
        ∑ i ∈ Finset.Ico 0 (phases k r).length, phaseLatency Z k r e i := by
    rw [← hQpart.sum_eq_Ico (phaseLatency Z k r e)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold superphaseLatency
    have hget : (superphasesOf Z k r).getD j.val ⟨0, 0⟩ = (superphasesOf Z k r)[j.val] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
    rw [hget]
    rfl
  rw [h1]
  have h2 :
      ∑ i ∈ Finset.Ico 0 (phases k r).length, phaseLatency Z k r e i =
        ∑ t ∈ Finset.Ico 0 T, (exec Z k r e).latency t := by
    rw [← hPpart.sum_eq_Ico (exec Z k r e).latency]
    refine (Finset.sum_bij (fun (i : Fin (phases k r).length) _ ↦ i.val) ?_ ?_ ?_ ?_).symm
    · intro i _; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, i.isLt⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro x hx
      exact ⟨⟨x, (Finset.mem_Ico.mp hx).2⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      unfold phaseLatency
      have hget : (phases k r).getD i.val ⟨0, 0⟩ = (phases k r)[i.val] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
      rw [hget]
      rfl
  rw [h2, totalLatency_eq_sum]
  refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_Ico.mp hx).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x₁ _ x₂ _ h; exact congrArg Fin.val h
  · intro t _; exact ⟨t.val, Finset.mem_Ico.mpr ⟨Nat.zero_le _, t.isLt⟩, rfl⟩
  · intro _ _; rfl

/-- An eviction schedule `e` is **marking** with respect to `r` (`main.tex:466`) if no page is
evicted during a phase `P^i` after having been requested earlier in `P^i`. -/
def IsMarking (k : ℕ) {n T : ℕ} (r : RequestSeq n T) (e : EvictionSchedule n T) : Prop :=
  ∀ (i : ℕ) (hi : i < (phases k r).length) (t₁ t₂ : Fin T),
    (phases k r)[i].start ≤ t₁.val → t₁.val < t₂.val → t₂.val < (phases k r)[i].stop →
    e t₂ ≠ some (r t₁)

/-- **Lemma (`main.tex:468-476`)**: Every schedule satisfying the LRU specification is marking. -/
theorem isMarking_of_isLRUSchedule {Z k n T : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : RequestSeq n T} {e : EvictionSchedule n T} (hlru : IsLRUSchedule Z k r e) :
    IsMarking k r e := by
  intro i hi t₁ t₂ hlo hlt hhi hev
  have hv := validSchedule_of_isLRUSchedule hlru
  by_cases hcond : 1 ≤ Z ∧ Z ≤ t₂.val ∧ (exec Z k r e).status (t₂.val - Z) = .miss
  · obtain ⟨p, hep, _, hmin⟩ := hlru.evict_min hcond
    have hp_eq : p = r t₁ := Option.some.inj (hep.symm.trans hev)
    subst hp_eq
    set cands : Finset (Fin n) :=
      insert (r ⟨t₂.val - Z, by omega⟩) ((exec Z k r e).cache t₂.val)
    have hnot : r ⟨t₂.val - Z, by omega⟩ ∉ (exec Z k r e).cache t₂.val :=
      prop_cache_size hcond.1 hcond.2.1 hcond.2.2
    have hcard_cache : ((exec Z k r e).cache t₂.val).card = k :=
      card_cache_eq hkn hv t₂.val (Nat.le_of_lt t₂.isLt)
    have hcard_cands : cands.card = k + 1 := by
      rw [Finset.card_insert_of_notMem hnot, hcard_cache]
    have hcard_pages :
        (phasePagesIn r (phases k r)[i].start (phases k r)[i].stop).card ≤ k :=
      card_phasePages_le hk r hi
    have hnot_sub : ¬(cands ⊆ phasePagesIn r (phases k r)[i].start (phases k r)[i].stop) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨s, hs_cands, hs_not⟩ := Finset.not_subset.mp hnot_sub
    have hs_lt : tLast r s t₂.val < ((phases k r)[i].start : WithBot ℕ) := by
      refine tLast_lt_of_forall_ne fun u hu_lo hu_lt hru ↦ hs_not ?_
      exact mem_phasePagesIn.mpr ⟨u, hu_lo, lt_trans hu_lt hhi, hru⟩
    have hp_ge : ((phases k r)[i].start : WithBot ℕ) ≤ tLast r (r t₁) t₂.val :=
      le_trans (WithBot.coe_le_coe.mpr hlo) (le_tLast_of_req hlt rfl)
    exact not_lt_of_ge (hmin s hs_cands) (lt_of_lt_of_le hs_lt hp_ge)
  · have hnone := hlru.eq_none_of_not_miss hcond
    rw [hnone] at hev
    cases hev

/-- The canonical `lruSchedule Z k r` is marking (`main.tex:468-470`). -/
theorem isMarking_lruSchedule {Z k n T : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (r : RequestSeq n T) :
    IsMarking k r (lruSchedule Z k r) :=
  isMarking_of_isLRUSchedule hk hkn (isLRUSchedule_lruSchedule Z k r)

/-- Cache-arrival time `t_2` associated with a request at time `t_1` (`main.tex:480-483`):
- `t_1` if `status t_1 = .hit`,
- `t_1 + Z` if `status t_1 = .miss`,
- `t_1 + (Z - i(t_1))` if `status t_1 = .delayedHit` with associated miss offset `i(t_1)`. -/
def arrivalTime (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) (e : EvictionSchedule n T)
    (t₁ : Fin T) : ℕ :=
  match (exec Z k r e).status t₁.val with
  | .hit => t₁.val
  | .miss => t₁.val + Z
  | .delayedHit =>
    let dset := matchingMissIndices Z r (exec Z k r e).status t₁.val t₁.isLt
    if hne : dset.Nonempty then t₁.val + (Z - dset.min' hne) else t₁.val + Z
  | .init => t₁.val

theorem arrivalTime_ge {Z k n T : ℕ} {r : RequestSeq n T} {e : EvictionSchedule n T}
    (t₁ : Fin T) : t₁.val ≤ arrivalTime Z k r e t₁ := by
  unfold arrivalTime
  cases (exec Z k r e).status t₁.val
  · exact le_refl _
  · exact Nat.le_add_right _ _
  · dsimp only
    split_ifs <;> exact Nat.le_add_right _ _
  · exact le_refl _

theorem arrivalTime_le_add_delay {Z k n T : ℕ} {r : RequestSeq n T} {e : EvictionSchedule n T}
    (t₁ : Fin T) : arrivalTime Z k r e t₁ ≤ t₁.val + Z := by
  unfold arrivalTime
  cases (exec Z k r e).status t₁.val
  · exact Nat.le_add_right _ _
  · exact le_refl _
  · dsimp only
    split_ifs
    · exact Nat.add_le_add_left (Nat.sub_le Z _) _
    · exact le_refl _
  · exact Nat.le_add_right _ _

/-- **Lemma (`main.tex:478-494`)**: In any valid marking schedule `e`, if page `p = r t₁` is
requested at time `t₁` during phase `P^i`, then for every time step `t' ∈ P^i` with
`arrivalTime Z k r e t₁ ≤ t'`, we have `r t₁ ∈ cache (t' + 1)`. -/
theorem mem_cache_of_marking_ge_arrivalTime {Z k n T : ℕ} (hZ : 1 ≤ Z) (hk : 1 ≤ k)
    {r : RequestSeq n T} {e : EvictionSchedule n T}
    (hv : ValidSchedule Z k r e) (hm : IsMarking k r e)
    {i : ℕ} (hi : i < (phases k r).length) {t₁ : Fin T}
    (ht₁_lo : (phases k r)[i].start ≤ t₁.val)
    {t' : ℕ} (ht'_lo : arrivalTime Z k r e t₁ ≤ t') (ht'_hi : t' < (phases k r)[i].stop) :
    r t₁ ∈ (exec Z k r e).cache (t' + 1) := by
  have hpart := phases_isContiguousPartition hk r
  have hstop_le : (phases k r)[i].stop ≤ T := (hpart.bounds hi).2.2
  set t₂ := arrivalTime Z k r e t₁
  have ht₂_lt_stop : t₂ < (phases k r)[i].stop := lt_of_le_of_lt ht'_lo ht'_hi
  have ht₂_lt_T : t₂ < T := lt_of_lt_of_le ht₂_lt_stop hstop_le
  -- Step 1: Establish cache membership at `t₂`.
  have hbase : r t₁ ∈ (exec Z k r e).cache (t₂ + 1) := by
    cases hst : (exec Z k r e).status t₁.val with
    | init =>
      exact absurd hst (exec_status_ne_init t₁.isLt)
    | hit =>
      have ht₂_eq : t₂ = t₁.val := by simp only [t₂, arrivalTime, hst]
      rw [ht₂_eq]
      exact (exec_status_eq_hit_iff t₁.isLt).mp hst
    | miss =>
      have ht₂_eq : t₂ = t₁.val + Z := by simp only [t₂, arrivalTime, hst]
      have ht₁_lt_t₂ : t₁.val < t₂ := by omega
      have hcond : 1 ≤ Z ∧ Z ≤ t₂ ∧ (exec Z k r e).status (t₂ - Z) = .miss := by
        refine ⟨hZ, by omega, ?_⟩
        have hsub : t₂ - Z = t₁.val := by omega
        rwa [hsub]
      obtain ⟨ev, hev, _⟩ := hv.evict_of_miss (t := ⟨t₂, ht₂_lt_T⟩) hcond
      have hne_ev : ev ≠ r t₁ := by
        intro heq
        exact hm i hi t₁ ⟨t₂, ht₂_lt_T⟩ ht₁_lo ht₁_lt_t₂ ht₂_lt_stop (by rw [hev, heq])
      rw [exec_cache_succ_of_miss ht₂_lt_T hcond.1 hcond.2.1 hcond.2.2 hev]
      have hreqEq : (⟨t₂ - Z, by omega⟩ : Fin T) = t₁ := Fin.ext (by change t₂ - Z = t₁.val; omega)
      rw [hreqEq]
      exact Finset.mem_erase.mpr ⟨hne_ev.symm, Finset.mem_insert_self _ _⟩
    | delayedHit =>
      obtain ⟨d, ⟨hd1, hdZ, hdt₁, hmiss_d, hreq_d⟩, huniq⟩ := delayedHit_unique_miss hst
      set dset := matchingMissIndices Z r (exec Z k r e).status t₁.val t₁.isLt
      have hd_mem : d ∈ dset := mem_matchingMissIndices.mpr ⟨hd1, hdZ, hdt₁, hmiss_d, hreq_d⟩
      have hdne : dset.Nonempty := ⟨d, hd_mem⟩
      have hmin_eq : dset.min' hdne = d :=
        huniq (dset.min' hdne) (mem_matchingMissIndices.mp (Finset.min'_mem dset hdne))
      have ht₂_eq : t₂ = t₁.val + (Z - d) := by
        simp only [t₂, arrivalTime, hst, dset, hdne, ↓reduceDIte, hmin_eq]
      have ht₁_lt_t₂ : t₁.val < t₂ := by omega
      have hsub : t₂ - Z = t₁.val - d := by omega
      have hcond : 1 ≤ Z ∧ Z ≤ t₂ ∧ (exec Z k r e).status (t₂ - Z) = .miss :=
        ⟨hZ, by omega, hsub ▸ hmiss_d⟩
      obtain ⟨ev, hev, _⟩ := hv.evict_of_miss (t := ⟨t₂, ht₂_lt_T⟩) hcond
      have hne_ev : ev ≠ r t₁ := by
        intro heq
        exact hm i hi t₁ ⟨t₂, ht₂_lt_T⟩ ht₁_lo ht₁_lt_t₂ ht₂_lt_stop (by rw [hev, heq])
      rw [exec_cache_succ_of_miss ht₂_lt_T hcond.1 hcond.2.1 hcond.2.2 hev]
      have hreqEq : (⟨t₂ - Z, by omega⟩ : Fin T) = ⟨t₁.val - d, by omega⟩ :=
        Fin.ext (by change t₂ - Z = t₁.val - d; exact hsub)
      rw [hreqEq, hreq_d]
      exact Finset.mem_erase.mpr ⟨hne_ev.symm, Finset.mem_insert_self _ _⟩
  -- Step 2: Induct over the remainder of phase `P^i` using the marking property.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht'_lo
  have hstep : ∀ s : ℕ, t₂ + s < (phases k r)[i].stop →
      r t₁ ∈ (exec Z k r e).cache (t₂ + s + 1) := by
    intro s
    induction s with
    | zero => intro _; exact hbase
    | succ s ih =>
      intro hs_lt
      have hprev := ih (by omega)
      by_contra hnot
      have hs1_lt_T : t₂ + s + 1 < T := lt_of_lt_of_le hs_lt hstop_le
      have hev := (eviction_of_not_mem_cache_succ hs1_lt_T hprev hnot).2
      have ht₁_le_t₂ : t₁.val ≤ t₂ := arrivalTime_ge t₁
      exact hm i hi t₁ ⟨t₂ + s + 1, hs1_lt_T⟩ ht₁_lo (by change t₁.val < t₂ + s + 1; omega)
        hs_lt hev
  exact hstep m ht'_hi

/-- **Lemma `lem:plru-ub:phase`** (`main.tex:447-451`): For any valid marking schedule `e` and any
phase `i`, the latency incurred during phase `i` is at most `k Z min(Z, |P^i|)`. -/
theorem phaseLatency_le_of_marking {Z k n T : ℕ} (hZ : 1 ≤ Z) (hk : 1 ≤ k)
    {r : RequestSeq n T} {e : EvictionSchedule n T}
    (hv : ValidSchedule Z k r e) (hm : IsMarking k r e)
    {i : ℕ} (hi : i < (phases k r).length) :
    phaseLatency Z k r e i ≤ k * Z * min Z (phases k r)[i].length := by
  have hpart := phases_isContiguousPartition hk r
  have hbd := hpart.bounds hi
  set I := (phases k r)[i]
  have hget : (phases k r).getD i ⟨0, 0⟩ = I := by
    simp only [I, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  unfold phaseLatency
  rw [hget]
  set R := phasePagesIn r I.start I.stop
  -- Partition `Ico I.start I.stop` by the requested page `p ∈ R`.
  let pageOf : ℕ → Fin n := fun t ↦ if ht : t < T then r ⟨t, ht⟩ else ⟨0, by
    have hTpos : 0 < T := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hbd.2.1 hbd.2.2)
    exact (r ⟨0, hTpos⟩).pos⟩
  have hmaps : ∀ t ∈ Finset.Ico I.start I.stop, pageOf t ∈ R := by
    intro t ht
    have ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
    have htT : t < T := lt_of_lt_of_le h2 hbd.2.2
    simp only [pageOf, htT, ↓reduceDIte]
    exact mem_phasePagesIn.mpr ⟨⟨t, htT⟩, h1, h2, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  -- Bound the contribution of each requested page `p ∈ R` by `Z * min Z I.length`.
  have hpage_le : ∀ p ∈ R,
      ∑ t ∈ (Finset.Ico I.start I.stop).filter (fun t ↦ pageOf t = p),
          (exec Z k r e).latency t ≤ Z * min Z I.length := by
    intro p hp
    set Sp := (Finset.Ico I.start I.stop).filter (fun t ↦ pageOf t = p)
    have hSp_ne : Sp.Nonempty := by
      obtain ⟨u, hu1, hu2, hru⟩ := mem_phasePagesIn.mp hp
      refine ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hu1, hu2⟩, ?_⟩⟩
      simp only [pageOf, u.isLt, ↓reduceDIte, hru]
    set t₁ := Sp.min' hSp_ne
    have ht₁_mem := Finset.min'_mem Sp hSp_ne
    have ⟨ht₁_Ico, ht₁_page⟩ := Finset.mem_filter.mp ht₁_mem
    have ⟨ht₁_lo, ht₁_hi⟩ := Finset.mem_Ico.mp ht₁_Ico
    have ht₁_T : t₁ < T := lt_of_lt_of_le ht₁_hi hbd.2.2
    have ht₁_req : r ⟨t₁, ht₁_T⟩ = p := by
      change pageOf t₁ = p at ht₁_page
      simpa only [pageOf, ht₁_T, ↓reduceDIte] using ht₁_page
    set t₂ := arrivalTime Z k r e ⟨t₁, ht₁_T⟩
    -- Every request for `p` in `Sp` at time `t ≥ t₂` is a `Hit` and incurs `0` latency.
    have hzero_ge : ∀ t ∈ Sp, t₂ ≤ t → (exec Z k r e).latency t = 0 := by
      intro t ht ht_ge
      have ⟨ht_Ico, ht_page⟩ := Finset.mem_filter.mp ht
      have ⟨_, ht_hi⟩ := Finset.mem_Ico.mp ht_Ico
      have ht_T : t < T := lt_of_lt_of_le ht_hi hbd.2.2
      have ht_req : r ⟨t, ht_T⟩ = p := by
        simpa only [pageOf, ht_T, ↓reduceDIte] using ht_page
      have hmem := mem_cache_of_marking_ge_arrivalTime hZ hk hv hm hi ht₁_lo ht_ge ht_hi
      rw [ht₁_req] at hmem
      have hhit : (exec Z k r e).status t = .hit :=
        (exec_status_eq_hit_iff ht_T).mpr (ht_req.symm ▸ hmem)
      exact exec_latency_of_hit ht_T hhit
    have hsum_eq :
        ∑ t ∈ Sp, (exec Z k r e).latency t =
          ∑ t ∈ Sp.filter (· < t₂), (exec Z k r e).latency t := by
      rw [← Finset.sum_filter_add_sum_filter_not Sp (· < t₂)]
      have hzero : ∑ t ∈ Sp.filter (fun x ↦ ¬x < t₂), (exec Z k r e).latency t = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have ⟨htSp, hnotlt⟩ := Finset.mem_filter.mp ht
        exact hzero_ge t htSp (not_lt.mp hnotlt)
      rw [hzero, Nat.add_zero]
    rw [hsum_eq]
    have hsub : Sp.filter (· < t₂) ⊆ Finset.Ico t₁ (min t₂ I.stop) := by
      intro t ht
      have ⟨htSp, hlt2⟩ := Finset.mem_filter.mp ht
      have ht_ge1 : t₁ ≤ t := Finset.min'_le Sp t htSp
      have ht_hi : t < I.stop := (Finset.mem_Ico.mp (Finset.mem_filter.mp htSp).1).2
      exact Finset.mem_Ico.mpr ⟨ht_ge1, lt_min hlt2 ht_hi⟩
    have hcard_le : (Sp.filter (· < t₂)).card ≤ min Z I.length := by
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Ico] at h1
      have ht₂_ub : t₂ ≤ t₁ + Z := arrivalTime_le_add_delay ⟨t₁, ht₁_T⟩
      have hlen_def : I.length = I.stop - I.start := TimeInterval.length_eq I
      omega
    calc ∑ t ∈ Sp.filter (· < t₂), (exec Z k r e).latency t
        ≤ ∑ _t ∈ Sp.filter (· < t₂), Z := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have ht_hi : t < I.stop :=
            (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).2
          exact exec_latency_le (lt_of_lt_of_le ht_hi hbd.2.2)
      _ = (Sp.filter (· < t₂)).card * Z := by simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ min Z I.length * Z := Nat.mul_le_mul_right Z hcard_le
      _ = Z * min Z I.length := Nat.mul_comm _ _
  calc ∑ p ∈ R, ∑ t ∈ (Finset.Ico I.start I.stop).filter (fun t ↦ pageOf t = p),
          (exec Z k r e).latency t
      ≤ ∑ _p ∈ R, Z * min Z I.length := Finset.sum_le_sum hpage_le
    _ = R.card * (Z * min Z I.length) := by simp only [Finset.sum_const, smul_eq_mul]
    _ ≤ k * (Z * min Z I.length) := Nat.mul_le_mul_right _ (card_phasePages_le hk r hi)
    _ = k * Z * min Z I.length := (Nat.mul_assoc _ _ _).symm

/-- **Lemma `lem:plru-ub:phase`** specialized to `lruSchedule` (`main.tex:447-451`). -/
theorem phaseLatency_le_lru {Z k n T : ℕ} (hZ : 1 ≤ Z) (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : RequestSeq n T) {i : ℕ} (hi : i < (phases k r).length) :
    phaseLatency Z k r (lruSchedule Z k r) i ≤ k * Z * min Z (phases k r)[i].length :=
  phaseLatency_le_of_marking hZ hk (validSchedule_lruSchedule Z k r)
    (isMarking_lruSchedule hk hkn r) hi

/-- **Lemma `lem:plru-ub`** (`main.tex:427-429`): For any valid marking schedule `e` and any
superphase `j`, the latency incurred during superphase `j` is at most `4 k Z^2`. -/
theorem superphaseLatency_le_of_marking {Z k n T : ℕ} (hZ : 1 ≤ Z) (hk : 1 ≤ k)
    {r : RequestSeq n T} {e : EvictionSchedule n T}
    (hv : ValidSchedule Z k r e) (hm : IsMarking k r e)
    {j : ℕ} (hj : j < (superphasesOf Z k r).length) :
    superphaseLatency Z k r e j ≤ 4 * k * Z ^ 2 := by
  have hQpart := superphasesOf_isContiguousPartition (k := k) hZ r
  have hQbd := hQpart.bounds hj
  set Q := (superphasesOf Z k r)[j]
  have hget : (superphasesOf Z k r).getD j ⟨0, 0⟩ = Q := by
    simp only [Q, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  unfold superphaseLatency
  rw [hget]
  have hsum_le :
      ∑ i ∈ Finset.Ico Q.start Q.stop, phaseLatency Z k r e i ≤
        ∑ i ∈ Finset.Ico Q.start Q.stop, k * Z * min Z ((phases k r).getD i ⟨0, 0⟩).length := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_lt : i < (phases k r).length := lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hQbd.2.2
    have hgetP : (phases k r).getD i ⟨0, 0⟩ = (phases k r)[i] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
    rw [hgetP]
    exact phaseLatency_le_of_marking hZ hk hv hm hi_lt
  have hmin_le := superphasesOf_sum_min_le hZ r hj
  calc ∑ i ∈ Finset.Ico Q.start Q.stop, phaseLatency Z k r e i
      ≤ ∑ i ∈ Finset.Ico Q.start Q.stop,
          k * Z * min Z ((phases k r).getD i ⟨0, 0⟩).length := hsum_le
    _ = k * Z * ∑ i ∈ Finset.Ico Q.start Q.stop,
          min Z ((phases k r).getD i ⟨0, 0⟩).length := by
        rw [Finset.mul_sum]
    _ ≤ k * Z * (4 * Z) := Nat.mul_le_mul_left _ hmin_le
    _ = 4 * k * Z ^ 2 := by
        rw [Nat.pow_two]
        linarith

/-- **Lemma `lem:plru-ub`** specialized to `lruSchedule` (`main.tex:427-429`). -/
theorem superphaseLatency_le_lru {Z k n T : ℕ} (hZ : 1 ≤ Z) (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : RequestSeq n T) {j : ℕ} (hj : j < (superphasesOf Z k r).length) :
    superphaseLatency Z k r (lruSchedule Z k r) j ≤ 4 * k * Z ^ 2 :=
  superphaseLatency_le_of_marking hZ hk (validSchedule_lruSchedule Z k r)
    (isMarking_lruSchedule hk hkn r) hj

end Papers.arxiv_2501_16535
