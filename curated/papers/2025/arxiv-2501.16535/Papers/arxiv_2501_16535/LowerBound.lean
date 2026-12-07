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

public import Papers.arxiv_2501_16535.UpperBound
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Optimal Policy Lower Bound and Competitive Ratio Theorem

This module formalizes Section 3.5 (Lemma `lem:popt-lb:phase` and Lemma `lem:popt-lb`) and
Section 3.3 (Theorem `thm:lru-bound`, including its generalization to arbitrary marking algorithms)
of Keerthana Gurushankar, Noah G. Singer, and Bernardo Subercaseaux,
*Latency Guarantees for Caching with Delayed Hits* (`arXiv:2501.16535`), together with a concrete
non-degenerate intended-domain witness verifying joint satisfiability of all standing hypotheses.

## Main results

* `Papers.arxiv_2501_16535.exists_miss_in_superphase`: **Lemma `lem:popt-lb:phase`**
  (`main.tex:509-511`), every non-final superphase `Q^j` (`j + 1 < m`) contains at least one
  `Miss` under any valid schedule (in particular `e_OPT`).
* `Papers.arxiv_2501_16535.superphaseLatency_ge_of_valid` and `superphaseLatency_ge_opt`:
  **Lemma `lem:popt-lb`** (`main.tex:431-433`), `L_OPT^j ≥ Z` for every `j < m - 1`.
* `Papers.arxiv_2501_16535.totalLatency_le_eight_mul_optCost_of_marking` and
  `lru_totalLatency_le_eight_mul_optCost`: multiplicative latency guarantee `L ≤ 8 k Z · L_OPT`
  for any valid marking schedule and for `P_LRU` (`main.tex:437-439`).
* `Papers.arxiv_2501_16535.lru_competitiveRatio_le`, `lru_competitiveRatioUniform_le`,
  `marking_competitiveRatio_le`, and `thm_lru_bound_bigO`: **Theorem `thm:lru-bound`**
  (`main.tex:370-372`), `CR(P_LRU) ≤ 8 k Z` (hence `CR(P_LRU) = O(k Z)`), extending to any
  marking policy.
* `Papers.arxiv_2501_16535.witness_nondegenerate_instance`: concrete intended-domain witness
  (`Z = 3`, `k = 2`, `n = 4`, `T = 13`) exhibiting a `Miss`, a `DelayedHit`, at least `2`
  superphases, and `optCost ≥ 3 > 0`.
-/

public section

namespace Papers.arxiv_2501_16535

open scoped ENNReal

section Helpers

private theorem exists_cache_change_of_ne {α : Type*} {f : ℕ → α} {a b : ℕ}
    (hab : a ≤ b) (hne : f a ≠ f b) :
    ∃ s : ℕ, a ≤ s ∧ s < b ∧ f (s + 1) ≠ f s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => exact absurd rfl hne
  | succ d ih =>
    by_cases hstep : f (a + d + 1) = f (a + d)
    · have hne' : f a ≠ f (a + d) := by
        intro h
        exact hne (h.trans hstep.symm)
      obtain ⟨s, hs1, hs2, hch⟩ := ih hne'
      exact ⟨s, hs1, Nat.lt_succ_of_lt hs2, hch⟩
    · exact ⟨a + d, Nat.le_add_right a d, Nat.lt_succ_self _, hstep⟩

end Helpers

/-! ### Section 3.5: Optimal Policy Lower Bound (`lem:popt-lb:phase`, `lem:popt-lb`) -/

/-- **Lemma `lem:popt-lb:phase`** (`main.tex:509-539`): Under any valid schedule `e` (in particular
`e_OPT`), every non-final superphase `Q^j` (`j + 1 < m`) contains at least one `Miss`. -/
theorem exists_miss_in_superphase {Z k n T : ℕ} (hZ : 1 ≤ Z) (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : RequestSeq n T} {e : EvictionSchedule n T} (hv : ValidSchedule Z k r e)
    {j : ℕ} (hj : j + 1 < (superphasesOf Z k r).length) :
    ∃ i ∈ Finset.Ico (superphasesOf Z k r)[j].start (superphasesOf Z k r)[j].stop,
      ∃ t ∈ Finset.Ico ((phases k r).getD i ⟨0, 0⟩).start ((phases k r).getD i ⟨0, 0⟩).stop,
        (exec Z k r e).status t = .miss := by
  have hPpart := phases_isContiguousPartition hk r
  obtain ⟨h3, hstop_lt, hpref_ge⟩ := superphasesOf_prefix_length_ge hZ r hj
  set Q := (superphasesOf Z k r)[j]
  set a := Q.start
  set b := Q.stop
  have ha_le_b2 : a ≤ b - 2 := by omega
  have hb2_lt : b - 2 < (phases k r).length := by omega
  have hb1_lt : b - 1 < (phases k r).length := by omega
  have h_start_add := hPpart.start_add_sum_lengths ha_le_b2 hb2_lt
  have hZ_gap : ((phases k r)[a]'(by omega)).start + Z ≤ (phases k r)[b - 2].start :=
    le_trans (Nat.add_le_add_left hpref_ge _) (le_of_eq h_start_add)
  -- Claim (*): there is a `Miss`, `DelayedHit`, or cache change in phases `b - 2` or `b - 1`.
  have hclaim :
      ∃ t' : ℕ, (phases k r)[b - 2].start ≤ t' ∧ t' < (phases k r)[b - 1].stop ∧
        ((exec Z k r e).status t' = .miss ∨
         (exec Z k r e).status t' = .delayedHit ∨
         (exec Z k r e).cache (t' + 1) ≠ (exec Z k r e).cache t') := by
    have hi_idx : b - 2 + 1 = b - 1 := by omega
    have hi_lt : b - 2 + 1 < (phases k r).length := by omega
    obtain ⟨ht, hfresh⟩ := first_request_fresh hk r hi_lt
    set t := (phases k r)[b - 2 + 1].start
    have ht_eq : t = (phases k r)[b - 1].start := by simp only [t, hi_idx]
    have hstop_prev : (phases k r)[b - 2].stop = t := hPpart.adj hi_lt
    have hbd_prev := hPpart.bounds hb2_lt
    have hbd_cur := hPpart.bounds hb1_lt
    have ht_ge_prev : (phases k r)[b - 2].start ≤ t := by
      rw [← hstop_prev]; exact Nat.le_of_lt hbd_prev.2.1
    have ht_lt_cur : t < (phases k r)[b - 1].stop := by
      rw [ht_eq]; exact hbd_cur.2.1
    set p := r ⟨t, ht⟩
    cases hst : (exec Z k r e).status t with
    | init => exact absurd hst (exec_status_ne_init ht)
    | miss => exact ⟨t, ht_ge_prev, ht_lt_cur, Or.inl hst⟩
    | delayedHit => exact ⟨t, ht_ge_prev, ht_lt_cur, Or.inr (Or.inl hst)⟩
    | hit =>
      have hp_in_succ : p ∈ (exec Z k r e).cache (t + 1) := (exec_status_eq_hit_iff ht).mp hst
      by_cases hp_in_prev : p ∈ (exec Z k r e).cache t
      · -- Subcase 3(b): `p ∈ cache t` (cache at end of phase `b - 2`).
        have hcard_cache : ((exec Z k r e).cache t).card = k :=
          card_cache_eq hkn hv t (Nat.le_of_lt ht)
        set Rprev := phasePagesIn r (phases k r)[b - 2].start (phases k r)[b - 2].stop
        have hcard_Rprev : Rprev.card = k := card_phasePages_eq_of_lt_last hk r hi_lt
        have hp_not_Rprev : p ∉ Rprev := hfresh.not_mem_prev
        have hnot_sub : ¬(Rprev ⊆ (exec Z k r e).cache t) := by
          intro hsub
          have hsub' : insert p Rprev ⊆ (exec Z k r e).cache t :=
            Finset.insert_subset_iff.mpr ⟨hp_in_prev, hsub⟩
          have hcard_le := Finset.card_le_card hsub'
          rw [Finset.card_insert_of_notMem hp_not_Rprev, hcard_Rprev, hcard_cache] at hcard_le
          omega
        obtain ⟨q, hq_Rprev, hq_not_cache⟩ := Finset.not_subset.mp hnot_sub
        obtain ⟨s, hs_lo, hs_hi, hrs⟩ := mem_phasePagesIn.mp hq_Rprev
        have hs_lt_t : s.val < t := hstop_prev ▸ hs_hi
        have hs_lt_cur : s.val < (phases k r)[b - 1].stop := lt_trans hs_lt_t ht_lt_cur
        cases hst_s : (exec Z k r e).status s.val with
        | init => exact absurd hst_s (exec_status_ne_init s.isLt)
        | miss => exact ⟨s.val, hs_lo, hs_lt_cur, Or.inl hst_s⟩
        | delayedHit => exact ⟨s.val, hs_lo, hs_lt_cur, Or.inr (Or.inl hst_s)⟩
        | hit =>
          have hq_in_s : q ∈ (exec Z k r e).cache (s.val + 1) := by
            rw [← hrs]
            exact (exec_status_eq_hit_iff s.isLt).mp hst_s
          have hne_cache : (exec Z k r e).cache (s.val + 1) ≠ (exec Z k r e).cache t := by
            intro heq
            rw [heq] at hq_in_s
            exact hq_not_cache hq_in_s
          obtain ⟨t', ht'_lo, ht'_hi, hch⟩ :=
            exists_cache_change_of_ne (Nat.succ_le_of_lt hs_lt_t) hne_cache
          exact ⟨t', by omega, lt_trans ht'_hi ht_lt_cur, Or.inr (Or.inr hch)⟩
      · -- Subcase 3(a): `p ∉ cache t` and `p ∈ cache (t + 1)`, so an eviction occurred at `t`.
        have hne_cache : (exec Z k r e).cache (t + 1) ≠ (exec Z k r e).cache t := by
          intro heq
          rw [heq] at hp_in_succ
          exact hp_in_prev hp_in_succ
        exact ⟨t, ht_ge_prev, ht_lt_cur, Or.inr (Or.inr hne_cache)⟩
  -- Deduce a `Miss` inside `[P[a].start, P[b - 1].stop)` from Claim (*).
  obtain ⟨t', ht'_lo, ht'_hi, hcase⟩ := hclaim
  have hstop_le_T : (phases k r)[b - 1].stop ≤ T := (hPpart.bounds hb1_lt).2.2
  have ht'_T : t' < T := lt_of_lt_of_le ht'_hi hstop_le_T
  have hmiss_in_slice :
      ∃ t_m : ℕ, ((phases k r)[a]'(by omega)).start ≤ t_m ∧
        t_m < (phases k r)[b - 1].stop ∧ (exec Z k r e).status t_m = .miss := by
    rcases hcase with hmiss | hdhit | hch
    · exact ⟨t', le_trans (Nat.le_add_right _ Z) (le_trans hZ_gap ht'_lo), ht'_hi, hmiss⟩
    · obtain ⟨d, ⟨hd1, hdZ, _, hmiss_d, _⟩, _⟩ :=
        delayedHit_unique_miss (t := ⟨t', ht'_T⟩) hdhit
      have hge_tm : ((phases k r)[a]'(by omega)).start ≤ t' - d :=
        Nat.le_sub_of_add_le (le_trans (Nat.add_le_add_left (Nat.le_of_lt hdZ) _)
          (le_trans hZ_gap ht'_lo))
      exact ⟨t' - d, hge_tm, by omega, hmiss_d⟩
    · have hmiss_ev := miss_of_cache_ne ht'_T hch
      have hge_tm : ((phases k r)[a]'(by omega)).start ≤ t' - Z :=
        Nat.le_sub_of_add_le (le_trans hZ_gap ht'_lo)
      exact ⟨t' - Z, hge_tm, by omega, hmiss_ev.2.2⟩
  obtain ⟨t_m, htm_lo, htm_hi, htm_miss⟩ := hmiss_in_slice
  obtain ⟨i, hi_mem, ht_lo, ht_hi⟩ :=
    hPpart.exists_mem_of_mem_slice (by omega : a < b) (Nat.le_of_lt hstop_lt) htm_lo htm_hi
  exact ⟨i, hi_mem, t_m, Finset.mem_Ico.mpr ⟨ht_lo, ht_hi⟩, htm_miss⟩

/-- **Lemma `lem:popt-lb`** (`main.tex:431-433`, `507`): Under any valid schedule `e`, every
non-final superphase `Q^j` (`j + 1 < m`) incurs latency at least `Z`. -/
theorem superphaseLatency_ge_of_valid {Z k n T : ℕ} (hZ : 1 ≤ Z) (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : RequestSeq n T} {e : EvictionSchedule n T} (hv : ValidSchedule Z k r e)
    {j : ℕ} (hj : j + 1 < (superphasesOf Z k r).length) :
    Z ≤ superphaseLatency Z k r e j := by
  have hPpart := phases_isContiguousPartition hk r
  have hQpart := superphasesOf_isContiguousPartition (k := k) hZ r
  have hQbd := hQpart.bounds (Nat.lt_of_succ_lt hj)
  obtain ⟨i, hi_mem, t, ht_mem, hmiss⟩ := exists_miss_in_superphase hZ hk hkn hv hj
  have hi_lt : i < (phases k r).length := lt_of_lt_of_le (Finset.mem_Ico.mp hi_mem).2 hQbd.2.2
  have hgetP : (phases k r).getD i ⟨0, 0⟩ = (phases k r)[i] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
  have ht_lt_T : t < T := by
    have ht_hi := (Finset.mem_Ico.mp ht_mem).2
    rw [hgetP] at ht_hi
    exact lt_of_lt_of_le ht_hi (hPpart.bounds hi_lt).2.2
  have hlat_eq : (exec Z k r e).latency t = Z := exec_latency_of_miss ht_lt_T hmiss
  have hlat_le_phase : Z ≤ phaseLatency Z k r e i :=
    le_trans (le_of_eq hlat_eq.symm) (latency_le_phaseLatency ht_mem)
  have hgetQ : (superphasesOf Z k r).getD j ⟨0, 0⟩ = (superphasesOf Z k r)[j] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_of_succ_lt hj),
      Option.getD_some]
  have hi_mem' : i ∈ Finset.Ico ((superphasesOf Z k r).getD j ⟨0, 0⟩).start
      ((superphasesOf Z k r).getD j ⟨0, 0⟩).stop := by
    rwa [hgetQ]
  exact le_trans hlat_le_phase (phaseLatency_le_superphaseLatency hi_mem')

/-- **Lemma `lem:popt-lb`** specialized to the optimal offline policy `P_OPT`
(`main.tex:431-433`). -/
theorem superphaseLatency_ge_opt {Z k n T : ℕ} (hZ : 1 ≤ Z) (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : RequestSeq n T) {j : ℕ} (hj : j + 1 < (superphasesOf Z k r).length) :
    Z ≤ superphaseLatency Z k r (optPolicy Z k n T r) j :=
  superphaseLatency_ge_of_valid hZ hk hkn (validSchedule_optPolicy Z k r) hj

/-! ### Base Cases for Single-Superphase Instances (`main.tex:438`) -/

private theorem prefix_all_hits_of_in_initCache {Z k n T : ℕ}
    {r : RequestSeq n T} {e : EvictionSchedule n T} :
    ∀ m : ℕ, m ≤ T → (∀ u : Fin T, u.val < m → r u ∈ initCache k n) →
      (exec Z k r e).cache m = initCache k n ∧
      (∀ u : ℕ, u < m → (exec Z k r e).status u = .hit ∧ (exec Z k r e).latency u = 0) := by
  intro m
  induction m with
  | zero =>
    intro _ _
    exact ⟨exec_cache_zero, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm hall
    have hm_lt : m < T := Nat.lt_of_succ_le hm
    obtain ⟨hcache_m, hprev⟩ := ih (Nat.le_of_lt hm_lt) (fun u hu ↦ hall u (Nat.lt_succ_of_lt hu))
    have hnot_miss : ¬(1 ≤ Z ∧ Z ≤ m ∧ (exec Z k r e).status (m - Z) = .miss) := by
      rintro ⟨hZ1, hZm, hmiss⟩
      have hhit := (hprev (m - Z) (by omega)).1
      rw [hhit] at hmiss
      exact absurd hmiss (by decide)
    have hcache_succ : (exec Z k r e).cache (m + 1) = initCache k n := by
      rw [exec_cache_succ_of_not_miss hm_lt hnot_miss, hcache_m]
    have hmem : r ⟨m, hm_lt⟩ ∈ (exec Z k r e).cache (m + 1) := by
      rw [hcache_succ]
      exact hall ⟨m, hm_lt⟩ (Nat.lt_succ_self m)
    have hhit_m : (exec Z k r e).status m = .hit := (exec_status_eq_hit_iff hm_lt).mpr hmem
    have hlat_m : (exec Z k r e).latency m = 0 := exec_latency_of_hit hm_lt hhit_m
    refine ⟨hcache_succ, fun u hu ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hu) with rfl | hlt
    · exact ⟨hhit_m, hlat_m⟩
    · exact hprev u hlt

/-- If every requested page lies in the initial cache `[k]`, every schedule incurs `0` latency
(`main.tex:438`). -/
theorem totalLatency_eq_zero_of_all_in_initCache {Z k n T : ℕ}
    {r : RequestSeq n T} {e : EvictionSchedule n T}
    (hall : ∀ t : Fin T, r t ∈ initCache k n) :
    totalLatency Z k r e = 0 := by
  have hprev := (prefix_all_hits_of_in_initCache (Z := Z) (k := k) (r := r) (e := e)
    T (le_refl T) (fun u _ ↦ hall u)).2
  rw [totalLatency_eq_sum]
  exact Finset.sum_eq_zero fun t _ ↦ (hprev t.val t.isLt).2

/-- If at least one requested page lies outside `[k]`, its first occurrence is a `Miss` under every
schedule, so total latency is at least `Z` (`main.tex:438`). -/
theorem delay_le_totalLatency_of_exists_not_in_initCache {Z k n T : ℕ}
    {r : RequestSeq n T} {e : EvictionSchedule n T}
    (hex : ∃ t : Fin T, r t ∉ initCache k n) :
    Z ≤ totalLatency Z k r e := by
  set bad := Finset.univ.filter (fun t : Fin T ↦ r t ∉ initCache k n)
  have hne : bad.Nonempty := by
    obtain ⟨t, ht⟩ := hex
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  set t₀ := bad.min' hne
  have ht₀_not : r t₀ ∉ initCache k n := (Finset.mem_filter.mp (Finset.min'_mem bad hne)).2
  have hbefore : ∀ u : Fin T, u.val < t₀.val → r u ∈ initCache k n := by
    intro u hu
    by_contra hnot
    have hmem : u ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnot⟩
    have hle : t₀ ≤ u := Finset.min'_le bad u hmem
    exact not_lt_of_ge hle hu
  obtain ⟨hcache_t₀, hprev⟩ :=
    prefix_all_hits_of_in_initCache (Z := Z) (k := k) (r := r) (e := e)
      t₀.val (Nat.le_of_lt t₀.isLt) hbefore
  have hnot_ev : ¬(1 ≤ Z ∧ Z ≤ t₀.val ∧ (exec Z k r e).status (t₀.val - Z) = .miss) := by
    rintro ⟨hZ1, hZt, hmiss⟩
    have hhit := (hprev (t₀.val - Z) (by omega)).1
    rw [hhit] at hmiss
    exact absurd hmiss (by decide)
  have hcache_succ : (exec Z k r e).cache (t₀.val + 1) = initCache k n := by
    rw [exec_cache_succ_of_not_miss t₀.isLt hnot_ev, hcache_t₀]
  have hnot_mem : r t₀ ∉ (exec Z k r e).cache (t₀.val + 1) := by
    rw [hcache_succ]; exact ht₀_not
  have hd_empty : ¬(matchingMissIndices Z r (exec Z k r e).status t₀.val t₀.isLt).Nonempty := by
    rintro ⟨i, hi⟩
    obtain ⟨hi1, _, hit, hmiss_i, _⟩ := mem_matchingMissIndices.mp hi
    have hhit := (hprev (t₀.val - i) (by omega)).1
    rw [hhit] at hmiss_i
    exact absurd hmiss_i (by decide)
  have hmiss_t₀ : (exec Z k r e).status t₀.val = .miss := by
    rw [exec_status_eq t₀.isLt]
    simp only [hnot_mem, hd_empty, ↓reduceIte]
  have hlat_t₀ : (exec Z k r e).latency t₀.val = Z := exec_latency_of_miss t₀.isLt hmiss_t₀
  rw [totalLatency_eq_sum]
  calc Z = (exec Z k r e).latency t₀.val := hlat_t₀.symm
    _ ≤ ∑ t : Fin T, (exec Z k r e).latency t.val :=
        Finset.single_le_sum (f := fun t : Fin T ↦ (exec Z k r e).latency t.val)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t₀)

/-! ### Section 3.3: Theorem `thm:lru-bound` (`main.tex:370-372`, `437-439`) -/

/-- **Main multiplicative bound (any marking schedule)** (`main.tex:93`, `437-439`): For `1 ≤ Z`
and `1 ≤ k ≤ n`, any valid marking schedule `e` incurs total latency at most `8 k Z · optCost r`. -/
theorem totalLatency_le_eight_mul_optCost_of_marking {Z k n T : ℕ}
    (hZ : 1 ≤ Z) (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : RequestSeq n T} {e : EvictionSchedule n T}
    (hv : ValidSchedule Z k r e) (hm : IsMarking k r e) :
    totalLatency Z k r e ≤ 8 * k * Z * optCost Z k r := by
  set m := (superphasesOf Z k r).length
  -- Upper bound: `totalLatency Z k r e ≤ m * (4 * k * Z^2)`.
  have hub : totalLatency Z k r e ≤ m * (4 * k * Z ^ 2) := by
    rw [← sum_superphaseLatency_eq_totalLatency hZ hk r e]
    calc ∑ j : Fin m, superphaseLatency Z k r e j.val
        ≤ ∑ _j : Fin m, 4 * k * Z ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ superphaseLatency_le_of_marking hZ hk hv hm j.isLt
      _ = m * (4 * k * Z ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  by_cases hm2 : 2 ≤ m
  · -- Case `m ≥ 2`: sum `lem:popt-lb` over the first `m - 1` superphases.
    have hlb : (m - 1) * Z ≤ optCost Z k r := by
      rw [← totalLatency_optPolicy Z k r,
        ← sum_superphaseLatency_eq_totalLatency hZ hk r (optPolicy Z k n T r)]
      set pref := (Finset.univ : Finset (Fin m)).filter (fun j : Fin m ↦ j.val + 1 < m)
      have hcard_pref : pref.card = m - 1 := by
        have hbij : pref.card = (Finset.range (m - 1)).card := by
          refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
          · intro j hj
            have hlt := (Finset.mem_filter.mp hj).2
            exact Finset.mem_range.mpr (by omega)
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro x hx
            have hxlt : x < m - 1 := Finset.mem_range.mp hx
            refine ⟨⟨x, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change x + 1 < m; omega⟩, rfl⟩
        rw [hbij, Finset.card_range]
      calc (m - 1) * Z
          = ∑ _j ∈ pref, Z := by simp only [Finset.sum_const, hcard_pref, smul_eq_mul]
        _ ≤ ∑ j ∈ pref, superphaseLatency Z k r (optPolicy Z k n T r) j.val :=
            Finset.sum_le_sum fun j hj ↦
              superphaseLatency_ge_opt hZ hk hkn r (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j : Fin m, superphaseLatency Z k r (optPolicy Z k n T r) j.val :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hm_le : m ≤ 2 * (m - 1) := by omega
    calc totalLatency Z k r e
        ≤ m * (4 * k * Z ^ 2) := hub
      _ ≤ (2 * (m - 1)) * (4 * k * Z ^ 2) := Nat.mul_le_mul_right _ hm_le
      _ = 8 * k * Z * ((m - 1) * Z) := by
          rw [Nat.pow_two]; linarith
      _ ≤ 8 * k * Z * optCost Z k r := Nat.mul_le_mul_left _ hlb
  · -- Case `m ≤ 1`: split on whether any page outside `[k]` is requested.
    by_cases hall : ∀ t : Fin T, r t ∈ initCache k n
    · rw [totalLatency_eq_zero_of_all_in_initCache hall]
      exact Nat.zero_le _
    · push Not at hall
      have hlb : Z ≤ optCost Z k r := by
        rw [← totalLatency_optPolicy Z k r]
        exact delay_le_totalLatency_of_exists_not_in_initCache hall
      have hm1 : m ≤ 1 := by omega
      have h4le8 : 4 * k * Z ^ 2 ≤ 8 * k * Z * Z := by
        calc 4 * k * Z ^ 2 = 4 * (k * Z * Z) := by rw [Nat.pow_two]; linarith
          _ ≤ 8 * (k * Z * Z) := Nat.mul_le_mul_right _ (by decide)
          _ = 8 * k * Z * Z := by linarith
      calc totalLatency Z k r e
          ≤ m * (4 * k * Z ^ 2) := hub
        _ ≤ 1 * (4 * k * Z ^ 2) := Nat.mul_le_mul_right _ hm1
        _ = 4 * k * Z ^ 2 := Nat.one_mul _
        _ ≤ 8 * k * Z * Z := h4le8
        _ ≤ 8 * k * Z * optCost Z k r := Nat.mul_le_mul_left _ hlb

/-- Multiplicative latency bound for any schedule satisfying the LRU specification. -/
theorem totalLatency_le_eight_mul_optCost_of_isLRUSchedule {Z k n T : ℕ}
    (hZ : 1 ≤ Z) (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : RequestSeq n T} {e : EvictionSchedule n T} (hlru : IsLRUSchedule Z k r e) :
    totalLatency Z k r e ≤ 8 * k * Z * optCost Z k r :=
  totalLatency_le_eight_mul_optCost_of_marking hZ hk hkn
    (validSchedule_of_isLRUSchedule hlru) (isMarking_of_isLRUSchedule hk hkn hlru)

/-- Multiplicative latency bound for the canonical LRU schedule: `L_LRU ≤ 8 k Z · L_OPT`. -/
theorem lru_totalLatency_le_eight_mul_optCost {Z k n T : ℕ}
    (hZ : 1 ≤ Z) (hk : 1 ≤ k) (hkn : k ≤ n) (r : RequestSeq n T) :
    totalLatency Z k r (lruSchedule Z k r) ≤ 8 * k * Z * optCost Z k r :=
  totalLatency_le_eight_mul_optCost_of_isLRUSchedule hZ hk hkn (isLRUSchedule_lruSchedule Z k r)

/-- Pointwise instance competitive ratio bound for any valid marking schedule:
`CR(r, e) ≤ 8 k Z`. -/
theorem marking_instanceCompetitiveRatio_le {Z k n T : ℕ}
    (hZ : 1 ≤ Z) (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : RequestSeq n T} {e : EvictionSchedule n T}
    (hv : ValidSchedule Z k r e) (hm : IsMarking k r e) :
    instanceCompetitiveRatio Z k r e ≤ ((8 * k * Z : ℕ) : ℝ≥0∞) :=
  instanceCompetitiveRatio_le_of_mul_le hv
    (totalLatency_le_eight_mul_optCost_of_marking hZ hk hkn hv hm)

/-- Pointwise instance competitive ratio bound for `P_LRU`: `CR(r, P_LRU(r)) ≤ 8 k Z`. -/
theorem lru_instanceCompetitiveRatio_le {Z k n T : ℕ}
    (hZ : 1 ≤ Z) (hk : 1 ≤ k) (hkn : k ≤ n) (r : RequestSeq n T) :
    instanceCompetitiveRatio Z k r (lruSchedule Z k r) ≤ ((8 * k * Z : ℕ) : ℝ≥0∞) :=
  marking_instanceCompetitiveRatio_le hZ hk hkn
    (validSchedule_lruSchedule Z k r) (isMarking_lruSchedule hk hkn r)

/-- Real-valued ratio formulation of `thm:lru-bound` on every instance with positive
optimal cost. -/
theorem lru_real_ratio_le {Z k n T : ℕ}
    (hZ : 1 ≤ Z) (hk : 1 ≤ k) (hkn : k ≤ n) (r : RequestSeq n T)
    (hpos : 0 < optCost Z k r) :
    (totalLatency Z k r (lruSchedule Z k r) : ℝ) / (optCost Z k r : ℝ) ≤ 8 * k * Z := by
  have hopt_pos : (0 : ℝ) < (optCost Z k r : ℝ) := Nat.cast_pos.mpr hpos
  rw [div_le_iff₀ hopt_pos]
  have hnat := lru_totalLatency_le_eight_mul_optCost hZ hk hkn r
  have hcast : (totalLatency Z k r (lruSchedule Z k r) : ℝ) ≤
      ((8 * k * Z * optCost Z k r : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast

/-- **Theorem `thm:lru-bound` (marking generalization)** (`main.tex:93`, `370-372`): Every valid
marking caching policy `P` has asymptotic competitive ratio `CR(P) ≤ 8 k Z`. -/
theorem marking_competitiveRatio_le {Z k n : ℕ} (hZ : 1 ≤ Z) (hk : 1 ≤ k) (hkn : k ≤ n)
    (P : CachingPolicy n)
    (hv : ∀ T (r : RequestSeq n T), ValidSchedule Z k r (P T r))
    (hm : ∀ T (r : RequestSeq n T), IsMarking k r (P T r)) :
    competitiveRatio Z k n P ≤ ((8 * k * Z : ℕ) : ℝ≥0∞) :=
  competitiveRatio_le_of_forall fun T r ↦
    marking_instanceCompetitiveRatio_le hZ hk hkn (hv T r) (hm T r)

/-- **Theorem `thm:lru-bound`** (`main.tex:370-372`): For every `Z ≥ 1` and `1 ≤ k ≤ n`, the
asymptotic competitive ratio of `P_LRU` in `(Z, k)`-DelayedHitsCaching satisfies
`CR(P_LRU) ≤ 8 k Z`. -/
theorem lru_competitiveRatio_le {Z k n : ℕ} (hZ : 1 ≤ Z) (hk : 1 ≤ k) (hkn : k ≤ n) :
    competitiveRatio Z k n (lruPolicy Z k n) ≤ ((8 * k * Z : ℕ) : ℝ≥0∞) :=
  marking_competitiveRatio_le hZ hk hkn (lruPolicy Z k n)
    (fun _ r ↦ by rw [lruPolicy_apply]; exact validSchedule_lruSchedule Z k r)
    (fun _ r ↦ by rw [lruPolicy_apply]; exact isMarking_lruSchedule hk hkn r)

/-- **Theorem `thm:lru-bound`** (uniform over all page counts `n ≥ k`):
`CR_uniform(P_LRU) ≤ 8 k Z`. -/
theorem lru_competitiveRatioUniform_le {Z k : ℕ} (hZ : 1 ≤ Z) (hk : 1 ≤ k) :
    competitiveRatioUniform Z k (lruPolicy Z k) ≤ ((8 * k * Z : ℕ) : ℝ≥0∞) :=
  competitiveRatioUniform_le_of_forall fun _ _ hkn r ↦ by
    rw [lruPolicy_apply]
    exact lru_instanceCompetitiveRatio_le hZ hk hkn r

/-- **Theorem `thm:lru-bound` (`O(kZ)` form)** (`main.tex:370-372`): There exists a universal finite
constant `C` (namely `C = 8`) such that `CR(P_LRU) ≤ C · k · Z` for all `Z ≥ 1`, `k ≥ 1`, and
`n ≥ k`. -/
theorem thm_lru_bound_bigO :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ Z k n : ℕ, 1 ≤ Z → 1 ≤ k → k ≤ n →
        competitiveRatio Z k n (lruPolicy Z k n) ≤ C * (k : ℝ≥0∞) * (Z : ℝ≥0∞) := by
  refine ⟨8, by simp only [ne_eq, ENNReal.ofNat_ne_top, not_false_eq_true],
    fun Z k n hZ hk hkn ↦ ?_⟩
  have h := lru_competitiveRatio_le hZ hk hkn
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

/-! ### Non-Degenerate Intended-Domain Joint-Hypothesis Witness -/

/-- Explicit non-degenerate request sequence of length `13` over `4` pages (`Z = 3`, `k = 2`),
triggering a `Miss` at step `0`, a `DelayedHit` at step `1`, multiple phases, and at least `2`
superphases. -/
def witnessRequestSeq : RequestSeq 4 13 :=
  fun t ↦ match t.val with
    | 0 => 2 | 1 => 2 | 2 => 3 | 3 => 0
    | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 0
    | 8 => 1 | 9 => 2 | 10 => 3 | 11 => 0 | _ => 1

/-- Joint non-vacuity witness on an intended-domain `(Z = 3, k = 2, n = 4, T = 13)` instance:
`lruSchedule` is simultaneously valid, LRU, and marking; the trace exhibits a `Miss` at step `0`
and a `DelayedHit` at step `1`; there are at least `2` superphases; and `optCost ≥ 3 > 0`. -/
theorem witness_nondegenerate_instance :
    ValidSchedule 3 2 witnessRequestSeq (lruSchedule 3 2 witnessRequestSeq) ∧
    IsLRUSchedule 3 2 witnessRequestSeq (lruSchedule 3 2 witnessRequestSeq) ∧
    IsMarking 2 witnessRequestSeq (lruSchedule 3 2 witnessRequestSeq) ∧
    (exec 3 2 witnessRequestSeq (lruSchedule 3 2 witnessRequestSeq)).status 0 = .miss ∧
    (exec 3 2 witnessRequestSeq (lruSchedule 3 2 witnessRequestSeq)).status 1 = .delayedHit ∧
    2 ≤ (superphasesOf 3 2 witnessRequestSeq).length ∧
    3 ≤ optCost 3 2 witnessRequestSeq ∧
    totalLatency 3 2 witnessRequestSeq (lruSchedule 3 2 witnessRequestSeq) ≤
      8 * 2 * 3 * optCost 3 2 witnessRequestSeq := by
  set r := witnessRequestSeq
  set e := lruSchedule 3 2 r
  -- Step 0 is a `Miss` (page `2 ∉ {0, 1}` and no prior misses).
  have hmiss0 : (exec 3 2 r e).status 0 = .miss := by
    have hnot_ev : ¬(1 ≤ 3 ∧ 3 ≤ 0 ∧ (exec 3 2 r e).status (0 - 3) = .miss) := by omega
    have hc1 : (exec 3 2 r e).cache 1 = initCache 2 4 := by
      rw [exec_cache_succ_of_not_miss (by decide : 0 < 13) hnot_ev, exec_cache_zero]
    have hnot_mem : r ⟨0, by decide⟩ ∉ (exec 3 2 r e).cache 1 := by
      rw [hc1, mem_initCache]; decide
    have hd_empty : ¬(matchingMissIndices 3 r (exec 3 2 r e).status 0 (by decide)).Nonempty := by
      rintro ⟨i, hi⟩
      obtain ⟨h1, _, hi0, _, _⟩ := mem_matchingMissIndices.mp hi
      omega
    rw [exec_status_eq (by decide : 0 < 13)]
    simp only [hnot_mem, hd_empty, ↓reduceIte]
  -- Step 1 requests page `2` again within `Z = 3` steps of step `0`, so it is a `DelayedHit`.
  have hdhit1 : (exec 3 2 r e).status 1 = .delayedHit :=
    (not_mem_cache_and_delayedHit_after_miss (Z := 3) (k := 2) (r := r) (e := e)
      1 (by decide)).2 0 (by decide) (by decide) (by decide) hmiss0 (by decide) rfl
  -- Every 4-element contiguous window of `r` contains at least 3 distinct pages, so every phase
  -- has length `≤ 3`, forcing at least `2` superphases since `13 > 4 * 3`.
  have hsp_ge2 : 2 ≤ (superphasesOf 3 2 r).length := by
    have hPpart := phases_isContiguousPartition (by decide : 1 ≤ 2) r
    have hQpart := superphasesOf_isContiguousPartition (k := 2) (by decide : 1 ≤ 3) r
    have hwin : ∀ a : ℕ, a + 4 ≤ 13 → 3 ≤ (phasePagesIn r a (a + 4)).card := by
      intro a ha
      have hcard_ge : ∀ p₁ p₂ p₃ : Fin 4, p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
          p₁ ∈ phasePagesIn r a (a + 4) → p₂ ∈ phasePagesIn r a (a + 4) →
          p₃ ∈ phasePagesIn r a (a + 4) → 3 ≤ (phasePagesIn r a (a + 4)).card := by
        intro p₁ p₂ p₃ h12 h13 h23 m1 m2 m3
        have hsub : ({p₁, p₂, p₃} : Finset (Fin 4)) ⊆ phasePagesIn r a (a + 4) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have h3 : ({p₁, p₂, p₃} : Finset (Fin 4)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp only [Finset.mem_singleton]; exact h23
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
        exact h3 ▸ Finset.card_le_card hsub
      have ha_le : a ≤ 9 := by omega
      interval_cases a
      · exact hcard_ge 2 3 0 (by decide) (by decide) (by decide)
          (mem_phasePagesIn.mpr ⟨⟨0, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨2, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨3, by decide⟩, by decide, by decide, rfl⟩)
      · exact hcard_ge 2 3 0 (by decide) (by decide) (by decide)
          (mem_phasePagesIn.mpr ⟨⟨1, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨2, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨3, by decide⟩, by decide, by decide, rfl⟩)
      · exact hcard_ge 3 0 1 (by decide) (by decide) (by decide)
          (mem_phasePagesIn.mpr ⟨⟨2, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨3, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨4, by decide⟩, by decide, by decide, rfl⟩)
      · exact hcard_ge 0 1 2 (by decide) (by decide) (by decide)
          (mem_phasePagesIn.mpr ⟨⟨3, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨4, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨5, by decide⟩, by decide, by decide, rfl⟩)
      · exact hcard_ge 1 2 3 (by decide) (by decide) (by decide)
          (mem_phasePagesIn.mpr ⟨⟨4, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨5, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨6, by decide⟩, by decide, by decide, rfl⟩)
      · exact hcard_ge 2 3 0 (by decide) (by decide) (by decide)
          (mem_phasePagesIn.mpr ⟨⟨5, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨6, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨7, by decide⟩, by decide, by decide, rfl⟩)
      · exact hcard_ge 3 0 1 (by decide) (by decide) (by decide)
          (mem_phasePagesIn.mpr ⟨⟨6, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨7, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨8, by decide⟩, by decide, by decide, rfl⟩)
      · exact hcard_ge 0 1 2 (by decide) (by decide) (by decide)
          (mem_phasePagesIn.mpr ⟨⟨7, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨8, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨9, by decide⟩, by decide, by decide, rfl⟩)
      · exact hcard_ge 1 2 3 (by decide) (by decide) (by decide)
          (mem_phasePagesIn.mpr ⟨⟨8, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨9, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨10, by decide⟩, by decide, by decide, rfl⟩)
      · exact hcard_ge 2 3 0 (by decide) (by decide) (by decide)
          (mem_phasePagesIn.mpr ⟨⟨9, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨10, by decide⟩, by decide, by decide, rfl⟩)
          (mem_phasePagesIn.mpr ⟨⟨11, by decide⟩, by decide, by decide, rfl⟩)
    have hphase_len_le : ∀ i (hi : i < (phases 2 r).length), (phases 2 r)[i].length ≤ 3 := by
      intro i hi
      by_contra hgt
      have hbd := hPpart.bounds hi
      have hlen_eq : (phases 2 r)[i].length = (phases 2 r)[i].stop - (phases 2 r)[i].start :=
        TimeInterval.length_eq _
      have h4 : (phases 2 r)[i].start + 4 ≤ (phases 2 r)[i].stop := by omega
      have hsub : phasePagesIn r (phases 2 r)[i].start ((phases 2 r)[i].start + 4) ⊆
          phasePagesIn r (phases 2 r)[i].start (phases 2 r)[i].stop := by
        intro p hp
        obtain ⟨u, hu1, hu2, rfl⟩ := mem_phasePagesIn.mp hp
        exact mem_phasePagesIn.mpr ⟨u, hu1, lt_of_lt_of_le hu2 h4, rfl⟩
      have hge3 := hwin (phases 2 r)[i].start (le_trans h4 hbd.2.2)
      have hle2 := card_phasePages_le (by decide : 1 ≤ 2) r hi
      have hcard := Finset.card_le_card hsub
      omega
    have hsum_len :
        ∑ i ∈ Finset.Ico 0 (phases 2 r).length, ((phases 2 r).getD i ⟨0, 0⟩).length = 13 := by
      have h1 := hPpart.sum_eq_Ico (fun _ ↦ 1)
      simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one, Nat.sub_zero] at h1
      refine Eq.trans ?_ h1
      refine (Finset.sum_bij (fun (i : Fin (phases 2 r).length) _ ↦ i.val) ?_ ?_ ?_ ?_).symm
      · intro i _; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, i.isLt⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro x hx; exact ⟨⟨x, (Finset.mem_Ico.mp hx).2⟩, Finset.mem_univ _, rfl⟩
      · intro i _
        have hget : (phases 2 r).getD i.val ⟨0, 0⟩ = (phases 2 r)[i.val] := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
        rw [hget, TimeInterval.length_eq]
        rfl
    by_contra hlt2
    have hne : superphasesOf 3 2 r ≠ [] := by
      intro hnil
      have hP0 : (phases 2 r).length = 0 := (hQpart.eq_of_nil hnil).symm
      have hPnil : phases 2 r = [] := List.eq_nil_of_length_eq_zero hP0
      have h013 : (0 : ℕ) = 13 := hPpart.eq_of_nil hPnil
      omega
    have hlen1 : (superphasesOf 3 2 r).length = 1 := by
      have hpos := List.length_pos_of_ne_nil hne
      omega
    have h0lt : 0 < (superphasesOf 3 2 r).length := by omega
    have hend := hQpart.endpoints hne
    have hQ0_start : (superphasesOf 3 2 r)[0].start = 0 := hend.1
    have hQ0_stop : (superphasesOf 3 2 r)[0].stop = (phases 2 r).length := by
      have hsub : (superphasesOf 3 2 r).length - 1 = 0 := by omega
      simpa only [hsub] using hend.2
    have hsum_le := superphasesOf_sum_min_le (by decide : 1 ≤ 3) r h0lt
    rw [hQ0_start, hQ0_stop] at hsum_le
    have hmin_eq :
        ∑ i ∈ Finset.Ico 0 (phases 2 r).length, min 3 ((phases 2 r).getD i ⟨0, 0⟩).length =
          ∑ i ∈ Finset.Ico 0 (phases 2 r).length, ((phases 2 r).getD i ⟨0, 0⟩).length := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < (phases 2 r).length := (Finset.mem_Ico.mp hi).2
      have hget : (phases 2 r).getD i ⟨0, 0⟩ = (phases 2 r)[i] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
      rw [hget]
      exact Nat.min_eq_right (hphase_len_le i hi_lt)
    rw [hmin_eq, hsum_len] at hsum_le
    omega
  have hopt_ge : 3 ≤ optCost 3 2 r := by
    rw [← totalLatency_optPolicy 3 2 r]
    refine delay_le_totalLatency_of_exists_not_in_initCache ⟨⟨0, by decide⟩, ?_⟩
    simp only [mem_initCache, r, witnessRequestSeq]
    decide
  exact ⟨validSchedule_lruSchedule 3 2 r,
    isLRUSchedule_lruSchedule 3 2 r,
    isMarking_lruSchedule (by decide) (by decide) r,
    hmiss0, hdhit1, hsp_ge2, hopt_ge,
    lru_totalLatency_le_eight_mul_optCost (by decide) (by decide) (by decide) r⟩

end Papers.arxiv_2501_16535
