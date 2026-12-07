module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunther Bidlingmaier, "Greedy
   Minimum-Energy Scheduling", arXiv:2307.00949, https://arxiv.org/abs/2307.00949. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00949.RealignmentDefs
import Mathlib.Tactic.Linarith

/-!
# Single-Step Realignment Invariant Preservation

This file proves the four inductive transition cases of Lemma `lemma:invariant`
(`main.tex:867–976`), together with single-step preservation of engagement times
(`lemma:engagements`) and auxiliary busy-slot bounds:

- `closeValley_preserves_inv` (Cases 1–3).
- `finishProc_preserves_inv` (Case 4).

## References

* Gunther Bidlingmaier, *Greedy Minimum-Energy Scheduling*, `arXiv:2307.00949`.
-/

public section

namespace Papers.arxiv_2307_00949

/-! ### Single-Step Invariant Preservation: `closeValley` (Cases 1–3) & `finishProc` (Case 4) -/

/-- **Cases 1–3 of Lemma `lemma:invariant` + Lemma `lemma:engagements` + auxiliary slot bound**:
closing a valley `V'` of `C_{crit(W)}` (for a parent valley `W` with `crit(W) ≥ 2`, `critProc st W
= k`, `V' ⊆ W`, `V'` disjoint from `st.closedOn k`, and `0 < st.sup V'`) preserves `RealignInv`.
-/
theorem closeValley_preserves_inv {J : Type*} [Fintype J] {I : Instance J}
    {C : CriticalSetFamily I} {st₀ st : RealignState I}
    (hinv : RealignInv C st₀ st)
    {k : ℕ} (hk_eq : k = st.curProc) (hk1 : 1 ≤ k) (hkm : k ≤ I.numProcs)
    {W V' : TimeInterval I.horizon}
    (hW : C.IsValley W) (hW2 : 2 ≤ C.critInterval W)
    (hkW : critProc st W = k)
    (hV'of : C.IsValleyOf (C.critInterval W) V') (hV'W : V'.toFinset ⊆ W.toFinset)
    (hV'_disj : ∀ U ∈ st.closedOn k, Disjoint U.toFinset V'.toFinset)
    (hV'_sup : 0 < st.sup V') :
    RealignInv C st₀ (closeValley st k hk1 hkm V') := by
  let st' := closeValley st k hk1 hkm V'
  change RealignInv C st₀ st'
  have hV'_val_crit := C.isValley_and_crit_lt_of_isValleyOf (by omega : 1 ≤ C.critInterval W) hV'of
  have hV'_val : C.IsValley V' := hV'_val_crit.1
  have hV'_crit_lt : C.critInterval V' < C.critInterval W := hV'_val_crit.2
  have hV'_not_mem : V' ∉ st.closedOn k := fun hmem ↦
    Finset.disjoint_left.mp (hV'_disj V' hmem) V'.lo_mem_toFinset V'.lo_mem_toFinset
  have hV'_unclosed_all : ∀ t ∈ V'.toFinset, ∀ U ∈ st.closedOn st.curProc, t ∉ U.toFinset := by
    intro t ht U hU htU
    rw [← hk_eq] at hU
    exact Finset.disjoint_left.mp (hV'_disj U hU) htU ht
  have hV'_neighbors : (∀ h : 0 < V'.lo.val, 2 ≤ C.crit ⟨V'.lo.val - 1, by omega⟩) ∧
      (∀ h : V'.hi.val + 1 ≤ I.horizon, 2 ≤ C.crit ⟨V'.hi.val + 1, by omega⟩) := by
    have hidle := isIdleInterval_iff.mp hV'of.1
    refine ⟨fun hpos ↦ ?_, fun hlt_d ↦ ?_⟩
    · have hmem : (⟨V'.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∈ C.set (C.critInterval W) := by
        simpa using hidle.2.1 hpos
      have := (C.mem_set_iff_le_crit (by omega) _).mp hmem
      omega
    · have hmem : (⟨V'.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∈ C.set (C.critInterval W) := by
        simpa using hidle.2.2 hlt_d
      have := (C.mem_set_iff_le_crit (by omega) _).mp hmem
      omega
  have hV'_jobs_pos : 0 < (valleyJobs (pltrSchedule I) V').card := by
    have hsup_le := hinv.sup_le_sub V' hV'_val
    omega
  -- Helper: `st'` field characterizations.
  have hcur_eq : st'.curProc = st.curProc := closeValley_curProc st k hk1 hkm V'
  have hsup_eq' : st'.sup = st.sup := closeValley_sup st k hk1 hkm V'
  have hclosed_k : st'.closedOn k = insert V' (st.closedOn k) := by
    rw [closeValley_closedOn, Function.update_self]
  have hclosed_ne : ∀ j, j ≠ k → st'.closedOn j = st.closedOn j := fun j hj ↦ by
    rw [closeValley_closedOn, Function.update_of_ne hj]
  -- Helper: `st'.busy` at `t` inside/outside `V'`.
  have hbusy_in : ∀ p t, t ∈ V'.toFinset → st'.busy p t = closeSlot st.busy k hk1 hkm t p :=
    fun p t ht ↦ by rw [closeValley_busy, ite_eq_left ht]
  have hbusy_out : ∀ p t, t ∉ V'.toFinset → st'.busy p t = st.busy p t :=
    fun p t ht ↦ by rw [closeValley_busy, ite_eq_right ht]
  -- Helper: `totalClosedAt st' t` vs `totalClosedAt st t`.
  have htotalClosed_out : ∀ t, t ∉ V'.toFinset → totalClosedAt st' t = totalClosedAt st t := by
    intro t ht
    rw [totalClosedAt_eq_card, totalClosedAt_eq_card]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    by_cases hjk : j = k
    · subst hjk
      simp [hclosed_k, ht]
    · simp [hclosed_ne j hjk]
  have htotalClosed_in : ∀ t, t ∈ V'.toFinset → totalClosedAt st' t = totalClosedAt st t + 1 := by
    intro t ht
    let S := (Finset.Icc 1 I.numProcs).filter fun j ↦ ∃ U ∈ st.closedOn j, t ∈ U.toFinset
    let S' := (Finset.Icc 1 I.numProcs).filter fun j ↦ ∃ U ∈ st'.closedOn j, t ∈ U.toFinset
    have hk_not_S : k ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc, not_and, not_exists]
      intro _ U hU
      exact hV'_unclosed_all t ht U (hk_eq ▸ hU)
    have hS'_eq : S' = insert k S := by
      ext j
      simp only [S', S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      by_cases hjk : j = k
      · subst hjk
        simp [hk1, hkm, hclosed_k, ht]
      · simp [hjk, hclosed_ne j hjk]
    rw [totalClosedAt_eq_card, totalClosedAt_eq_card]
    change S'.card = S.card + 1
    rw [hS'_eq, Finset.card_insert_of_notMem hk_not_S]
  -- Helper: `busy_above_unclosed` for `st'`.
  have hbusy_above' : ∀ t (p : Fin I.numProcs),
      st'.curProc < p.val + 1 → st'.busy p t = true →
      (∀ U ∈ st'.closedOn (p.val + 1), t ∉ U.toFinset) →
      ∀ q : Fin I.numProcs, q.val + 1 ≤ st'.curProc → st'.busy q t = true := by
    intro t p hgt hp huncl q hqk
    rw [hcur_eq] at hgt hqk
    have hp_ne : p.val + 1 ≠ k := by omega
    rw [hclosed_ne (p.val + 1) hp_ne] at huncl
    have hp_st : st.busy p t = true := by
      by_cases ht : t ∈ V'.toFinset
      · rw [hbusy_in p t ht, closeSlot_of_gt hk1 hkm t (by omega)] at hp
        exact hp
      · rwa [hbusy_out p t ht] at hp
    have hall := hinv.busy_above_unclosed t p hgt hp_st huncl
    by_cases ht : t ∈ V'.toFinset
    · rw [hbusy_in q t ht, closeSlot_of_busy hk1 hkm (hall ⟨k - 1, by omega⟩ (by dsimp; omega))]
      exact hall q hqk
    · rw [hbusy_out q t ht]
      exact hall q hqk
  -- Helper: `stair_unclosed` for `st'`.
  have hstair_uncl' : ∀ t, (∀ U ∈ st'.closedOn st'.curProc, t ∉ U.toFinset) →
      ∀ (p₁ p₂ : Fin I.numProcs), p₁ ≤ p₂ → p₂.val + 1 ≤ st'.curProc →
        st'.busy p₂ t = true → st'.busy p₁ t = true := by
    intro t huncl p₁ p₂ hle hp₂ hbusy₂
    rw [hcur_eq] at huncl hp₂
    have hV'_mem_cur : V' ∈ st'.closedOn st.curProc := by
      rw [← hk_eq, hclosed_k]
      exact Finset.mem_insert_self _ _
    have ht_notV' : t ∉ V'.toFinset := huncl V' hV'_mem_cur
    rw [hbusy_out p₂ t ht_notV'] at hbusy₂
    rw [hbusy_out p₁ t ht_notV']
    refine hinv.stair_unclosed t (fun U hU ↦ huncl U ?_) p₁ p₂ hle hp₂ hbusy₂
    rw [← hk_eq, hclosed_k]
    exact Finset.mem_insert_of_mem (hk_eq ▸ hU)
  -- Helper: `stair_below` for `st'`.
  have hstair_below' : ∀ t (p₁ p₂ : Fin I.numProcs), p₁ ≤ p₂ → p₂.val + 1 < st'.curProc →
      st'.busy p₂ t = true → st'.busy p₁ t = true := by
    intro t p₁ p₂ hle hp₂ hbusy₂
    rw [hcur_eq] at hp₂
    by_cases ht : t ∈ V'.toFinset
    · rw [hbusy_in p₂ t ht] at hbusy₂
      rw [hbusy_in p₁ t ht]
      exact closeSlot_stair_below hk1 hkm t
        (fun q₁ q₂ hq hq2 ↦ hinv.stair_below t q₁ q₂ hq (by omega)) p₁ p₂ hle (by omega) hbusy₂
    · rw [hbusy_out p₂ t ht] at hbusy₂
      rw [hbusy_out p₁ t ht]
      exact hinv.stair_below t p₁ p₂ hle hp₂ hbusy₂
  -- Helper: `totalClosedAt st' t ≤ 2 * vol(t)`.
  have htotalClosed_le' :
      ∀ t, totalClosedAt st' t ≤ 2 * busyCount (pltrSchedule I).busyPattern t := by
    intro t
    by_cases ht : t ∈ V'.toFinset
    · rw [htotalClosed_in t ht]
      have hpast_le : totalClosedAt st t ≤ closedPastCount st V' := by
        rw [totalClosedAt_eq_card, closedPastCount_eq_card]
        refine Finset.card_le_card fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        obtain ⟨⟨hj1, hjm⟩, U, hU, htU⟩ := hj
        have hj_gt : st.curProc < j := by
          by_contra hle
          rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | rfl
          · rw [hinv.closedOn_empty_lt j hlt] at hU
            exact Finset.notMem_empty U hU
          · exact hV'_unclosed_all t ht U hU htU
        exact ⟨⟨by omega, hjm⟩, U, hU, ⟨t, Finset.mem_inter.mpr ⟨htU, ht⟩⟩⟩
      have hsup_le := hinv.sup_le_sub V' hV'_val
      have hj_le_vol := card_valleyJobs_le_busyCount (S := pltrSchedule I) V' ht
      omega
    · rw [htotalClosed_out t ht]
      exact hinv.totalClosedAt_le t
  -- Helper: `busyCount` bounds for `st'`.
  have hbusyCount_ge' : ∀ t, busyCount (pltrSchedule I).busyPattern t ≤ busyCount st'.busy t := by
    intro t
    by_cases ht : t ∈ V'.toFinset
    · have hbc := busyCount_closeSlot st.busy k hk1 hkm t
      have heq : busyCount st'.busy t =
          busyCount (fun p s ↦
            if s = t then closeSlot st.busy k hk1 hkm t p else st.busy p s) t := by
        rw [busyCount_eq_card, busyCount_eq_card]
        congr 1
        ext p
        simp [hbusy_in p t ht]
      rw [heq]
      exact le_trans (hinv.busyCount_ge_pltr t) hbc.1
    · have heq : busyCount st'.busy t = busyCount st.busy t := by
        rw [busyCount_eq_card, busyCount_eq_card]
        congr 1
        ext p
        simp [hbusy_out p t ht]
      rw [heq]
      exact hinv.busyCount_ge_pltr t
  have hbusyCount_le' : ∀ t, busyCount st'.busy t ≤
      max (busyCount (augPattern C) t) (totalClosedAt st' t) := by
    intro t
    by_cases ht : t ∈ V'.toFinset
    · have hbc := busyCount_closeSlot st.busy k hk1 hkm t
      have heq : busyCount st'.busy t =
          busyCount (fun p s ↦
            if s = t then closeSlot st.busy k hk1 hkm t p else st.busy p s) t := by
        rw [busyCount_eq_card, busyCount_eq_card]
        congr 1
        ext p
        simp [hbusy_in p t ht]
      rw [heq, htotalClosed_in t ht]
      by_cases hex : ∃ q : Fin I.numProcs, q.val + 1 ≤ k ∧ st.busy q t = true
      · rw [hbc.2.1 hex]
        exact le_trans (hinv.busyCount_le_max t) (max_le_max_left _ (Nat.le_succ _))
      · push Not at hex
        have hall_false : ∀ q : Fin I.numProcs, q.val + 1 ≤ k → st.busy q t = false :=
          fun q hqk ↦ Bool.eq_false_iff.mpr (hex q hqk)
        rw [hbc.2.2 hall_false]
        -- Every busy processor `p` with `p.val + 1 > k` must have closed a valley covering `t`!
        have habove_le : ((Finset.univ : Finset (Fin I.numProcs)).filter fun p ↦
            k < p.val + 1 ∧ st.busy p t = true).card ≤ totalClosedAt st t := by
          rw [totalClosedAt_eq_card]
          refine Finset.card_le_card_of_injOn (fun p : Fin I.numProcs ↦ p.val + 1) ?_ ?_
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_Icc] at hp ⊢
            refine ⟨⟨Nat.succ_pos _, p.isLt⟩, ?_⟩
            by_contra hnone
            push Not at hnone
            have hpk_true := hinv.busy_above_unclosed t p (by omega) hp.2 hnone
              ⟨k - 1, by omega⟩ (by dsimp; omega)
            have hpk_false := hall_false ⟨k - 1, by omega⟩ (by dsimp; omega)
            rw [hpk_false] at hpk_true
            exact absurd hpk_true (by decide)
          · intro p₁ _ p₂ _ h
            dsimp only at h
            exact Fin.ext (by omega)
        exact le_trans (Nat.add_le_add_right habove_le 1) (le_max_right _ _)
    · have heq : busyCount st'.busy t = busyCount st.busy t := by
        rw [busyCount_eq_card, busyCount_eq_card]
        congr 1
        ext p
        simp [hbusy_out p t ht]
      rw [heq, htotalClosed_out t ht]
      exact hinv.busyCount_le_max t
  -- Helper: Case 1–3 critical processor comparison for any valley `V` with `2 ≤ crit(V)`.
  -- Case 1: `V ⊆ V' → critProc st' V + 1 ≤ critProc st V` (or both 0).
  have hcase1 : ∀ V : TimeInterval I.horizon, C.IsValley V → V.toFinset ⊆ V'.toFinset →
      (critProc st' V = 0 ∨ critProc st' V + 1 ≤ critProc st V) := by
    intro V hV hVV'
    by_cases h0 : critProc st' V = 0
    · exact Or.inl h0
    · right
      set k' := critProc st' V
      have hk'_pos : 1 ≤ k' := by omega
      obtain ⟨hk'_bnd, hk'_le_cur, hk'_uncl, B', hB', hB'V⟩ :=
        critProc_eligible_of_pos (st := st') (V := V) hk'_pos
      have hk'_lt_k : k' < k := by
        by_contra hge
        have hle_st : k' ≤ st.curProc := hcur_eq ▸ hk'_le_cur
        have hkeq : k' = k := by omega
        have hmemV' : V' ∈ st'.closedOn k' := by
          rw [hkeq, hclosed_k]
          exact Finset.mem_insert_self _ _
        exact hk'_uncl V' hmemV' hVV'
      let p' : Fin I.numProcs := ⟨k' - 1, by omega⟩
      let pNext : Fin I.numProcs := ⟨k', by omega⟩
      have hp'_val : p'.val = k' - 1 := rfl
      have hpNext_val : pNext.val = k' := rfl
      -- Every slot in `B'` has `st.busy pNext s = true`.
      have hB'_next : ∀ s ∈ B'.toFinset, st.busy pNext s = true := by
        intro s hs
        have hsV' : s ∈ V'.toFinset := hVV' (hB'V hs)
        have hs_true : st'.busy p' s = true := hB'.1 s hs
        rw [hbusy_in p' s hsV'] at hs_true
        have hsurv := (closeSlot_survive_iff_next_busy hk1 hkm s
          (fun q₁ q₂ hq hq2 ↦ hinv.stair_unclosed s (hV'_unclosed_all s hsV') q₁ q₂ hq (by omega))
          (by omega)).mp hs_true
        have hp_eq : (⟨p'.val + 1, by omega⟩ : Fin I.numProcs) = pNext :=
          Fin.ext (by dsimp; omega)
        rwa [← hp_eq]
      obtain ⟨B'', ⟨hB''_busy, hlo_B''⟩, _⟩ :=
        existsUnique_isBusyInterval_of_busy (hB'_next B'.lo B'.lo_mem_toFinset)
      -- `B' ⊆ B''` since `st.busy pNext = true` on all of `B'`.
      have hB'_sub_B'' : B'.toFinset ⊆ B''.toFinset := by
        have hlo_le : B''.lo ≤ B'.lo := ((TimeInterval.mem_toFinset_iff B'').mp hlo_B'').1
        have hhi_ge : B'.hi ≤ B''.hi := by
          by_contra hlt
          have hlt' : B''.hi.val < B'.hi.val := lt_of_not_ge hlt
          have hlt_d : B''.hi.val + 1 ≤ I.horizon := by omega
          have hmemB' : (⟨B''.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∈ B'.toFinset := by
            rw [TimeInterval.mem_toFinset_iff]
            have h1 : B'.lo.val ≤ B''.hi.val := ((TimeInterval.mem_toFinset_iff B'').mp hlo_B'').2
            exact ⟨show B'.lo.val ≤ B''.hi.val + 1 by omega,
              show B''.hi.val + 1 ≤ B'.hi.val by omega⟩
          have ht := hB'_next _ hmemB'
          have hf := hB''_busy.2.2 hlt_d
          rw [hf] at ht
          exact absurd ht (by decide)
        intro s hs
        rw [TimeInterval.mem_toFinset_iff] at hs ⊢
        exact ⟨le_trans hlo_le hs.1, le_trans hs.2 hhi_ge⟩
      -- Show `B'' ⊆ V` (otherwise `B'` could be extended on `p'` in `st'`, contradiction!).
      have hB''_sub_V : B''.toFinset ⊆ V.toFinset := by
        have hlo_V : V.lo ≤ B''.lo := by
          by_contra hlt
          have hlt' : B''.lo.val < V.lo.val := lt_of_not_ge hlt
          have hB'lo_ge : V.lo.val ≤ B'.lo.val :=
            ((TimeInterval.mem_toFinset_iff V).mp (hB'V B'.lo_mem_toFinset)).1
          have hpos_B' : 0 < B'.lo.val := by omega
          let t₀ : Fin (I.horizon + 1) := ⟨B'.lo.val - 1, by omega⟩
          have ht₀_B'' : t₀ ∈ B''.toFinset := by
            rw [TimeInterval.mem_toFinset_iff]
            have h1 : B'.lo.val ≤ B''.hi.val := ((TimeInterval.mem_toFinset_iff B'').mp hlo_B'').2
            exact ⟨show B''.lo.val ≤ B'.lo.val - 1 by omega,
              show B'.lo.val - 1 ≤ B''.hi.val by omega⟩
          have ht₀_next : st.busy pNext t₀ = true := hB''_busy.1 t₀ ht₀_B''
          have ht₀_uncl : ∀ U ∈ st.closedOn st.curProc, t₀ ∉ U.toFinset := by
            intro U hU
            by_cases ht₀V' : t₀ ∈ V'.toFinset
            · exact hV'_unclosed_all t₀ ht₀V' U hU
            · have hV'lo_eq : V'.lo.val = B'.lo.val := by
                have h1 : V'.lo.val ≤ B'.lo.val :=
                  ((TimeInterval.mem_toFinset_iff V').mp (hVV' (hB'V B'.lo_mem_toFinset))).1
                have h2 : B'.lo.val ≤ V'.hi.val :=
                  ((TimeInterval.mem_toFinset_iff V').mp (hVV' (hB'V B'.lo_mem_toFinset))).2
                by_contra hne
                exact ht₀V' ((TimeInterval.mem_toFinset_iff V').mpr
                  ⟨show V'.lo.val ≤ B'.lo.val - 1 by omega,
                   show B'.lo.val - 1 ≤ V'.hi.val by omega⟩)
              have ht₀_eq : t₀ = ⟨V'.lo.val - 1, by omega⟩ := Fin.ext (by simp [t₀, hV'lo_eq])
              rw [ht₀_eq]
              exact not_mem_disjoint_valley_of_pred_lo C (hinv.closedOn_props _ U hU).1 hV'_val
                (hV'_disj U (hk_eq ▸ hU)) (by omega)
          have ht₀_p'_st' : st'.busy p' t₀ = true := by
            by_cases ht₀V' : t₀ ∈ V'.toFinset
            · rw [hbusy_in p' t₀ ht₀V']
              have hp_eq : (⟨p'.val + 1, by omega⟩ : Fin I.numProcs) = pNext :=
                Fin.ext (by dsimp; omega)
              exact (closeSlot_survive_iff_next_busy hk1 hkm t₀
                (fun q₁ q₂ hq hq2 ↦ hinv.stair_unclosed t₀ ht₀_uncl q₁ q₂ hq (by omega))
                (by omega)).mpr (hp_eq.symm ▸ ht₀_next)
            · rw [hbusy_out p' t₀ ht₀V']
              exact hinv.stair_unclosed t₀ ht₀_uncl p' pNext (show p'.val ≤ pNext.val by omega)
                (by omega) ht₀_next
          have hfalse := hB'.2.1 hpos_B'
          rw [hfalse] at ht₀_p'_st'
          exact absurd ht₀_p'_st' (by decide)
        have hhi_V : B''.hi ≤ V.hi := by
          by_contra hlt
          have hlt' : V.hi.val < B''.hi.val := lt_of_not_ge hlt
          have hB'hi_le : B'.hi.val ≤ V.hi.val :=
            ((TimeInterval.mem_toFinset_iff V).mp (hB'V B'.hi_mem_toFinset)).2
          have hlt_B' : B'.hi.val + 1 ≤ I.horizon := by omega
          let t₀ : Fin (I.horizon + 1) := ⟨B'.hi.val + 1, by omega⟩
          have ht₀_B'' : t₀ ∈ B''.toFinset := by
            rw [TimeInterval.mem_toFinset_iff]
            have h1 : B''.lo.val ≤ B'.hi.val :=
              ((TimeInterval.mem_toFinset_iff B'').mp (hB'_sub_B'' B'.hi_mem_toFinset)).1
            exact ⟨show B''.lo.val ≤ B'.hi.val + 1 by omega,
              show B'.hi.val + 1 ≤ B''.hi.val by omega⟩
          have ht₀_next : st.busy pNext t₀ = true := hB''_busy.1 t₀ ht₀_B''
          have ht₀_uncl : ∀ U ∈ st.closedOn st.curProc, t₀ ∉ U.toFinset := by
            intro U hU
            by_cases ht₀V' : t₀ ∈ V'.toFinset
            · exact hV'_unclosed_all t₀ ht₀V' U hU
            · have hV'hi_eq : V'.hi.val = B'.hi.val := by
                have h1 : V'.lo.val ≤ B'.hi.val :=
                  ((TimeInterval.mem_toFinset_iff V').mp (hVV' (hB'V B'.hi_mem_toFinset))).1
                have h2 : B'.hi.val ≤ V'.hi.val :=
                  ((TimeInterval.mem_toFinset_iff V').mp (hVV' (hB'V B'.hi_mem_toFinset))).2
                by_contra hne
                exact ht₀V' ((TimeInterval.mem_toFinset_iff V').mpr
                  ⟨show V'.lo.val ≤ B'.hi.val + 1 by omega,
                   show B'.hi.val + 1 ≤ V'.hi.val by omega⟩)
              have ht₀_eq : t₀ = ⟨V'.hi.val + 1, by omega⟩ := Fin.ext (by simp [t₀, hV'hi_eq])
              rw [ht₀_eq]
              exact not_mem_disjoint_valley_of_succ_hi C (hinv.closedOn_props _ U hU).1 hV'_val
                (hV'_disj U (hk_eq ▸ hU)) (by omega)
          have ht₀_p'_st' : st'.busy p' t₀ = true := by
            by_cases ht₀V' : t₀ ∈ V'.toFinset
            · rw [hbusy_in p' t₀ ht₀V']
              have hp_eq : (⟨p'.val + 1, by omega⟩ : Fin I.numProcs) = pNext :=
                Fin.ext (by dsimp; omega)
              exact (closeSlot_survive_iff_next_busy hk1 hkm t₀
                (fun q₁ q₂ hq hq2 ↦ hinv.stair_unclosed t₀ ht₀_uncl q₁ q₂ hq (by omega))
                (by omega)).mpr (hp_eq.symm ▸ ht₀_next)
            · rw [hbusy_out p' t₀ ht₀V']
              exact hinv.stair_unclosed t₀ ht₀_uncl p' pNext (show p'.val ≤ pNext.val by omega)
                (by omega) ht₀_next
          have hfalse := hB'.2.2 hlt_B'
          rw [hfalse] at ht₀_p'_st'
          exact absurd ht₀_p'_st' (by decide)
        intro s hs
        rw [TimeInterval.mem_toFinset_iff] at hs ⊢
        exact ⟨le_trans hlo_V hs.1, le_trans hs.2 hhi_V⟩
      -- Hence `k' + 1` is eligible for `V` in `st`!
      have huncl_next : ∀ U ∈ st.closedOn (k' + 1), ¬ V.toFinset ⊆ U.toFinset := by
        intro U hU hVU
        by_cases heqk : k' + 1 = k
        · rw [heqk] at hU
          exact Finset.disjoint_left.mp (hV'_disj U hU) (hVU V.lo_mem_toFinset)
            (hVV' V.lo_mem_toFinset)
        · rw [hinv.closedOn_empty_lt (k' + 1) (by omega)] at hU
          exact Finset.notMem_empty U hU
      have hp_eq : (⟨(k' + 1) - 1, by omega⟩ : Fin I.numProcs) = pNext :=
        Fin.ext (by dsimp [pNext])
      exact le_critProc_of_eligible ⟨⟨by omega, by omega⟩, by omega, huncl_next,
        B'', hp_eq.symm ▸ hB''_busy, hB''_sub_V⟩
  -- Case 2: `V' ⊂ V` (i.e. `V' ⊆ V` and `V' ≠ V`) → `critProc st V = k ≥ critProc st' V`.
  have hcase2 : ∀ V : TimeInterval I.horizon, C.IsValley V → V'.toFinset ⊆ V.toFinset →
      V' ≠ V → critProc st V = k ∧ critProc st' V ≤ k := by
    intro V hV hV'V hne
    have hcrit_lt : C.critInterval V' < C.critInterval V := by
      have hle := C.critInterval_mono hV'V
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exact absurd (C.isValley_eq_of_inter_of_crit_eq hV'_val hV
          ⟨V'.lo, Finset.mem_inter.mpr ⟨V'.lo_mem_toFinset, hV'V V'.lo_mem_toFinset⟩⟩ heq) hne
    have hWV : W.toFinset ⊆ V.toFinset := by
      have hinter : (W.toFinset ∩ V.toFinset).Nonempty :=
        ⟨V'.lo, Finset.mem_inter.mpr ⟨hV'W V'.lo_mem_toFinset, hV'V V'.lo_mem_toFinset⟩⟩
      have hcritW_le : C.critInterval W ≤ C.critInterval V := by
        by_contra hgt
        have hlt_VW : C.critInterval V < C.critInterval W := not_le.mp hgt
        have hVW_sub : V.toFinset ⊆ W.toFinset :=
          C.subset_isValley_of_inter hW (by rwa [Finset.inter_comm]) (le_of_lt hlt_VW)
        obtain ⟨U, ⟨hU_ch, hVU⟩, hU_uniq⟩ := C.existsUnique_childValley_supset hVW_sub hlt_VW
        have hV'_ch : C.IsChildValley W V' := C.isChildValley_of_isValleyOf hV'W hV'of
        have hU_eq : U = V' := by
          by_contra hne'
          exact Finset.disjoint_left.mp (IsIdleInterval.disjoint_of_ne hU_ch hV'_ch hne')
            (hVU (hV'V V'.lo_mem_toFinset)) V'.lo_mem_toFinset
        rw [hU_eq] at hVU
        exact hne (TimeInterval.toFinset_injective (Finset.Subset.antisymm hV'V hVU))
      exact C.subset_isValley_of_inter hV hinter hcritW_le
    have hkV_ge : k ≤ critProc st V := by
      rw [← hkW]
      refine critProc_mono_of_unclosed hWV ?_
      rw [hkW]
      intro U hU hVU
      exact Finset.disjoint_left.mp (hV'_disj U hU) (hVU (hV'V V'.lo_mem_toFinset))
        V'.lo_mem_toFinset
    have hkV_le : critProc st V ≤ k := hk_eq ▸ critProc_le_curProc st V
    have hk'V_le : critProc st' V ≤ k := by
      have := critProc_le_curProc st' V
      omega
    exact ⟨le_antisymm hkV_le hkV_ge, hk'V_le⟩
  -- Case 3: `Disjoint V' V` → `critProc st' V = critProc st V`.
  have hcase3 : ∀ V : TimeInterval I.horizon, C.IsValley V → Disjoint V'.toFinset V.toFinset →
      critProc st' V = critProc st V := by
    intro V hV hdisj
    have hnot_lo : ∀ h : 0 < V.lo.val, (⟨V.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∉
        V'.toFinset := fun h ↦ not_mem_disjoint_valley_of_pred_lo C hV'_val hV hdisj h
    have hnot_hi : ∀ h : V.hi.val + 1 ≤ I.horizon,
        (⟨V.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∉ V'.toFinset :=
      fun h ↦ not_mem_disjoint_valley_of_succ_hi C hV'_val hV hdisj h
    have hsame_busy : ∀ p (B : TimeInterval I.horizon), B.toFinset ⊆ V.toFinset →
        (IsBusyInterval (st'.busy p) B ↔ IsBusyInterval (st.busy p) B) := by
      intro p B hBV
      have hB_out : ∀ s ∈ B.toFinset, s ∉ V'.toFinset := fun s hs ↦
        Finset.disjoint_right.mp hdisj (hBV hs)
      have hlo_out : ∀ h : 0 < B.lo.val,
          (⟨B.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∉ V'.toFinset := by
        intro hpos
        by_cases heq : B.lo = V.lo
        · have hfin : (⟨B.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) =
              ⟨V.lo.val - 1, by omega⟩ := Fin.ext (by simp [heq])
          rw [hfin]
          exact hnot_lo (by rw [← heq]; exact hpos)
        · have h1 : V.lo.val ≤ B.lo.val :=
            ((TimeInterval.mem_toFinset_iff V).mp (hBV B.lo_mem_toFinset)).1
          have h2 : B.lo.val ≤ V.hi.val :=
            ((TimeInterval.mem_toFinset_iff V).mp (hBV B.lo_mem_toFinset)).2
          have hlt : V.lo.val < B.lo.val := lt_of_le_of_ne h1 (fun h ↦ heq (Fin.ext h.symm))
          exact Finset.disjoint_right.mp hdisj ((TimeInterval.mem_toFinset_iff V).mpr
            ⟨show V.lo.val ≤ B.lo.val - 1 by omega, show B.lo.val - 1 ≤ V.hi.val by omega⟩)
      have hhi_out : ∀ h : B.hi.val + 1 ≤ I.horizon,
          (⟨B.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∉ V'.toFinset := by
        intro hlt_d
        by_cases heq : B.hi = V.hi
        · have hfin : (⟨B.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) =
              ⟨V.hi.val + 1, by omega⟩ := Fin.ext (by simp [heq])
          rw [hfin]
          exact hnot_hi (by rw [← heq]; exact hlt_d)
        · have h1 : V.lo.val ≤ B.hi.val :=
            ((TimeInterval.mem_toFinset_iff V).mp (hBV B.hi_mem_toFinset)).1
          have h2 : B.hi.val ≤ V.hi.val :=
            ((TimeInterval.mem_toFinset_iff V).mp (hBV B.hi_mem_toFinset)).2
          have hlt : B.hi.val < V.hi.val := lt_of_le_of_ne h2 (fun h ↦ heq (Fin.ext h))
          exact Finset.disjoint_right.mp hdisj ((TimeInterval.mem_toFinset_iff V).mpr
            ⟨show V.lo.val ≤ B.hi.val + 1 by omega, show B.hi.val + 1 ≤ V.hi.val by omega⟩)
      constructor <;> rintro ⟨h1, h2, h3⟩
      · refine ⟨fun s hs ↦ by rw [← hbusy_out p s (hB_out s hs)]; exact h1 s hs,
          fun hpos ↦ by rw [← hbusy_out p _ (hlo_out hpos)]; exact h2 hpos,
          fun hlt_d ↦ by rw [← hbusy_out p _ (hhi_out hlt_d)]; exact h3 hlt_d⟩
      · refine ⟨fun s hs ↦ by rw [hbusy_out p s (hB_out s hs)]; exact h1 s hs,
          fun hpos ↦ by rw [hbusy_out p _ (hlo_out hpos)]; exact h2 hpos,
          fun hlt_d ↦ by rw [hbusy_out p _ (hhi_out hlt_d)]; exact h3 hlt_d⟩
    have helig_iff : ∀ j, IsEligibleProc st' V j ↔ IsEligibleProc st V j := by
      intro j
      constructor <;> rintro ⟨hj, hcur, huncl, B, hB, hBV⟩
      · refine ⟨hj, hcur_eq ▸ hcur, fun U hU ↦ ?_, B, (hsame_busy _ B hBV).mp hB, hBV⟩
        by_cases hjk : j = k
        · subst hjk
          exact huncl U (by rw [hclosed_k]; exact Finset.mem_insert_of_mem hU)
        · exact huncl U (by rw [hclosed_ne j hjk]; exact hU)
      · refine ⟨hj, hcur_eq.symm ▸ hcur, fun U hU ↦ ?_, B, (hsame_busy _ B hBV).mpr hB, hBV⟩
        by_cases hjk : j = k
        · subst hjk
          rw [hclosed_k] at hU
          rcases Finset.mem_insert.mp hU with rfl | hU_old
          · intro hsub
            exact Finset.disjoint_left.mp hdisj (hsub V.lo_mem_toFinset) V.lo_mem_toFinset
          · exact huncl U hU_old
        · rw [hclosed_ne j hjk] at hU
          exact huncl U hU
    apply le_antisymm
    · by_cases h0 : critProc st' V = 0
      · omega
      · exact le_critProc_of_eligible ((helig_iff _).mp (critProc_eligible_of_pos (by omega)))
    · by_cases h0 : critProc st V = 0
      · omega
      · exact le_critProc_of_eligible ((helig_iff _).mpr (critProc_eligible_of_pos (by omega)))
  -- Helper: `engagements_sub_aug` for `st'`.
  have heng_sub' : ∀ t (p : Fin I.numProcs), IsEngagement (st'.busy p) t →
      ∃ q : Fin I.numProcs, IsEngagement (augPattern C q) t := by
    intro t p heng'
    -- First show `t` was already an engagement of some processor in `st`.
    suffices hex_st : ∃ r : Fin I.numProcs, IsEngagement (st.busy r) t by
      obtain ⟨r, hr⟩ := hex_st
      exact hinv.engagements_sub_aug t r hr
    by_cases ht0 : t.val = 0
    · have ht_notV' : t ∉ V'.toFinset := by
        intro htV'
        have := ((TimeInterval.mem_toFinset_iff V').mp htV').1
        have := hV'of.2.1
        omega
      refine ⟨p, ?_, fun hpos ↦ absurd hpos (by omega)⟩
      rw [← hbusy_out p t ht_notV']
      exact heng'.1
    · have hpos : 0 < t.val := Nat.pos_of_ne_zero ht0
      let tPrev : Fin (I.horizon + 1) := ⟨t.val - 1, by omega⟩
      have hprev_false : st'.busy p tPrev = false := heng'.2 hpos
      rcases lt_trichotomy (p.val + 1) k with hlt_k | heq_k | hgt_k
      · -- `p.val + 1 < k`: `st.busy p t = true`.
        have heng1 : st'.busy p t = true := heng'.1
        have hp_st : st.busy p t = true := by
          by_cases htV' : t ∈ V'.toFinset
          · rw [hbusy_in p t htV'] at heng1
            exact closeSlot_le_of_lt hk1 hkm t hlt_k heng1
          · rwa [hbusy_out p t htV'] at heng1
        by_cases hprev_st : st.busy p tPrev = false
        · exact ⟨p, hp_st, fun _ ↦ hprev_st⟩
        · have hprev_true : st.busy p tPrev = true := Bool.eq_true_of_not_eq_false hprev_st
          have htPrev_V' : tPrev ∈ V'.toFinset := by
            by_contra hnot
            rw [hbusy_out p tPrev hnot, hprev_true] at hprev_false
            exact absurd hprev_false (by decide)
          let pNext : Fin I.numProcs := ⟨p.val + 1, by omega⟩
          have hpNext_prev_false : st.busy pNext tPrev = false := by
            by_contra hnot
            have hntrue : st.busy pNext tPrev = true := Bool.eq_true_of_not_eq_false hnot
            have hsurv := (closeSlot_survive_iff_next_busy hk1 hkm tPrev
              (fun q₁ q₂ hq hq2 ↦ hinv.stair_unclosed tPrev (hV'_unclosed_all tPrev htPrev_V')
                q₁ q₂ hq (by omega)) hlt_k).mpr hntrue
            rw [hbusy_in p tPrev htPrev_V', hsurv] at hprev_false
            exact absurd hprev_false (by decide)
          -- Show `st.busy pNext t = true`, so `pNext` has an engagement at `t` in `st`.
          have hpNext_t_true : st.busy pNext t = true := by
            by_cases htV' : t ∈ V'.toFinset
            · rw [hbusy_in p t htV'] at heng1
              exact (closeSlot_survive_iff_next_busy hk1 hkm t
                (fun q₁ q₂ hq hq2 ↦ hinv.stair_unclosed t (hV'_unclosed_all t htV')
                  q₁ q₂ hq (by omega)) hlt_k).mp heng1
            · -- `t = V'.hi + 1`: `crit(t) ≥ crit(W) ≥ 2` and super-valley `W' ⊇ W` has `k ≥ k_W`.
              have ht_eq : t = ⟨V'.hi.val + 1, by have := hV'of.2.2; omega⟩ := by
                have h1 : V'.lo.val ≤ tPrev.val :=
                  ((TimeInterval.mem_toFinset_iff V').mp htPrev_V').1
                have h2 : tPrev.val ≤ V'.hi.val :=
                  ((TimeInterval.mem_toFinset_iff V').mp htPrev_V').2
                apply Fin.ext
                by_contra hne
                have hne' : t.val ≠ V'.hi.val + 1 := hne
                exact htV' ((TimeInterval.mem_toFinset_iff V').mpr
                  ⟨show V'.lo.val ≤ t.val by dsimp [tPrev] at h1; omega,
                   show t.val ≤ V'.hi.val by dsimp [tPrev] at h2; omega⟩)
              have ht_crit_ge : C.critInterval W ≤ C.crit t := by
                have hmem : (⟨V'.hi.val + 1, by have := hV'of.2.2; omega⟩ : Fin (I.horizon + 1)) ∈
                    C.set (C.critInterval W) := by
                  simpa using (isIdleInterval_iff.mp hV'of.1).2.2 (by have := hV'of.2.2; omega)
                rw [ht_eq]
                exact (C.mem_set_iff_le_crit (by omega) _).mp hmem
              obtain ⟨W', ⟨hW', htW', hcritW'⟩, _⟩ :=
                C.existsUnique_isValley_supset_same_crit ⟨t, t, le_rfl⟩
              have hcritW'_eq : C.critInterval W' = C.crit t := by
                rw [hcritW']
                apply le_antisymm
                · refine C.critInterval_le_iff.mpr fun s hs ↦ ?_
                  rw [TimeInterval.mem_toFinset_iff] at hs
                  rw [le_antisymm hs.2 hs.1]
                · exact C.crit_le_critInterval (TimeInterval.lo_mem_toFinset ⟨t, t, le_rfl⟩)
              have htW'_mem : t ∈ W'.toFinset := htW' (TimeInterval.lo_mem_toFinset ⟨t, t, le_rfl⟩)
              have hWW' : W.toFinset ⊆ W'.toFinset := by
                have hinter : (W.toFinset ∩ W'.toFinset).Nonempty := by
                  by_cases htW : t ∈ W.toFinset
                  · exact ⟨t, Finset.mem_inter.mpr ⟨htW, htW'_mem⟩⟩
                  · have hWhi_eq : W.hi = V'.hi := by
                      have h1 : V'.hi ≤ W.hi :=
                        ((TimeInterval.mem_toFinset_iff W).mp (hV'W V'.hi_mem_toFinset)).2
                      have h2 : W.lo ≤ V'.hi :=
                        ((TimeInterval.mem_toFinset_iff W).mp (hV'W V'.hi_mem_toFinset)).1
                      apply Fin.ext
                      by_contra hne
                      have hlt_w : V'.hi.val < W.hi.val := lt_of_le_of_ne h1 (Ne.symm hne)
                      exact htW ((TimeInterval.mem_toFinset_iff W).mpr
                        ⟨show W.lo.val ≤ t.val by
                           rw [ht_eq]; dsimp; have : W.lo.val ≤ V'.hi.val := h2; omega,
                         show t.val ≤ W.hi.val by rw [ht_eq]; dsimp; omega⟩)
                    by_contra hdisj_ne
                    have hdisj : Disjoint W'.toFinset W.toFinset := by
                      rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
                      exact Finset.not_nonempty_iff_eq_empty.mp hdisj_ne
                    have hfin : (⟨W.hi.val + 1, by rw [hWhi_eq]; have := hV'of.2.2; omega⟩ :
                        Fin (I.horizon + 1)) = t :=
                      Fin.ext (by rw [ht_eq]; simp [hWhi_eq])
                    exact not_mem_disjoint_valley_of_succ_hi C hW' hW hdisj
                      (by rw [hWhi_eq]; have := hV'of.2.2; omega) (hfin.symm ▸ htW'_mem)
                exact C.subset_isValley_of_inter hW' hinter (by omega)
              have hkW'_ge : k ≤ critProc st W' := by
                rw [← hkW]
                refine critProc_mono_of_unclosed hWW' ?_
                rw [hkW]
                intro U hU hW'U
                exact Finset.disjoint_left.mp (hV'_disj U hU)
                  (hW'U (hWW' (hV'W V'.lo_mem_toFinset))) V'.lo_mem_toFinset
              have htCW' : t ∈ C.set (C.critInterval W') :=
                (C.mem_set_iff_le_crit (by omega) t).mpr (by omega)
              exact invariant2_iff.mp hinv.inv2 W' hW' (by omega) t
                (Finset.mem_inter.mpr ⟨htCW', htW'_mem⟩) pNext (by dsimp [pNext]; omega)
          exact ⟨pNext, hpNext_t_true, fun _ ↦ hpNext_prev_false⟩
      · -- `p.val + 1 = k`: `t` cannot be inside `V'` (so `st.busy p t = true` and `tPrev` false).
        have hp_eq : p = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have ht_notV' : t ∉ V'.toFinset := by
          intro htV'
          by_cases htPrev_V' : tPrev ∈ V'.toFinset
          · rw [hbusy_in p tPrev htPrev_V', hp_eq, closeSlot_self hk1 hkm tPrev] at hprev_false
            exact absurd hprev_false (by decide)
          · -- `tPrev = V'.lo - 1 ∈ C_{crit(W)}`: by `inv2` on super-valley `W'`, `p` was busy!
            have htPrev_eq : tPrev = ⟨V'.lo.val - 1, by omega⟩ := by
              have h1 : V'.lo.val ≤ t.val := ((TimeInterval.mem_toFinset_iff V').mp htV').1
              have h2 : t.val ≤ V'.hi.val := ((TimeInterval.mem_toFinset_iff V').mp htV').2
              apply Fin.ext
              by_contra hne
              have hne' : t.val - 1 ≠ V'.lo.val - 1 := hne
              exact htPrev_V' ((TimeInterval.mem_toFinset_iff V').mpr
                ⟨show V'.lo.val ≤ tPrev.val by dsimp [tPrev]; omega,
                 show tPrev.val ≤ V'.hi.val by dsimp [tPrev]; omega⟩)
            have htPrev_crit_ge : C.critInterval W ≤ C.crit tPrev := by
              have hmem : (⟨V'.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∈
                  C.set (C.critInterval W) := by
                simpa using (isIdleInterval_iff.mp hV'of.1).2.1 hV'of.2.1
              rw [htPrev_eq]
              exact (C.mem_set_iff_le_crit (by omega) _).mp hmem
            obtain ⟨W', ⟨hW', htW', hcritW'⟩, _⟩ :=
              C.existsUnique_isValley_supset_same_crit ⟨tPrev, tPrev, le_rfl⟩
            have hcritW'_eq : C.critInterval W' = C.crit tPrev := by
              rw [hcritW']
              apply le_antisymm
              · refine C.critInterval_le_iff.mpr fun s hs ↦ ?_
                rw [TimeInterval.mem_toFinset_iff] at hs
                rw [le_antisymm hs.2 hs.1]
              · exact C.crit_le_critInterval (TimeInterval.lo_mem_toFinset ⟨tPrev, tPrev, le_rfl⟩)
            have htW'_mem : tPrev ∈ W'.toFinset :=
              htW' (TimeInterval.lo_mem_toFinset ⟨tPrev, tPrev, le_rfl⟩)
            have hWW' : W.toFinset ⊆ W'.toFinset := by
              have hinter : (W.toFinset ∩ W'.toFinset).Nonempty := by
                by_cases htW : tPrev ∈ W.toFinset
                · exact ⟨tPrev, Finset.mem_inter.mpr ⟨htW, htW'_mem⟩⟩
                · have hWlo_eq : W.lo = V'.lo := by
                    have h1 : W.lo ≤ V'.lo :=
                      ((TimeInterval.mem_toFinset_iff W).mp (hV'W V'.lo_mem_toFinset)).1
                    have h2 : V'.lo ≤ W.hi :=
                      ((TimeInterval.mem_toFinset_iff W).mp (hV'W V'.lo_mem_toFinset)).2
                    apply Fin.ext
                    by_contra hne
                    have hlt_w : W.lo.val < V'.lo.val := lt_of_le_of_ne h1 hne
                    exact htW ((TimeInterval.mem_toFinset_iff W).mpr
                      ⟨show W.lo.val ≤ tPrev.val by rw [htPrev_eq]; dsimp; omega,
                       show tPrev.val ≤ W.hi.val by
                         rw [htPrev_eq]; dsimp; have : V'.lo.val ≤ W.hi.val := h2; omega⟩)
                  by_contra hdisj_ne
                  have hdisj : Disjoint W'.toFinset W.toFinset := by
                    rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
                    exact Finset.not_nonempty_iff_eq_empty.mp hdisj_ne
                  have hfin : (⟨W.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) = tPrev :=
                    Fin.ext (by rw [htPrev_eq]; simp [hWlo_eq])
                  exact not_mem_disjoint_valley_of_pred_lo C hW' hW hdisj
                    (by rw [hWlo_eq]; exact hV'of.2.1) (hfin.symm ▸ htW'_mem)
              exact C.subset_isValley_of_inter hW' hinter (by omega)
            have hkW'_ge : k ≤ critProc st W' := by
              rw [← hkW]
              refine critProc_mono_of_unclosed hWW' ?_
              rw [hkW]
              intro U hU hW'U
              exact Finset.disjoint_left.mp (hV'_disj U hU)
                (hW'U (hWW' (hV'W V'.lo_mem_toFinset))) V'.lo_mem_toFinset
            have htCW' : tPrev ∈ C.set (C.critInterval W') :=
              (C.mem_set_iff_le_crit (by omega) tPrev).mpr (by omega)
            have hp_true := invariant2_iff.mp hinv.inv2 W' hW' (by omega) tPrev
              (Finset.mem_inter.mpr ⟨htCW', htW'_mem⟩) p (by omega)
            rw [hbusy_out p tPrev htPrev_V', hp_true] at hprev_false
            exact absurd hprev_false (by decide)
        refine ⟨p, ?_, fun _ ↦ ?_⟩
        · rw [← hbusy_out p t ht_notV']
          exact heng'.1
        · by_cases htPrev_V' : tPrev ∈ V'.toFinset
          · rw [hbusy_in p tPrev htPrev_V', hp_eq, closeSlot_self hk1 hkm tPrev] at hprev_false
            exact absurd hprev_false (by decide)
          · rwa [hbusy_out p tPrev htPrev_V'] at hprev_false
      · -- `k < p.val + 1`: `p` is untouched by `closeValley`.
        have hp_same : ∀ s, st'.busy p s = st.busy p s := fun s ↦ by
          by_cases hs : s ∈ V'.toFinset
          · rw [hbusy_in p s hs, closeSlot_of_gt hk1 hkm s hgt_k]
          · exact hbusy_out p s hs
        exact ⟨p, hp_same t ▸ heng'.1, fun h ↦ hp_same _ ▸ heng'.2 h⟩
  -- Assemble all fields of `RealignInv C st₀ st'`.
  refine ⟨hcur_eq.trans hinv.curProc_eq, hcur_eq ▸ hinv.curProc_le,
    hsup_eq'.trans hinv.sup_eq, ?_, ?_, hcur_eq.symm ▸ hinv.closedOn_init_empty,
    ?_, ?_, ?_, ?_, hstair_below', hstair_uncl', hbusy_above', hbusyCount_ge', hbusyCount_le',
    htotalClosed_le', heng_sub', ?_, ?_, hinv.inv1_init, ?_, ?_⟩
  · -- `sup_le_sub`
    intro V hV
    have hpast_eq : closedPastCount st' V = closedPastCount st V := by
      rw [closedPastCount_eq_card, closedPastCount_eq_card, hcur_eq]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      by_cases hgt : st.curProc + 1 ≤ j
      · have hjne : j ≠ k := by omega
        simp [hclosed_ne j hjne]
      · simp [hgt]
    rw [hsup_eq', hpast_eq]
    exact hinv.sup_le_sub V hV
  · intro j hj
    rw [hcur_eq] at hj
    rw [hclosed_ne j (by omega)]
    exact hinv.closedOn_other j hj
  · intro j hj
    rw [hcur_eq] at hj
    rw [hclosed_ne j (by omega)]
    exact hinv.closedOn_empty_lt j hj
  · rw [hclosed_ne 0 (by omega)]
    exact hinv.closedOn_zero
  · intro j U hU
    by_cases hjk : j = k
    · subst hjk
      rw [hclosed_k] at hU
      rcases Finset.mem_insert.mp hU with rfl | hU_old
      · exact ⟨hV'_val, hV'of.2.1, hV'of.2.2, hV'_neighbors.1, hV'_neighbors.2, hV'_jobs_pos⟩
      · exact hinv.closedOn_props j U hU_old
    · rw [hclosed_ne j hjk] at hU
      exact hinv.closedOn_props j U hU
  · intro j U₁ hU₁ U₂ hU₂ hne
    by_cases hjk : j = k
    · subst hjk
      rw [hclosed_k] at hU₁ hU₂
      rcases Finset.mem_insert.mp hU₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp hU₂ with rfl | h2
      · exact absurd rfl hne
      · exact (hV'_disj U₂ h2).symm
      · exact hV'_disj U₁ h1
      · exact hinv.closedOn_disjoint j U₁ h1 U₂ h2 hne
    · rw [hclosed_ne j hjk] at hU₁ hU₂
      exact hinv.closedOn_disjoint j U₁ hU₁ U₂ hU₂ hne
  · -- `inv1` on `st'`
    rw [invariant1_iff]
    intro V hV hV2 D hDV hsec δ hδ hdens
    have hinv1_st := invariant1_iff.mp hinv.inv1
    have hoptSup_eq : ∀ o, optSup st' o = optSup st o := fun o ↦ by
      cases o <;> simp [optSup_none, optSup_some, hsup_eq']
    rw [hoptSup_eq, hoptSup_eq]
    rcases C.isValley_laminar hV hV'_val with hdisj | hVV' | hV'V
    · have hk_eq' := hcase3 V hV hdisj.symm
      rw [hk_eq'] at hdens
      exact hinv1_st V hV hV2 D hDV hsec δ hδ hdens
    · rcases hcase1 V hV hVV' with h0 | hdrop
      · rw [h0, Nat.cast_zero] at hdens
        have hnn := I.density_nonneg (C.set (C.critInterval V) ∩ D.toFinset)
        have hδ1 : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
        linarith
      · have hdens' : I.density (C.set (C.critInterval V) ∩ D.toFinset) ≤
            (critProc st V : ℝ) - ((δ + 1 : ℕ) : ℝ) := by
          have hle_r : (critProc st' V : ℝ) + 1 ≤ (critProc st V : ℝ) := by exact_mod_cast hdrop
          push_cast
          linarith
        have hres := hinv1_st V hV hV2 D hDV hsec (δ + 1) (by omega) hdens'
        exact ⟨hres.1, by omega⟩
    · by_cases heq : V' = V
      · rcases hcase1 V hV (heq ▸ le_rfl) with h0 | hdrop
        · rw [h0, Nat.cast_zero] at hdens
          have hnn := I.density_nonneg (C.set (C.critInterval V) ∩ D.toFinset)
          have hδ1 : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
          linarith
        · have hdens' : I.density (C.set (C.critInterval V) ∩ D.toFinset) ≤
              (critProc st V : ℝ) - ((δ + 1 : ℕ) : ℝ) := by
            have hle_r : (critProc st' V : ℝ) + 1 ≤ (critProc st V : ℝ) := by exact_mod_cast hdrop
            push_cast
            linarith
          have hres := hinv1_st V hV hV2 D hDV hsec (δ + 1) (by omega) hdens'
          exact ⟨hres.1, by omega⟩
      · have ⟨hk_st, hk_st'⟩ := hcase2 V hV hV'V heq
        have hdens' : I.density (C.set (C.critInterval V) ∩ D.toFinset) ≤
            (critProc st V : ℝ) - (δ : ℝ) := by
          have hle_r : (critProc st' V : ℝ) ≤ (critProc st V : ℝ) := by
            exact_mod_cast (hk_st ▸ hk_st')
          linarith
        exact hinv1_st V hV hV2 D hDV hsec δ hδ hdens'
  · -- `inv2` on `st'`
    rw [invariant2_iff]
    intro V hV hV2 t ht p hp
    have hinv2_st := invariant2_iff.mp hinv.inv2
    rcases C.isValley_laminar hV hV'_val with hdisj | hVV' | hV'V
    · have hk_eq' := hcase3 V hV hdisj.symm
      have ht_notV' : t ∉ V'.toFinset := Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp ht).2
      rw [hbusy_out p t ht_notV']
      exact hinv2_st V hV hV2 t ht p (hk_eq' ▸ hp)
    · rcases hcase1 V hV hVV' with h0 | hdrop
      · omega
      · have htV' : t ∈ V'.toFinset := hVV' (Finset.mem_inter.mp ht).2
        have hplt : p.val + 1 < k := by
          have hk_le : critProc st V ≤ k := hk_eq ▸ critProc_le_curProc st V
          omega
        rw [hbusy_in p t htV']
        exact (closeSlot_survive_iff_next_busy hk1 hkm t
          (fun q₁ q₂ hq hq2 ↦ hinv.stair_unclosed t (hV'_unclosed_all t htV') q₁ q₂ hq (by omega))
          hplt).mpr (hinv2_st V hV hV2 t ht ⟨p.val + 1, by omega⟩ (by dsimp; omega))
    · by_cases heq : V' = V
      · rcases hcase1 V hV (heq ▸ le_rfl) with h0 | hdrop
        · omega
        · have htV' : t ∈ V'.toFinset := heq ▸ (Finset.mem_inter.mp ht).2
          have hplt : p.val + 1 < k := by
            have hk_le : critProc st V ≤ k := hk_eq ▸ critProc_le_curProc st V
            omega
          rw [hbusy_in p t htV']
          exact (closeSlot_survive_iff_next_busy hk1 hkm t
            (fun q₁ q₂ hq hq2 ↦ hinv.stair_unclosed t (hV'_unclosed_all t htV') q₁ q₂ hq (by omega))
            hplt).mpr (hinv2_st V hV hV2 t ht ⟨p.val + 1, by omega⟩ (by dsimp; omega))
      · have ⟨hk_st, hk_st'⟩ := hcase2 V hV hV'V heq
        have ht_notV' : t ∉ V'.toFinset := by
          intro htV'
          have h1 : C.critInterval V ≤ C.crit t :=
            (C.mem_set_iff_le_crit (by omega) t).mp (Finset.mem_inter.mp ht).1
          have h2 : C.crit t ≤ C.critInterval V' := C.crit_le_critInterval htV'
          have h3 : C.critInterval V' ≤ C.critInterval V := C.critInterval_mono hV'V
          have heq_v := C.isValley_eq_of_inter_of_crit_eq hV'_val hV
            ⟨t, Finset.mem_inter.mpr ⟨htV', (Finset.mem_inter.mp ht).2⟩⟩ (by omega)
          exact heq heq_v
        rw [hbusy_out p t ht_notV']
        exact hinv2_st V hV hV2 t ht p (by omega)
  · -- `critProc_le_init`
    intro V hV hV2
    have h0 := hinv.critProc_le_init V hV hV2
    rcases C.isValley_laminar hV hV'_val with hdisj | hVV' | hV'V
    · rw [hcase3 V hV hdisj.symm]; exact h0
    · rcases hcase1 V hV hVV' with hz | hdrop <;> omega
    · by_cases heq : V' = V
      · rcases hcase1 V hV (heq ▸ le_rfl) with hz | hdrop <;> omega
      · have ⟨hk_st, hk_st'⟩ := hcase2 V hV hV'V heq
        omega
  · -- `critProc_drop_init`
    intro V hV hV2 ⟨U, hU, hinter⟩
    rw [hcur_eq] at hU ⊢
    rw [← hk_eq, hclosed_k] at hU
    rcases Finset.mem_insert.mp hU with hUV' | hU_old
    · rw [hUV'] at hinter
      rcases C.isValley_laminar hV hV'_val with hdisj | hVV' | hV'V
      · exfalso
        obtain ⟨t, ht⟩ := hinter
        exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp ht).2 (Finset.mem_inter.mp ht).1
      · rcases hcase1 V hV hVV' with hz | hdrop
        · exact Or.inl hz
        · have := hinv.critProc_le_init V hV hV2
          exact Or.inr (Or.inl (by omega))
      · by_cases heq : V' = V
        · rcases hcase1 V hV (heq ▸ le_rfl) with hz | hdrop
          · exact Or.inl hz
          · have := hinv.critProc_le_init V hV hV2
            exact Or.inr (Or.inl (by omega))
        · have ⟨hk_st, _⟩ := hcase2 V hV hV'V heq
          have hle := hinv.critProc_le_init V hV hV2
          have hinit_le : critProc st₀ V ≤ k := by
            have := critProc_le_curProc st₀ V
            have := hinv.curProc_eq
            omega
          exact Or.inr (Or.inr (by omega))
    · have hold := hinv.critProc_drop_init V hV hV2 ⟨U, hk_eq ▸ hU_old, hinter⟩
      have hmono : critProc st' V ≤ critProc st V := by
        rcases C.isValley_laminar hV hV'_val with hdisj | hVV' | hV'V
        · exact le_of_eq (hcase3 V hV hdisj.symm)
        · rcases hcase1 V hV hVV' with hz | hdrop <;> omega
        · by_cases heq : V' = V
          · rcases hcase1 V hV (heq ▸ le_rfl) with hz | hdrop <;> omega
          · have ⟨hk_st, hk_st'⟩ := hcase2 V hV hV'V heq
            omega
      rcases hold with h0 | hlt | heq
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (lt_of_le_of_lt hmono hlt))
      · exact Or.inr (Or.inr heq)

/-- **Case 4 of Lemma `lemma:invariant`** (`main.tex:958–976`): finishing outer iteration
`st.curProc` preserves `RealignInv` with the finished state as the new outer-iteration snapshot!
-/
theorem finishProc_preserves_inv {J : Type*} [Fintype J] {I : Instance J}
    {C : CriticalSetFamily I} {st₀ st : RealignState I}
    (hinv : RealignInv C st₀ st) (hk1 : 1 ≤ st.curProc) :
    RealignInv C (finishProc st) (finishProc st) := by
  let st' := finishProc st
  change RealignInv C st' st'
  have hcur' : st'.curProc = st.curProc - 1 := finishProc_curProc st
  have hbusy' : st'.busy = st.busy := finishProc_busy st
  have hclosed' : st'.closedOn = st.closedOn := finishProc_closedOn st
  have hcp_le : ∀ V : TimeInterval I.horizon, critProc st' V ≤ critProc st V := by
    intro V
    by_cases h0 : critProc st' V = 0
    · omega
    · obtain ⟨hk, hle_cur, huncl, B, hB, hBV⟩ :=
        critProc_eligible_of_pos (by omega : 1 ≤ critProc st' V)
      exact le_critProc_of_eligible ⟨hk, by omega, hclosed' ▸ huncl, B, hbusy' ▸ hB, hBV⟩
  have hinv1' : Invariant1 C st' := by
    rw [invariant1_iff]
    intro V hV hV2 D hDV hsec δ hδ hdens
    have hinv1_0 := invariant1_iff.mp hinv.inv1_init
    have hk'_pos : 1 ≤ critProc st' V := by
      by_contra hle
      have h0 : critProc st' V = 0 := by omega
      rw [h0, Nat.cast_zero] at hdens
      have hnn := I.density_nonneg (C.set (C.critInterval V) ∩ D.toFinset)
      have hδ1 : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
      linarith
    by_cases hinter : ∃ V' ∈ st.closedOn st.curProc, (V'.toFinset ∩ V.toFinset).Nonempty
    · have hdrop : critProc st' V + 1 ≤ critProc st₀ V := by
        have hk'_le_cur : critProc st' V ≤ st.curProc - 1 := hcur' ▸ critProc_le_curProc st' V
        rcases hinv.critProc_drop_init V hV hV2 hinter with h0 | hlt | heq
        · have := hcp_le V
          omega
        · have := hcp_le V
          omega
        · omega
      have hdens₀ : I.density (C.set (C.critInterval V) ∩ D.toFinset) ≤
          (critProc st₀ V : ℝ) - ((δ + 1 : ℕ) : ℝ) := by
        have hle_r : (critProc st' V : ℝ) + 1 ≤ (critProc st₀ V : ℝ) := by exact_mod_cast hdrop
        push_cast
        linarith
      have hres := hinv1_0 V hV hV2 D hDV hsec (δ + 1) (by omega) hdens₀
      refine ⟨hres.1, ?_⟩
      have hdec : ∀ opt : Option (TimeInterval I.horizon),
          optSup st₀ opt - 1 ≤ optSup st' opt := by
        intro opt
        cases opt with
        | none => simp [optSup_none]
        | some U =>
          rw [optSup_some, optSup_some, finishProc_sup, ← hinv.sup_eq]
          split_ifs <;> omega
      have hl := hdec (C.leftValley (C.critInterval V) D)
      have hr := hdec (C.rightValley (C.critInterval V) D)
      omega
    · have hdens₀ : I.density (C.set (C.critInterval V) ∩ D.toFinset) ≤
          (critProc st₀ V : ℝ) - (δ : ℝ) := by
        have hle : critProc st' V ≤ critProc st₀ V :=
          le_trans (hcp_le V) (hinv.critProc_le_init V hV hV2)
        have hle_r : (critProc st' V : ℝ) ≤ (critProc st₀ V : ℝ) := by exact_mod_cast hle
        linarith
      have hres := hinv1_0 V hV hV2 D hDV hsec δ hδ hdens₀
      refine ⟨hres.1, ?_⟩
      have hsame_sub : ∀ U : TimeInterval I.horizon, U.toFinset ⊆ V.toFinset →
          st'.sup U = st₀.sup U := by
        intro U hUV
        rw [finishProc_sup, ← hinv.sup_eq, ite_eq_right]
        rintro ⟨V', hV', t, ht⟩
        exact hinter ⟨V', hV', t, Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp ht).1, hUV (Finset.mem_inter.mp ht).2⟩⟩
      have hl : optSup st' (C.leftValley (C.critInterval V) D) =
          optSup st₀ (C.leftValley (C.critInterval V) D) := by
        cases hVl : C.leftValley (C.critInterval V) D with
        | none => rw [optSup_none, optSup_none]
        | some U =>
          rw [optSup_some, optSup_some]
          exact hsame_sub U (C.leftValley_subset_valley hV (by omega) hDV hVl).1
      have hr : optSup st' (C.rightValley (C.critInterval V) D) =
          optSup st₀ (C.rightValley (C.critInterval V) D) := by
        cases hVr : C.rightValley (C.critInterval V) D with
        | none => rw [optSup_none, optSup_none]
        | some U =>
          rw [optSup_some, optSup_some]
          exact hsame_sub U (C.rightValley_subset_valley hV (by omega) hDV hVr).1
      rw [hl, hr]
      exact hres.2
  have hinv2' : Invariant2 C st' := by
    rw [invariant2_iff]
    intro V hV hV2 t ht p hp
    rw [hbusy']
    exact invariant2_iff.mp hinv.inv2 V hV hV2 t ht p (le_trans hp (hcp_le V))
  have hclosed_cur_empty : st'.closedOn st'.curProc = ∅ := by
    rw [hclosed', hcur']
    exact hinv.closedOn_empty_lt (st.curProc - 1) (by omega)
  have htotalClosed_eq : ∀ t, totalClosedAt st' t = totalClosedAt st t := fun t ↦ by
    rw [totalClosedAt_eq_card, totalClosedAt_eq_card, hclosed']
  refine ⟨rfl, by have := hinv.curProc_le; omega, rfl, ?_, fun _ _ ↦ rfl,
    hclosed_cur_empty,
    fun j hj ↦ by rw [hclosed']; exact hinv.closedOn_empty_lt j (by omega),
    hclosed' ▸ hinv.closedOn_zero,
    hclosed' ▸ hinv.closedOn_props,
    hclosed' ▸ hinv.closedOn_disjoint,
    fun t p₁ p₂ hle hp₂ ↦ by rw [hbusy']; exact hinv.stair_below t p₁ p₂ hle (by omega),
    fun t _ p₁ p₂ hle hp₂ ↦ by rw [hbusy']; exact hinv.stair_below t p₁ p₂ hle (by omega),
    ?_,
    fun t ↦ hbusy' ▸ hinv.busyCount_ge_pltr t,
    fun t ↦ by rw [hbusy', htotalClosed_eq t]; exact hinv.busyCount_le_max t,
    fun t ↦ by rw [htotalClosed_eq t]; exact hinv.totalClosedAt_le t,
    fun t p hp ↦ hinv.engagements_sub_aug t p (hbusy' ▸ hp),
    hinv1', hinv2', hinv1',
    fun _ _ _ ↦ le_rfl,
    fun _ _ _ ⟨_, h, _⟩ ↦ by rw [hclosed_cur_empty] at h; exact absurd h (Finset.notMem_empty _)⟩
  · -- `sup_le_sub`
    intro V hV
    have hprev := hinv.sup_le_sub V hV
    let S := (Finset.Icc (st.curProc + 1) I.numProcs).filter fun j ↦
      ∃ W ∈ st.closedOn j, (W.toFinset ∩ V.toFinset).Nonempty
    let S' := (Finset.Icc (st'.curProc + 1) I.numProcs).filter fun j ↦
      ∃ W ∈ st.closedOn j, (W.toFinset ∩ V.toFinset).Nonempty
    have hnot_mem : st.curProc ∉ S := by simp [S]
    by_cases hinter : ∃ W ∈ st.closedOn st.curProc, (W.toFinset ∩ V.toFinset).Nonempty
    · have hS'_eq : S' = insert st.curProc S := by
        ext j
        simp only [S', S, hcur', Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        by_cases hjeq : j = st.curProc
        · subst hjeq
          have := hinv.curProc_le
          simp [hk1, this, hinter]
        · constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
          · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
            · exact absurd h hjeq
            · exact ⟨⟨by omega, h2⟩, h3⟩
      have hcard' : closedPastCount st' V = closedPastCount st V + 1 := by
        rw [closedPastCount_eq_card, closedPastCount_eq_card, hclosed']
        change S'.card = S.card + 1
        rw [hS'_eq, Finset.card_insert_of_notMem hnot_mem]
      rw [hcard', finishProc_sup, ite_eq_left hinter]
      omega
    · have hS'_eq : S' = S := by
        ext j
        simp only [S', S, hcur', Finset.mem_filter, Finset.mem_Icc]
        by_cases hjeq : j = st.curProc
        · subst hjeq
          simp [hinter]
        · constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, h2⟩, h3⟩
      have hcard' : closedPastCount st' V = closedPastCount st V := by
        rw [closedPastCount_eq_card, closedPastCount_eq_card, hclosed']
        exact congrArg Finset.card hS'_eq
      rw [hcard', finishProc_sup, ite_eq_right hinter]
      exact hprev
  · -- `busy_above_unclosed`
    intro t p hgt hp huncl q hqk
    rw [hbusy'] at hp ⊢
    rw [hclosed'] at huncl
    rw [hcur'] at hgt hqk
    rcases lt_or_eq_of_le (show st.curProc ≤ p.val + 1 by omega) with hstrict | heq
    · exact hinv.busy_above_unclosed t p hstrict hp huncl q (by omega)
    · have huncl_cur : ∀ V' ∈ st.closedOn st.curProc, t ∉ V'.toFinset := by
        rw [heq]
        exact huncl
      exact hinv.stair_unclosed t huncl_cur q p (by omega) (by omega) hp

end Papers.arxiv_2307_00949

end
