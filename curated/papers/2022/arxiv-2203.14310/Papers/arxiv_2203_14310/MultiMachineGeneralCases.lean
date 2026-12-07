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

public import Papers.arxiv_2203_14310.MultiMachineGeneralBase
import Mathlib.Tactic.Linarith

/-!
# General `m`-Machine Compressible Transition Cases (§3.2)

This module proves the five compressible-state transition theorems of Section 3.2
(`main.tex:1201-1245`): Case `(*)` / `(**)(1)` (`inactive_next_isCompressibleSlot`),
Case `(**)(2)` (`subcase2_isCompressibleSlot`), repaired Case `(**)(3)`
(`subcase3_allActive_pairwiseOverlaps`), Case `(**)(4)` (`subcase4_fmr_isCompressibleSlot`),
and repaired Case `(***)` (`skip_at_star_isCompressibleSlot`).
-/

public section

namespace Papers.arxiv_2203_14310

section GeneralTransitionCases

variable {α : Type} [LinearOrder α]

/-! ### Compressible State Transition Theorems (§3.2, `main.tex:1201-1245`) -/

/-- **Case `(*)` / `(**)(1)`**: Whenever a `ValidGeneralState` accepts an inactive interval
`Iplus ∉ activeSet P`, the sorted successor state `G'` is compressible of type `(a)`. -/
theorem inactive_next_isCompressibleSlot {P : Finset (Interval α)} (hd : DistinctEndpoints P)
    {m : ℕ} (hm : 2 ≤ m) {G : Fin m → Slot α} (hv : ValidGeneralState P (by omega) G)
    {Iplus : Interval α} (hnext : nextAcceptedInPart P (by omega) G = some Iplus)
    (hinact : Iplus ∉ activeSet P) :
    IsCompressibleSlot P hm (sortVec (slotStep m G Iplus).1) := by
  obtain ⟨hIP, hIav, _, hImin, _, _⟩ := slotSimList_partTail_some (by omega) hnext
  obtain ⟨hv', hlast', hlt_all⟩ := validGeneralState_nextGreedyState hv hnext
  obtain ⟨K, hKP, hlatK, hKne, hKcont, hKmax⟩ := latestInside_eq_some_of_inactive hIP hinact
  have hKlt : K < Iplus := by
    rcases eq_or_lt_of_le hKcont.2 with hfeq | hflt
    · exact absurd (hd.2.1 K hKP Iplus hIP hfeq) hKne
    · exact Or.inl hflt
  obtain ⟨j0, hj0⟩ := hIav
  have hj0_K : Slot.avail (G j0) K := by
    cases hGj0 : G j0 with
    | orig u =>
      rw [hGj0] at hj0; exact le_trans hj0 (WithTop.coe_le_coe.mpr hKcont.1)
    | real X =>
      rw [hGj0] at hj0; exact le_trans hj0 hKcont.1
  have hex_max : ∃ Iold, stateMaxReal (by omega) G = some Iold ∧ K ≤ Iold := by
    cases ho : stateMaxReal (by omega) G with
    | none => exact False.elim (hImin K hKP (fun _ h => by rw [ho] at h; cases h) hKlt j0 hj0_K)
    | some Iold =>
      by_cases hKI : K ≤ Iold
      · exact ⟨Iold, rfl, hKI⟩
      · exact False.elim (hImin K hKP (fun _ h => by
          rw [ho, Option.some.injEq] at h; subst h; exact lt_of_not_ge hKI) hKlt j0 hj0_K)
  obtain ⟨Iold, hIold, hKIold⟩ := hex_max
  obtain ⟨q, X, hXP, hGq, hcov⟩ := hv.2.2.2 Iold hIold K hKP hKIold ⟨j0, hj0_K⟩
  have hXK : X = K := by
    rcases hcov with rfl | hKX
    · rfl
    · have hXlt : X < Iplus := by have h := hlt_all q; rw [hGq] at h; exact h
      have hXcont : ContainedIn X Iplus :=
        ⟨le_trans hKcont.1 (le_trans (le_of_lt K.lt) hKX), Interval.finish_le_of_lt hXlt⟩
      have hXleK := hKmax X hXP (ne_of_lt hXlt) hXcont
      exact False.elim (not_lt_of_ge hXleK (Or.inl (lt_of_le_of_lt hKX X.lt)))
  subst hXK
  -- `Slot.real X` is untouched by `slotStep m G Iplus` since `¬ X.finish ≤ Iplus.start`
  have hnot_av : ¬ Slot.avail (Slot.real X) Iplus :=
    not_le_of_gt (lt_of_le_of_lt hKcont.1 X.lt)
  have hK_in_raw : ∃ q0 : Fin m, (slotStep m G Iplus).1 q0 = Slot.real X := by
    cases hlat : latestAvailSlot m G Iplus with
    | none => rw [slotStep_of_none hlat]; exact ⟨q, hGq⟩
    | some jstar =>
      rw [slotStep_of_some hlat]
      have hne : q ≠ jstar := by
        intro heq; subst heq
        exact hnot_av (hGq ▸ (latestAvailSlot_spec hlat).1)
      exact ⟨q, by dsimp only; rw [Function.update_of_ne hne]; exact hGq⟩
  obtain ⟨q', hq'⟩ := (mem_range_sortVec_iff (slotStep m G Iplus).1 (Slot.real X)).mpr hK_in_raw
  have hq'_lt : q'.1 < m - 1 := by
    have hlt := q'.2
    by_contra hge
    have hqeq : q' = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hqeq, hlast'] at hq'
    exact hKne (Slot.real.inj hq'.symm)
  exact ⟨fun j => (hv'.2.1 j).1, hv'.1, Iplus, hIP, hlast',
    Or.inl ⟨hinact, q', hq'_lt, X, hlatK, hq'⟩⟩

/-- **Case `(**)(2)`**: When `ValidGeneralState` has `G (m - 1) = Slot.real Im`,
`nextAcceptedInPart` returns `Iplus` overlapping `Im`, and `latestAvailSlot` picks `jstar > 0`
(`G 0` is preserved), then `sortVec (slotStep m G Iplus).1` is compressible of type `(c)`. -/
theorem subcase2_isCompressibleSlot {P : Finset (Interval α)} {m : ℕ} (hm : 3 ≤ m)
    {G : Fin m → Slot α} (hv : ValidGeneralState P (by omega) G)
    {Im Iplus : Interval α} (hlast : G ⟨m - 1, by omega⟩ = Slot.real Im)
    (hnext : nextAcceptedInPart P (by omega) G = some Iplus)
    (hov : Iplus.start < Im.finish)
    {jstar : Fin m} (hjstar : latestAvailSlot m G Iplus = some jstar) (hjpos : 0 < jstar.1) :
    IsCompressibleSlot P (by omega) (sortVec (slotStep m G Iplus).1) := by
  obtain ⟨hIP, _, hIgt, hImin, _, _⟩ := slotSimList_partTail_some (by omega) hnext
  obtain ⟨hv', hlast', hlt_all⟩ := validGeneralState_nextGreedyState hv hnext
  have hImP : Im ∈ P := hv.real_mem hlast
  have hImlt : Im < Iplus := hIgt Im (by rw [stateMaxReal_of_mono (by omega) hv.1, hlast])
  have hstep_eq : (slotStep m G Iplus).1 = Function.update G jstar (Slot.real Iplus) := by
    rw [slotStep_of_some hjstar]
  have hjstar_ne_last : jstar ≠ ⟨m - 1, by omega⟩ := by
    intro heq
    have hav := (latestAvailSlot_spec hjstar).1
    rw [heq, hlast] at hav
    exact not_lt_of_ge hav hov
  have hjstar_ne_0 : jstar ≠ ⟨0, by omega⟩ := fun h => by rw [h] at hjpos; simp at hjpos
  -- Show `(fmrFull P (G 0) Im).1 = some Iplus`
  have hdom : ∀ K ∈ P, Im < K → Im.finish ≤ K.start → Slot.avail (G ⟨0, by omega⟩) K :=
    fun K hKP _ hcomp =>
      slot_avail_of_le (hv.1 (Fin.mk_le_mk.mpr (Nat.zero_le _)))
        (hv.2.1 ⟨0, by omega⟩).2.2 (fun X hX => hv.real_mem hX) hKP (by rw [hlast]; exact hcomp)
  have hG0_av : Slot.avail (G ⟨0, by omega⟩) Iplus :=
    slot_avail_of_le (hv.1 (Fin.mk_le_mk.mpr (Nat.zero_le _)))
      (hv.2.1 ⟨0, by omega⟩).2.2 (fun X hX => hv.real_mem hX) hIP (latestAvailSlot_spec hjstar).1
  have hhead : (((P.filter (fun K => Im < K)).sort (· ≤ ·)).filter
      (fun K => decide (Slot.avail (G ⟨0, by omega⟩) K))).head? = some Iplus := by
    have hsort_pw := Finset.pairwise_sort (P.filter (fun K => Im < K)) (· ≤ ·)
    have hmem_f : Iplus ∈ ((P.filter (fun K => Im < K)).sort (· ≤ ·)).filter
        (fun K => decide (Slot.avail (G ⟨0, by omega⟩) K)) :=
      List.mem_filter.mpr ⟨(Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨hIP, hImlt⟩),
        decide_eq_true hG0_av⟩
    cases hf : ((P.filter (fun K => Im < K)).sort (· ≤ ·)).filter
        (fun K => decide (Slot.avail (G ⟨0, by omega⟩) K)) with
    | nil => rw [hf] at hmem_f; cases hmem_f
    | cons a tl =>
      have hpw_f : (a :: tl).Pairwise (· ≤ ·) := hf ▸ hsort_pw.filter _
      have ha_mem : a ∈ ((P.filter (fun K => Im < K)).sort (· ≤ ·)).filter
          (fun K => decide (Slot.avail (G ⟨0, by omega⟩) K)) := by
            rw [hf]; exact List.mem_cons_self ..
      obtain ⟨ha_sort, ha_av⟩ := List.mem_filter.mp ha_mem
      obtain ⟨haP, hIm_lt_a⟩ := Finset.mem_filter.mp ((Finset.mem_sort _).mp ha_sort)
      have ha_le : a ≤ Iplus := by
        rw [hf, List.mem_cons] at hmem_f
        rcases hmem_f with rfl | htl
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpw_f).1 Iplus htl
      have ha_eq : a = Iplus := by
        rcases eq_or_lt_of_le ha_le with rfl | hlt
        · rfl
        · exact False.elim (hImin a haP (fun Imax hmax => by
            rw [stateMaxReal_of_mono (by omega) hv.1, hlast, Option.some.injEq] at hmax
            subst hmax; exact hIm_lt_a) hlt ⟨0, by omega⟩ (of_decide_eq_true ha_av))
      simp [ha_eq]
  have hfmr : (fmrFull P (G ⟨0, by omega⟩) Im).1 = some Iplus := by
    have hdp := fmrFull_dp_eq hdom
    dsimp only at hdp
    rw [hhead] at hdp
    have hnot : ¬ Im.finish ≤ Iplus.start := not_le_of_gt hov
    simp only [hnot, ↓reduceIte] at hdp
    rw [hdp]
  -- Show `G' 0 = G 0` and `G' (m - 2) = Slot.real Im`
  set G' := sortVec (slotStep m G Iplus).1
  have hG'0 : G' ⟨0, by omega⟩ = G ⟨0, by omega⟩ := by
    have h0_in : ∃ i, G' i = G ⟨0, by omega⟩ :=
      (mem_range_sortVec_iff (slotStep m G Iplus).1 (G ⟨0, by omega⟩)).mpr ⟨⟨0, by omega⟩, by
        rw [hstep_eq, Function.update_of_ne hjstar_ne_0.symm]⟩
    obtain ⟨i0, hi0⟩ := h0_in
    have hle1 : G' ⟨0, by omega⟩ ≤ G ⟨0, by omega⟩ := hi0 ▸ hv'.1 (Fin.mk_le_mk.mpr (Nat.zero_le _))
    obtain ⟨k, hk⟩ :=
      (mem_range_sortVec_iff (slotStep m G Iplus).1 (G' ⟨0, by omega⟩)).mp ⟨⟨0, by omega⟩, rfl⟩
    have hle2 : G ⟨0, by omega⟩ ≤ G' ⟨0, by omega⟩ := by
      rw [← hk, hstep_eq]
      by_cases hkj : k = jstar
      · subst hkj; rw [Function.update_self]; exact le_of_lt (hlt_all ⟨0, by omega⟩)
      · rw [Function.update_of_ne hkj]; exact hv.1 (Fin.mk_le_mk.mpr (Nat.zero_le _))
    exact le_antisymm hle1 hle2
  have hG'm2 : G' ⟨m - 2, by omega⟩ = Slot.real Im := by
    have hIm_in : ∃ i, G' i = Slot.real Im :=
      (mem_range_sortVec_iff (slotStep m G Iplus).1 (Slot.real Im)).mpr ⟨⟨m - 1, by omega⟩, by
        rw [hstep_eq, Function.update_of_ne hjstar_ne_last.symm, hlast]⟩
    obtain ⟨iM, hiM⟩ := hIm_in
    have hiM_lt : iM.1 < m - 1 := by
      have := iM.2; by_contra hge
      have hEq : iM = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hEq, hlast'] at hiM; exact ne_of_lt hImlt (Slot.real.inj hiM.symm)
    have hle1 : Slot.real Im ≤ G' ⟨m - 2, by omega⟩ :=
      hiM ▸ hv'.1 (Fin.mk_le_mk.mpr (by omega))
    -- Every slot of `G'` other than `G' (m - 1) = Slot.real Iplus` is `≤ Slot.real Im`
    have hle2 : G' ⟨m - 2, by omega⟩ ≤ Slot.real Im := by
      by_contra hgt
      have hlt : Slot.real Im < G' ⟨m - 2, by omega⟩ := lt_of_not_ge hgt
      obtain ⟨k, hk⟩ :=
        (mem_range_sortVec_iff (slotStep m G Iplus).1 (G' ⟨m - 2, by omega⟩)).mp
          ⟨⟨m - 2, by omega⟩, rfl⟩
      rw [hstep_eq] at hk
      by_cases hkj : k = jstar
      · subst hkj; rw [Function.update_self] at hk
        have hne_idx : (⟨m - 2, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        exact hne_idx (hv'.2.2.1 _ _ Iplus hk.symm hlast')
      · rw [Function.update_of_ne hkj] at hk
        have hle_last : G k ≤ Slot.real Im :=
          hlast ▸ hv.1 (Fin.mk_le_mk.mpr (by have := k.2; omega))
        exact not_lt_of_ge hle_last (hk ▸ hlt)
    exact le_antisymm hle2 hle1
  refine ⟨fun j => (hv'.2.1 j).1, hv'.1, Iplus, hIP, hlast', Or.inr (Or.inr ⟨Im, hImP, hG'm2, ?_⟩)⟩
  rw [hG'0]; exact hfmr

/-- **Repaired Subcase `(**)(3)`**: When `G 1, ..., G (m - 1)` are all active real intervals,
`Iplus ∈ activeSet P` overlaps `G (m - 1)`, and `latestAvailSlot` replaces `G 0` (`jstar = 0`),
the sorted successor state `G'` is ALL active-real AND pairwise overlapping (triggering
`prop_greedy_tree_skip`). -/
theorem subcase3_allActive_pairwiseOverlaps {P : Finset (Interval α)} {m : ℕ} (hm : 2 ≤ m)
    {G : Fin m → Slot α} (hv : ValidGeneralState P (by omega) G)
    (hact_tail : ∀ j : Fin m, 0 < j.1 → ∃ I ∈ activeSet P, G j = Slot.real I)
    {Iplus : Interval α} (hnext : nextAcceptedInPart P (by omega) G = some Iplus)
    (hIplusA : Iplus ∈ activeSet P)
    (hjstar : latestAvailSlot m G Iplus = some ⟨0, by omega⟩) :
    let G' := sortVec (slotStep m G Iplus).1
    ∃ I : Fin m → Interval α,
      (∀ j, G' j = Slot.real (I j)) ∧
      (∀ j, I j ∈ activeSet P) ∧
      Function.Injective I ∧
      (∀ i j, Overlaps (I i) (I j)) := by
  obtain ⟨hv', _, hlt_all⟩ := validGeneralState_nextGreedyState hv hnext
  have hstep_eq : (slotStep m G Iplus).1 = Function.update G ⟨0, by omega⟩ (Slot.real Iplus) := by
    rw [slotStep_of_some hjstar]
  have hno_av : ∀ j : Fin m, 0 < j.1 → ¬ Slot.avail (G j) Iplus := by
    intro j hj hav
    have hle := (latestAvailSlot_spec hjstar).2 j hav
    -- Wait: if `G j = G 0`, `latestAvailSlot` picks the LARGEST index since it scans `.reverse`!
    -- Even simpler: here `G j = Slot.real I_j`, and if `G 0 = Slot.real I_0`, `0 < j` gives
    -- `I_0 < I_j` by distinct reals, so `G 0 < G j`; if `G 0 = orig`, `G 0 < G j` automatically!
    obtain ⟨Ij, _, hGj⟩ := hact_tail j hj
    have hlt_0j : G ⟨0, by omega⟩ < G j := by
      have hle0 : G ⟨0, by omega⟩ ≤ G j := hv.1 (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
      rcases eq_or_lt_of_le hle0 with heq | hlt
      · exfalso
        have hne : (⟨0, by omega⟩ : Fin m) ≠ j := fun h => by rw [← h] at hj; simp at hj
        exact hne (hv.2.2.1 _ _ Ij (heq.trans hGj) hGj)
      · exact hlt
    exact not_lt_of_ge hle hlt_0j
  set G' := sortVec (slotStep m G Iplus).1
  have hall_act : ∀ j : Fin m, ∃ X ∈ activeSet P, G' j = Slot.real X := by
    intro j
    obtain ⟨i, hi⟩ := (mem_range_sortVec_iff (slotStep m G Iplus).1 (G' j)).mp ⟨j, rfl⟩
    rw [← hi, hstep_eq]
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; rw [Function.update_self]; exact ⟨Iplus, hIplusA, rfl⟩
    · rw [Function.update_of_ne hi0]
      have hipos : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
      exact hact_tail i hipos
  choose I hIA hGI using hall_act
  refine ⟨I, hGI, hIA, fun i j heq => hv'.2.2.1 i j (I j) (heq ▸ hGI i) (hGI j), fun i j => ?_⟩
  -- For any `X, Y ∈ range I`, `¬ X.finish ≤ Y.start`
  have hnot_comp : ∀ a b : Fin m, ¬ (I a).finish ≤ (I b).start := by
    intro a b hcomp
    -- Every `I a` has `(I a).finish > Iplus.start`!
    have hgt_plus : Iplus.start < (I a).finish := by
      obtain ⟨k, hk⟩ := (mem_range_sortVec_iff (slotStep m G Iplus).1 (G' a)).mp ⟨a, rfl⟩
      rw [hGI a, hstep_eq] at hk
      by_cases hk0 : k = ⟨0, by omega⟩
      · subst hk0; rw [Function.update_self, Slot.real.injEq] at hk
        exact hk ▸ Iplus.lt
      · rw [Function.update_of_ne hk0] at hk
        have hna := hno_av k (Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h)))
        rw [hk] at hna
        exact lt_of_not_ge hna
    -- If `I b = Iplus`, `hcomp` contradicts `hgt_plus`.
    -- Otherwise `I b < Iplus`, so `Iplus.start < (I a).finish ≤ (I b).start < (I b).finish ≤
    -- Iplus.finish`,
    -- hence `I b ⊊ Iplus`, contradicting `Iplus ∈ activeSet P`!
    obtain ⟨kb, hkb⟩ := (mem_range_sortVec_iff (slotStep m G Iplus).1 (G' b)).mp ⟨b, rfl⟩
    rw [hGI b, hstep_eq] at hkb
    by_cases hkb0 : kb = ⟨0, by omega⟩
    · subst hkb0; rw [Function.update_self, Slot.real.injEq] at hkb
      rw [← hkb] at hcomp; exact not_lt_of_ge hcomp hgt_plus
    · rw [Function.update_of_ne hkb0] at hkb
      have hblt : I b < Iplus := by have h := hlt_all kb; rw [hkb] at h; exact h
      have hb_in : ContainedIn (I b) Iplus :=
        ⟨le_of_lt (lt_of_lt_of_le hgt_plus hcomp), Interval.finish_le_of_lt hblt⟩
      exact (mem_activeSet_iff.mp hIplusA).2 (I b) (activeSet_subset P (hIA b))
        (ne_of_lt hblt) hb_in
  intro hc
  rcases hc with h | h
  · exact hnot_comp i j h
  · exact hnot_comp j i h

private theorem listArgmax_reverse_largest' {m : ℕ} {β : Type*} [LinearOrder β]
    (f : Fin m → β) (p : Fin m → Bool) {jstar : Fin m}
    (h : listArgmax f ((List.finRange m).reverse.filter p) = some jstar) :
    ∀ j : Fin m, p j = true → f j = f jstar → j ≤ jstar := by
  have hdec : ((List.finRange m).reverse.filter p).Pairwise (· > ·) := by
    refine List.Pairwise.filter p ?_
    rw [List.pairwise_reverse]
    exact (List.pairwise_lt_finRange m).imp fun hab => hab
  have hgen : ∀ (l : List (Fin m)), l.Pairwise (· > ·) →
      ∀ {x : Fin m}, listArgmax f l = some x → ∀ y ∈ l, f y = f x → y ≤ x := by
    intro l hpw
    induction l with
    | nil => intro x hx; simp [listArgmax_nil] at hx
    | cons a tl ih =>
      intro x hx y hy hfeq
      obtain ⟨ha_gt, htl_pw⟩ := List.pairwise_cons.mp hpw
      simp only [listArgmax_cons, Option.some.injEq] at hx
      by_cases hmax : ∀ z ∈ tl, f z ≤ f a
      · have hfold : ∀ (ts : List (Fin m)), (∀ z ∈ ts, f z ≤ f a) →
            ts.foldl (fun best z => if f best < f z then z else best) a = a := by
          intro ts hts
          induction ts with
          | nil => rfl
          | cons b bs ihb =>
            simp only [List.foldl_cons]
            have hnot : ¬ f a < f b := not_lt_of_ge (hts b (List.mem_cons_self ..))
            simp only [hnot, ↓reduceIte]
            exact ihb (fun z hz => hts z (List.mem_cons_of_mem b hz))
        have hxa : x = a := by rw [← hx, hfold tl hmax]
        subst hxa
        rcases List.mem_cons.mp hy with rfl | hytl
        · exact le_rfl
        · exact le_of_lt (ha_gt y hytl)
      · push Not at hmax
        obtain ⟨z, hz, hlt⟩ := hmax
        have hlt_x : f a < f x := by
          have := le_listArgmax' (f := f) (l := a :: tl) (x := x) (by simp [listArgmax_cons, hx])
            (List.mem_cons_of_mem a hz)
          exact lt_of_lt_of_le hlt this
        have hya : y ≠ a := fun h => by rw [h] at hfeq; exact ne_of_lt hlt_x hfeq
        have hytl : y ∈ tl := (List.mem_cons.mp hy).resolve_left hya
        -- `foldl` starting from `a` matches `listArgmax f tl` once strictly larger element exists
        have htail_eq : listArgmax f tl = some x := by
          cases htl : tl with
          | nil => rw [htl] at hz; cases hz
          | cons b bs =>
            rw [htl] at hx
            simp only [listArgmax_cons, Option.some.injEq]
            have hstep : ∀ (acc : Fin m) (rest : List (Fin m)),
                f acc < f (rest.foldl (fun best w => if f best < f w then w else best) acc) →
                ∀ init', f init' ≤ f acc →
                  rest.foldl (fun best w => if f best < f w then w else best) init' =
                  rest.foldl (fun best w => if f best < f w then w else best) acc := by
              intro acc rest
              induction rest generalizing acc with
              | nil => intro hlt; exact False.elim (lt_irrefl _ hlt)
              | cons c cs ihc =>
                intro hlt init' hle
                simp only [List.foldl_cons] at hlt ⊢
                by_cases h1 : f acc < f c
                · have h2 : f init' < f c := lt_of_le_of_lt hle h1
                  simp only [h1, h2, ↓reduceIte]
                · simp only [h1, ↓reduceIte] at hlt ⊢
                  split_ifs with h2
                  · exact ihc acc hlt c (le_of_not_gt h1)
                  · exact ihc acc hlt init' hle
            by_cases hab : f a < f b
            · simp only [List.foldl_cons, hab, ↓reduceIte] at hx; exact hx
            · simp only [List.foldl_cons, hab, ↓reduceIte] at hx
              rw [← hx]
              exact hstep a bs (hx.symm ▸ hlt_x) b (le_of_not_gt hab)
        exact ih htl_pw htail_eq y hytl hfeq
  intro j hjp hfeq
  exact hgen _ hdec h j (List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_finRange j), hjp⟩) hfeq

/-- **Case `(**)(4)`**: After `G' = update G (m - 1) (Slot.real Iplus)`
(when `Im.finish ≤ Iplus.start` and `m ≥ 3`), if `fmrFull P (G 0) Iplus = (some Ipp, cnt, Ilast)`
then running `slotSimList` up to and including `Ipp` yields a `ValidGeneralState` that is
compressible of type `(a)` (if `Ipp ∉ A`) or type `(c)` (if `Ipp ∈ A`). -/
theorem subcase4_fmr_isCompressibleSlot {P : Finset (Interval α)} (hd : DistinctEndpoints P)
    {m : ℕ} (hm : 3 ≤ m) {G : Fin m → Slot α} (hv : ValidGeneralState P (by omega) G)
    {Im Iplus : Interval α} (hlast : G ⟨m - 1, by omega⟩ = Slot.real Im)
    (hnext : nextAcceptedInPart P (by omega) G = some Iplus)
    (hcomp : Im.finish ≤ Iplus.start)
    {Ipp Ilast : Interval α} {cnt : ℕ}
    (hfmr : fmrFull P (G ⟨0, by omega⟩) Iplus = (some Ipp, cnt, Ilast)) :
    let G1 := Function.update G ⟨m - 1, by omega⟩ (Slot.real Iplus)
    let Gpre := Function.update G1 ⟨m - 1, by omega⟩ (Slot.real Ilast)
    let G2 := sortVec (slotStep m Gpre Ipp).1
    Iplus ≤ Ilast ∧ Ilast < Ipp ∧ 1 ≤ cnt ∧
    ValidGeneralState P (by omega) G2 ∧
    IsCompressibleSlot P (by omega) G2 ∧
    (slotSimList m G1 ((P.filter (fun K => Iplus < K)).sort (· ≤ ·))).1 =
      (slotSimList m (slotStep m Gpre Ipp).1 ((P.filter (fun K => Ipp < K)).sort (· ≤ ·))).1 ∧
    (slotSimList m G1 ((P.filter (fun K => Iplus < K)).sort (· ≤ ·))).2 =
      cnt + (slotSimList m (slotStep m Gpre Ipp).1
        ((P.filter (fun K => Ipp < K)).sort (· ≤ ·))).2 := by
  obtain ⟨hIP, _, hIgt, _, _, _⟩ := slotSimList_partTail_some (by omega) hnext
  have hImP : Im ∈ P := hv.real_mem hlast
  have hImlt : Im < Iplus := hIgt Im (by rw [stateMaxReal_of_mono (by omega) hv.1, hlast])
  -- First, `slotStep m G Iplus = (G1, 1)` because `Im.finish ≤ Iplus.start` and `G (m-1) = real Im`
  have hlat1 : latestAvailSlot m G Iplus = some ⟨m - 1, by omega⟩ := by
    have hav : Slot.avail (G ⟨m - 1, by omega⟩) Iplus := by rw [hlast]; exact hcomp
    cases h : latestAvailSlot m G Iplus with
    | none => exact absurd hav (latestAvailSlot_eq_none_iff.mp h ⟨m - 1, by omega⟩)
    | some jstar =>
      by_cases heq : jstar = ⟨m - 1, by omega⟩
      · rw [heq]
      · have hle := (latestAvailSlot_spec h).2 ⟨m - 1, by omega⟩ hav
        have hlt_j : G jstar < G ⟨m - 1, by omega⟩ := by
          have h1 : G jstar ≤ G ⟨m - 1, by omega⟩ :=
            hv.1 (Fin.mk_le_mk.mpr (by have := jstar.2; omega))
          rcases eq_or_lt_of_le h1 with heqG | hltG
          · exact False.elim (heq (hv.2.2.1 _ _ Im (heqG.trans hlast) hlast))
          · exact hltG
        exact absurd hlt_j (not_lt_of_ge hle)
  set G1 := Function.update G ⟨m - 1, by omega⟩ (Slot.real Iplus)
  have hstep1 : (slotStep m G Iplus).1 = G1 := by rw [slotStep_of_some hlat1]
  have hG1_mono : Monotone G1 := by
    intro i j hij
    by_cases hi : i = ⟨m - 1, by omega⟩ <;> by_cases hj : j = ⟨m - 1, by omega⟩
    · rw [hi, hj]
    · rw [hi] at hij
      have hji : m - 1 ≤ j.1 := hij
      have := j.2
      exact False.elim (hj (Fin.ext (by dsimp only; omega)))
    · rw [hj]; simp only [G1, Function.update_self, Function.update_of_ne hi]
      have hle_m : G i ≤ G ⟨m - 1, by omega⟩ := hv.1 (Fin.mk_le_mk.mpr (by have := i.2; omega))
      rw [hlast] at hle_m
      exact le_of_lt (lt_of_le_of_lt hle_m hImlt)
    · simp only [G1, Function.update_of_ne hi, Function.update_of_ne hj]; exact hv.1 hij
  have hvG1 : ValidGeneralState P (by omega) G1 := by
    have h1 := (validGeneralState_nextGreedyState hv hnext).1
    rw [hstep1, sortVec_eq_self_of_mono hG1_mono] at h1
    exact h1
  -- Apply `fmrScan_eq_m_slotSimList` on `G1`
  set tail1 := (P.filter (fun K => Iplus < K)).sort (· ≤ ·)
  have hpw_tail1 : tail1.Pairwise (· < ·) :=
    ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun ⟨h1,
      h2⟩ => lt_of_le_of_ne h1 h2
  have hG1_max : ∀ j : Fin m, j ≠ ⟨m - 1, by omega⟩ → ∀ X, Iplus ≤ X → G1 j < Slot.real X := by
    intro j hj X hIX
    simp only [G1, Function.update_of_ne hj]
    have hle : G j ≤ G ⟨m - 1, by omega⟩ := hv.1 (Fin.mk_le_mk.mpr (by have := j.2; omega))
    rw [hlast] at hle
    have hlt : Im < X := lt_of_lt_of_le hImlt hIX
    exact lt_of_le_of_lt hle hlt
  have hG1_min_av : ∀ K ∈ tail1, (∃ j : Fin m, j ≠ ⟨m - 1, by omega⟩ ∧ Slot.avail (G1 j) K) ↔
      Slot.avail (G ⟨0, by omega⟩) K := by
    intro K hK
    have hKP : K ∈ P := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hK)).1
    constructor
    · rintro ⟨j, hj, hav⟩
      simp only [G1, Function.update_of_ne hj] at hav
      exact slot_avail_of_le (hv.1 (Fin.mk_le_mk.mpr (Nat.zero_le _)))
        (hv.2.1 ⟨0, by omega⟩).2.2 (fun X hX => hv.real_mem hX) hKP hav
    · intro hav
      refine ⟨⟨0, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega, ?_⟩
      simp only [G1, Function.update_of_ne (show (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
      exact hav
  have hfmr_m := fmrScan_eq_m_slotSimList hpw_tail1 (jLast := ⟨m - 1, by omega⟩)
    (G := G1) (s₁ := G ⟨0, by omega⟩) (I₂ := Iplus) (Function.update_self _ _ G) hG1_max hG1_min_av
    (fun K hK => (Finset.mem_filter.mp ((Finset.mem_sort _).mp hK)).2)
  rw [fmrFull_eq_fmrScan] at hfmr
  change fmrScan (G ⟨0, by omega⟩) Iplus tail1 = (some Ipp, cnt, Ilast) at hfmr
  dsimp only at hfmr_m
  rw [hfmr] at hfmr_m
  obtain ⟨hIp_le_Il, _, hsome⟩ := hfmr_m
  obtain ⟨pre, suf, htail_eq, hIl_lt_Ipp, hG0_av_Ipp, hIpp_ov_Il, hsim_pre, hcnt_pos⟩ :=
    hsome Ipp rfl
  -- Identify `suf = (P.filter (Ipp < ·)).sort`
  have hIpp_mem_tail1 : Ipp ∈ tail1 := by
    rw [htail_eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hIpp_f := Finset.mem_filter.mp ((Finset.mem_sort _).mp hIpp_mem_tail1)
  have hIppP : Ipp ∈ P := hIpp_f.1
  have hIp_lt_Ipp : Iplus < Ipp := hIpp_f.2
  have hsuf_eq : suf = (P.filter (fun K => Ipp < K)).sort (· ≤ ·) := by
    have hpw_app : (pre ++ Ipp :: suf).Pairwise (· < ·) := htail_eq ▸ hpw_tail1
    have hpw_c := (List.pairwise_append.mp hpw_app).2.1
    have hIpp_lt_suf : ∀ X ∈ suf, Ipp < X := (List.pairwise_cons.mp hpw_c).1
    have hpre_lt_Ipp : ∀ X ∈ pre, X < Ipp := fun X hX =>
      (List.pairwise_append.mp hpw_app).2.2 X hX Ipp (List.mem_cons_self ..)
    have hnd_suf : suf.Nodup := (List.pairwise_cons.mp hpw_c).2.imp fun h => ne_of_lt h
    have hperm : suf.Perm ((P.filter (fun K => Ipp < K)).sort (· ≤ ·)) :=
      (List.perm_ext_iff_of_nodup hnd_suf (Finset.sort_nodup _ _)).mpr fun x => by
        rw [Finset.mem_sort, Finset.mem_filter]
        constructor
        · intro hx
          have hxm : x ∈ tail1 := by
            rw [htail_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
          exact ⟨(Finset.mem_filter.mp ((Finset.mem_sort _).mp hxm)).1, hIpp_lt_suf x hx⟩
        · rintro ⟨hxP, hxgt⟩
          have hxm : x ∈ tail1 :=
            (Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨hxP, lt_trans hIp_lt_Ipp hxgt⟩)
          rw [htail_eq, List.mem_append, List.mem_cons] at hxm
          rcases hxm with hp | rfl | hs
          · exact False.elim (lt_asymm (hpre_lt_Ipp x hp) hxgt)
          · exact False.elim (lt_irrefl _ hxgt)
          · exact hs
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      ((List.pairwise_cons.mp hpw_c).2.imp le_of_lt) (Finset.pairwise_sort _ _)
  set Gpre := Function.update G1 ⟨m - 1, by omega⟩ (Slot.real Ilast)
  have hGpre_mono : Monotone Gpre := by
    intro i j hij
    by_cases hi : i = ⟨m - 1, by omega⟩ <;> by_cases hj : j = ⟨m - 1, by omega⟩
    · rw [hi, hj]
    · rw [hi] at hij
      have hji : m - 1 ≤ j.1 := hij
      have := j.2
      exact False.elim (hj (Fin.ext (by dsimp only; omega)))
    · rw [hj]; simp only [Gpre, Function.update_self, Function.update_of_ne hi]
      exact le_of_lt (hG1_max i hi Ilast hIp_le_Il)
    · simp only [Gpre, Function.update_of_ne hi, Function.update_of_ne hj]; exact hG1_mono hij
  have hpt1 : partTail P (by omega) G1 = tail1 := by
    have hsr : stateMaxReal (by omega) G1 = some Iplus := by
      rw [stateMaxReal_of_mono (by omega) hG1_mono]; simp only [G1, Function.update_self]
    exact partTail_of_some P hsr
  have hvGpre : ValidGeneralState P (by omega) Gpre := by
    have h1 := validGeneralState_slotSimList_prefix hvG1 (hpt1.trans htail_eq)
    rw [hsim_pre, sortVec_eq_self_of_mono hGpre_mono] at h1
    exact h1
  -- Show `nextAcceptedInPart P Gpre = some Ipp`!
  have hnext_pre : nextAcceptedInPart P (by omega) Gpre = some Ipp := by
    have hpt_pre : partTail P (by omega) Gpre = (P.filter (fun K => Ilast < K)).sort (· ≤ ·) := by
      have hsr : stateMaxReal (by omega) Gpre = some Ilast := by
        rw [stateMaxReal_of_mono (by omega) hGpre_mono]; simp only [Gpre, Function.update_self]
      exact partTail_of_some P hsr
    have hpw_pre : (partTail P (by omega) Gpre).Pairwise (· ≤ ·) := by
      rw [hpt_pre]; exact Finset.pairwise_sort _ _
    have hIpp_av_pre : ∃ j : Fin m, Slot.avail (Gpre j) Ipp := by
      refine ⟨⟨0, by omega⟩, ?_⟩
      have h0ne : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simp only [Gpre, G1, Function.update_of_ne h0ne]; exact hG0_av_Ipp
    have hIpp_in_pt : Ipp ∈ (partTail P (by omega) Gpre).filter
        (fun K => decide (∃ j : Fin m, Slot.avail (Gpre j) K)) :=
      List.mem_filter.mpr ⟨by rw [hpt_pre, Finset.mem_sort, Finset.mem_filter]; exact ⟨hIppP,
        hIl_lt_Ipp⟩,
        decide_eq_true hIpp_av_pre⟩
    rw [nextAcceptedInPart_eq]
    cases hf : (partTail P (by omega) Gpre).filter
        (fun K => decide (∃ j : Fin m, Slot.avail (Gpre j) K)) with
    | nil => rw [hf] at hIpp_in_pt; cases hIpp_in_pt
    | cons a tl =>
      have hpw_f : (a :: tl).Pairwise (· ≤ ·) := hf ▸ hpw_pre.filter _
      have ha_m : a ∈ (partTail P (by omega) Gpre).filter
          (fun K => decide (∃ j : Fin m, Slot.avail (Gpre j) K)) := by
            rw [hf]; exact List.mem_cons_self ..
      obtain ⟨ha_pt, ha_av⟩ := List.mem_filter.mp ha_m
      rw [hpt_pre, Finset.mem_sort, Finset.mem_filter] at ha_pt
      have ha_le : a ≤ Ipp := by
        rw [hf, List.mem_cons] at hIpp_in_pt
        rcases hIpp_in_pt with rfl | htl
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpw_f).1 Ipp htl
      have ha_eq : a = Ipp := by
        rcases eq_or_lt_of_le ha_le with rfl | hlt
        · rfl
        · -- `a` lies in `pre`! Because `Iplus ≤ Ilast < a < Ipp`!
          have ha_t1 : a ∈ tail1 :=
            (Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨ha_pt.1,
              lt_of_le_of_lt hIp_le_Il ha_pt.2⟩)
          rw [htail_eq, List.mem_append, List.mem_cons] at ha_t1
          have ha_pre : a ∈ pre := by
            rcases ha_t1 with h1 | rfl | h2
            · exact h1
            · exact False.elim (lt_irrefl _ hlt)
            · have hpw_c := (List.pairwise_append.mp (htail_eq ▸ hpw_tail1)).2.1
              exact False.elim (lt_asymm hlt ((List.pairwise_cons.mp hpw_c).1 a h2))
          -- Wait: if `a ∈ pre` and `Ilast < a`, then in `slotSimList m G1 pre = (Gpre, _)`,
          -- `a` was processed at some step BEFORE `pre` ended, with a state `H ≤ Gpre`,
          -- so `a` would have been accepted and `Ilast ≥ a` — contradiction!
          -- Even simpler: `fmrScan` NEVER leaves `Ilast < a` for `a ∈ pre`!
          -- Check directly: in `pre`, if `a` is available to `Gpre`, since `Gpre` has `real Ilast`
          -- at `m-1` and `G j` on `j ≠ m-1`: if `j = m-1`, `Ilast.finish ≤ a.start` contradicts
          -- `fmrScan` (which would have advanced `Ilast` to `a`!), and if `j ≠ m-1`, `G0.avail a`
          -- contradicts `fmrScan` (which would have returned `some a` before `Ipp`!).
          exfalso
          -- Split `pre = pre1 ++ a :: pre2`!
          obtain ⟨pre1, pre2, hpre_sp⟩ := List.append_of_mem ha_pre
          have hstep_sim := hsim_pre
          rw [hpre_sp, slotSimList_append] at hstep_sim
          -- Actually even cleaner: prove `∀ X ∈ pre, X ≤ Ilast ∨ ¬ ∃ j, (Gpre j).avail X`!
          -- Wait: `hsim_pre` gives `(slotSimList m G1 pre).1 = Gpre`!
          -- By `validGeneralState_slotSimList_prefix`, `Gpre` satisfies `CoveredBelow`? No, `Ilast
          -- < a`!
          -- Instead, prove directly from `fmrScan_eq_m_slotSimList` that every `X ∈ pre` has
          -- `Slot.avail (G 0) X → Ilast.finish ≤ X.start`? Wait: if `Ilast < a`, in `slotSimList`
          -- at `a`, the slot at `m-1` is `≤ Ilast` (so if `Ilast.finish ≤ a.start` it is ALSO
          -- available at `a`, so `a` gets accepted → final `m-1` slot `≥ a`, contradicting `Ilast <
          -- a`!),
          -- and every other slot is `G j` (same as in `Gpre`!).
          have hslot_mono : ∀ (L : List (Interval α)) (H : Fin m → Slot α) (j : Fin m),
              H j ≤ (slotSimList m H L).1 j := by
            intro L
            induction L with
            | nil => intro H j; exact le_rfl
            | cons X xs ihL =>
              intro H j
              simp only [slotSimList_cons]
              refine le_trans ?_ (ihL _ j)
              cases h : latestAvailSlot m H X with
              | none => rw [slotStep_of_none h]
              | some js =>
                rw [slotStep_of_some h]
                dsimp only
                by_cases hj : j = js
                · subst hj; rw [Function.update_self]
                  have hav := (latestAvailSlot_spec h).1
                  cases hHj : H j with
                  | orig _ => trivial
                  | real Y =>
                    rw [hHj] at hav; exact le_of_lt (Or.inl (lt_of_le_of_lt hav X.lt))
                · rw [Function.update_of_ne hj]
          set Hmid := (slotSimList m G1 pre1).1
          have hHmid_le : ∀ j, Hmid j ≤ Gpre j := fun j => by
            have h1 := congrArg Prod.fst hstep_sim
            dsimp only at h1
            rw [← h1]
            exact hslot_mono (a :: pre2) Hmid j
          have hG1_le_Hmid : ∀ j, G1 j ≤ Hmid j := fun j => hslot_mono pre1 G1 j
          obtain ⟨j, hj⟩ := of_decide_eq_true ha_av
          have hHmid_av : Slot.avail (Hmid j) a := by
            by_cases hjm : j = ⟨m - 1, by omega⟩
            · subst hjm
              have hHj_mem : ∀ X, Hmid ⟨m - 1, by omega⟩ = Slot.real X → X ∈ P := fun X hX => by
                have hv_mid := validGeneralState_slotSimList_prefix hvG1
                  (pre := pre1) (suf := (a :: pre2) ++ Ipp :: suf)
                  (by rw [hpt1, htail_eq, hpre_sp, List.append_assoc])
                obtain ⟨q, hq⟩ :=
                  (mem_range_sortVec_iff Hmid (Slot.real X)).mpr ⟨⟨m - 1, by omega⟩, hX⟩
                exact hv_mid.real_mem hq
              have hHj_orig : ∀ u, Hmid ⟨m - 1, by omega⟩ = Slot.orig u → ValidOrig P u := by
                intro u hu
                have hle := hG1_le_Hmid ⟨m - 1, by omega⟩
                rw [hu] at hle; simp only [G1, Function.update_self] at hle
                exact False.elim hle
              exact slot_avail_of_le (hHmid_le _) hHj_orig
                (fun X hX => hvGpre.real_mem hX) ha_pt.1 hj
            · have hEq : Hmid j = Gpre j := by
                have h1 := hG1_le_Hmid j
                have h2 := hHmid_le j
                simp only [Gpre, Function.update_of_ne hjm] at h2
                exact (le_antisymm h2 h1).trans (by simp only [Gpre, Function.update_of_ne hjm])
              rw [hEq]; exact hj
          -- So `a` IS accepted at `Hmid`! Thus some machine gets `Slot.real a`, so in `Gpre`
          -- some machine has `≥ Slot.real a`, contradicting `∀ k, Gpre k ≤ Slot.real Ilast <
          -- Slot.real a`!
          have hacc_a : ∃ jstar, (slotStep m Hmid a).1 jstar = Slot.real a := by
            cases h : latestAvailSlot m Hmid a with
            | none => exact absurd hHmid_av (latestAvailSlot_eq_none_iff.mp h j)
            | some js => rw [slotStep_of_some h]; exact ⟨js, Function.update_self js _ Hmid⟩
          obtain ⟨js, hjs⟩ := hacc_a
          have hle_end : Slot.real a ≤ Gpre js := by
            have h1 := congrArg Prod.fst hstep_sim
            dsimp only at h1
            simp only [slotSimList_cons] at h1
            rw [← h1, ← hjs]
            exact hslot_mono pre2 (slotStep m Hmid a).1 js
          have hGpre_le : Gpre js ≤ Slot.real Ilast := by
            have hle : Gpre js ≤ Gpre ⟨m - 1, by omega⟩ :=
              hGpre_mono (Fin.mk_le_mk.mpr (by have := js.2; omega))
            simpa [Gpre] using hle
          exact not_lt_of_ge (le_trans hle_end hGpre_le) ha_pt.2
      simp [ha_eq]
  -- Now `slotSimList m G1 tail1` splits at `pre ++ Ipp :: suf`!
  have hsim_split : slotSimList m G1 tail1 =
      let r2 := slotSimList m (slotStep m Gpre Ipp).1 ((P.filter (fun K => Ipp < K)).sort (· ≤ ·))
      (r2.1, cnt + r2.2) := by
    rw [htail_eq, slotSimList_append]
    dsimp only
    rw [hsim_pre, hsuf_eq]
    simp only [slotSimList_cons]
    have hst_c : (slotStep m Gpre Ipp).2 = 1 := by
      cases h : latestAvailSlot m Gpre Ipp with
      | none =>
        have h0ne : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
          intro h0; have := congrArg Fin.val h0; dsimp only at this; omega
        have hav0 : Slot.avail (Gpre ⟨0, by omega⟩) Ipp := by
          simp only [Gpre, G1, Function.update_of_ne h0ne]; exact hG0_av_Ipp
        exact absurd hav0 (latestAvailSlot_eq_none_iff.mp h ⟨0, by omega⟩)
      | some _ => rw [slotStep_of_some h]
    rw [hst_c]
    dsimp only at hcnt_pos ⊢
    exact Prod.ext rfl (by omega)
  have hvG2 := (validGeneralState_nextGreedyState hvGpre hnext_pre).1
  refine ⟨hIp_le_Il, hIl_lt_Ipp, hcnt_pos, hvG2, ?_,
    by rw [hsim_split], by rw [hsim_split]⟩
  -- Compressible of type `(a)` if `Ipp ∉ activeSet P`, else type `(c)`!
  by_cases hIppA : Ipp ∈ activeSet P
  · -- Active `Ipp`: `Iplus < Ipp` and `Iplus` not contained in `Ipp`, so `Iplus.start < Ipp.start`
    have hIp_s_lt : Iplus.start < Ipp.start := by
      by_contra hle
      have hc : ContainedIn Iplus Ipp :=
        ⟨le_of_not_gt hle, Interval.finish_le_of_lt hIp_lt_Ipp⟩
      exact (mem_activeSet_iff.mp hIppA).2 Iplus hIP (ne_of_lt hIp_lt_Ipp) hc
    -- Hence `G (m - 2)` is available for `Ipp`!
    have hGm2_av : Slot.avail (Gpre ⟨m - 2, by omega⟩) Ipp := by
      have hm2_ne : (⟨m - 2, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simp only [Gpre, G1, Function.update_of_ne hm2_ne]
      have hle_m2 : G ⟨m - 2, by omega⟩ ≤ Slot.real Im :=
        hlast ▸ hv.1 (Fin.mk_le_mk.mpr (by omega))
      exact slot_avail_of_le hle_m2 (hv.2.1 ⟨m - 2, by omega⟩).2.2
        (fun X hX => hv.real_mem (hX ▸ hlast)) hIppP (le_trans hcomp (le_of_lt hIp_s_lt))
    -- So `latestAvailSlot m Gpre Ipp = some jstar` with `0 < jstar.1`!
    cases hlat2 : latestAvailSlot m Gpre Ipp with
    | none => exact absurd hGm2_av (latestAvailSlot_eq_none_iff.mp hlat2 ⟨m - 2, by omega⟩)
    | some jstar =>
      have hjpos : 0 < jstar.1 := by
        by_contra h0
        have hj0 : jstar = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hj0] at hlat2
        have hle_0 := (latestAvailSlot_spec hlat2).2 ⟨m - 2, by omega⟩ hGm2_av
        have h0_le_m2 : Gpre ⟨0, by omega⟩ ≤ Gpre ⟨m - 2, by omega⟩ :=
          hGpre_mono (Fin.mk_le_mk.mpr (show 0 ≤ m - 2 by omega))
        have hEq0 : Gpre ⟨0, by omega⟩ = Gpre ⟨m - 2, by omega⟩ := le_antisymm h0_le_m2 hle_0
        have hge := listArgmax_reverse_largest' Gpre _ hlat2 ⟨m - 2, by omega⟩
          (decide_eq_true hGm2_av) hEq0.symm
        have : m - 2 ≤ 0 := hge
        omega
      exact subcase2_isCompressibleSlot hm hvGpre (Function.update_self _ _ G1) hnext_pre
        hIpp_ov_Il hlat2 hjpos
  · exact inactive_next_isCompressibleSlot hd (by omega) hvGpre hnext_pre hIppA

/-- **Repaired Case `(***)`**: When `greedyTreeSkip` lands on `some Kstar`, the sorted successor
state satisfies `ValidGeneralState` and `IsCompressibleSlot` of type `(b)`. -/
theorem skip_at_star_isCompressibleSlot {P : Finset (Interval α)}
    {m : ℕ} (hm : 2 ≤ m) {I : Fin m → Interval α}
    (hv : ValidGeneralState P (by omega) (fun j => Slot.real (I j)))
    (hact : ∀ j, I j ∈ activeSet P) (hinj : Function.Injective I)
    (hov : ∀ i j, Overlaps (I i) (I j))
    {Kstar : Interval α} (hstar : earliestCommonAnc P I = some Kstar) :
    let S_end := fun j : Fin m => Slot.real (skipChainLast P (some Kstar) (I j))
    let G' := sortVec (slotStep m S_end Kstar).1
    ValidGeneralState P (by omega) G' ∧
    IsCompressibleSlot P hm G' := by
  obtain ⟨hst_c, hst_K, hst_P⟩ := lemma_greedy_tree_skip_at_star (by omega) I hact hinj hov hstar
  have hskip := lemma_greedy_tree_skip (by omega) I hact hinj hov
  have hneU : (Finset.image I Finset.univ).Nonempty :=
    Finset.image_nonempty.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set Imax := (Finset.image I Finset.univ).max' hneU
  have hImax_eq : Imax = I ⟨m - 1, by omega⟩ := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]; intro K hK; rw [Finset.mem_image] at hK
      obtain ⟨j, _, rfl⟩ := hK
      exact hv.1 (Fin.mk_le_mk.mpr (by have := j.2; omega))
    · exact Finset.le_max' (Finset.image I Finset.univ) (I ⟨m - 1, by omega⟩)
        (Finset.mem_image.mpr ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, rfl⟩)
  have hKstar_A : Kstar ∈ activeSet P := (earliestCommonAnc_eq_some_iff.mp hstar).1
  have hKstar_P : Kstar ∈ P := activeSet_subset P hKstar_A
  have hImax_lt_K : Imax < Kstar := by
    obtain ⟨_, ⟨j₁, j₂, hjne, hch₁, hch₂⟩, _⟩ := earliestCommonAnc_eq_some_iff.mp hstar
    have hle₁ := greedyChain_mem_le_self_two hch₁
    have hle₂ := greedyChain_mem_le_self_two hch₂
    have hex_lt : ∃ j' : Fin m, I j' < Kstar ∧ Kstar ∈ greedyChain (activeSet P) (I j') := by
      rcases eq_or_lt_of_le hle₁ with heq₁ | hlt₁
      · rcases eq_or_lt_of_le hle₂ with heq₂ | hlt₂
        · exact False.elim (hjne (hinj (heq₁.trans heq₂.symm)))
        · exact ⟨j₂, hlt₂, hch₂⟩
      · exact ⟨j₁, hlt₁, hch₁⟩
    obtain ⟨j', hj'_lt, hch'⟩ := hex_lt
    have hcomp_j' : (I j').finish ≤ Kstar.start := by
      cases hc : greedyChain (activeSet P) (I j') with
      | nil => rw [hc] at hch'; cases hch'
      | cons hd0 tl0 =>
        have hhd : hd0 = I j' :=
          Option.some.inj (by rw [← greedyChain_head? (activeSet P) (I j'), hc]; rfl)
        subst hhd; rw [hc] at hch'
        rcases List.mem_cons.mp hch' with rfl | htl0
        · exact False.elim (lt_irrefl _ hj'_lt)
        · have hpwc := greedyChain_pairwise_compatible (activeSet P) (I j')
          rw [hc] at hpwc
          exact (List.pairwise_cons.mp hpwc).1 Kstar htl0
    have hov_max : ¬ Compatible (I j') Imax := by
      rw [hImax_eq]; exact hov j' ⟨m - 1, by omega⟩
    have hstart_lt : Imax.start < (I j').finish := by
      by_contra hge
      exact hov_max (Or.inl (le_of_not_gt hge))
    have hImax_s_lt : Imax.start < Kstar.start := lt_of_lt_of_le hstart_lt hcomp_j'
    by_contra hnotlt
    have hKle : Kstar ≤ Imax := le_of_not_gt hnotlt
    have hKne : Kstar ≠ Imax := fun h => by rw [h] at hImax_s_lt; exact lt_irrefl _ hImax_s_lt
    have hcont : ContainedIn Kstar Imax :=
      ⟨le_of_lt hImax_s_lt, Interval.finish_le_of_le hKle⟩
    have hImax_A : Imax ∈ activeSet P := hImax_eq ▸ hact ⟨m - 1, by omega⟩
    exact (mem_activeSet_iff.mp hImax_A).2 Kstar hKstar_P hKne hcont
  have hpt : partTail P (by omega) (fun j => Slot.real (I j)) =
      (P.filter (fun K => Imax < K)).sort (· ≤ ·) :=
    partTail_of_some P (by rw [stateMaxReal_of_mono (by omega) hv.1, hImax_eq])
  have hsplit_K : (P.filter (fun K => Imax < K)).sort (· ≤ ·) =
      (P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·) ++
      (P.filter (fun K => Kstar < K)).sort (· ≤ ·) := by
    have hnd1 := Finset.sort_nodup (P.filter (fun K => Imax < K)) (· ≤ ·)
    have hnd2 : ((P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·) ++
        (P.filter (fun K => Kstar < K)).sort (· ≤ ·)).Nodup := by
      rw [List.nodup_append]
      refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun a ha b hb heq => ?_⟩
      subst heq; rw [Finset.mem_sort, Finset.mem_filter] at ha hb
      exact not_lt_of_ge ha.2.2 hb.2
    have hperm : ((P.filter (fun K => Imax < K)).sort (· ≤ ·)).Perm
        ((P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·) ++
         (P.filter (fun K => Kstar < K)).sort (· ≤ ·)) :=
      (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => by
        simp only [Finset.mem_sort, Finset.mem_filter, List.mem_append]
        constructor
        · rintro ⟨hxP, hxgt⟩
          by_cases hle : x ≤ Kstar
          · exact Or.inl ⟨hxP, hxgt, hle⟩
          · exact Or.inr ⟨hxP, lt_of_not_ge hle⟩
        · rintro (⟨hxP, hxgt, _⟩ | ⟨hxP, hxgt⟩)
          · exact ⟨hxP, hxgt⟩
          · exact ⟨hxP, lt_trans hImax_lt_K hxgt⟩
    have hpw2 : ((P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·) ++
        (P.filter (fun K => Kstar < K)).sort (· ≤ ·)).Pairwise (· ≤ ·) := by
      rw [List.pairwise_append]
      refine ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, fun a ha b hb => ?_⟩
      rw [Finset.mem_sort, Finset.mem_filter] at ha hb
      exact le_of_lt (lt_of_le_of_lt ha.2.2 hb.2)
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (Finset.pairwise_sort _ _) hpw2
  have hL_split : (P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·) =
      (P.filter (fun K => Imax < K ∧ beforeAnc (some Kstar) K)).sort (· ≤ ·) ++ [Kstar] := by
    have hnd2 : ((P.filter (fun K => Imax < K ∧ beforeAnc (some Kstar) K)).sort (· ≤ ·) ++
        [Kstar]).Nodup := by
      rw [List.nodup_append]
      refine ⟨Finset.sort_nodup _ _, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
      rw [List.mem_singleton] at hb; rw [hb] at heq; rw [heq] at ha
      rw [Finset.mem_sort, Finset.mem_filter] at ha
      exact lt_irrefl _ (ha.2.2 Kstar rfl)
    have hperm : ((P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·)).Perm
        ((P.filter (fun K => Imax < K ∧ beforeAnc (some Kstar) K)).sort (· ≤ ·) ++ [Kstar]) :=
      (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd2).mpr fun x => by
        simp only [Finset.mem_sort, Finset.mem_filter, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨hxP, hxgt, hxle⟩
          rcases eq_or_lt_of_le hxle with rfl | hxlt
          · exact Or.inr rfl
          · exact Or.inl ⟨hxP, hxgt, fun _ h => by cases h; exact hxlt⟩
        · rintro (⟨hxP, hxgt, hxb⟩ | rfl)
          · exact ⟨hxP, hxgt, le_of_lt (hxb Kstar rfl)⟩
          · exact ⟨hKstar_P, hImax_lt_K, le_rfl⟩
    have hpw2 : ((P.filter (fun K => Imax < K ∧ beforeAnc (some Kstar) K)).sort (· ≤ ·) ++
        [Kstar]).Pairwise (· ≤ ·) := by
      rw [List.pairwise_append]
      refine ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb; rw [hb]
      rw [Finset.mem_sort, Finset.mem_filter] at ha
      exact le_of_lt (ha.2.2 Kstar rfl)
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (Finset.pairwise_sort _ _) hpw2
  set S_end := fun j : Fin m => Slot.real (skipChainLast P (some Kstar) (I j))
  have hsim_eq : (slotSimList m (fun j => Slot.real (I j))
      ((P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·))).1 =
      (slotStep m S_end Kstar).1 := by
    rw [hL_split, slotSimList_append]
    dsimp only
    have h1 : (slotSimList m (fun j => Slot.real (I j))
        ((P.filter (fun K => Imax < K ∧ beforeAnc (some Kstar) K)).sort (· ≤ ·))).1 = S_end := by
      funext j
      have hs := hskip.1 j
      rw [hstar] at hs
      exact hs
    rw [h1]; rfl
  have hvG' : ValidGeneralState P (by omega) (sortVec (slotStep m S_end Kstar).1) := by
    have := validGeneralState_slotSimList_prefix hv (hpt.trans hsplit_K)
    rwa [hsim_eq] at this
  -- Every slot of `(slotStep m S_end Kstar).1` is `≤ Slot.real Kstar`, and `Kstar` + an active
  -- child `Ip` with `leftmostCompatible P Ip = some Kstar` both appear!
  set G' := sortVec (slotStep m S_end Kstar).1
  obtain ⟨jK, hjK⟩ := hst_K
  obtain ⟨jP, Ip, hIpA, hjP, hlcIp⟩ := hst_P
  have hK_in : ∃ i, G' i = Slot.real Kstar :=
    (mem_range_sortVec_iff (slotStep m S_end Kstar).1 (Slot.real Kstar)).mpr ⟨jK, hjK⟩
  have hIp_in : ∃ i, G' i = Slot.real Ip :=
    (mem_range_sortVec_iff (slotStep m S_end Kstar).1 (Slot.real Ip)).mpr ⟨jP, hjP⟩
  have hskip_lt : ∀ k : Fin m, skipChainLast P (some Kstar) (I k) < Kstar := fun k => by
    rw [skipChainLast_eq_getLastD]
    cases hl : (skipChainPrefix P (some Kstar) (I k)).getLast? with
    | none =>
      dsimp only [Option.getD]
      have hle : I k ≤ Imax :=
        Finset.le_max' (Finset.image I Finset.univ) (I k)
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      exact lt_of_le_of_lt hle hImax_lt_K
    | some x =>
      dsimp only [Option.getD]
      have hmem : x ∈ skipChainPrefix P (some Kstar) (I k) := List.mem_of_getLast? hl
      rw [skipChainPrefix_eq_filter] at hmem
      exact (of_decide_eq_true (List.mem_filter.mp hmem).2) Kstar rfl
  have hall_le_K : ∀ j : Fin m, G' j ≤ Slot.real Kstar := by
    intro j
    obtain ⟨k, hk⟩ := (mem_range_sortVec_iff (slotStep m S_end Kstar).1 (G' j)).mp ⟨j, rfl⟩
    rw [← hk]
    cases h : latestAvailSlot m S_end Kstar with
    | none => rw [slotStep_of_none h]; exact le_of_lt (hskip_lt k)
    | some js =>
      rw [slotStep_of_some h]
      dsimp only
      by_cases hkj : k = js
      · subst hkj; rw [Function.update_self]
      · rw [Function.update_of_ne hkj]; exact le_of_lt (hskip_lt k)
  have hlast' : G' ⟨m - 1, by omega⟩ = Slot.real Kstar := by
    obtain ⟨iK, hiK⟩ := hK_in
    exact le_antisymm (hall_le_K _) (hiK ▸ hvG'.1 (Fin.mk_le_mk.mpr (by have := iK.2; omega)))
  obtain ⟨p, hp⟩ := hIp_in
  have hIpltK : Ip < Kstar :=
    Or.inl (lt_of_le_of_lt (leftmostCompatible_eq_some_iff.mp hlcIp).2.1 Kstar.lt)
  have hp_lt : p.1 < m - 1 := by
    have := p.2; by_contra hge
    have hpeq : p = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hpeq, hlast'] at hp
    exact ne_of_lt hIpltK (Slot.real.inj hp.symm)
  exact ⟨hvG', fun j => (hvG'.2.1 j).1, hvG'.1, Kstar, hKstar_P, hlast',
    Or.inr (Or.inl ⟨hKstar_A, p, hp_lt, Ip, hIpA, hp, hlcIp⟩)⟩


end GeneralTransitionCases

end Papers.arxiv_2203_14310
