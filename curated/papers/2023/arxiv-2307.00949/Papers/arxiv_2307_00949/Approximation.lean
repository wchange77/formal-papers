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

public import Papers.arxiv_2307_00949.Realignment
public import Papers.arxiv_2307_00949.StairAndCost
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation Guarantee (`arXiv:2307.00949`, Section 5.4 & 5.5)

This file formalizes the final steps of the approximation analysis of Gunther Bidlingmaier,
*Greedy Minimum-Energy Scheduling* (`arXiv:2307.00949`, `main.tex:634–712`):

- **Lemma `lemma:constellation`** (`lemma_constellation`, `main.tex:634–664`): an idle interval
  `I_id` on processor `p` in `S_real` with adjacent busy intervals `B_l` (possibly empty when
  `I_id.lo = 0`) and `B_r` (nonempty, `I_id.hi < d`) satisfying `crit(B_l) ≤ 1` and
  `crit(B_r) ≤ 1` forces `p = 0` (processor 1) and `φ̂(B_l ∪ I_id ∪ B_r) > 0`.
- **Lemma `lemma:intersection`** (`lemma_intersection`, `main.tex:666–682`): every idle interval
  on processor `p` in an optimal stair-property schedule `S_opt` intersects at most two distinct
  idle intervals of processor `p` in `S_real`.
- **Theorem `theorem:approximation`** (`theorem_approximation`, `main.tex:688–712`): Algorithm
  `PLTR` constructs a feasible schedule of energy cost at most `2 * OPT + P`.
- `nonvacuity_witness`: unconditional non-degenerate joint-hypothesis witness on a 2-processor,
  4-slot, 3-job instance with positive turn-on cost `q = 2`.

## Main results

- `lemma_constellation`: Lemma `lemma:constellation` (`main.tex:634–664`).
- `lemma_intersection`: Lemma `lemma:intersection` (`main.tex:666–682`).
- `theorem_approximation`: Theorem `theorem:approximation` (`main.tex:688–712`).
- `nonvacuity_witness`: concrete non-degenerate instantiation of `theorem_feasibility` and
  `theorem_approximation`.

## References

* Gunther Bidlingmaier, *Greedy Minimum-Energy Scheduling*, `arXiv:2307.00949`.
-/

public section

namespace Papers.arxiv_2307_00949

/-! ### Helper Lemmas for `lemma:constellation` -/

/-- No valley closed during `realign C` can contain a slot `t` with `vol(t) = 0` in `S_pltr`. -/
private theorem not_closed_at_zero_vol {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I) {t : Fin (I.horizon + 1)}
    (hvol0 : busyCount (pltrSchedule I).busyPattern t = 0) :
    ∀ j, ∀ U ∈ (realign C).closedOn j, t ∉ U.toFinset := by
  intro j U hU htU
  have hprops := (lemma_s_real hfeas C).2.closedOn_props j U hU
  have hle := card_valleyJobs_le_busyCount (S := pltrSchedule I) U htU
  omega

/-- If `t0 ∈ D` lies in no closed valley of `realign C`, and every slot of `D` has `crit ≤ 1`,
then no closed valley intersects `D`. -/
private theorem not_closed_on_low_crit_interval {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I)
    {D : TimeInterval I.horizon} {t0 : Fin (I.horizon + 1)} (ht0D : t0 ∈ D.toFinset)
    (ht0_not : ∀ j, ∀ U ∈ (realign C).closedOn j, t0 ∉ U.toFinset)
    (hcrit1 : ∀ t ∈ D.toFinset, C.crit t ≤ 1) :
    ∀ t ∈ D.toFinset, ∀ j, ∀ U ∈ (realign C).closedOn j, t ∉ U.toFinset := by
  intro t htD j U hU htU
  have hprops := (lemma_s_real hfeas C).2.closedOn_props j U hU
  have ht0_notU : t0 ∉ U.toFinset := ht0_not j U hU
  have hloD : D.lo.val ≤ t0.val := ((TimeInterval.mem_toFinset_iff D).mp ht0D).1
  have hhiD : t0.val ≤ D.hi.val := ((TimeInterval.mem_toFinset_iff D).mp ht0D).2
  have hloDt : D.lo.val ≤ t.val := ((TimeInterval.mem_toFinset_iff D).mp htD).1
  have hhiDt : t.val ≤ D.hi.val := ((TimeInterval.mem_toFinset_iff D).mp htD).2
  have hloU : U.lo.val ≤ t.val := ((TimeInterval.mem_toFinset_iff U).mp htU).1
  have hhiU : t.val ≤ U.hi.val := ((TimeInterval.mem_toFinset_iff U).mp htU).2
  by_cases hlt : t0.val < U.lo.val
  · have hmem : (⟨U.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∈ D.toFinset :=
      (TimeInterval.mem_toFinset_iff D).mpr
        ⟨show D.lo.val ≤ U.lo.val - 1 by omega, show U.lo.val - 1 ≤ D.hi.val by omega⟩
    have hc1 := hcrit1 _ hmem
    have hc2 := hprops.2.2.2.1 hprops.2.1
    omega
  · have hgt : U.hi.val < t0.val := by
      by_contra hle
      exact ht0_notU ((TimeInterval.mem_toFinset_iff U).mpr
        ⟨show U.lo.val ≤ t0.val by omega, show t0.val ≤ U.hi.val by omega⟩)
    have hmem : (⟨U.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∈ D.toFinset :=
      (TimeInterval.mem_toFinset_iff D).mpr
        ⟨show D.lo.val ≤ U.hi.val + 1 by omega, show U.hi.val + 1 ≤ D.hi.val by omega⟩
    have hc1 := hcrit1 _ hmem
    have hc2 := hprops.2.2.2.2.1 (by omega)
    omega

/-- If `I_id` is idle on processor 1 (`p = 0`) in `S_real` and `I_id.hi` lies in no closed
valley, then every slot in `I_id` has `crit ≤ 1`. -/
private theorem crit_le_one_on_idle_of_hi_unclosed {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I)
    {I_id : TimeInterval I.horizon}
    (hidle : ∀ t ∈ I_id.toFinset, realPattern C ⟨0, I.numProcs_pos⟩ t = false)
    (hhi_not : ∀ j, ∀ U ∈ (realign C).closedOn j, I_id.hi ∉ U.toFinset) :
    ∀ t ∈ I_id.toFinset, C.crit t ≤ 1 := by
  classical
  have htf := theorem_feasibility I hfeas
  let bad : Finset (Fin (I.horizon + 1)) := I_id.toFinset.filter fun t ↦ 2 ≤ C.crit t
  by_contra hnot
  push Not at hnot
  obtain ⟨t0, ht0_in, ht0_gt⟩ := hnot
  have hne : bad.Nonempty := ⟨t0, Finset.mem_filter.mpr ⟨ht0_in, by omega⟩⟩
  let tMax := bad.max' hne
  have htMax_mem := Finset.mem_filter.mp (Finset.max'_mem bad hne)
  have haug_true : augPattern C ⟨0, I.numProcs_pos⟩ tMax = true := by
    rw [augPattern_eq_true_iff]
    left
    have hvol_ge := C.crit_sub_one_le_busyCount tMax
    have hcrit_ge : 2 ≤ C.crit tMax := htMax_mem.2
    exact (htf.2.1.busy_iff_lt_busyCount ⟨0, I.numProcs_pos⟩ tMax).mpr (by dsimp; omega)
  have hreal_false := hidle tMax htMax_mem.1
  have hex_closed : ∃ j, ∃ U ∈ (realign C).closedOn j, tMax ∈ U.toFinset := by
    by_contra hnone
    push Not at hnone
    have heq := realPattern_eq_augPattern_of_not_closed C hnone ⟨0, I.numProcs_pos⟩
    rw [hreal_false, haug_true] at heq
    exact absurd heq (by decide)
  obtain ⟨j, U, hU, htMax_U⟩ := hex_closed
  have hprops := (lemma_s_real hfeas C).2.closedOn_props j U hU
  have hhi_notU := hhi_not j U hU
  have h1 : I_id.lo.val ≤ tMax.val := ((TimeInterval.mem_toFinset_iff I_id).mp htMax_mem.1).1
  have h2 : tMax.val ≤ I_id.hi.val := ((TimeInterval.mem_toFinset_iff I_id).mp htMax_mem.1).2
  have h3 : U.lo.val ≤ tMax.val := ((TimeInterval.mem_toFinset_iff U).mp htMax_U).1
  have h4 : tMax.val ≤ U.hi.val := ((TimeInterval.mem_toFinset_iff U).mp htMax_U).2
  have hUhi_lt : U.hi.val < I_id.hi.val := by
    by_contra hge
    exact hhi_notU ((TimeInterval.mem_toFinset_iff U).mpr
      ⟨show U.lo.val ≤ I_id.hi.val by omega, show I_id.hi.val ≤ U.hi.val by omega⟩)
  let tNext : Fin (I.horizon + 1) := ⟨U.hi.val + 1, by omega⟩
  have htNext_in : tNext ∈ I_id.toFinset :=
    (TimeInterval.mem_toFinset_iff I_id).mpr
      ⟨show I_id.lo.val ≤ U.hi.val + 1 by omega, show U.hi.val + 1 ≤ I_id.hi.val by omega⟩
  have htNext_crit : 2 ≤ C.crit tNext := hprops.2.2.2.2.1 (by omega)
  have htNext_bad : tNext ∈ bad := Finset.mem_filter.mpr ⟨htNext_in, htNext_crit⟩
  have hle_max : tNext.val ≤ tMax.val := Finset.le_max' bad tNext htNext_bad
  dsimp [tNext] at hle_max
  omega

/-- Moving the unique job `j` running at slot `t_from` (where `vol(t_from) = 1`) to a completely
idle slot `t_to ∈ E_j` (`t_to ≠ t_from`, `vol(t_to) = 0`) preserves feasibility and changes
`busyCount` only at `t_from` (`1 → 0`) and `t_to` (`0 → 1`). -/
private theorem move_single_job_schedule {J : Type*} {I : Instance J} {S : Schedule I}
    (hS : S.IsFeasible) {p_from : Fin I.numProcs} {t_from t_to : Fin (I.horizon + 1)} {j : J}
    (hassign : S.assign p_from t_from = some j)
    (hvol_from : busyCount S.busyPattern t_from = 1)
    (hvol_to : busyCount S.busyPattern t_to = 0)
    (hto_exec : t_to ∈ I.execInterval j) (hne : t_to ≠ t_from) :
    ∃ S' : Schedule I,
      S'.IsFeasible ∧
      busyCount S'.busyPattern t_from = 0 ∧
      busyCount S'.busyPattern t_to = 1 ∧
      ∀ s : Fin (I.horizon + 1), s ≠ t_from → s ≠ t_to →
        busyCount S'.busyPattern s = busyCount S.busyPattern s := by
  classical
  have hall_from_other : ∀ p : Fin I.numProcs, p ≠ p_from → S.assign p t_from = none := by
    intro p hp
    cases h : S.assign p t_from with
    | none => rfl
    | some j' =>
      have hsub : ({p_from, p} : Finset (Fin I.numProcs)) ⊆
          Finset.univ.filter fun q ↦ S.busyPattern q t_from = true := by
        intro q hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩
        rw [Schedule.busyPattern_eq_isSome]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · simp [hassign]
        · simp [h]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hp.symm, ← busyCount_eq_card, hvol_from] at hle
      omega
  have hall_to_none : ∀ p : Fin I.numProcs, S.assign p t_to = none := by
    intro p
    cases h : S.assign p t_to with
    | none => rfl
    | some j' =>
      have hmem : p ∈ Finset.univ.filter fun q ↦ S.busyPattern q t_to = true := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
        rw [Schedule.busyPattern_eq_isSome]; simp [h]
      have hpos : 0 < busyCount S.busyPattern t_to := by
        rw [busyCount_eq_card]; exact Finset.card_pos.mpr ⟨p, hmem⟩
      omega
  let p0 : Fin I.numProcs := ⟨0, I.numProcs_pos⟩
  let S' : Schedule I :=
    { assign := fun p t ↦
        if t = t_from then none
        else if t = t_to then if p = p0 then some j else none
        else S.assign p t }
  have hS'_feas : S'.IsFeasible := by
    refine ⟨?_, ?_, ?_⟩
    · intro p t j' h
      dsimp [S'] at h
      split_ifs at h with h1 h2 h3
      · subst h2; cases h; exact hto_exec
      · exact hS.in_exec p t j' h
    · intro t k₁ k₂ j' h1 h2
      dsimp [S'] at h1 h2
      split_ifs at h1 h2 with ht1 ht2 hk1 hk2
      · rw [hk1, hk2]
      · exact hS.no_parallel t k₁ k₂ j' h1 h2
    · intro j'
      rw [Schedule.volJob_eq_card]
      by_cases hj : j' = j
      · rw [hj]
        have hruns_from : S.runsAt j t_from := ⟨p_from, hassign⟩
        have hruns_to : ¬ S.runsAt j t_to := by
          rintro ⟨p, hp⟩; rw [hall_to_none p] at hp; cases hp
        have hset : (Finset.univ.filter fun t ↦ S'.runsAt j t) =
            insert t_to ((Finset.univ.filter fun t ↦ S.runsAt j t).erase t_from) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase]
          by_cases ht1 : t = t_from
          · subst ht1
            constructor
            · rintro ⟨p, hp⟩; simp [S'] at hp
            · rintro (heq | ⟨hne', _⟩)
              · exact absurd heq.symm hne
              · exact absurd rfl hne'
          · by_cases ht2 : t = t_to
            · subst ht2
              exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨p0, by simp [S', hne]⟩⟩
            · constructor
              · rintro ⟨p, hp⟩
                right; exact ⟨ht1, p, by simpa [S', ht1, ht2] using hp⟩
              · rintro (rfl | ⟨_, p, hp⟩)
                · exact absurd rfl ht2
                · exact ⟨p, by simpa [S', ht1, ht2] using hp⟩
        rw [hset]
        have hnot_mem : t_to ∉ (Finset.univ.filter fun t ↦ S.runsAt j t).erase t_from := by
          intro hm
          exact hruns_to (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2
        have hmem_from : t_from ∈ Finset.univ.filter fun t ↦ S.runsAt j t :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hruns_from⟩
        rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_erase_add_one hmem_from,
          ← Schedule.volJob_eq_card]
        exact hS.complete j
      · have hset : (Finset.univ.filter fun t ↦ S'.runsAt j' t) =
            Finset.univ.filter fun t ↦ S.runsAt j' t := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases ht1 : t = t_from
          · subst ht1
            constructor
            · rintro ⟨p, hp⟩; simp [S'] at hp
            · rintro ⟨p, hp⟩
              by_cases hpp : p = p_from
              · subst hpp; rw [hassign] at hp; exact absurd (Option.some.inj hp).symm hj
              · rw [hall_from_other p hpp] at hp; cases hp
          · by_cases ht2 : t = t_to
            · subst ht2
              constructor
              · rintro ⟨p, hp⟩
                dsimp [S'] at hp
                rw [ite_eq_right hne, ite_eq_left rfl] at hp
                split_ifs at hp
                exact absurd (Option.some.inj hp).symm hj
              · rintro ⟨p, hp⟩; rw [hall_to_none p] at hp; cases hp
            · constructor <;> rintro ⟨p, hp⟩ <;> exact ⟨p, by simpa [S', ht1, ht2] using hp⟩
        rw [hset, ← Schedule.volJob_eq_card]
        exact hS.complete j'
  refine ⟨S', hS'_feas, ?_, ?_, ?_⟩
  · rw [busyCount_eq_card]
    have : (Finset.univ.filter fun p ↦ S'.busyPattern p t_from = true) = ∅ := by
      ext p; simp [Schedule.busyPattern_eq_isSome, S']
    rw [this, Finset.card_empty]
  · rw [busyCount_eq_card]
    have : (Finset.univ.filter fun p ↦ S'.busyPattern p t_to = true) = {p0} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Schedule.busyPattern_eq_isSome, S', ite_eq_right hne]
      by_cases hp : p = p0 <;> simp [hp]
    rw [this, Finset.card_singleton]
  · intro s hs1 hs2
    rw [busyCount_eq_card, busyCount_eq_card]
    congr 1
    ext p
    simp [Schedule.busyPattern_eq_isSome, S', hs1, hs2]

/-- If `B` is a busy interval on processor `p = 0` in `S_real` with `crit(B) ≤ 1`, no closed
valley intersects `B`, and `B.hi + 1 ≤ d`, then `B.hi + 1` also lies in no closed valley and has
`vol(B.hi + 1) = 0` in `S_pltr`. -/
private theorem zero_vol_after_unclosed_low_crit_busy {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I)
    {B : TimeInterval I.horizon}
    (hB : IsBusyInterval (realPattern C ⟨0, I.numProcs_pos⟩) B)
    (hB1 : C.critInterval B ≤ 1)
    (hB_uncl : ∀ t ∈ B.toFinset, ∀ j, ∀ U ∈ (realign C).closedOn j, t ∉ U.toFinset)
    (hlt_d : B.hi.val + 1 ≤ I.horizon) :
    busyCount (pltrSchedule I).busyPattern ⟨B.hi.val + 1, by omega⟩ = 0 := by
  have htf := theorem_feasibility I hfeas
  let tNext : Fin (I.horizon + 1) := ⟨B.hi.val + 1, by omega⟩
  have hnot_cl : ∀ j, ∀ U ∈ (realign C).closedOn j, tNext ∉ U.toFinset := by
    intro j U hU htU
    have hprops := (lemma_s_real hfeas C).2.closedOn_props j U hU
    have hloU : U.lo.val ≤ B.hi.val + 1 := ((TimeInterval.mem_toFinset_iff U).mp htU).1
    have hhiU : B.hi.val + 1 ≤ U.hi.val := ((TimeInterval.mem_toFinset_iff U).mp htU).2
    by_cases hlo_eq : U.lo.val = B.hi.val + 1
    · have hc2 := hprops.2.2.2.1 hprops.2.1
      have hfin : (⟨U.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) = B.hi :=
        Fin.ext (by dsimp; omega)
      rw [hfin] at hc2
      have hc1 := C.crit_le_critInterval B.hi_mem_toFinset
      omega
    · have hmem : B.hi ∈ U.toFinset :=
        (TimeInterval.mem_toFinset_iff U).mpr
          ⟨show U.lo.val ≤ B.hi.val by omega, show B.hi.val ≤ U.hi.val by omega⟩
      exact hB_uncl B.hi B.hi_mem_toFinset j U hU hmem
  have hreal_false : realPattern C ⟨0, I.numProcs_pos⟩ tNext = false := hB.2.2 hlt_d
  have haug_false : augPattern C ⟨0, I.numProcs_pos⟩ tNext = false := by
    rw [← realPattern_eq_augPattern_of_not_closed C hnot_cl]
    exact hreal_false
  by_contra hpos
  have htrue : (pltrSchedule I).busyPattern ⟨0, I.numProcs_pos⟩ tNext = true :=
    (htf.2.1.busy_iff_lt_busyCount ⟨0, I.numProcs_pos⟩ tNext).mpr (by
      change 0 < busyCount (pltrSchedule I).busyPattern tNext
      dsimp only [tNext] at hpos ⊢; omega)
  have haug_true : augPattern C ⟨0, I.numProcs_pos⟩ tNext = true :=
    (augPattern_eq_true_iff ..).mpr (Or.inl htrue)
  rw [haug_false] at haug_true
  exact absurd haug_true (by decide)

/-! ### Lemma `lemma:constellation` (`main.tex:634–664`) -/

/-- **Lemma `lemma:constellation`** (`main.tex:634–664`): let `I_id` be an idle interval in
`S_real` on processor `p`, with adjacent busy intervals `B_l` (possibly `none` when `I_id.lo = 0`)
and `B_r` (nonempty, `I_id.hi < d`) satisfying `crit(B_l) ≤ 1` and `crit(B_r) ≤ 1`. Then
`p.val = 0` (1-indexed processor 1) and `φ̂(B_l ∪ I_id ∪ B_r) > 0` (in fact `φ̂(I_id ∪ B_r) > 0`).
-/
theorem lemma_constellation {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I)
    {p : Fin I.numProcs} {I_id B_r : TimeInterval I.horizon}
    (B_l : Option (TimeInterval I.horizon))
    (hI : IsIdleInterval (realPattern C p) I_id)
    (hBr : IsBusyInterval (realPattern C p) B_r)
    (hI_lt_d : I_id.hi.val < I.horizon)
    (hBr_adj : B_r.lo.val = I_id.hi.val + 1)
    (hBl_spec : match B_l with
      | none => I_id.lo.val = 0
      | some Bl => IsBusyInterval (realPattern C p) Bl ∧ Bl.hi.val + 1 = I_id.lo.val ∧
          C.critInterval Bl ≤ 1)
    (hBr1 : C.critInterval B_r ≤ 1) :
    p.val = 0 ∧
      0 < I.peakDensity ((B_l.elim ∅ TimeInterval.toFinset) ∪ I_id.toFinset ∪ B_r.toFinset) := by
  classical
  have htf := theorem_feasibility I hfeas
  -- Step 1: `t_r := B_r.lo` is an engagement of `p` in `S_real`, hence of some `q` in `S_aug`;
  -- since `crit(t_r) ≤ 1`, we have `q = 0`, `vol(I_id.hi) = 0`, and `vol(t_r) = 1`.
  have htr_eng_real : IsEngagement (realPattern C p) B_r.lo :=
    ⟨hBr.1 _ B_r.lo_mem_toFinset, hBr.2.1⟩
  obtain ⟨q, htr_eng_aug⟩ := lemma_engagements hfeas C htr_eng_real
  have hcrit_tr : C.crit B_r.lo ≤ 1 :=
    le_trans (C.crit_le_critInterval B_r.lo_mem_toFinset) hBr1
  have hq_le : q.val + 1 ≤ C.crit B_r.lo :=
    isEngagement_augPattern_le_crit C htr_eng_aug
  have hq0 : q = ⟨0, I.numProcs_pos⟩ := Fin.ext (by dsimp; omega)
  subst hq0
  have hpos_tr : 0 < B_r.lo.val := by omega
  have hprev_eq : (⟨B_r.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) = I_id.hi :=
    Fin.ext (by dsimp; omega)
  have hhi_aug_false : augPattern C ⟨0, I.numProcs_pos⟩ I_id.hi = false := by
    rw [← hprev_eq]; exact htr_eng_aug.2 hpos_tr
  have hvol_hi : busyCount (pltrSchedule I).busyPattern I_id.hi = 0 := by
    by_contra hne
    have htrue : (pltrSchedule I).busyPattern ⟨0, I.numProcs_pos⟩ I_id.hi = true :=
      (htf.2.1.busy_iff_lt_busyCount ⟨0, I.numProcs_pos⟩ I_id.hi).mpr (by dsimp; omega)
    have haug := (augPattern_eq_true_iff C ⟨0, I.numProcs_pos⟩ I_id.hi).mpr (Or.inl htrue)
    rw [hhi_aug_false] at haug; exact absurd haug (by decide)
  have hcrit_hi : C.crit I_id.hi ≤ 1 := by
    have := C.crit_sub_one_le_busyCount I_id.hi; omega
  have hhi_uncl : ∀ j, ∀ U ∈ (realign C).closedOn j, I_id.hi ∉ U.toFinset :=
    not_closed_at_zero_vol hfeas C hvol_hi
  -- Step 2: No closed valley intersects `[I_id.hi, B_r.hi]`, so `S_real = S_aug = S_pltr` on `B_r`,
  -- forcing `p.val = 0` and `vol(B_r.lo) = 1`.
  let D_r : TimeInterval I.horizon :=
    ⟨I_id.hi, B_r.hi, by have := B_r.lo_le_hi; change I_id.hi.val ≤ B_r.hi.val; omega⟩
  have hDr_crit : ∀ t ∈ D_r.toFinset, C.crit t ≤ 1 := by
    intro t ht
    rw [TimeInterval.mem_toFinset_iff] at ht
    by_cases hteq : t = I_id.hi
    · rw [hteq]; exact hcrit_hi
    · have hlt : I_id.hi.val < t.val := lt_of_le_of_ne ht.1 (fun h ↦ hteq (Fin.ext h.symm))
      exact le_trans (C.crit_le_critInterval ((TimeInterval.mem_toFinset_iff B_r).mpr
        ⟨show B_r.lo.val ≤ t.val by omega, ht.2⟩)) hBr1
  have hDr_uncl := not_closed_on_low_crit_interval hfeas C D_r.lo_mem_toFinset hhi_uncl hDr_crit
  have hBr_uncl : ∀ t ∈ B_r.toFinset, ∀ j, ∀ U ∈ (realign C).closedOn j, t ∉ U.toFinset := by
    intro t ht
    refine hDr_uncl t ((TimeInterval.mem_toFinset_iff D_r).mpr ?_)
    have h1 := (TimeInterval.mem_toFinset_iff B_r).mp ht
    exact ⟨show I_id.hi.val ≤ t.val by omega, h1.2⟩
  have hvol_tr_eq_1 : busyCount (pltrSchedule I).busyPattern B_r.lo = 1 := by
    have hge1 : 1 ≤ busyCount (pltrSchedule I).busyPattern B_r.lo := by
      rcases (augPattern_eq_true_iff ..).mp htr_eng_aug.1 with hpltr | ⟨hc2, _, _⟩
      · have := (htf.2.1.busy_iff_lt_busyCount ⟨0, I.numProcs_pos⟩ B_r.lo).mp hpltr
        dsimp at this; omega
      · omega
    have hle1 : busyCount (pltrSchedule I).busyPattern B_r.lo ≤ 1 := by
      by_contra hgt
      have h2_le : 2 ≤ busyCount (pltrSchedule I).busyPattern B_r.lo := by omega
      have hlt_m : 1 < I.numProcs :=
        lt_of_lt_of_le (by omega) (busyCount_le (pltrSchedule I).busyPattern B_r.lo)
      let p1 : Fin I.numProcs := ⟨1, hlt_m⟩
      have heng2 : IsEngagement ((pltrSchedule I).busyPattern p1) B_r.lo := by
        refine ⟨(htf.2.1.busy_iff_lt_busyCount p1 B_r.lo).mpr (by dsimp [p1]; omega), fun _ ↦ ?_⟩
        rw [hprev_eq]
        exact Bool.eq_false_iff.mpr fun h ↦ by
          have := (htf.2.1.busy_iff_lt_busyCount p1 I_id.hi).mp h
          dsimp [p1] at this; omega
      have hmem2 : B_r.lo ∈ C.set 2 := C.engagements_mem p1 B_r.lo heng2
      have hcrit2 : 2 ≤ C.crit B_r.lo := (C.mem_set_iff_le_crit (by omega) _).mp hmem2
      omega
    omega
  have hp0 : p.val = 0 := by
    have htrue : realPattern C p B_r.lo = true := hBr.1 _ B_r.lo_mem_toFinset
    rw [realPattern_eq_augPattern_of_not_closed C (hBr_uncl B_r.lo B_r.lo_mem_toFinset)] at htrue
    rcases (augPattern_eq_true_iff ..).mp htrue with hpltr | ⟨hc2, _, _⟩
    · have := (htf.2.1.busy_iff_lt_busyCount p B_r.lo).mp hpltr; omega
    · omega
  have hp_eq : p = ⟨0, I.numProcs_pos⟩ := Fin.ext hp0
  subst hp_eq
  -- Step 3: Every slot of `I_id` has `crit ≤ 1` and lies in no closed valley, so `S_real = S_pltr`
  -- on `I_id ∪ B_r` (and `vol(I_id.lo) = 0`, and if `I_id.lo > 0`, `vol(I_id.lo - 1) ≥ 1`).
  have hI_crit : ∀ t ∈ I_id.toFinset, C.crit t ≤ 1 :=
    crit_le_one_on_idle_of_hi_unclosed hfeas C (isIdleInterval_iff.mp hI).1 hhi_uncl
  have hI_uncl := not_closed_on_low_crit_interval hfeas C I_id.hi_mem_toFinset hhi_uncl hI_crit
  have hvol_Ilo : busyCount (pltrSchedule I).busyPattern I_id.lo = 0 := by
    have hfalse : realPattern C ⟨0, I.numProcs_pos⟩ I_id.lo = false :=
      (isIdleInterval_iff.mp hI).1 I_id.lo I_id.lo_mem_toFinset
    rw [realPattern_eq_augPattern_of_not_closed C (hI_uncl I_id.lo I_id.lo_mem_toFinset)] at hfalse
    by_contra hpos
    have htrue : (pltrSchedule I).busyPattern ⟨0, I.numProcs_pos⟩ I_id.lo = true :=
      (htf.2.1.busy_iff_lt_busyCount ⟨0, I.numProcs_pos⟩ I_id.lo).mpr (by dsimp; omega)
    have haug := (augPattern_eq_true_iff C ⟨0, I.numProcs_pos⟩ I_id.lo).mpr (Or.inl htrue)
    rw [hfalse] at haug; exact absurd haug (by decide)
  -- Step 4: Let `j` be the unique job running at `B_r.lo` in `S_pltr`. Show `E_j ⊆ I_id ∪ B_r`.
  have hbusy0 : (pltrSchedule I).busyPattern ⟨0, I.numProcs_pos⟩ B_r.lo = true :=
    (htf.2.1.busy_iff_lt_busyCount ⟨0, I.numProcs_pos⟩ B_r.lo).mpr (by dsimp; omega)
  rw [Schedule.busyPattern_eq_isSome] at hbusy0
  obtain ⟨j, hj_assign⟩ := Option.isSome_iff_exists.mp hbusy0
  have hj_tr_exec : B_r.lo ∈ I.execInterval j := htf.1.in_exec _ _ j hj_assign
  -- Subclaim 4a: `I_id.lo.val ≤ I.release j` (in fact `<` when `0 < I_id.lo.val`).
  have hrel_ge : I_id.lo.val ≤ I.release j := by
    cases hBl : B_l with
    | none =>
      rw [hBl] at hBl_spec
      omega
    | some Bl =>
      rw [hBl] at hBl_spec
      have hpos_Ilo : 0 < I_id.lo.val := by omega
      -- Show `Bl.hi = I_id.lo - 1` lies in no closed valley, hence `vol(I_id.lo - 1) ≥ 1`.
      have hBl_hi_uncl : ∀ j', ∀ U ∈ (realign C).closedOn j', Bl.hi ∉ U.toFinset := by
        intro j' U hU hmem
        have hprops := (lemma_s_real hfeas C).2.closedOn_props j' U hU
        have hnot_Ilo := hI_uncl I_id.lo I_id.lo_mem_toFinset j' U hU
        have hloU : U.lo.val ≤ Bl.hi.val := ((TimeInterval.mem_toFinset_iff U).mp hmem).1
        have hhiU : Bl.hi.val ≤ U.hi.val := ((TimeInterval.mem_toFinset_iff U).mp hmem).2
        have hhi_eq : U.hi.val = Bl.hi.val := by
          by_contra hne
          exact hnot_Ilo ((TimeInterval.mem_toFinset_iff U).mpr
            ⟨show U.lo.val ≤ I_id.lo.val by omega, show I_id.lo.val ≤ U.hi.val by omega⟩)
        have hc2 := hprops.2.2.2.2.1 (by omega)
        have hfin : (⟨U.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) = I_id.lo :=
          Fin.ext (by dsimp; omega)
        rw [hfin] at hc2
        have hc1 := hI_crit I_id.lo I_id.lo_mem_toFinset
        omega
      have hvol_prev_ge1 :
          1 ≤ busyCount (pltrSchedule I).busyPattern ⟨I_id.lo.val - 1, by omega⟩ := by
        have hfin : (⟨I_id.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) = Bl.hi :=
          Fin.ext (by dsimp; omega)
        rw [hfin]
        have htrue : realPattern C ⟨0, I.numProcs_pos⟩ Bl.hi = true :=
          hBl_spec.1.1 Bl.hi Bl.hi_mem_toFinset
        rw [realPattern_eq_augPattern_of_not_closed C hBl_hi_uncl] at htrue
        rcases (augPattern_eq_true_iff ..).mp htrue with hpltr | ⟨hc2, _, _⟩
        · have := (htf.2.1.busy_iff_lt_busyCount ⟨0, I.numProcs_pos⟩ Bl.hi).mp hpltr
          dsimp at this; omega
        · have := C.crit_le_critInterval Bl.hi_mem_toFinset; omega
      by_contra hlt
      have hIlo_exec : I_id.lo ∈ I.execInterval j := by
        rw [Instance.mem_execInterval_iff]
        have htr_ex := (Instance.mem_execInterval_iff I).mp hj_tr_exec
        have := I_id.lo_le_hi
        omega
      have hne_slots : I_id.lo ≠ B_r.lo := by
        intro heq; have := congrArg Fin.val heq; have := I_id.lo_le_hi; omega
      obtain ⟨S', hS'_feas, hS'_from, hS'_to, hS'_other⟩ :=
        move_single_job_schedule htf.1 hj_assign hvol_tr_eq_1 hvol_Ilo hIlo_exec hne_slots
      obtain ⟨b2, htight2, _, hhi_ge1, hlo_zero, hinfeas2⟩ :=
        pltr_keepBusy_stop_bounds I hfeas hpos_Ilo hvol_prev_ge1 hvol_Ilo
      apply hinfeas2
      refine (Schedule.boundedInstanceFeasible_iff ..).mpr ⟨S', hS'_feas, fun s ↦ ?_⟩
      by_cases hs1 : s = I_id.lo
      · subst hs1
        rw [hS'_to, Function.update_self]
        exact ⟨le_rfl, hhi_ge1 I_id.lo le_rfl⟩
      · rw [Function.update_of_ne hs1]
        by_cases hs2 : s = B_r.lo
        · subst hs2
          have hle_slots : I_id.lo ≤ B_r.lo := by
            change I_id.lo.val ≤ B_r.lo.val; have := I_id.lo_le_hi; omega
          rw [hS'_from, hlo_zero B_r.lo hle_slots hvol_tr_eq_1]
          exact ⟨le_rfl, Nat.zero_le _⟩
        · rw [hS'_other s hs2 hs1]
          have hb := htight2.bounds s
          have hlo_eq := htf.2.2 s
          have hhi_eq := (pltrBounds_spec I hfeas).2.1 s
          omega
  -- Subclaim 4b: `I.deadline j ≤ B_r.hi.val`.
  have hdead_le : I.deadline j ≤ B_r.hi.val := by
    by_contra hgt
    have hlt_d : B_r.hi.val + 1 ≤ I.horizon := by
      have := I.deadline_le_horizon j; omega
    let tNext : Fin (I.horizon + 1) := ⟨B_r.hi.val + 1, by omega⟩
    have hvol_next : busyCount (pltrSchedule I).busyPattern tNext = 0 :=
      zero_vol_after_unclosed_low_crit_busy hfeas C hBr hBr1 hBr_uncl hlt_d
    have hnext_exec : tNext ∈ I.execInterval j := by
      rw [Instance.mem_execInterval_iff]
      have htr_ex := (Instance.mem_execInterval_iff I).mp hj_tr_exec
      have := B_r.lo_le_hi
      dsimp [tNext]; omega
    have hne_slots : tNext ≠ B_r.lo := by
      intro heq
      have hval : B_r.hi.val + 1 = B_r.lo.val := congrArg Fin.val heq
      have := B_r.lo_le_hi; omega
    obtain ⟨S', hS'_feas, hS'_from, hS'_to, hS'_other⟩ :=
      move_single_job_schedule htf.1 hj_assign hvol_tr_eq_1 hvol_next hnext_exec hne_slots
    obtain ⟨b1, htight1, _, _, _, hge_from, hlo_tr, _, hinfeas1⟩ :=
      pltr_engagement_bounds I hfeas (t0 := B_r.lo) (by omega) (fun _ ↦ by rw [hprev_eq]; omega)
    apply hinfeas1
    refine (Schedule.boundedInstanceFeasible_iff ..).mpr ⟨S', hS'_feas, fun s ↦ ?_⟩
    by_cases hs1 : s = B_r.lo
    · subst hs1
      rw [hS'_from, hlo_tr, Function.update_self, hvol_tr_eq_1]
      exact ⟨le_rfl, le_rfl⟩
    · rw [Function.update_of_ne hs1]
      by_cases hs2 : s = tNext
      · subst hs2
        have hlo_next : b1.lo tNext = 0 := by
          have hb := (htight1.bounds tNext).1
          have := htf.2.2 tNext
          omega
        have hle_next : B_r.lo ≤ tNext := by
          change B_r.lo.val ≤ B_r.hi.val + 1; have := B_r.lo_le_hi; omega
        have hhi_next : 1 ≤ b1.hi tNext := by
          have := hge_from tNext hle_next; omega
        rw [hS'_to, hlo_next]
        exact ⟨by omega, hhi_next⟩
      · rw [hS'_other s hs1 hs2]
        have hb := htight1.bounds s
        have hlo_eq := htf.2.2 s
        have hhi_eq := (pltrBounds_spec I hfeas).2.1 s
        omega
  -- Step 5: `E_j ⊆ I_id ∪ B_r`, so `fv(I_id ∪ B_r) ≥ p_j ≥ 1` and `peakDensity > 0`.
  have hEj_sub : I.execInterval j ⊆ I_id.toFinset ∪ B_r.toFinset := by
    intro t ht
    rw [Instance.mem_execInterval_iff] at ht
    by_cases hle : t.val ≤ I_id.hi.val
    · exact Finset.mem_union_left _ ((TimeInterval.mem_toFinset_iff I_id).mpr
        ⟨show I_id.lo.val ≤ t.val by omega, hle⟩)
    · exact Finset.mem_union_right _ ((TimeInterval.mem_toFinset_iff B_r).mpr
        ⟨show B_r.lo.val ≤ t.val by omega, show t.val ≤ B_r.hi.val by omega⟩)
  have hpj_pos : 1 ≤ I.procVol j := by
    have hrun : (pltrSchedule I).runsAt j B_r.lo := ⟨⟨0, I.numProcs_pos⟩, hj_assign⟩
    have hvol_pos : 1 ≤ (pltrSchedule I).volJob j Finset.univ := by
      rw [Schedule.volJob_eq_card]
      exact Finset.card_pos.mpr ⟨B_r.lo, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrun⟩⟩
    have hcomp := htf.1.complete j
    omega
  have hfv_pos : 1 ≤ I.fv (I_id.toFinset ∪ B_r.toFinset) := by
    have hfvj : I.procVol j ≤ I.fvJob j (I_id.toFinset ∪ B_r.toFinset) := by
      have hge := I.procVol_le_card_sdiff_add_fvJob j (I_id.toFinset ∪ B_r.toFinset)
      have hemp : I.execInterval j \ (I_id.toFinset ∪ B_r.toFinset) = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr hEj_sub
      rw [hemp, Finset.card_empty] at hge
      omega
    have hle_sum : I.fvJob j (I_id.toFinset ∪ B_r.toFinset) ≤
        I.fv (I_id.toFinset ∪ B_r.toFinset) := by
      rw [Instance.fv_eq_sum]
      exact Finset.single_le_sum (f := fun j' ↦ I.fvJob j' (I_id.toFinset ∪ B_r.toFinset))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hdens_pos : 0 < I.density (I_id.toFinset ∪ B_r.toFinset) := by
    rw [Instance.density_eq_div]
    have hcard_pos : 0 < (I_id.toFinset ∪ B_r.toFinset).card :=
      Finset.card_pos.mpr ⟨B_r.lo, Finset.mem_union_right _ B_r.lo_mem_toFinset⟩
    have hfv_r : (0 : ℝ) < (I.fv (I_id.toFinset ∪ B_r.toFinset) : ℝ) := by exact_mod_cast hfv_pos
    have hcard_r : (0 : ℝ) < ((I_id.toFinset ∪ B_r.toFinset).card : ℝ) := by
      exact_mod_cast hcard_pos
    positivity
  refine ⟨rfl, lt_of_lt_of_le hdens_pos (I.density_le_peakDensity ?_)⟩
  intro t ht
  rcases Finset.mem_union.mp ht with h1 | h2
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
  · exact Finset.mem_union_right _ h2

/-- Leading busy-interval companion to `lemma_constellation`: any busy interval `B` on processor
`p` in `S_real` starting at `t = 0` satisfies `p < φ̂(B)`. -/
private theorem leading_busy_peakDensity_gt {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I)
    {p : Fin I.numProcs} {B : TimeInterval I.horizon}
    (hB : IsBusyInterval (realPattern C p) B) (hBlo0 : B.lo.val = 0) :
    ((p.val + 1 : ℕ) : ℝ) - 1 < I.peakDensity B.toFinset := by
  by_cases hcrit2 : 2 ≤ C.critInterval B
  · exact lemma_phi_prop hfeas C p hB hcrit2
  · classical
    have hB1 : C.critInterval B ≤ 1 := by omega
    have htf := theorem_feasibility I hfeas
    have h0_eng_real : IsEngagement (realPattern C p) B.lo :=
      ⟨hB.1 _ B.lo_mem_toFinset, hB.2.1⟩
    obtain ⟨q, h0_eng_aug⟩ := lemma_engagements hfeas C h0_eng_real
    have hcrit0 : C.crit B.lo ≤ 1 := le_trans (C.crit_le_critInterval B.lo_mem_toFinset) hB1
    have hq_le := isEngagement_augPattern_le_crit C h0_eng_aug
    have hq0 : q = ⟨0, I.numProcs_pos⟩ := Fin.ext (by dsimp; omega)
    subst hq0
    have h0_uncl : ∀ j, ∀ U ∈ (realign C).closedOn j, B.lo ∉ U.toFinset := by
      intro j U hU hmem
      have hprops := (lemma_s_real hfeas C).2.closedOn_props j U hU
      have := ((TimeInterval.mem_toFinset_iff U).mp hmem).1
      omega
    have hB_uncl := not_closed_on_low_crit_interval hfeas C B.lo_mem_toFinset h0_uncl
      (fun t ht ↦ le_trans (C.crit_le_critInterval ht) hB1)
    have hvol0 : busyCount (pltrSchedule I).busyPattern B.lo = 1 := by
      have hge1 : 1 ≤ busyCount (pltrSchedule I).busyPattern B.lo := by
        rcases (augPattern_eq_true_iff ..).mp h0_eng_aug.1 with hpltr | ⟨hc2, _, _⟩
        · have := (htf.2.1.busy_iff_lt_busyCount ⟨0, I.numProcs_pos⟩ B.lo).mp hpltr
          dsimp at this; omega
        · omega
      have hle1 : busyCount (pltrSchedule I).busyPattern B.lo ≤ 1 := by
        by_contra hgt
        have hlt_m : 1 < I.numProcs :=
          lt_of_lt_of_le (by omega) (busyCount_le (pltrSchedule I).busyPattern B.lo)
        let p1 : Fin I.numProcs := ⟨1, hlt_m⟩
        have heng2 : IsEngagement ((pltrSchedule I).busyPattern p1) B.lo :=
          ⟨(htf.2.1.busy_iff_lt_busyCount p1 B.lo).mpr (by dsimp [p1]; omega), fun h ↦ by omega⟩
        have hmem2 : B.lo ∈ C.set 2 := C.engagements_mem p1 B.lo heng2
        have hc2 := (C.mem_set_iff_le_crit (by omega) _).mp hmem2
        omega
      omega
    have hp0 : p.val = 0 := by
      have htrue := hB.1 _ B.lo_mem_toFinset
      rw [realPattern_eq_augPattern_of_not_closed C (hB_uncl B.lo B.lo_mem_toFinset)] at htrue
      rcases (augPattern_eq_true_iff ..).mp htrue with hpltr | ⟨hc2, _, _⟩
      · have := (htf.2.1.busy_iff_lt_busyCount p B.lo).mp hpltr; omega
      · omega
    have hp_eq : p = ⟨0, I.numProcs_pos⟩ := Fin.ext hp0
    subst hp_eq
    have hbusy0 : (pltrSchedule I).busyPattern ⟨0, I.numProcs_pos⟩ B.lo = true :=
      (htf.2.1.busy_iff_lt_busyCount ⟨0, I.numProcs_pos⟩ B.lo).mpr (by dsimp; omega)
    rw [Schedule.busyPattern_eq_isSome] at hbusy0
    obtain ⟨j, hj_assign⟩ := Option.isSome_iff_exists.mp hbusy0
    have hj_exec := htf.1.in_exec _ _ j hj_assign
    have hdead_le : I.deadline j ≤ B.hi.val := by
      by_contra hgt
      have hlt_d : B.hi.val + 1 ≤ I.horizon := by have := I.deadline_le_horizon j; omega
      let tNext : Fin (I.horizon + 1) := ⟨B.hi.val + 1, by omega⟩
      have hvol_next : busyCount (pltrSchedule I).busyPattern tNext = 0 :=
        zero_vol_after_unclosed_low_crit_busy hfeas C hB hB1 hB_uncl hlt_d
      have hnext_exec : tNext ∈ I.execInterval j := by
        rw [Instance.mem_execInterval_iff]
        have := (Instance.mem_execInterval_iff I).mp hj_exec
        dsimp [tNext]; omega
      have hne_slots : tNext ≠ B.lo := by
        intro heq; have := congrArg Fin.val heq; dsimp [tNext] at this; omega
      obtain ⟨S', hS'_feas, hS'_from, hS'_to, hS'_other⟩ :=
        move_single_job_schedule htf.1 hj_assign hvol0 hvol_next hnext_exec hne_slots
      obtain ⟨b1, htight1, _, _, _, hge_from, hlo_tr, _, hinfeas1⟩ :=
        pltr_engagement_bounds I hfeas (t0 := B.lo) (by omega) (fun h ↦ by omega)
      apply hinfeas1
      refine (Schedule.boundedInstanceFeasible_iff ..).mpr ⟨S', hS'_feas, fun s ↦ ?_⟩
      by_cases hs1 : s = B.lo
      · subst hs1; rw [hS'_from, hlo_tr, Function.update_self, hvol0]; exact ⟨le_rfl, le_rfl⟩
      · rw [Function.update_of_ne hs1]
        by_cases hs2 : s = tNext
        · subst hs2
          have hlo_next : b1.lo tNext = 0 := by
            have := (htight1.bounds tNext).1; have := htf.2.2 tNext; omega
          have hhi_next : 1 ≤ b1.hi tNext := by
            have := hge_from tNext (show B.lo ≤ tNext by change B.lo.val ≤ B.hi.val + 1; omega)
            omega
          rw [hS'_to, hlo_next]; exact ⟨by omega, hhi_next⟩
        · rw [hS'_other s hs1 hs2]
          have hb := htight1.bounds s
          have := htf.2.2 s
          have := (pltrBounds_spec I hfeas).2.1 s
          omega
    have hEj_sub : I.execInterval j ⊆ B.toFinset := by
      intro t ht
      rw [Instance.mem_execInterval_iff] at ht
      exact (TimeInterval.mem_toFinset_iff B).mpr ⟨by omega, by omega⟩
    have hpj_pos : 1 ≤ I.procVol j := by
      have hrun : (pltrSchedule I).runsAt j B.lo := ⟨⟨0, I.numProcs_pos⟩, hj_assign⟩
      have hvp : 1 ≤ (pltrSchedule I).volJob j Finset.univ := by
        rw [Schedule.volJob_eq_card]
        exact Finset.card_pos.mpr ⟨B.lo, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrun⟩⟩
      have := htf.1.complete j; omega
    have hfv_pos : 1 ≤ I.fv B.toFinset := by
      have hge := I.procVol_le_card_sdiff_add_fvJob j B.toFinset
      rw [Finset.sdiff_eq_empty_iff_subset.mpr hEj_sub, Finset.card_empty] at hge
      have hle_sum : I.fvJob j B.toFinset ≤ I.fv B.toFinset := by
        rw [Instance.fv_eq_sum]
        exact Finset.single_le_sum (f := fun j' ↦ I.fvJob j' B.toFinset)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hdens_pos : 0 < I.density B.toFinset := by
      rw [Instance.density_eq_div]
      have h1 : (0 : ℝ) < (I.fv B.toFinset : ℝ) := by exact_mod_cast hfv_pos
      have h2 : (0 : ℝ) < (B.toFinset.card : ℝ) := by exact_mod_cast B.toFinset_nonempty.card_pos
      positivity
    simpa using lt_of_lt_of_le hdens_pos (I.density_le_peakDensity le_rfl)

/-! ### Lemma `lemma:intersection` (`main.tex:666–682`) and Off-Interval Bounds -/

/-- No subset `Q ⊆ T` on which a feasible stair-property schedule `S_opt` is idle on processor `p`
can contain a busy interval `B` with `crit(B) ≥ 2`, a leading busy interval `B` (`B.lo = 0`), or
a constellation `(B_l?, I_id, B_r)`. -/
private theorem not_peakDensity_gt_on_opt_idle {J : Type*} [Fintype J] {I : Instance J}
    {S_opt : Schedule I} (hS : S_opt.IsFeasible) (hstair : HasStairProperty S_opt.busyPattern)
    {p : Fin I.numProcs} {Q : Finset (Fin (I.horizon + 1))}
    (hidle : ∀ t ∈ Q, S_opt.busyPattern p t = false) :
    ¬ (((p.val + 1 : ℕ) : ℝ) - 1 < I.peakDensity Q) := by
  intro hgt
  obtain ⟨t, htQ, hge⟩ := hS.exists_busyCount_ge_of_peakDensity_gt (Nat.succ_pos p.val) hgt
  have htrue : S_opt.busyPattern p t = true :=
    (hstair.busy_iff_lt_busyCount p t).mpr (by omega)
  rw [hidle t htQ] at htrue
  exact absurd htrue (by decide)

/-- Helper: if `S_opt` is idle on processor `p` on an interval `D` containing an idle interval
`I_id` of `realPattern C p` together with its right neighbor busy interval `B_r` AND either
`I_id.lo = 0` or its left neighbor busy interval `B_l`, we obtain a contradiction. -/
private theorem false_of_constellation_in_opt_idle {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I)
    {S_opt : Schedule I} (hS : S_opt.IsFeasible) (hstair : HasStairProperty S_opt.busyPattern)
    {p : Fin I.numProcs} {D I_id : TimeInterval I.horizon}
    (hD_idle : ∀ t ∈ D.toFinset, S_opt.busyPattern p t = false)
    (hI : IsIdleInterval (realPattern C p) I_id)
    (hI_sub : I_id.toFinset ⊆ D.toFinset)
    (hI_lt_d : I_id.hi.val < I.horizon)
    (hBr_sub : ∀ B_r : TimeInterval I.horizon,
      IsBusyInterval (realPattern C p) B_r → B_r.lo.val = I_id.hi.val + 1 →
      B_r.toFinset ⊆ D.toFinset)
    (hBl_sub : ∀ _ : 0 < I_id.lo.val, ∀ B_l : TimeInterval I.horizon,
      IsBusyInterval (realPattern C p) B_l → B_l.hi.val + 1 = I_id.lo.val →
      B_l.toFinset ⊆ D.toFinset) : False := by
  have hnext_busy : realPattern C p ⟨I_id.hi.val + 1, by omega⟩ = true :=
    (isIdleInterval_iff.mp hI).2.2 (by omega)
  obtain ⟨B_r, ⟨hBr, hBr_mem⟩, _⟩ := existsUnique_isBusyInterval_of_busy hnext_busy
  have hBr_adj : B_r.lo.val = I_id.hi.val + 1 := by
    have hle : B_r.lo.val ≤ I_id.hi.val + 1 := ((TimeInterval.mem_toFinset_iff B_r).mp hBr_mem).1
    have hge_hi : I_id.hi.val + 1 ≤ B_r.hi.val := ((TimeInterval.mem_toFinset_iff B_r).mp hBr_mem).2
    by_contra hne
    have hmem : I_id.hi ∈ B_r.toFinset :=
      (TimeInterval.mem_toFinset_iff B_r).mpr
        ⟨show B_r.lo.val ≤ I_id.hi.val by omega, show I_id.hi.val ≤ B_r.hi.val by omega⟩
    have h1 := hBr.1 I_id.hi hmem
    have h2 := (isIdleInterval_iff.mp hI).1 I_id.hi I_id.hi_mem_toFinset
    rw [h2] at h1; exact absurd h1 (by decide)
  have hBr_in_D : B_r.toFinset ⊆ D.toFinset := hBr_sub B_r hBr hBr_adj
  by_cases hBr2 : 2 ≤ C.critInterval B_r
  · exact not_peakDensity_gt_on_opt_idle hS hstair hD_idle
      (lt_of_lt_of_le (lemma_phi_prop hfeas C p hBr hBr2) (I.peakDensity_mono hBr_in_D))
  · have hBr1 : C.critInterval B_r ≤ 1 := by omega
    by_cases hIlo0 : I_id.lo.val = 0
    · have ⟨hp0, hpd⟩ := lemma_constellation hfeas C none hI hBr hI_lt_d hBr_adj hIlo0 hBr1
      have hsub : (∅ ∪ I_id.toFinset ∪ B_r.toFinset) ⊆ D.toFinset := by
        simp only [Finset.empty_union, Finset.union_subset_iff]
        exact ⟨hI_sub, hBr_in_D⟩
      exact not_peakDensity_gt_on_opt_idle hS hstair hD_idle
        (by simpa [hp0] using lt_of_lt_of_le hpd (I.peakDensity_mono hsub))
    · have hpos : 0 < I_id.lo.val := by omega
      have hprev_busy : realPattern C p ⟨I_id.lo.val - 1, by omega⟩ = true :=
        (isIdleInterval_iff.mp hI).2.1 hpos
      obtain ⟨B_l, ⟨hBl, hBl_mem⟩, _⟩ := existsUnique_isBusyInterval_of_busy hprev_busy
      have hBl_adj : B_l.hi.val + 1 = I_id.lo.val := by
        have hlo_le : B_l.lo.val ≤ I_id.lo.val - 1 :=
          ((TimeInterval.mem_toFinset_iff B_l).mp hBl_mem).1
        have hge : I_id.lo.val - 1 ≤ B_l.hi.val :=
          ((TimeInterval.mem_toFinset_iff B_l).mp hBl_mem).2
        by_contra hne
        have hmem : I_id.lo ∈ B_l.toFinset :=
          (TimeInterval.mem_toFinset_iff B_l).mpr
            ⟨show B_l.lo.val ≤ I_id.lo.val by omega, show I_id.lo.val ≤ B_l.hi.val by omega⟩
        have h1 := hBl.1 I_id.lo hmem
        have h2 := (isIdleInterval_iff.mp hI).1 I_id.lo I_id.lo_mem_toFinset
        rw [h2] at h1; exact absurd h1 (by decide)
      have hBl_in_D : B_l.toFinset ⊆ D.toFinset := hBl_sub hpos B_l hBl hBl_adj
      by_cases hBl2 : 2 ≤ C.critInterval B_l
      · exact not_peakDensity_gt_on_opt_idle hS hstair hD_idle
          (lt_of_lt_of_le (lemma_phi_prop hfeas C p hBl hBl2) (I.peakDensity_mono hBl_in_D))
      · have hBl1 : C.critInterval B_l ≤ 1 := by omega
        have ⟨hp0, hpd⟩ := lemma_constellation hfeas C (some B_l) hI hBr hI_lt_d hBr_adj
          ⟨hBl, hBl_adj, hBl1⟩ hBr1
        have hsub : (B_l.toFinset ∪ I_id.toFinset ∪ B_r.toFinset) ⊆ D.toFinset :=
          Finset.union_subset (Finset.union_subset hBl_in_D hI_sub) hBr_in_D
        exact not_peakDensity_gt_on_opt_idle hS hstair hD_idle
          (by simpa [hp0] using lt_of_lt_of_le hpd (I.peakDensity_mono hsub))

/-- Any interval `D` on which `S_opt` is idle on processor `p` intersects at most 2 distinct idle
intervals of `realPattern C p`. -/
private theorem card_idleIntervals_inter_le_two {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I)
    {S_opt : Schedule I} (hS : S_opt.IsFeasible) (hstair : HasStairProperty S_opt.busyPattern)
    {p : Fin I.numProcs} {D : TimeInterval I.horizon}
    (hD_idle : ∀ t ∈ D.toFinset, S_opt.busyPattern p t = false) :
    ((idleIntervals (realPattern C p)).filter fun I_r ↦
      (D.toFinset ∩ I_r.toFinset).Nonempty).card ≤ 2 := by
  classical
  set hit := (idleIntervals (realPattern C p)).filter fun I_r ↦
    (D.toFinset ∩ I_r.toFinset).Nonempty
  by_contra hgt
  have h3 : 3 ≤ hit.card := by omega
  -- Extract 3 distinct intervals from `hit` and sort them by `.lo`.
  have hne1 : hit.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A₁, hA₁⟩ := hne1
  have hne2 : (hit.erase A₁).Nonempty := Finset.card_pos.mp (by
    have := Finset.card_erase_add_one hA₁; omega)
  obtain ⟨A₂, hA₂⟩ := hne2
  have hne3 : ((hit.erase A₁).erase A₂).Nonempty := Finset.card_pos.mp (by
    have h1 := Finset.card_erase_add_one hA₁
    have h2 := Finset.card_erase_add_one hA₂
    omega)
  obtain ⟨A₃, hA₃⟩ := hne3
  have hA₂_hit := (Finset.mem_erase.mp hA₂).2
  have hA₃_hit := (Finset.mem_erase.mp (Finset.mem_erase.mp hA₃).2).2
  have h12 : A₁ ≠ A₂ := (Finset.mem_erase.mp hA₂).1.symm
  have h13 : A₁ ≠ A₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hA₃).2).1.symm
  have h23 : A₂ ≠ A₃ := (Finset.mem_erase.mp hA₃).1.symm
  -- Order `{A₁, A₂, A₃}` as `I₁ < I₂ < I₃` by `.lo` (pairwise disjoint idle intervals!).
  have hord : ∀ X ∈ hit, ∀ Y ∈ hit, X ≠ Y → X.hi.val < Y.lo.val ∨ Y.hi.val < X.lo.val := by
    intro X hX Y hY hne
    have hXi := mem_idleIntervals_iff.mp (Finset.mem_filter.mp hX).1
    have hYi := mem_idleIntervals_iff.mp (Finset.mem_filter.mp hY).1
    exact TimeInterval.disjoint_toFinset_iff.mp (IsIdleInterval.disjoint_of_ne hXi hYi hne)
  have hex_ord : ∃ I₁ ∈ hit, ∃ I₂ ∈ hit, ∃ I₃ ∈ hit,
      I₁.hi.val < I₂.lo.val ∧ I₂.hi.val < I₃.lo.val := by
    rcases hord A₁ hA₁ A₂ hA₂_hit h12 with h12' | h21'
    · rcases hord A₂ hA₂_hit A₃ hA₃_hit h23 with h23' | h32'
      · exact ⟨A₁, hA₁, A₂, hA₂_hit, A₃, hA₃_hit, h12', h23'⟩
      · rcases hord A₁ hA₁ A₃ hA₃_hit h13 with h13' | h31'
        · exact ⟨A₁, hA₁, A₃, hA₃_hit, A₂, hA₂_hit, h13', h32'⟩
        · exact ⟨A₃, hA₃_hit, A₁, hA₁, A₂, hA₂_hit, h31', h12'⟩
    · rcases hord A₁ hA₁ A₃ hA₃_hit h13 with h13' | h31'
      · exact ⟨A₂, hA₂_hit, A₁, hA₁, A₃, hA₃_hit, h21', h13'⟩
      · rcases hord A₂ hA₂_hit A₃ hA₃_hit h23 with h23' | h32'
        · exact ⟨A₂, hA₂_hit, A₃, hA₃_hit, A₁, hA₁, h23', h31'⟩
        · exact ⟨A₃, hA₃_hit, A₂, hA₂_hit, A₁, hA₁, h32', h21'⟩
  obtain ⟨I₁, hI₁, I₂, hI₂, I₃, hI₃, h12_lt, h23_lt⟩ := hex_ord
  obtain ⟨t₁, ht₁⟩ := (Finset.mem_filter.mp hI₁).2
  obtain ⟨t₃, ht₃⟩ := (Finset.mem_filter.mp hI₃).2
  have ht₁D := (TimeInterval.mem_toFinset_iff D).mp (Finset.mem_inter.mp ht₁).1
  have ht₁I := (TimeInterval.mem_toFinset_iff I₁).mp (Finset.mem_inter.mp ht₁).2
  have ht₃D := (TimeInterval.mem_toFinset_iff D).mp (Finset.mem_inter.mp ht₃).1
  have ht₃I := (TimeInterval.mem_toFinset_iff I₃).mp (Finset.mem_inter.mp ht₃).2
  have hI₂_idle := mem_idleIntervals_iff.mp (Finset.mem_filter.mp hI₂).1
  have hI₁_idle := mem_idleIntervals_iff.mp (Finset.mem_filter.mp hI₁).1
  have hI₃_idle := mem_idleIntervals_iff.mp (Finset.mem_filter.mp hI₃).1
  have hI₂_sub : I₂.toFinset ⊆ D.toFinset := fun s hs ↦ by
    have hs2 := (TimeInterval.mem_toFinset_iff I₂).mp hs
    exact (TimeInterval.mem_toFinset_iff D).mpr ⟨by omega, by omega⟩
  have hBr_sub : ∀ B_r : TimeInterval I.horizon, IsBusyInterval (realPattern C p) B_r →
      B_r.lo.val = I₂.hi.val + 1 → B_r.toFinset ⊆ D.toFinset := by
    intro B_r hBr hlo s hs
    have hsB := (TimeInterval.mem_toFinset_iff B_r).mp hs
    have hI₂_le := I₂.lo_le_hi
    have hBhi_lt : B_r.hi.val < I₃.lo.val := by
      by_contra hge
      have hmem : I₃.lo ∈ B_r.toFinset :=
        (TimeInterval.mem_toFinset_iff B_r).mpr ⟨by omega, by omega⟩
      have h1 := hBr.1 I₃.lo hmem
      have h2 := (isIdleInterval_iff.mp hI₃_idle).1 I₃.lo I₃.lo_mem_toFinset
      rw [h2] at h1; exact absurd h1 (by decide)
    exact (TimeInterval.mem_toFinset_iff D).mpr ⟨by omega, by omega⟩
  have hBl_sub : ∀ hpos : 0 < I₂.lo.val, ∀ B_l : TimeInterval I.horizon,
      IsBusyInterval (realPattern C p) B_l → B_l.hi.val + 1 = I₂.lo.val →
      B_l.toFinset ⊆ D.toFinset := by
    intro _ B_l hBl hhi s hs
    have hsB := (TimeInterval.mem_toFinset_iff B_l).mp hs
    have hI₂_le := I₂.lo_le_hi
    have hBlo_gt : I₁.hi.val < B_l.lo.val := by
      by_contra hle
      have hmem : I₁.hi ∈ B_l.toFinset :=
        (TimeInterval.mem_toFinset_iff B_l).mpr ⟨by omega, by omega⟩
      have h1 := hBl.1 I₁.hi hmem
      have h2 := (isIdleInterval_iff.mp hI₁_idle).1 I₁.hi I₁.hi_mem_toFinset
      rw [h2] at h1; exact absurd h1 (by decide)
    exact (TimeInterval.mem_toFinset_iff D).mpr ⟨by omega, by omega⟩
  have hI₂_lt_d : I₂.hi.val < I.horizon := by have := I₃.lo.isLt; omega
  exact false_of_constellation_in_opt_idle hfeas C hS hstair hD_idle hI₂_idle hI₂_sub
    hI₂_lt_d hBr_sub hBl_sub

/-- **Lemma `lemma:intersection`** (`main.tex:666–682`): for every processor `p` and every idle
interval `I_opt` on processor `p` in an optimal stair-property schedule `S_opt`, `I_opt`
intersects at most two distinct idle intervals of processor `p` in `S_real`. -/
theorem lemma_intersection {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I)
    {S_opt : Schedule I} (hS : S_opt.IsFeasible) (hstair : HasStairProperty S_opt.busyPattern)
    (p : Fin I.numProcs) {I_opt : TimeInterval I.horizon}
    (hI_opt : IsIdleInterval (S_opt.busyPattern p) I_opt) :
    ((idleIntervals (realPattern C p)).filter fun I_r ↦
      (I_opt.toFinset ∩ I_r.toFinset).Nonempty).card ≤ 2 :=
  card_idleIntervals_inter_le_two hfeas C hS hstair (isIdleInterval_iff.mp hI_opt).1

/-- No interval `D` starting at `t = 0` on which `S_opt` is idle on `p` can contain a busy
interval `B` of `realPattern C p`. -/
private theorem no_busyInterval_in_leading_opt_idle {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I)
    {S_opt : Schedule I} (hS : S_opt.IsFeasible) (hstair : HasStairProperty S_opt.busyPattern)
    {p : Fin I.numProcs} {D B : TimeInterval I.horizon}
    (hD0 : D.lo.val = 0)
    (hD_idle : ∀ t ∈ D.toFinset, S_opt.busyPattern p t = false)
    (hB : IsBusyInterval (realPattern C p) B) (hBD : B.toFinset ⊆ D.toFinset) : False := by
  by_cases hB2 : 2 ≤ C.critInterval B
  · exact not_peakDensity_gt_on_opt_idle hS hstair hD_idle
      (lt_of_lt_of_le (lemma_phi_prop hfeas C p hB hB2) (I.peakDensity_mono hBD))
  · by_cases hBlo0 : B.lo.val = 0
    · exact not_peakDensity_gt_on_opt_idle hS hstair hD_idle
        (lt_of_lt_of_le (leading_busy_peakDensity_gt hfeas C hB hBlo0) (I.peakDensity_mono hBD))
    · have hpos : 0 < B.lo.val := by omega
      have hprev_false : realPattern C p ⟨B.lo.val - 1, by omega⟩ = false := hB.2.1 hpos
      obtain ⟨I_id, ⟨hI_id, hI_mem⟩, _⟩ := existsUnique_isIdleInterval_of_idle hprev_false
      have hIhi_eq : I_id.hi.val = B.lo.val - 1 := by
        have hlo_le : I_id.lo.val ≤ B.lo.val - 1 :=
          ((TimeInterval.mem_toFinset_iff I_id).mp hI_mem).1
        have hge : B.lo.val - 1 ≤ I_id.hi.val :=
          ((TimeInterval.mem_toFinset_iff I_id).mp hI_mem).2
        by_contra hne
        have hmem : B.lo ∈ I_id.toFinset :=
          (TimeInterval.mem_toFinset_iff I_id).mpr
            ⟨show I_id.lo.val ≤ B.lo.val by omega, show B.lo.val ≤ I_id.hi.val by omega⟩
        have h1 := (isIdleInterval_iff.mp hI_id).1 B.lo hmem
        have h2 := hB.1 B.lo B.lo_mem_toFinset
        rw [h2] at h1; exact absurd h1 (by decide)
      have hBlo_le_Dhi : B.lo.val ≤ D.hi.val :=
        ((TimeInterval.mem_toFinset_iff D).mp (hBD B.lo_mem_toFinset)).2
      have hI_sub : I_id.toFinset ⊆ D.toFinset := fun s hs ↦ by
        have hsI := (TimeInterval.mem_toFinset_iff I_id).mp hs
        exact (TimeInterval.mem_toFinset_iff D).mpr ⟨by omega, by omega⟩
      have hBr_sub : ∀ B_r : TimeInterval I.horizon, IsBusyInterval (realPattern C p) B_r →
          B_r.lo.val = I_id.hi.val + 1 → B_r.toFinset ⊆ D.toFinset := by
        intro B_r hBr hlo
        have heq : B_r = B := by
          by_contra hne
          have hlo_eq : B_r.lo = B.lo := Fin.ext (by omega)
          exact Finset.disjoint_left.mp (IsBusyInterval.disjoint_of_ne hBr hB hne)
            B_r.lo_mem_toFinset (hlo_eq ▸ B.lo_mem_toFinset)
        exact heq ▸ hBD
      have hBl_sub : ∀ _ : 0 < I_id.lo.val, ∀ B_l : TimeInterval I.horizon,
          IsBusyInterval (realPattern C p) B_l → B_l.hi.val + 1 = I_id.lo.val →
          B_l.toFinset ⊆ D.toFinset := by
        intro _ B_l _ hhi s hs
        have hsB := (TimeInterval.mem_toFinset_iff B_l).mp hs
        have := I_id.lo_le_hi
        exact (TimeInterval.mem_toFinset_iff D).mpr ⟨by omega, by omega⟩
      have hI_lt_d : I_id.hi.val < I.horizon := by have := B.lo.isLt; omega
      exact false_of_constellation_in_opt_idle hfeas C hS hstair hD_idle hI_id hI_sub
        hI_lt_d hBr_sub hBl_sub

/-- If `S_opt` is completely idle on processor `p`, then `S_real` is also completely idle on `p`. -/
private theorem realPattern_all_false_of_opt_all_false {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I)
    {S_opt : Schedule I} (hS : S_opt.IsFeasible) (hstair : HasStairProperty S_opt.busyPattern)
    {p : Fin I.numProcs} (hopt : ∀ t, S_opt.busyPattern p t = false) :
    ∀ t, realPattern C p t = false := by
  intro t
  by_contra hne
  have htrue : realPattern C p t = true := Bool.eq_true_of_not_eq_false hne
  obtain ⟨B, ⟨hB, _⟩, _⟩ := existsUnique_isBusyInterval_of_busy htrue
  have hfull_lo : (TimeInterval.full I.horizon).lo.val = 0 := by
    have h0 : (⟨0, Nat.succ_pos I.horizon⟩ : Fin (I.horizon + 1)) ∈
        (TimeInterval.full I.horizon).toFinset := by
      rw [TimeInterval.toFinset_full]; exact Finset.mem_univ _
    have hle0 : (TimeInterval.full I.horizon).lo.val ≤ 0 :=
      ((TimeInterval.mem_toFinset_iff _).mp h0).1
    omega
  exact no_busyInterval_in_leading_opt_idle hfeas C hS hstair (D := TimeInterval.full I.horizon)
    hfull_lo (fun s _ ↦ hopt s) hB (by rw [TimeInterval.toFinset_full]; exact Finset.subset_univ _)

/-- A leading interval `D` (`D.lo = 0`) on which `S_opt` is idle on `p` intersects ZERO internal
idle intervals of `realPattern C p`. -/
private theorem card_internalIdle_inter_leading_eq_zero {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I)
    {S_opt : Schedule I} (hS : S_opt.IsFeasible) (hstair : HasStairProperty S_opt.busyPattern)
    {p : Fin I.numProcs} {D : TimeInterval I.horizon}
    (hD0 : D.lo.val = 0)
    (hD_idle : ∀ t ∈ D.toFinset, S_opt.busyPattern p t = false) :
    ((internalIdleIntervals (realPattern C p)).filter fun I_r ↦
      (D.toFinset ∩ I_r.toFinset).Nonempty).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro I_r hIr
  have hmem := Finset.mem_filter.mp hIr
  have hIr' := mem_internalIdleIntervals_iff.mp hmem.1
  obtain ⟨t, ht⟩ := hmem.2
  have htD := (TimeInterval.mem_toFinset_iff D).mp (Finset.mem_inter.mp ht).1
  have htI := (TimeInterval.mem_toFinset_iff I_r).mp (Finset.mem_inter.mp ht).2
  have hprev_busy : realPattern C p ⟨I_r.lo.val - 1, by omega⟩ = true :=
    (isIdleInterval_iff.mp hIr'.1).2.1 hIr'.2.1
  obtain ⟨B, ⟨hB, hB_mem⟩, _⟩ := existsUnique_isBusyInterval_of_busy hprev_busy
  have hBhi : B.hi.val = I_r.lo.val - 1 := by
    have hlo_le : B.lo.val ≤ I_r.lo.val - 1 := ((TimeInterval.mem_toFinset_iff B).mp hB_mem).1
    have hge : I_r.lo.val - 1 ≤ B.hi.val := ((TimeInterval.mem_toFinset_iff B).mp hB_mem).2
    by_contra hne
    have hmemI : I_r.lo ∈ B.toFinset :=
      (TimeInterval.mem_toFinset_iff B).mpr
        ⟨show B.lo.val ≤ I_r.lo.val by omega, show I_r.lo.val ≤ B.hi.val by omega⟩
    have h1 := hB.1 I_r.lo hmemI
    have h2 := (isIdleInterval_iff.mp hIr'.1).1 I_r.lo I_r.lo_mem_toFinset
    rw [h2] at h1; exact absurd h1 (by decide)
  have hBD : B.toFinset ⊆ D.toFinset := fun s hs ↦ by
    have hsB := (TimeInterval.mem_toFinset_iff B).mp hs
    exact (TimeInterval.mem_toFinset_iff D).mpr ⟨by omega, by omega⟩
  exact no_busyInterval_in_leading_opt_idle hfeas C hS hstair hD0 hD_idle hB hBD

/-- A trailing interval `D` (`D.hi = d`) on which `S_opt` is idle on `p` intersects AT MOST ONE
internal idle interval of `realPattern C p`. -/
private theorem card_internalIdle_inter_trailing_le_one {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I)
    {S_opt : Schedule I} (hS : S_opt.IsFeasible) (hstair : HasStairProperty S_opt.busyPattern)
    {p : Fin I.numProcs} {D : TimeInterval I.horizon}
    (hDd : D.hi.val = I.horizon)
    (hD_idle : ∀ t ∈ D.toFinset, S_opt.busyPattern p t = false) :
    ((internalIdleIntervals (realPattern C p)).filter fun I_r ↦
      (D.toFinset ∩ I_r.toFinset).Nonempty).card ≤ 1 := by
  classical
  set hit := (internalIdleIntervals (realPattern C p)).filter fun I_r ↦
    (D.toFinset ∩ I_r.toFinset).Nonempty
  by_contra hgt
  have h2 : 2 ≤ hit.card := by omega
  obtain ⟨A₁, hA₁, A₂, hA₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < hit.card)
  have hA₁' := mem_internalIdleIntervals_iff.mp (Finset.mem_filter.mp hA₁).1
  have hA₂' := mem_internalIdleIntervals_iff.mp (Finset.mem_filter.mp hA₂).1
  have hdisj := TimeInterval.disjoint_toFinset_iff.mp
    (IsIdleInterval.disjoint_of_ne hA₁'.1 hA₂'.1 hne)
  have hex : ∃ I₁ ∈ hit, ∃ I₂ ∈ hit, I₁.hi.val < I₂.lo.val := by
    rcases hdisj with h12 | h21
    · exact ⟨A₁, hA₁, A₂, hA₂, h12⟩
    · exact ⟨A₂, hA₂, A₁, hA₁, h21⟩
  obtain ⟨I₁, hI₁, I₂, hI₂, h12⟩ := hex
  have hI₁' := mem_internalIdleIntervals_iff.mp (Finset.mem_filter.mp hI₁).1
  have hI₂' := mem_internalIdleIntervals_iff.mp (Finset.mem_filter.mp hI₂).1
  obtain ⟨t₁, ht₁⟩ := (Finset.mem_filter.mp hI₁).2
  have ht₁D := (TimeInterval.mem_toFinset_iff D).mp (Finset.mem_inter.mp ht₁).1
  have ht₁I := (TimeInterval.mem_toFinset_iff I₁).mp (Finset.mem_inter.mp ht₁).2
  have hI₂_sub : I₂.toFinset ⊆ D.toFinset := fun s hs ↦ by
    have hs2 := (TimeInterval.mem_toFinset_iff I₂).mp hs
    have := s.isLt
    exact (TimeInterval.mem_toFinset_iff D).mpr ⟨by omega, by omega⟩
  have hBr_sub : ∀ B_r : TimeInterval I.horizon, IsBusyInterval (realPattern C p) B_r →
      B_r.lo.val = I₂.hi.val + 1 → B_r.toFinset ⊆ D.toFinset := fun B_r _ hlo s hs ↦ by
    have hsB := (TimeInterval.mem_toFinset_iff B_r).mp hs
    have := I₂.lo_le_hi; have := s.isLt
    exact (TimeInterval.mem_toFinset_iff D).mpr ⟨by omega, by omega⟩
  have hBl_sub : ∀ _ : 0 < I₂.lo.val, ∀ B_l : TimeInterval I.horizon,
      IsBusyInterval (realPattern C p) B_l → B_l.hi.val + 1 = I₂.lo.val →
      B_l.toFinset ⊆ D.toFinset := by
    intro _ B_l hBl hhi s hs
    have hsB := (TimeInterval.mem_toFinset_iff B_l).mp hs
    have hBlo_gt : I₁.hi.val < B_l.lo.val := by
      by_contra hle
      have hmem : I₁.hi ∈ B_l.toFinset :=
        (TimeInterval.mem_toFinset_iff B_l).mpr ⟨by omega, by omega⟩
      have h1 := hBl.1 I₁.hi hmem
      have h2 := (isIdleInterval_iff.mp hI₁'.1).1 I₁.hi I₁.hi_mem_toFinset
      rw [h2] at h1; exact absurd h1 (by decide)
    have := s.isLt
    exact (TimeInterval.mem_toFinset_iff D).mpr ⟨by omega, by omega⟩
  exact false_of_constellation_in_opt_idle hfeas C hS hstair hD_idle hI₂'.1 hI₂_sub
    hI₂'.2.2 hBr_sub hBl_sub

/-- Number of internal idle intervals of any boolean pattern `on` with `turnOnCount on ≥ 1` is at
most `turnOnCount on - 1`. -/
private theorem card_internalIdleIntervals_le_turnOnCount_sub_one {d : ℕ}
    (on : Fin (d + 1) → Bool) (hr : 1 ≤ turnOnCount on) :
    (internalIdleIntervals on).card ≤ turnOnCount on - 1 := by
  classical
  let engSet : Finset (Fin (d + 1)) := Finset.univ.filter fun t ↦ IsEngagement on t
  have hne : engSet.Nonempty := Finset.card_pos.mp (by rw [← turnOnCount_eq_card]; exact hr)
  let t0 := engSet.min' hne
  have ht0_mem : t0 ∈ engSet := Finset.min'_mem engSet hne
  have hcard_erase : (engSet.erase t0).card = turnOnCount on - 1 := by
    rw [turnOnCount_eq_card]
    change (engSet.erase t0).card = engSet.card - 1
    have := Finset.card_erase_add_one ht0_mem
    omega
  rw [← hcard_erase]
  let f : TimeInterval d → Fin (d + 1) := fun F ↦
    if h : F.hi.val + 1 ≤ d then ⟨F.hi.val + 1, by omega⟩ else ⟨0, Nat.succ_pos d⟩
  refine Finset.card_le_card_of_injOn f (fun F hF ↦ ?_) (fun F₁ hF₁ F₂ hF₂ heq ↦ ?_)
  · have hF' := mem_internalIdleIntervals_iff.mp hF
    have hlt_d : F.hi.val + 1 ≤ d := hF'.2.2
    have hf_eq : f F = ⟨F.hi.val + 1, by omega⟩ := dite_eq_left hlt_d
    rw [hf_eq]
    have hnext_on : on ⟨F.hi.val + 1, by omega⟩ = true := (isIdleInterval_iff.mp hF'.1).2.2 hlt_d
    have hhi_off : on F.hi = false := (isIdleInterval_iff.mp hF'.1).1 F.hi F.hi_mem_toFinset
    have heng : IsEngagement on ⟨F.hi.val + 1, by omega⟩ := by
      refine ⟨hnext_on, fun _ ↦ ?_⟩
      have hfin : (⟨(F.hi.val + 1) - 1, by omega⟩ : Fin (d + 1)) = F.hi := Fin.ext (by simp)
      rw [hfin]; exact hhi_off
    have hprev_on : on ⟨F.lo.val - 1, by omega⟩ = true :=
      (isIdleInterval_iff.mp hF'.1).2.1 hF'.2.1
    obtain ⟨B, ⟨hB, hB_mem⟩, _⟩ := existsUnique_isBusyInterval_of_busy hprev_on
    have hBlo_eng : B.lo ∈ engSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hB.1 _ B.lo_mem_toFinset, hB.2.1⟩⟩
    have ht0_le : t0.val ≤ B.lo.val := Finset.min'_le engSet B.lo hBlo_eng
    have hBlo_le : B.lo.val ≤ F.lo.val - 1 := ((TimeInterval.mem_toFinset_iff B).mp hB_mem).1
    have hF_le : F.lo.val ≤ F.hi.val := F.lo_le_hi
    have hne_t0 : (⟨F.hi.val + 1, by omega⟩ : Fin (d + 1)) ≠ t0 := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    exact Finset.mem_erase.mpr ⟨hne_t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heng⟩⟩
  · have hF₁' := mem_internalIdleIntervals_iff.mp hF₁
    have hF₂' := mem_internalIdleIntervals_iff.mp hF₂
    have h1 : F₁.hi.val + 1 ≤ d := hF₁'.2.2
    have h2 : F₂.hi.val + 1 ≤ d := hF₂'.2.2
    dsimp only [f] at heq
    rw [dite_eq_left h1, dite_eq_left h2] at heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hhi_eq : F₁.hi = F₂.hi := Fin.ext (by omega)
    by_contra hne
    exact Finset.disjoint_left.mp (IsIdleInterval.disjoint_of_ne hF₁'.1 hF₂'.1 hne)
      F₁.hi_mem_toFinset (hhi_eq ▸ F₂.hi_mem_toFinset)

/-- Per-processor energy-cost bound (`main.tex:693–698`): for every processor `p`,
`procCost q (realPattern C p) ≤ busySlots (realPattern C p) + 2 * off(S_opt^p) + on(S_opt^p)`. -/
private theorem procCost_realPattern_le {J : Type*} [Fintype J] {I : Instance J}
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I)
    {S_opt : Schedule I} (hS : S_opt.IsFeasible) (hstair : HasStairProperty S_opt.busyPattern)
    (p : Fin I.numProcs) :
    procCost I.turnOnCost (realPattern C p) ≤
      (busySlots (realPattern C p) : ℝ) +
        2 * offCost I.turnOnCost (optPowerState I.turnOnCost (S_opt.busyPattern p)) +
        onCost (optPowerState I.turnOnCost (S_opt.busyPattern p)) := by
  classical
  set q := I.turnOnCost
  have hq : 0 ≤ q := I.turnOnCost_nonneg
  set on_opt := optPowerState q (S_opt.busyPattern p)
  by_cases hreal_ne : ∃ t, realPattern C p t = true
  · -- First note `on_opt` must be turned on at least once (`1 ≤ turnOnCount on_opt`).
    have hr_pos : 1 ≤ turnOnCount on_opt := by
      by_contra h0
      have h0' : turnOnCount on_opt = 0 := by omega
      have hall_off : ∀ t, on_opt t = false := by
        intro t
        by_contra hnt
        have hon : on_opt t = true := Bool.eq_true_of_not_eq_false hnt
        obtain ⟨B, ⟨hB, _⟩, _⟩ := existsUnique_isBusyInterval_of_busy hon
        have heng : IsEngagement on_opt B.lo := ⟨hB.1 _ B.lo_mem_toFinset, hB.2.1⟩
        have hpos : 0 < turnOnCount on_opt := by
          rw [turnOnCount_eq_card]
          exact Finset.card_pos.mpr ⟨B.lo, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heng⟩⟩
        omega
      have hopt_idle : ∀ t, S_opt.busyPattern p t = false := by
        intro t
        by_contra hnt
        have hbt : S_opt.busyPattern p t = true := Bool.eq_true_of_not_eq_false hnt
        have hon : on_opt t = true :=
          (powerCompatible_iff.mp (optPowerState_compatible q (S_opt.busyPattern p))) t hbt
        rw [hall_off t] at hon; exact absurd hon (by decide)
      obtain ⟨t, ht⟩ := hreal_ne
      rw [realPattern_all_false_of_opt_all_false hfeas C hS hstair hopt_idle t] at ht
      exact absurd ht (by decide)
    -- Split `internalIdleIntervals (realPattern C p)` into `I₁` (hitting some off-interval of
    -- `on_opt`) and `I₂` (wholly contained in `on_opt = true`).
    let I₁ := (internalIdleIntervals (realPattern C p)).filter fun I_r ↦
      ∃ F ∈ idleIntervals on_opt, (F.toFinset ∩ I_r.toFinset).Nonempty
    let I₂ := (internalIdleIntervals (realPattern C p)).filter fun I_r ↦
      ¬ ∃ F ∈ idleIntervals on_opt, (F.toFinset ∩ I_r.toFinset).Nonempty
    -- Bound `I₁.card ≤ 2 * turnOnCount on_opt - 1`.
    have hI₁_card : I₁.card ≤ 2 * turnOnCount on_opt - 1 := by
      let hits (F : TimeInterval I.horizon) : Finset (TimeInterval I.horizon) :=
        (internalIdleIntervals (realPattern C p)).filter fun I_r ↦
          (F.toFinset ∩ I_r.toFinset).Nonempty
      have hsub_bi : I₁ ⊆ (idleIntervals on_opt).biUnion hits := by
        intro I_r hIr
        have hf := Finset.mem_filter.mp hIr
        obtain ⟨F, hF, hinter⟩ := hf.2
        exact Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_filter.mpr ⟨hf.1, hinter⟩⟩
      have hle_sum : I₁.card ≤ ∑ F ∈ idleIntervals on_opt, (hits F).card :=
        le_trans (Finset.card_le_card hsub_bi) Finset.card_biUnion_le
      -- Every `F ∈ idleIntervals on_opt` is a subset of `S_opt.busyPattern p = false`.
      have hF_opt_idle : ∀ F ∈ idleIntervals on_opt,
          ∀ t ∈ F.toFinset, S_opt.busyPattern p t = false := by
        intro F hF t ht
        have hoff := (isIdleInterval_iff.mp (mem_idleIntervals_iff.mp hF)).1 t ht
        by_contra hnt
        have hbt := Bool.eq_true_of_not_eq_false hnt
        have hon : on_opt t = true :=
          (powerCompatible_iff.mp (optPowerState_compatible q (S_opt.busyPattern p))) t hbt
        rw [hoff] at hon; exact absurd hon (by decide)
      -- Partition `idleIntervals on_opt` into leading (`lo = 0`), internal (`0 < lo ∧ hi < d`),
      -- and trailing (`0 < lo ∧ hi = d`).
      let leadSet := (idleIntervals on_opt).filter fun F ↦ F.lo.val = 0
      let trailSet := (idleIntervals on_opt).filter fun F ↦ 0 < F.lo.val ∧ F.hi.val = I.horizon
      have hdisj_lt : Disjoint leadSet trailSet := by
        rw [Finset.disjoint_left]
        intro F h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hdisj_int : Disjoint (internalIdleIntervals on_opt) (leadSet ∪ trailSet) := by
        rw [Finset.disjoint_left]
        intro F h1 h2
        have h1' := mem_internalIdleIntervals_iff.mp h1
        rcases Finset.mem_union.mp h2 with hl | ht
        · have := (Finset.mem_filter.mp hl).2; omega
        · have := (Finset.mem_filter.mp ht).2; omega
      have hpart : idleIntervals on_opt = internalIdleIntervals on_opt ∪ (leadSet ∪ trailSet) := by
        ext F
        simp only [Finset.mem_union, mem_internalIdleIntervals_iff, Finset.mem_filter,
          mem_idleIntervals_iff, leadSet, trailSet]
        constructor
        · intro hF
          by_cases h0 : F.lo.val = 0
          · exact Or.inr (Or.inl ⟨hF, h0⟩)
          · by_cases hd : F.hi.val = I.horizon
            · exact Or.inr (Or.inr ⟨hF, by omega, hd⟩)
            · have := F.hi.isLt; exact Or.inl ⟨hF, by omega, by omega⟩
        · rintro (⟨hF, _, _⟩ | ⟨hF, _⟩ | ⟨hF, _, _⟩) <;> exact hF
      have hsum_lead : ∑ F ∈ leadSet, (hits F).card = 0 := by
        refine Finset.sum_eq_zero fun F hF ↦ ?_
        have hf := Finset.mem_filter.mp hF
        exact card_internalIdle_inter_leading_eq_zero hfeas C hS hstair hf.2
          (hF_opt_idle F hf.1)
      have hsum_trail : ∑ F ∈ trailSet, (hits F).card ≤ 1 := by
        have hcard_trail : trailSet.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun F₁ h₁ F₂ h₂ ↦ ?_
          have hf₁ := Finset.mem_filter.mp h₁
          have hf₂ := Finset.mem_filter.mp h₂
          by_contra hne
          have hhi : F₁.hi = F₂.hi := Fin.ext (by omega)
          exact Finset.disjoint_left.mp
            (IsIdleInterval.disjoint_of_ne (mem_idleIntervals_iff.mp hf₁.1)
              (mem_idleIntervals_iff.mp hf₂.1) hne)
            F₁.hi_mem_toFinset (hhi ▸ F₂.hi_mem_toFinset)
        calc ∑ F ∈ trailSet, (hits F).card
            ≤ ∑ _F ∈ trailSet, 1 := Finset.sum_le_sum fun F hF ↦
              card_internalIdle_inter_trailing_le_one hfeas C hS hstair
                (Finset.mem_filter.mp hF).2.2 (hF_opt_idle F (Finset.mem_filter.mp hF).1)
          _ = trailSet.card := by simp
          _ ≤ 1 := hcard_trail
      have hsum_int : ∑ F ∈ internalIdleIntervals on_opt, (hits F).card ≤
          2 * (turnOnCount on_opt - 1) := by
        calc ∑ F ∈ internalIdleIntervals on_opt, (hits F).card
            ≤ ∑ _F ∈ internalIdleIntervals on_opt, 2 := Finset.sum_le_sum fun F hF ↦ by
              have hF_idle : F ∈ idleIntervals on_opt :=
                mem_idleIntervals_iff.mpr (mem_internalIdleIntervals_iff.mp hF).1
              have hsub : hits F ⊆ (idleIntervals (realPattern C p)).filter fun I_r ↦
                  (F.toFinset ∩ I_r.toFinset).Nonempty := by
                intro I_r hIr
                have hm := Finset.mem_filter.mp hIr
                exact Finset.mem_filter.mpr
                  ⟨mem_idleIntervals_iff.mpr (mem_internalIdleIntervals_iff.mp hm.1).1, hm.2⟩
              exact le_trans (Finset.card_le_card hsub)
                (card_idleIntervals_inter_le_two hfeas C hS hstair (hF_opt_idle F hF_idle))
          _ = (internalIdleIntervals on_opt).card * 2 := by simp
          _ ≤ (turnOnCount on_opt - 1) * 2 :=
              Nat.mul_le_mul_right 2
                (card_internalIdleIntervals_le_turnOnCount_sub_one on_opt hr_pos)
          _ = 2 * (turnOnCount on_opt - 1) := by ring
      rw [hpart, Finset.sum_union hdisj_int, Finset.sum_union hdisj_lt, hsum_lead] at hle_sum
      omega
    -- Bound `∑ I_r ∈ I₂, I_r.len ≤ onSlots on_opt`.
    have hI₂_len : ∑ I_r ∈ I₂, I_r.len ≤ onSlots on_opt := by
      have hsub : I₂.biUnion TimeInterval.toFinset ⊆
          Finset.univ.filter fun t ↦ on_opt t = true := by
        intro t ht
        obtain ⟨I_r, hIr, htI⟩ := Finset.mem_biUnion.mp ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
        by_contra hnot
        have hoff : on_opt t = false := Bool.eq_false_iff.mpr hnot
        obtain ⟨F, ⟨hF, htF⟩, _⟩ := existsUnique_isIdleInterval_of_idle hoff
        exact (Finset.mem_filter.mp hIr).2 ⟨F, mem_idleIntervals_iff.mpr hF,
          ⟨t, Finset.mem_inter.mpr ⟨htF, htI⟩⟩⟩
      have hpair :
          Set.PairwiseDisjoint (I₂ : Set (TimeInterval I.horizon)) TimeInterval.toFinset := by
        intro A hA B hB hne
        have hA' := mem_internalIdleIntervals_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).1
        have hB' := mem_internalIdleIntervals_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).1
        exact IsIdleInterval.disjoint_of_ne hA'.1 hB'.1 hne
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_biUnion hpair] at hcard
      rw [onSlots_eq_busySlots, busySlots_eq_card]
      simpa only [TimeInterval.card_toFinset] using hcard
    -- Assemble `procCost_eq_busy_add_idle`.
    rw [procCost_eq_busy_add_idle q hreal_ne, offCost_eq, onCost_eq]
    rw [← Finset.sum_filter_add_sum_filter_not (internalIdleIntervals (realPattern C p))
      (fun I_r ↦ ∃ F ∈ idleIntervals on_opt, (F.toFinset ∩ I_r.toFinset).Nonempty)]
    have hsum1 : ∑ I_r ∈ I₁, min (I_r.len : ℝ) q ≤ (I₁.card : ℝ) * q := by
      calc ∑ I_r ∈ I₁, min (I_r.len : ℝ) q
          ≤ ∑ _I_r ∈ I₁, q := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
        _ = (I₁.card : ℝ) * q := by simp
    have hsum2 : ∑ I_r ∈ I₂, min (I_r.len : ℝ) q ≤ (onSlots on_opt : ℝ) := by
      calc ∑ I_r ∈ I₂, min (I_r.len : ℝ) q
          ≤ ∑ I_r ∈ I₂, (I_r.len : ℝ) := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
        _ = ((∑ I_r ∈ I₂, I_r.len : ℕ) : ℝ) := by rw [Nat.cast_sum]
        _ ≤ (onSlots on_opt : ℝ) := by exact_mod_cast hI₂_len
    have hcard_real : (1 : ℝ) + (I₁.card : ℝ) ≤ 2 * (turnOnCount on_opt : ℝ) := by
      have hnat : 1 + I₁.card ≤ 2 * turnOnCount on_opt := by omega
      exact_mod_cast hnat
    have hq_mul : (1 + (I₁.card : ℝ)) * q ≤ (2 * (turnOnCount on_opt : ℝ)) * q :=
      mul_le_mul_of_nonneg_right hcard_real hq
    change (busySlots (realPattern C p) : ℝ) + q +
      (∑ I_r ∈ I₁, min (I_r.len : ℝ) q + ∑ I_r ∈ I₂, min (I_r.len : ℝ) q) ≤ _
    linarith
  · push Not at hreal_ne
    have hall : ∀ t, realPattern C p t = false := fun t ↦ Bool.eq_false_iff.mpr (hreal_ne t)
    rw [procCost_eq_zero_of_all_false q hall, offCost_eq, onCost_eq]
    positivity

/-! ### Theorem `theorem:approximation` (`main.tex:688–712`) -/

/-- **Theorem `theorem:approximation`** (`main.tex:688–712`): for every feasible scheduling
instance `I`, Algorithm `PLTR` produces a feasible schedule of energy cost at most
`2 * I.optCost + I.totalProcVol` (`2 * OPT + P`). -/
theorem theorem_approximation {J : Type*} [Fintype J] (I : Instance J)
    (hfeas : Schedule.InstanceFeasible I) :
    (pltrSchedule I).cost ≤ 2 * I.optCost + (I.totalProcVol : ℝ) := by
  have htf := theorem_feasibility I hfeas
  obtain ⟨C⟩ := exists_critical_set_family I hfeas
  obtain ⟨S_opt, hS_opt, hstair_opt, hcost_opt, _⟩ := lemma_stair_property_opt I hfeas
  set q := I.turnOnCost
  have hq : 0 ≤ q := I.turnOnCost_nonneg
  -- Step 1: `cost(S_pltr) ≤ totalCost q (realPattern C)` by removing auxiliary slots + stair-sort.
  have hpltr_le_real : (pltrSchedule I).cost ≤ totalCost q (realPattern C) := by
    rw [Schedule.cost_eq_totalCost]
    refine le_trans ?_ (totalCost_stairSort_le hq (realPattern C))
    rw [totalCost_eq_sum, totalCost_eq_sum]
    refine Finset.sum_le_sum fun p _ ↦ procCost_mono hq fun t ht ↦ ?_
    rw [stairSort_apply, decide_eq_true_eq]
    have hlt := (htf.2.1.busy_iff_lt_busyCount p t).mp ht
    exact lt_of_lt_of_le hlt (busyCount_pltr_le_realPattern hfeas C t)
  -- Step 2: `totalCost q (realPattern C) ≤ 2 * OPT + P`.
  have hreal_le_opt : totalCost q (realPattern C) ≤ 2 * I.optCost + (I.totalProcVol : ℝ) := by
    rw [totalCost_eq_sum]
    have hsum_proc :
        ∑ p : Fin I.numProcs, procCost q (realPattern C p) ≤
          ∑ p : Fin I.numProcs,
            ((busySlots (realPattern C p) : ℝ) +
              2 * offCost q (optPowerState q (S_opt.busyPattern p)) +
              onCost (optPowerState q (S_opt.busyPattern p))) :=
      Finset.sum_le_sum fun p _ ↦ procCost_realPattern_le hfeas C hS_opt hstair_opt p
    have hbusy_real :
        (∑ p : Fin I.numProcs, (busySlots (realPattern C p) : ℝ)) ≤ 2 * (I.totalProcVol : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast sum_busySlots_realPattern_le_two_mul hfeas C
    have hP_le_on : (I.totalProcVol : ℝ) ≤
        ∑ p : Fin I.numProcs, onCost (optPowerState q (S_opt.busyPattern p)) := by
      have hP_nat : I.totalProcVol ≤
          ∑ p : Fin I.numProcs, onSlots (optPowerState q (S_opt.busyPattern p)) := by
        rw [← hS_opt.vol_univ, hS_opt.vol_eq_sum_busyCount, ← sum_busySlots_eq_sum_busyCount]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [onSlots_eq_busySlots, busySlots_eq_card, busySlots_eq_card]
        exact Finset.card_le_card fun t ht ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact (powerCompatible_iff.mp (optPowerState_compatible q (S_opt.busyPattern p))) t ht
      have hcast : (I.totalProcVol : ℝ) ≤
          ∑ p : Fin I.numProcs, (onSlots (optPowerState q (S_opt.busyPattern p)) : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast hP_nat
      simpa only [onCost_eq] using hcast
    have hopt_decomp : I.optCost =
        (∑ p : Fin I.numProcs, onCost (optPowerState q (S_opt.busyPattern p))) +
        (∑ p : Fin I.numProcs, offCost q (optPowerState q (S_opt.busyPattern p))) := by
      rw [← hcost_opt, Schedule.cost_eq_totalCost, totalCost_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [procCost_eq_powerCost, powerCost_eq, onCost_eq, offCost_eq]
    have hsplit :
        ∑ p : Fin I.numProcs,
          ((busySlots (realPattern C p) : ℝ) +
            2 * offCost q (optPowerState q (S_opt.busyPattern p)) +
            onCost (optPowerState q (S_opt.busyPattern p))) =
        (∑ p : Fin I.numProcs, (busySlots (realPattern C p) : ℝ)) +
        2 * (∑ p : Fin I.numProcs, offCost q (optPowerState q (S_opt.busyPattern p))) +
        (∑ p : Fin I.numProcs, onCost (optPowerState q (S_opt.busyPattern p))) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsplit] at hsum_proc
    linarith
  exact le_trans hpltr_le_real hreal_le_opt

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Non-degenerate 2-processor, 4-slot (`d = 3`), 3-job instance with turn-on cost `q = 2`
witnessing joint non-vacuity of `theorem_feasibility` and `theorem_approximation`. -/
abbrev nonvacuityInstance : Instance (Fin 3) where
  numProcs := 2
  numProcs_pos := by omega
  horizon := 3
  turnOnCost := 2
  turnOnCost_nonneg := by norm_num
  release j :=
    match j.val with
    | 0 => 0
    | 1 => 1
    | _ => 2
  deadline j :=
    match j.val with
    | 0 => 2
    | 1 => 3
    | _ => 3
  procVol j := if j.val = 0 then 2 else 1
  release_le_deadline j := by fin_cases j <;> decide
  deadline_le_horizon j := by fin_cases j <;> decide

/-- Unconditional non-degenerate witness instantiating `theorem_feasibility`,
`lemma_stair_property_opt`, and `theorem_approximation` on `nonvacuityInstance`. -/
theorem nonvacuity_witness :
    Schedule.InstanceFeasible nonvacuityInstance ∧
    (pltrSchedule nonvacuityInstance).IsFeasible ∧
    HasStairProperty (pltrSchedule nonvacuityInstance).busyPattern ∧
    (pltrSchedule nonvacuityInstance).cost ≤
      2 * nonvacuityInstance.optCost + (nonvacuityInstance.totalProcVol : ℝ) := by
  let S : Schedule nonvacuityInstance :=
    { assign := fun p t ↦
        match p.val, t.val with
        | 0, 1 => some 0
        | 0, 2 => some 0
        | 1, 2 => some 1
        | 0, 3 => some 2
        | _, _ => none }
  have hfeas : Schedule.InstanceFeasible nonvacuityInstance := by
    refine (Schedule.instanceFeasible_iff nonvacuityInstance).mpr ⟨S, ?_, ?_, ?_⟩
    · intro p t j h
      rw [Instance.mem_execInterval_iff]
      fin_cases p <;> fin_cases t <;> dsimp [S] at h <;> cases h <;> decide
    · intro t k₁ k₂ j h1 h2
      fin_cases t <;> fin_cases k₁ <;> fin_cases k₂ <;> dsimp [S] at h1 h2 <;>
        first | rfl | (cases h1; cases h2) | cases h1
    · intro j
      rw [Schedule.volJob_eq_card]
      fin_cases j <;> decide
  have htf := theorem_feasibility nonvacuityInstance hfeas
  exact ⟨hfeas, htf.1, htf.2.1, theorem_approximation nonvacuityInstance hfeas⟩

attribute [nolint defsWithUnderscore]
  nonvacuityInstance

end Papers.arxiv_2307_00949

end
