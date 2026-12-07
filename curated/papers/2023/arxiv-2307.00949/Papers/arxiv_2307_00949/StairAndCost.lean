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

public import Papers.arxiv_2307_00949.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stair Property and Energy-Cost Structure (`arXiv:2307.00949`)

Formalizes the optimal power-state cost formula (`main.tex:196–206`), monotonicity of energy
cost under removing busy slots (`main.tex:709`), non-increase of energy cost under enforcing
the stair property (`main.tex:710–711`), and Lemma `lemma:stair_property_opt`
(`main.tex:221–223, 769–780`) for Gunther Bidlingmaier, *Greedy Minimum-Energy Scheduling*
(`arXiv:2307.00949`).

## Main definitions

- `stairSort`: sorts busy/on indicators downward onto the lowest-numbered processors at each slot.
- `Schedule.toStairSchedule`: compacts any schedule to satisfy `HasStairProperty`.
- `Instance.optCost`: minimum energy cost over all feasible schedules.

## Main results

- `procCost_eq_busy_add_idle`: exact decomposition `procCost q b = busy(b) + q + ∑ I, min |I| q`
  for every non-idle processor `b` (and `procCost q b = 0` when completely idle).
- `procCost_le_powerCost`: `optPowerState q b` achieves the minimum energy cost among all
  compatible power states.
- `procCost_mono`: removing busy slots never increases energy cost.
- `totalCost_stairSort_le`: enforcing the stair property never increases total energy cost.
- `lemma_stair_property_opt`: Lemma `lemma:stair_property_opt` (`main.tex:221–223, 769–780`).
-/

public section

namespace Papers.arxiv_2307_00949

/-! ### Optimal Power-State Decomposition and Optimality -/

private theorem internalIdleIntervals_empty_of_all_false {d : ℕ} {b : Fin (d + 1) → Bool}
    (hall : ∀ t, b t = false) : internalIdleIntervals b = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro I hI
  have hI' := mem_internalIdleIntervals_iff.mp hI
  have hprev := (isIdleInterval_iff.mp hI'.1).2.1 hI'.2.1
  rw [hall] at hprev
  exact absurd hprev (by decide)

/-- A completely idle processor incurs zero energy cost. -/
theorem procCost_eq_zero_of_all_false {d : ℕ} (q : ℝ) {b : Fin (d + 1) → Bool}
    (hall : ∀ t, b t = false) : procCost q b = 0 := by
  have hemp := internalIdleIntervals_empty_of_all_false hall
  have hon : optPowerState q b = fun _ ↦ false := by
    ext t
    rw [Bool.eq_false_iff]
    intro ht
    rcases (optPowerState_eq_true_iff q b t).mp ht with hbt | ⟨I, hI, _⟩
    · rw [hall t] at hbt
      exact absurd hbt (by decide)
    · rw [hemp] at hI
      exact Finset.notMem_empty I hI
  rw [procCost_eq_powerCost, powerCost_eq, hon, onSlots_eq_busySlots, busySlots_eq_card,
    turnOnCount_eq_card]
  have hzero : (Finset.univ.filter fun t : Fin (d + 1) ↦ IsEngagement (fun _ ↦ false) t) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦ Bool.noConfusion (Finset.mem_filter.mp ht).2.1
  rw [hzero]
  simp

private theorem onSlots_optPowerState {d : ℕ} (q : ℝ) (b : Fin (d + 1) → Bool) :
    onSlots (optPowerState q b) =
      busySlots b +
        ∑ I ∈ (internalIdleIntervals b).filter (fun I ↦ (I.len : ℝ) ≤ q), I.len := by
  classical
  have hpart : Finset.univ.filter (fun t ↦ optPowerState q b t = true) =
      (Finset.univ.filter fun t ↦ b t = true) ∪
      ((internalIdleIntervals b).filter fun I ↦ (I.len : ℝ) ≤ q).biUnion TimeInterval.toFinset := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion,
      optPowerState_eq_true_iff]
    constructor
    · rintro (hbt | ⟨I, hI, htI, hlen⟩)
      · exact Or.inl hbt
      · exact Or.inr ⟨I, ⟨hI, hlen⟩, htI⟩
    · rintro (hbt | ⟨I, ⟨hI, hlen⟩, htI⟩)
      · exact Or.inl hbt
      · exact Or.inr ⟨I, hI, htI, hlen⟩
  have hdisj_union : Disjoint (Finset.univ.filter fun t ↦ b t = true)
      (((internalIdleIntervals b).filter fun I ↦ (I.len : ℝ) ≤ q).biUnion
        TimeInterval.toFinset) := by
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁
    simp only [Finset.mem_biUnion, Finset.mem_filter] at ht₂
    obtain ⟨I, ⟨hI, _⟩, htI⟩ := ht₂
    have hI' := mem_internalIdleIntervals_iff.mp hI
    have hbf := (isIdleInterval_iff.mp hI'.1).1 t htI
    rw [ht₁] at hbf
    exact absurd hbf (by decide)
  have hpair : Set.PairwiseDisjoint
      (((internalIdleIntervals b).filter fun I ↦ (I.len : ℝ) ≤ q) : Set (TimeInterval d))
      TimeInterval.toFinset := by
    intro I₁ hI₁ I₂ hI₂ hne
    have h1 := mem_internalIdleIntervals_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hI₁)).1
    have h2 := mem_internalIdleIntervals_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hI₂)).1
    exact IsIdleInterval.disjoint_of_ne h1.1 h2.1 hne
  rw [onSlots_eq_busySlots, busySlots_eq_card, busySlots_eq_card, hpart,
    Finset.card_union_of_disjoint hdisj_union, Finset.card_biUnion hpair]
  congr 1
  exact Finset.sum_congr rfl fun I _ ↦ I.card_toFinset

private theorem busy_of_engagement_optPowerState {d : ℕ} (q : ℝ) {b : Fin (d + 1) → Bool}
    {t : Fin (d + 1)} (ht_eng : IsEngagement (optPowerState q b) t) :
    b t = true := by
  by_contra hbf
  have hbf' : b t = false := Bool.eq_false_iff.mpr hbf
  rcases (optPowerState_eq_true_iff q b t).mp ht_eng.1 with hbt | ⟨I, hI, htI, hlen⟩
  · exact hbf hbt
  · have hI' := mem_internalIdleIntervals_iff.mp hI
    have ht_pos : 0 < t.val := by
      have : I.lo.val ≤ t.val := ((TimeInterval.mem_toFinset_iff I).mp htI).1
      omega
    have hprev_false := ht_eng.2 ht_pos
    by_cases hteq : t = I.lo
    · have hprev_busy := (isIdleInterval_iff.mp hI'.1).2.1 hI'.2.1
      have hprev_on := (powerCompatible_iff.mp (optPowerState_compatible q b))
        ⟨I.lo.val - 1, by omega⟩ hprev_busy
      subst hteq
      rw [hprev_false] at hprev_on
      exact absurd hprev_on (by decide)
    · have hlo_lt : I.lo.val < t.val :=
        lt_of_le_of_ne ((TimeInterval.mem_toFinset_iff I).mp htI).1
          (fun h ↦ hteq (Fin.ext h.symm))
      have hprev_mem : (⟨t.val - 1, by omega⟩ : Fin (d + 1)) ∈ I.toFinset := by
        rw [TimeInterval.mem_toFinset_iff]
        have hhi : t.val ≤ I.hi.val := ((TimeInterval.mem_toFinset_iff I).mp htI).2
        exact ⟨show I.lo.val ≤ t.val - 1 by omega, show t.val - 1 ≤ I.hi.val by omega⟩
      have hprev_on : optPowerState q b ⟨t.val - 1, by omega⟩ = true :=
        (optPowerState_eq_true_iff q b _).mpr (Or.inr ⟨I, hI, hprev_mem, hlen⟩)
      rw [hprev_false] at hprev_on
      exact absurd hprev_on (by decide)

private theorem turnOnCount_optPowerState {d : ℕ} (q : ℝ) {b : Fin (d + 1) → Bool}
    (hne : ∃ t, b t = true) :
    turnOnCount (optPowerState q b) =
      1 + ((internalIdleIntervals b).filter fun I ↦ q < (I.len : ℝ)).card := by
  classical
  let busySet : Finset (Fin (d + 1)) := Finset.univ.filter fun t ↦ b t = true
  have hbusy_ne : busySet.Nonempty := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  let t0 : Fin (d + 1) := busySet.min' hbusy_ne
  have ht0_busy : b t0 = true := (Finset.mem_filter.mp (Finset.min'_mem busySet hbusy_ne)).2
  have ht0_le : ∀ t, b t = true → t0 ≤ t := fun t ht ↦
    Finset.min'_le busySet t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
  have hlt_t0_off : ∀ t : Fin (d + 1), t < t0 → optPowerState q b t = false := by
    intro t ht
    rw [Bool.eq_false_iff]
    intro hon
    rcases (optPowerState_eq_true_iff q b t).mp hon with hbt | ⟨I, hI, htI, _⟩
    · exact not_le_of_gt ht (ht0_le t hbt)
    · have hI' := mem_internalIdleIntervals_iff.mp hI
      have hprev := (isIdleInterval_iff.mp hI'.1).2.1 hI'.2.1
      have hle_t0 : t0.val ≤ I.lo.val - 1 := ht0_le ⟨I.lo.val - 1, by omega⟩ hprev
      have hlo_le : I.lo.val ≤ t.val := ((TimeInterval.mem_toFinset_iff I).mp htI).1
      have ht_lt : t.val < t0.val := ht
      omega
  have ht0_eng : IsEngagement (optPowerState q b) t0 := by
    refine ⟨(powerCompatible_iff.mp (optPowerState_compatible q b)) t0 ht0_busy, fun hpos ↦ ?_⟩
    exact hlt_t0_off ⟨t0.val - 1, by omega⟩ (show (t0.val - 1 : ℕ) < t0.val by omega)
  let longIdles : Finset (TimeInterval d) :=
    (internalIdleIntervals b).filter fun I ↦ q < (I.len : ℝ)
  let engSet : Finset (Fin (d + 1)) :=
    Finset.univ.filter fun t ↦ IsEngagement (optPowerState q b) t
  have hcard : engSet.card = 1 + (engSet.erase t0).card := by
    have hmem : t0 ∈ engSet := Finset.mem_filter.mpr ⟨Finset.mem_univ t0, ht0_eng⟩
    have := Finset.card_erase_add_one hmem
    omega
  rw [turnOnCount_eq_card]
  change engSet.card = 1 + longIdles.card
  rw [hcard]
  congr 1
  have hprev_idle : ∀ t ∈ engSet.erase t0,
      ∃ hpos : 0 < t.val, b ⟨t.val - 1, by omega⟩ = false := by
    intro t ht
    have ht_mem := Finset.mem_erase.mp ht
    have ht_eng := (Finset.mem_filter.mp ht_mem.2).2
    have hbt := busy_of_engagement_optPowerState q ht_eng
    have hpos : 0 < t.val := by
      have hlt : t0.val < t.val := lt_of_le_of_ne (ht0_le t hbt) (fun h ↦ ht_mem.1 (Fin.ext h.symm))
      omega
    refine ⟨hpos, ?_⟩
    cases h : b ⟨t.val - 1, by omega⟩ with
    | false => rfl
    | true =>
      have hon := (powerCompatible_iff.mp (optPowerState_compatible q b)) _ h
      rw [ht_eng.2 hpos] at hon
      exact absurd hon (by decide)
  have hex_idle : ∀ t ∈ engSet.erase t0,
      ∃ I ∈ longIdles, I.hi.val + 1 = t.val := by
    intro t ht
    obtain ⟨hpos, hprev_bf⟩ := hprev_idle t ht
    obtain ⟨I, hI_idle, hI_mem⟩ := (existsUnique_isIdleInterval_of_idle hprev_bf).exists
    have ht_mem := Finset.mem_erase.mp ht
    have ht_eng := (Finset.mem_filter.mp ht_mem.2).2
    have hbt := busy_of_engagement_optPowerState q ht_eng
    have hlt_t0 : t0.val < t.val :=
      lt_of_le_of_ne (ht0_le t hbt) (fun h ↦ ht_mem.1 (Fin.ext h.symm))
    have hI_lo_pos : 0 < I.lo.val := by
      by_contra hzero
      have hlo0 : I.lo.val = 0 := by omega
      have ht0_in : t0 ∈ I.toFinset := by
        rw [TimeInterval.mem_toFinset_iff]
        have hhi : t.val - 1 ≤ I.hi.val := ((TimeInterval.mem_toFinset_iff I).mp hI_mem).2
        exact ⟨show I.lo.val ≤ t0.val by omega, show t0.val ≤ I.hi.val by omega⟩
      have hbf0 := (isIdleInterval_iff.mp hI_idle).1 t0 ht0_in
      rw [ht0_busy] at hbf0
      exact absurd hbf0 (by decide)
    have hI_hi_eq : I.hi.val = t.val - 1 := by
      have hge : t.val - 1 ≤ I.hi.val := ((TimeInterval.mem_toFinset_iff I).mp hI_mem).2
      by_contra hne_hi
      have hgt : t.val ≤ I.hi.val := by omega
      have ht_in : t ∈ I.toFinset := by
        rw [TimeInterval.mem_toFinset_iff]
        have hlo : I.lo.val ≤ t.val - 1 := ((TimeInterval.mem_toFinset_iff I).mp hI_mem).1
        exact ⟨show I.lo.val ≤ t.val by omega, show t.val ≤ I.hi.val by omega⟩
      have hbf := (isIdleInterval_iff.mp hI_idle).1 t ht_in
      rw [hbt] at hbf
      exact absurd hbf (by decide)
    have hI_int : I ∈ internalIdleIntervals b :=
      mem_internalIdleIntervals_iff.mpr ⟨hI_idle, hI_lo_pos, by omega⟩
    have hq_lt : q < (I.len : ℝ) := by
      by_contra hle
      push Not at hle
      have hprev_false := ht_eng.2 hpos
      have hprev_on : optPowerState q b ⟨t.val - 1, by omega⟩ = true :=
        (optPowerState_eq_true_iff q b _).mpr (Or.inr ⟨I, hI_int, hI_mem, hle⟩)
      rw [hprev_false] at hprev_on
      exact absurd hprev_on (by decide)
    exact ⟨I, Finset.mem_filter.mpr ⟨hI_int, hq_lt⟩, by omega⟩
  refine Finset.card_bij (fun t ht ↦ Classical.choose (hex_idle t ht)) ?_ ?_ ?_
  · intro t ht
    exact (Classical.choose_spec (hex_idle t ht)).1
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 := (Classical.choose_spec (hex_idle t₁ ht₁)).2
    have h2 := (Classical.choose_spec (hex_idle t₂ ht₂)).2
    rw [heq] at h1
    exact Fin.ext (by omega)
  · intro I hI
    have hI_filt := Finset.mem_filter.mp hI
    have hI' := mem_internalIdleIntervals_iff.mp hI_filt.1
    have hlt_d : I.hi.val + 1 ≤ d := hI'.2.2
    let t : Fin (d + 1) := ⟨I.hi.val + 1, by omega⟩
    have hbt : b t = true := (isIdleInterval_iff.mp hI'.1).2.2 hlt_d
    have hprev_off : optPowerState q b I.hi = false := by
      rw [Bool.eq_false_iff]
      intro hon
      rcases (optPowerState_eq_true_iff q b I.hi).mp hon with hhi_b | ⟨J, hJ, hmemJ, hlenJ⟩
      · have hbf := (isIdleInterval_iff.mp hI'.1).1 I.hi I.hi_mem_toFinset
        rw [hhi_b] at hbf
        exact absurd hbf (by decide)
      · have hJ' := mem_internalIdleIntervals_iff.mp hJ
        have hJE : J = I := by
          by_contra hneJ
          exact Finset.disjoint_left.mp (IsIdleInterval.disjoint_of_ne hJ'.1 hI'.1 hneJ)
            hmemJ I.hi_mem_toFinset
        subst hJE
        linarith [hI_filt.2]
    have ht_eng : IsEngagement (optPowerState q b) t := by
      refine ⟨(powerCompatible_iff.mp (optPowerState_compatible q b)) t hbt, fun _ ↦ ?_⟩
      have heq_prev : (⟨t.val - 1, by omega⟩ : Fin (d + 1)) = I.hi := Fin.ext (by simp [t])
      rw [heq_prev]
      exact hprev_off
    have ht_ne : t ≠ t0 := by
      intro hteq
      have hprev_busy := (isIdleInterval_iff.mp hI'.1).2.1 hI'.2.1
      have hle : t0.val ≤ I.lo.val - 1 := ht0_le ⟨I.lo.val - 1, by omega⟩ hprev_busy
      have hlo_le : I.lo.val ≤ I.hi.val := I.lo_le_hi
      have ht_val : t.val = I.hi.val + 1 := rfl
      rw [hteq] at ht_val
      omega
    have ht_mem : t ∈ engSet.erase t0 :=
      Finset.mem_erase.mpr ⟨ht_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_eng⟩⟩
    refine ⟨t, ht_mem, ?_⟩
    have hspec := Classical.choose_spec (hex_idle t ht_mem)
    set J := Classical.choose (hex_idle t ht_mem)
    have hJ' := mem_internalIdleIntervals_iff.mp (Finset.mem_filter.mp hspec.1).1
    have hhi_eq : J.hi = I.hi := Fin.ext (by have := hspec.2; simp only [t] at this; omega)
    by_contra hne_JI
    exact Finset.disjoint_left.mp (IsIdleInterval.disjoint_of_ne hJ'.1 hI'.1 hne_JI)
      J.hi_mem_toFinset (hhi_eq ▸ I.hi_mem_toFinset)

/-- Exact busy/idle energy decomposition for any non-idle processor (`main.tex:196–204`):
`procCost q b = busySlots b + q + ∑ I ∈ internalIdleIntervals b, min I.len q`. -/
theorem procCost_eq_busy_add_idle {d : ℕ} (q : ℝ) {b : Fin (d + 1) → Bool}
    (hne : ∃ t, b t = true) :
    procCost q b =
      (busySlots b : ℝ) + q + ∑ I ∈ internalIdleIntervals b, min (I.len : ℝ) q := by
  classical
  rw [procCost_eq_powerCost, powerCost_eq, onSlots_optPowerState,
    turnOnCount_optPowerState q hne]
  have hsplit : ∑ I ∈ internalIdleIntervals b, min (I.len : ℝ) q =
      (∑ I ∈ (internalIdleIntervals b).filter (fun I ↦ (I.len : ℝ) ≤ q), (I.len : ℝ)) +
      (∑ I ∈ (internalIdleIntervals b).filter (fun I ↦ ¬ (I.len : ℝ) ≤ q), q) := by
    rw [← Finset.sum_filter_add_sum_filter_not (internalIdleIntervals b) (fun I ↦ (I.len : ℝ) ≤ q)]
    congr 1
    · refine Finset.sum_congr rfl fun I hI ↦ min_eq_left (Finset.mem_filter.mp hI).2
    · refine Finset.sum_congr rfl fun I hI ↦ min_eq_right (le_of_not_ge (Finset.mem_filter.mp hI).2)
  have hfilt : (internalIdleIntervals b).filter (fun I ↦ ¬ (I.len : ℝ) ≤ q) =
      (internalIdleIntervals b).filter (fun I ↦ q < (I.len : ℝ)) := by
    ext I
    simp [not_le]
  rw [hsplit, hfilt, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

/-- `optPowerState q b` achieves the minimum energy cost among all compatible power states
(`main.tex:196–199`). -/
theorem procCost_le_powerCost {d : ℕ} {q : ℝ} (hq : 0 ≤ q) {b on : Fin (d + 1) → Bool}
    (hcompat : PowerCompatible b on) :
    procCost q b ≤ powerCost q on := by
  classical
  have hcomp := powerCompatible_iff.mp hcompat
  by_cases hne : ∃ t, b t = true
  · rw [procCost_eq_busy_add_idle q hne, powerCost_eq]
    let fullOnIdles := (internalIdleIntervals b).filter fun I ↦ ∀ s ∈ I.toFinset, on s = true
    let hasOffIdles := (internalIdleIntervals b).filter fun I ↦ ∃ s ∈ I.toFinset, on s = false
    have hon_le : busySlots b + ∑ I ∈ fullOnIdles, I.len ≤ onSlots on := by
      have hsub : (Finset.univ.filter fun t ↦ b t = true) ∪
          fullOnIdles.biUnion TimeInterval.toFinset ⊆
          Finset.univ.filter fun t ↦ on t = true := by
        intro t ht
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion] at ht ⊢
        rcases ht with hbt | ⟨I, hI, htI⟩
        · exact hcomp t hbt
        · exact (Finset.mem_filter.mp hI).2 t htI
      have hdisj : Disjoint (Finset.univ.filter fun t ↦ b t = true)
          (fullOnIdles.biUnion TimeInterval.toFinset) := by
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁
        simp only [Finset.mem_biUnion] at ht₂
        obtain ⟨I, hI, htI⟩ := ht₂
        have hI' := mem_internalIdleIntervals_iff.mp (Finset.mem_filter.mp hI).1
        have hbf := (isIdleInterval_iff.mp hI'.1).1 t htI
        rw [ht₁] at hbf
        exact absurd hbf (by decide)
      have hpair : Set.PairwiseDisjoint (fullOnIdles : Set (TimeInterval d))
          TimeInterval.toFinset := by
        intro I₁ hI₁ I₂ hI₂ hne_I
        have h1 := mem_internalIdleIntervals_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hI₁)).1
        have h2 := mem_internalIdleIntervals_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hI₂)).1
        exact IsIdleInterval.disjoint_of_ne h1.1 h2.1 hne_I
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpair] at hcard
      rw [onSlots_eq_busySlots, busySlots_eq_card, busySlots_eq_card]
      simpa only [TimeInterval.card_toFinset] using hcard
    have hturn_le : 1 + hasOffIdles.card ≤ turnOnCount on := by
      let onSet : Finset (Fin (d + 1)) := Finset.univ.filter fun t ↦ on t = true
      have hon_ne : onSet.Nonempty := by
        obtain ⟨t, ht⟩ := hne
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hcomp t ht⟩⟩
      let t0 := onSet.min' hon_ne
      have ht0_on : on t0 = true := (Finset.mem_filter.mp (Finset.min'_mem onSet hon_ne)).2
      have ht0_le : ∀ t, on t = true → t0 ≤ t := fun t ht ↦
        Finset.min'_le onSet t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
      have ht0_eng : IsEngagement on t0 := by
        refine ⟨ht0_on, fun hpos ↦ ?_⟩
        cases h : on ⟨t0.val - 1, by omega⟩ with
        | false => rfl
        | true =>
          have hle : t0.val ≤ t0.val - 1 := ht0_le _ h
          omega
      let engSet : Finset (Fin (d + 1)) := Finset.univ.filter fun t ↦ IsEngagement on t
      have ht0_mem : t0 ∈ engSet := Finset.mem_filter.mpr ⟨Finset.mem_univ t0, ht0_eng⟩
      have hcard_split : engSet.card = 1 + (engSet.erase t0).card := by
        have := Finset.card_erase_add_one ht0_mem
        omega
      rw [turnOnCount_eq_card]
      change 1 + hasOffIdles.card ≤ engSet.card
      rw [hcard_split]
      have hhas : ∀ I ∈ hasOffIdles,
          ∃ t ∈ engSet.erase t0, I.lo.val < t.val ∧ t.val ≤ I.hi.val + 1 := by
        intro I hI
        have hI_filt := Finset.mem_filter.mp hI
        have hIint := mem_internalIdleIntervals_iff.mp hI_filt.1
        obtain ⟨s0, hs0I, hs0off⟩ := hI_filt.2
        let offInI := I.toFinset.filter fun s ↦ on s = false
        have hoff_ne : offInI.Nonempty := ⟨s0, Finset.mem_filter.mpr ⟨hs0I, hs0off⟩⟩
        let smax := offInI.max' hoff_ne
        have hsmax_mem := Finset.mem_filter.mp (Finset.max'_mem offInI hoff_ne)
        have hsmax_le : smax.val ≤ I.hi.val :=
          ((TimeInterval.mem_toFinset_iff I).mp hsmax_mem.1).2
        have hlo_le_smax : I.lo.val ≤ smax.val :=
          ((TimeInterval.mem_toFinset_iff I).mp hsmax_mem.1).1
        have hsucc_lt : smax.val + 1 < d + 1 := by omega
        let t : Fin (d + 1) := ⟨smax.val + 1, hsucc_lt⟩
        have ht_on : on t = true := by
          by_cases heq : smax = I.hi
          · have hhi_next : b ⟨I.hi.val + 1, by omega⟩ = true :=
              (isIdleInterval_iff.mp hIint.1).2.2 hIint.2.2
            have hteq : t = ⟨I.hi.val + 1, by omega⟩ := Fin.ext (by simp [t, heq])
            rw [hteq]
            exact hcomp _ hhi_next
          · have hlt : smax.val < I.hi.val := lt_of_le_of_ne hsmax_le (fun h ↦ heq (Fin.ext h))
            have ht_in : t ∈ I.toFinset := by
              rw [TimeInterval.mem_toFinset_iff]
              exact ⟨show I.lo.val ≤ smax.val + 1 by omega, show smax.val + 1 ≤ I.hi.val by omega⟩
            cases h : on t with
            | true => rfl
            | false =>
              have hle_max : t.val ≤ smax.val :=
                Finset.le_max' offInI t (Finset.mem_filter.mpr ⟨ht_in, h⟩)
              simp only [t] at hle_max
              omega
        have ht_eng : IsEngagement on t := by
          refine ⟨ht_on, fun _ ↦ ?_⟩
          have hprev_eq : (⟨t.val - 1, by omega⟩ : Fin (d + 1)) = smax := Fin.ext (by simp [t])
          rw [hprev_eq]
          exact hsmax_mem.2
        have ht_ne : t ≠ t0 := by
          intro hteq
          have hprev_busy := (isIdleInterval_iff.mp hIint.1).2.1 hIint.2.1
          have hle : t0.val ≤ I.lo.val - 1 := ht0_le _ (hcomp _ hprev_busy)
          have ht_val : t.val = smax.val + 1 := rfl
          rw [hteq] at ht_val
          omega
        exact ⟨t, Finset.mem_erase.mpr ⟨ht_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_eng⟩⟩,
          by simp [t]; omega, by simp [t]; omega⟩
      have hcard_le : hasOffIdles.card ≤ (engSet.erase t0).card := by
        refine Finset.card_le_card_of_injOn
          (fun I ↦ if h : I ∈ hasOffIdles then Classical.choose (hhas I h) else t0) ?_ ?_
        · intro I hI
          simp only [Finset.mem_coe] at hI ⊢
          simp only [dite_eq_left, hI]
          exact (Classical.choose_spec (hhas I hI)).1
        · intro I₁ hI₁ I₂ hI₂ heq
          simp only [Finset.mem_coe] at hI₁ hI₂
          simp only [dite_eq_left, hI₁, hI₂] at heq
          have hs1 := Classical.choose_spec (hhas I₁ hI₁)
          have hs2 := Classical.choose_spec (hhas I₂ hI₂)
          by_contra hne_I
          have hI1' := mem_internalIdleIntervals_iff.mp (Finset.mem_filter.mp hI₁).1
          have hI2' := mem_internalIdleIntervals_iff.mp (Finset.mem_filter.mp hI₂).1
          have hdisj := TimeInterval.disjoint_toFinset_iff.mp
            (IsIdleInterval.disjoint_of_ne hI1'.1 hI2'.1 hne_I)
          rw [heq] at hs1
          rcases hdisj with hlt | hlt
          · have : I₁.hi.val < I₂.lo.val := hlt
            omega
          · have : I₂.hi.val < I₁.lo.val := hlt
            omega
      omega
    have hsum_le : ∑ I ∈ internalIdleIntervals b, min (I.len : ℝ) q ≤
        (∑ I ∈ fullOnIdles, (I.len : ℝ)) + q * (hasOffIdles.card : ℝ) := by
      have hsplit : ∑ I ∈ internalIdleIntervals b, min (I.len : ℝ) q =
          (∑ I ∈ fullOnIdles, min (I.len : ℝ) q) + (∑ I ∈ hasOffIdles, min (I.len : ℝ) q) := by
        have hcomp_f : hasOffIdles = (internalIdleIntervals b).filter
            fun I ↦ ¬ ∀ s ∈ I.toFinset, on s = true := by
          ext I
          simp only [hasOffIdles, Finset.mem_filter, not_forall, Bool.not_eq_true, exists_prop]
        rw [hcomp_f]
        exact (Finset.sum_filter_add_sum_filter_not (internalIdleIntervals b)
          (fun I ↦ ∀ s ∈ I.toFinset, on s = true) _).symm
      rw [hsplit]
      have h1 : ∑ I ∈ fullOnIdles, min (I.len : ℝ) q ≤ ∑ I ∈ fullOnIdles, (I.len : ℝ) :=
        Finset.sum_le_sum fun I _ ↦ min_le_left _ _
      have h2 : ∑ I ∈ hasOffIdles, min (I.len : ℝ) q ≤ q * (hasOffIdles.card : ℝ) := by
        calc ∑ I ∈ hasOffIdles, min (I.len : ℝ) q
            ≤ ∑ _I ∈ hasOffIdles, q := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
          _ = q * (hasOffIdles.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      linarith
    have hon_le_r : (busySlots b : ℝ) + ∑ I ∈ fullOnIdles, (I.len : ℝ) ≤ (onSlots on : ℝ) := by
      have h : ((busySlots b + ∑ I ∈ fullOnIdles, I.len : ℕ) : ℝ) ≤ (onSlots on : ℝ) := by
        exact_mod_cast hon_le
      push_cast at h
      exact h
    have hturn_le_r : q + q * (hasOffIdles.card : ℝ) ≤ q * (turnOnCount on : ℝ) := by
      have h : (1 + (hasOffIdles.card : ℝ)) ≤ (turnOnCount on : ℝ) := by
        exact_mod_cast hturn_le
      nlinarith
    linarith
  · push Not at hne
    have hall : ∀ t, b t = false := fun t ↦ Bool.eq_false_iff.mpr (hne t)
    rw [procCost_eq_zero_of_all_false q hall]
    exact powerCost_nonneg hq on

/-- Monotonicity of `procCost`: removing busy slots never increases energy cost (`main.tex:709`).
-/
theorem procCost_mono {d : ℕ} {q : ℝ} (hq : 0 ≤ q) {b₁ b₂ : Fin (d + 1) → Bool}
    (hle : ∀ t, b₁ t = true → b₂ t = true) :
    procCost q b₁ ≤ procCost q b₂ := by
  rw [procCost_eq_powerCost q b₂]
  exact procCost_le_powerCost hq
    (powerCompatible_iff.mpr fun t ht ↦
      (powerCompatible_iff.mp (optPowerState_compatible q b₂)) t (hle t ht))

/-! ### Pairwise Boolean Sorting and the Stair Property -/

private theorem onSlots_or_add_and {d : ℕ} (a b : Fin (d + 1) → Bool) :
    onSlots (fun t ↦ a t || b t) + onSlots (fun t ↦ a t && b t) = onSlots a + onSlots b := by
  simp only [onSlots_eq_busySlots, busySlots_eq_card, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  cases a t <;> cases b t <;> rfl

private theorem turnOnCount_or_add_and_le {d : ℕ} (a b : Fin (d + 1) → Bool) :
    turnOnCount (fun t ↦ a t || b t) + turnOnCount (fun t ↦ a t && b t) ≤
      turnOnCount a + turnOnCount b := by
  simp only [turnOnCount_eq_card, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  by_cases hpos : 0 < t.val
  · have heng : ∀ f : Fin (d + 1) → Bool,
        IsEngagement f t ↔ f t = true ∧ f ⟨t.val - 1, by omega⟩ = false := fun f ↦
      ⟨fun h ↦ ⟨h.1, h.2 hpos⟩, fun h ↦ ⟨h.1, fun _ ↦ h.2⟩⟩
    simp only [heng]
    cases a t <;> cases a ⟨t.val - 1, by omega⟩ <;>
      cases b t <;> cases b ⟨t.val - 1, by omega⟩ <;> simp
  · have heng : ∀ f : Fin (d + 1) → Bool, IsEngagement f t ↔ f t = true := fun f ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hp ↦ by omega⟩⟩
    simp only [heng]
    cases a t <;> cases b t <;> simp

private theorem powerCost_or_add_and_le {d : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (a b : Fin (d + 1) → Bool) :
    powerCost q (fun t ↦ a t || b t) + powerCost q (fun t ↦ a t && b t) ≤
      powerCost q a + powerCost q b := by
  simp only [powerCost_eq]
  have h1 : (onSlots (fun t ↦ a t || b t) : ℝ) + (onSlots (fun t ↦ a t && b t) : ℝ) =
      (onSlots a : ℝ) + (onSlots b : ℝ) := by
    exact_mod_cast onSlots_or_add_and a b
  have h2 : (turnOnCount (fun t ↦ a t || b t) : ℝ) + (turnOnCount (fun t ↦ a t && b t) : ℝ) ≤
      (turnOnCount a : ℝ) + (turnOnCount b : ℝ) := by
    exact_mod_cast turnOnCount_or_add_and_le a b
  nlinarith

/-- Sorting a multi-processor boolean pattern downward onto the lowest-numbered processors at
each time slot (`main.tex:216–219`). -/
def stairSort {m d : ℕ} (b : Fin m → Fin (d + 1) → Bool) : Fin m → Fin (d + 1) → Bool :=
  fun k t ↦ decide (k.val < busyCount b t)

/-- Pointwise evaluation of `stairSort`. -/
theorem stairSort_apply {m d : ℕ} (b : Fin m → Fin (d + 1) → Bool) (k : Fin m)
    (t : Fin (d + 1)) :
    stairSort b k t = decide (k.val < busyCount b t) := by
  rfl

/-- `stairSort b` satisfies `HasStairProperty`. -/
theorem hasStairProperty_stairSort {m d : ℕ} (b : Fin m → Fin (d + 1) → Bool) :
    HasStairProperty (stairSort b) := by
  rw [hasStairProperty_iff]
  intro t k₁ k₂ hle hk₂
  simp only [stairSort, decide_eq_true_eq] at hk₂ ⊢
  exact lt_of_le_of_lt hle hk₂

/-- `stairSort b` preserves `busyCount` at every time slot `t`. -/
theorem busyCount_stairSort {m d : ℕ} (b : Fin m → Fin (d + 1) → Bool) (t : Fin (d + 1)) :
    busyCount (stairSort b) t = busyCount b t := by
  rw [busyCount_eq_card]
  simp only [stairSort, decide_eq_true_eq]
  have hle : busyCount b t ≤ m := busyCount_le b t
  have hbij : (Finset.univ.filter fun k : Fin m ↦ k.val < busyCount b t).card =
      (Finset.range (busyCount b t)).card := by
    refine Finset.card_bij (fun k _ ↦ k.val) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    · intro k₁ _ k₂ _ heq
      exact Fin.ext heq
    · intro n hn
      have hn' := Finset.mem_range.mp hn
      refine ⟨⟨n, lt_of_lt_of_le hn' hle⟩, ?_, rfl⟩
      simp [hn']
  rw [hbij, Finset.card_range]

private theorem stairSort_eq_self_of_hasStairProperty {m d : ℕ}
    {b : Fin m → Fin (d + 1) → Bool} (hb : HasStairProperty b) :
    stairSort b = b := by
  ext k t
  simp only [stairSort]
  cases h : b k t with
  | true =>
    simp only [decide_eq_true_eq]
    exact (hb.busy_iff_lt_busyCount k t).mp h
  | false =>
    simp only [decide_eq_false_iff_not]
    intro hlt
    have := (hb.busy_iff_lt_busyCount k t).mpr hlt
    rw [h] at this
    exact absurd this (by decide)

private def procWeight {m d : ℕ} (on : Fin m → Fin (d + 1) → Bool) : ℕ :=
  ∑ k : Fin m, k.val * busySlots (on k)

private theorem totalPowerCost_stairSort_le_aux {m d : ℕ} {q : ℝ} (hq : 0 ≤ q) :
    ∀ w : ℕ, ∀ on : Fin m → Fin (d + 1) → Bool, procWeight on = w →
      totalPowerCost q (stairSort on) ≤ totalPowerCost q on := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro on hw
    by_cases hst : HasStairProperty on
    · rw [stairSort_eq_self_of_hasStairProperty hst]
    · rw [hasStairProperty_iff] at hst
      push Not at hst
      obtain ⟨t0, k₁, k₂, hle, hk₂_true, hk₁_not⟩ := hst
      have hk₁_false : on k₁ t0 = false := Bool.eq_false_iff.mpr hk₁_not
      have hne : k₁ ≠ k₂ := by
        intro heq
        subst heq
        rw [hk₁_false] at hk₂_true
        exact absurd hk₂_true (by decide)
      have hlt : k₁.val < k₂.val := lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h))
      let on' : Fin m → Fin (d + 1) → Bool := fun k t ↦
        if k = k₁ then on k₁ t || on k₂ t
        else if k = k₂ then on k₁ t && on k₂ t
        else on k t
      have hbusy_eq : ∀ t, busyCount on' t = busyCount on t := by
        intro t
        simp only [busyCount_eq_card, Finset.card_filter]
        have hsum_pair :
            (if on' k₁ t = true then 1 else 0) + (if on' k₂ t = true then 1 else 0) =
            (if on k₁ t = true then 1 else 0) + (if on k₂ t = true then 1 else 0) := by
          simp only [on', ↓reduceIte, hne.symm]
          cases on k₁ t <;> cases on k₂ t <;> rfl
        have hrest : ∀ k : Fin m, k ≠ k₁ → k ≠ k₂ →
            (if on' k t = true then 1 else 0) = (if on k t = true then 1 else 0) := by
          intro k h1 h2
          simp [on', h1, h2]
        have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
          (fun k ↦ if on' k t = true then 1 else 0) (Finset.mem_univ k₁)
        have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin m)).erase k₁)
          (fun k ↦ if on' k t = true then 1 else 0)
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩)
        have h3 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
          (fun k ↦ if on k t = true then 1 else 0) (Finset.mem_univ k₁)
        have h4 := Finset.add_sum_erase ((Finset.univ : Finset (Fin m)).erase k₁)
          (fun k ↦ if on k t = true then 1 else 0)
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩)
        have heq_rem :
            ∑ x ∈ (Finset.univ.erase k₁).erase k₂, (if on' x t = true then 1 else 0) =
            ∑ x ∈ (Finset.univ.erase k₁).erase k₂, (if on x t = true then 1 else 0) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk2 := Finset.mem_erase.mp hk
            have hk1 := Finset.mem_erase.mp hk2.2
            exact hrest k hk1.1 hk2.1
        omega
      have hstair_eq : stairSort on' = stairSort on := by
        ext k t
        simp [stairSort, hbusy_eq t]
      have hcost_le : totalPowerCost q on' ≤ totalPowerCost q on := by
        simp only [totalPowerCost_eq_sum]
        have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
          (fun k ↦ powerCost q (on' k)) (Finset.mem_univ k₁)
        have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin m)).erase k₁)
          (fun k ↦ powerCost q (on' k))
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩)
        have h3 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
          (fun k ↦ powerCost q (on k)) (Finset.mem_univ k₁)
        have h4 := Finset.add_sum_erase ((Finset.univ : Finset (Fin m)).erase k₁)
          (fun k ↦ powerCost q (on k))
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩)
        have heq_rem :
            ∑ x ∈ (Finset.univ.erase k₁).erase k₂, powerCost q (on' x) =
            ∑ x ∈ (Finset.univ.erase k₁).erase k₂, powerCost q (on x) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk2 := Finset.mem_erase.mp hk
            have hk1 := Finset.mem_erase.mp hk2.2
            have hfun : on' k = on k := by ext t; simp [on', hk1.1, hk2.1]
            rw [hfun]
        have hpair : powerCost q (on' k₁) + powerCost q (on' k₂) ≤
            powerCost q (on k₁) + powerCost q (on k₂) := by
          have hk1_eq : on' k₁ = fun t ↦ on k₁ t || on k₂ t := by ext t; simp [on']
          have hk2_eq : on' k₂ = fun t ↦ on k₁ t && on k₂ t := by ext t; simp [on', hne.symm]
          rw [hk1_eq, hk2_eq]
          exact powerCost_or_add_and_le hq (on k₁) (on k₂)
        linarith
      have hweight_lt : procWeight on' < procWeight on := by
        simp only [procWeight]
        have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
          (fun k ↦ k.val * busySlots (on' k)) (Finset.mem_univ k₁)
        have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin m)).erase k₁)
          (fun k ↦ k.val * busySlots (on' k))
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩)
        have h3 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
          (fun k ↦ k.val * busySlots (on k)) (Finset.mem_univ k₁)
        have h4 := Finset.add_sum_erase ((Finset.univ : Finset (Fin m)).erase k₁)
          (fun k ↦ k.val * busySlots (on k))
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩)
        have heq_rem :
            ∑ x ∈ (Finset.univ.erase k₁).erase k₂, x.val * busySlots (on' x) =
            ∑ x ∈ (Finset.univ.erase k₁).erase k₂, x.val * busySlots (on x) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk2 := Finset.mem_erase.mp hk
            have hk1 := Finset.mem_erase.mp hk2.2
            have hfun : on' k = on k := by ext t; simp [on', hk1.1, hk2.1]
            rw [hfun]
        have hsum_bs : busySlots (on' k₁) + busySlots (on' k₂) =
            busySlots (on k₁) + busySlots (on k₂) := by
          have hk1_eq : on' k₁ = fun t ↦ on k₁ t || on k₂ t := by ext t; simp [on']
          have hk2_eq : on' k₂ = fun t ↦ on k₁ t && on k₂ t := by ext t; simp [on', hne.symm]
          rw [hk1_eq, hk2_eq]
          simpa only [onSlots_eq_busySlots] using onSlots_or_add_and (on k₁) (on k₂)
        have hgt_bs : busySlots (on k₁) < busySlots (on' k₁) := by
          have hk1_eq : on' k₁ = fun t ↦ on k₁ t || on k₂ t := by ext t; simp [on']
          rw [hk1_eq, busySlots_eq_card, busySlots_eq_card]
          refine Finset.card_lt_card ⟨?_, ?_⟩
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            simp [ht]
          · intro hsub
            have ht0_mem : t0 ∈ Finset.univ.filter fun t ↦ (on k₁ t || on k₂ t) = true := by
              simp [hk₂_true]
            have := hsub ht0_mem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk₁_false] at this
            exact absurd this (by decide)
        have hmul : k₁.val * busySlots (on' k₁) + k₂.val * busySlots (on' k₂) <
            k₁.val * busySlots (on k₁) + k₂.val * busySlots (on k₂) := by
          have hdiff : busySlots (on' k₂) + (busySlots (on' k₁) - busySlots (on k₁)) =
              busySlots (on k₂) := by omega
          have hpos : 0 < busySlots (on' k₁) - busySlots (on k₁) := by omega
          nlinarith
        omega
      rw [← hstair_eq]
      exact le_trans (ih (procWeight on') (hw ▸ hweight_lt) on' rfl) hcost_le

/-- Enforcing the stair property on any power-state assignment never increases total power cost.
-/
theorem totalPowerCost_stairSort_le {m d : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (on : Fin m → Fin (d + 1) → Bool) :
    totalPowerCost q (stairSort on) ≤ totalPowerCost q on :=
  totalPowerCost_stairSort_le_aux hq (procWeight on) on rfl

/-- Enforcing the stair property on any busy pattern never increases its optimal energy cost
(`main.tex:710–711`). -/
theorem totalCost_stairSort_le {m d : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (b : Fin m → Fin (d + 1) → Bool) :
    totalCost q (stairSort b) ≤ totalCost q b := by
  let on : Fin m → Fin (d + 1) → Bool := fun k ↦ optPowerState q (b k)
  have hbc_le : ∀ t, busyCount b t ≤ busyCount on t := fun t ↦ by
    rw [busyCount_eq_card, busyCount_eq_card]
    exact Finset.card_le_card fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact (powerCompatible_iff.mp (optPowerState_compatible q (b k))) t hk
  have hcompat : ∀ k, PowerCompatible (stairSort b k) (stairSort on k) := by
    intro k
    rw [powerCompatible_iff]
    intro t ht
    simp only [stairSort, decide_eq_true_eq] at ht ⊢
    exact lt_of_lt_of_le ht (hbc_le t)
  calc totalCost q (stairSort b)
      = ∑ k : Fin m, procCost q (stairSort b k) := totalCost_eq_sum q _
    _ ≤ ∑ k : Fin m, powerCost q (stairSort on k) :=
        Finset.sum_le_sum fun k _ ↦ procCost_le_powerCost hq (hcompat k)
    _ = totalPowerCost q (stairSort on) := (totalPowerCost_eq_sum q _).symm
    _ ≤ totalPowerCost q on := totalPowerCost_stairSort_le hq on
    _ = totalCost q b := by
        rw [totalPowerCost_eq_sum, totalCost_eq_sum]
        exact Finset.sum_congr rfl fun k _ ↦ (procCost_eq_powerCost q (b k)).symm

/-! ### Lemma `lemma:stair_property_opt` (`main.tex:221–223, 769–780`) -/

/-- Compacts the jobs scheduled at each time slot `t` onto the lowest-numbered processors
`0, ..., busyCount S t - 1`, preserving feasibility and establishing `HasStairProperty`. -/
def Schedule.toStairSchedule {J : Type*} {I : Instance J} (S : Schedule I) : Schedule I where
  assign k t :=
    let busyProcs : Finset (Fin I.numProcs) :=
      Finset.univ.filter fun p ↦ (S.assign p t).isSome
    if h : k.val < busyProcs.card then
      S.assign (busyProcs.orderEmbOfFin rfl ⟨k.val, h⟩) t
    else
      none

/-- The busy pattern of `S.toStairSchedule` is exactly `stairSort S.busyPattern`. -/
theorem Schedule.busyPattern_toStairSchedule {J : Type*} {I : Instance J} (S : Schedule I) :
    S.toStairSchedule.busyPattern = stairSort S.busyPattern := by
  ext k t
  rw [Schedule.busyPattern_eq_isSome, stairSort_apply, busyCount_eq_card]
  simp only [Schedule.toStairSchedule, Schedule.busyPattern_eq_isSome]
  split_ifs with h
  · have hmem := Finset.orderEmbOfFin_mem
      (Finset.univ.filter fun p : Fin I.numProcs ↦ (S.assign p t).isSome = true) rfl ⟨k.val, h⟩
    have hsome : (S.assign ((Finset.univ.filter fun p ↦ (S.assign p t).isSome = true).orderEmbOfFin
        rfl ⟨k.val, h⟩) t).isSome = true := (Finset.mem_filter.mp hmem).2
    simp [hsome, h]
  · simp [h]

/-- `S.toStairSchedule` satisfies the stair property (`def:stair_property`). -/
theorem Schedule.hasStairProperty_toStairSchedule {J : Type*} {I : Instance J} (S : Schedule I) :
    HasStairProperty S.toStairSchedule.busyPattern := by
  rw [S.busyPattern_toStairSchedule]
  exact hasStairProperty_stairSort S.busyPattern

/-- `S.toStairSchedule` schedules the exact same set of jobs at each time slot `t`. -/
theorem Schedule.runsAt_toStairSchedule_iff {J : Type*} {I : Instance J} (S : Schedule I)
    (j : J) (t : Fin (I.horizon + 1)) :
    S.toStairSchedule.runsAt j t ↔ S.runsAt j t := by
  let busyProcs : Finset (Fin I.numProcs) :=
    Finset.univ.filter fun p ↦ (S.assign p t).isSome
  constructor
  · rintro ⟨k, hk⟩
    simp only [Schedule.toStairSchedule] at hk
    split_ifs at hk with h
    · exact ⟨busyProcs.orderEmbOfFin rfl ⟨k.val, h⟩, hk⟩
  · rintro ⟨p, hp⟩
    have hp_mem : p ∈ busyProcs := by
      simp [busyProcs, hp]
    obtain ⟨idx, hidx⟩ : ∃ idx : Fin busyProcs.card,
        busyProcs.orderEmbOfFin rfl idx = p := by
      have hrange : p ∈ Set.range (busyProcs.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hp_mem
      exact hrange
    have hcard_le : busyProcs.card ≤ I.numProcs := by
      simpa [busyProcs] using
        (Finset.card_filter_le (Finset.univ : Finset (Fin I.numProcs))
          fun p ↦ (S.assign p t).isSome)
    let k : Fin I.numProcs := ⟨idx.val, lt_of_lt_of_le idx.isLt hcard_le⟩
    refine ⟨k, ?_⟩
    change (if h : idx.val < busyProcs.card then
        S.assign (busyProcs.orderEmbOfFin rfl ⟨idx.val, h⟩) t else none) = some j
    rw [dite_eq_left idx.isLt]
    exact hidx.symm ▸ hp

/-- `S.toStairSchedule` preserves feasibility. -/
theorem Schedule.IsFeasible.toStairSchedule {J : Type*} {I : Instance J} {S : Schedule I}
    (hS : S.IsFeasible) : S.toStairSchedule.IsFeasible := by
  refine ⟨?_, ?_, ?_⟩
  · intro k t j hk
    simp only [Schedule.toStairSchedule] at hk
    split_ifs at hk with h
    · exact hS.in_exec _ t j hk
  · intro t k₁ k₂ j h1 h2
    simp only [Schedule.toStairSchedule] at h1 h2
    split_ifs at h1 with hk1
    split_ifs at h2 with hk2
    have heq := hS.no_parallel t _ _ j h1 h2
    have hidx := (Finset.orderEmbOfFin _ rfl).injective heq
    have hval : k₁.val = k₂.val := by simpa using congrArg Fin.val hidx
    exact Fin.ext hval
  · intro j
    classical
    have hvol : S.toStairSchedule.volJob j Finset.univ = S.volJob j Finset.univ := by
      rw [Schedule.volJob_eq_card, Schedule.volJob_eq_card]
      congr 1
      ext t
      simp [S.runsAt_toStairSchedule_iff j t]
    rw [hvol]
    exact hS.complete j

/-- `S.toStairSchedule` has energy cost at most that of `S`. -/
theorem Schedule.cost_toStairSchedule_le {J : Type*} {I : Instance J} (S : Schedule I) :
    S.toStairSchedule.cost ≤ S.cost := by
  rw [Schedule.cost_eq_totalCost, Schedule.cost_eq_totalCost, S.busyPattern_toStairSchedule]
  exact totalCost_stairSort_le I.turnOnCost_nonneg S.busyPattern

@[instance_reducible]
private noncomputable def scheduleFintype {J : Type*} [Fintype J] (I : Instance J) :
    Fintype (Schedule I) := by
  classical
  exact Fintype.ofEquiv (Fin I.numProcs → Fin (I.horizon + 1) → Option J)
    { toFun := Schedule.mk
      invFun := Schedule.assign
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl }

/-- Optimal energy cost `OPT` of a feasible scheduling instance `I`: the minimum of `S.cost`
over all feasible schedules `S` (and `0` if infeasible). -/
noncomputable def Instance.optCost {J : Type*} [Fintype J] (I : Instance J) : ℝ := by
  classical
  let feas : Finset (Schedule I) := (scheduleFintype I).elems.filter fun S ↦ S.IsFeasible
  exact if h : feas.Nonempty then (feas.image Schedule.cost).min' (h.image _) else 0

/-- Every feasible schedule has cost at least `I.optCost`. -/
theorem Instance.optCost_le_cost {J : Type*} [Fintype J] (I : Instance J)
    {S : Schedule I} (hS : S.IsFeasible) :
    I.optCost ≤ S.cost := by
  classical
  let feas : Finset (Schedule I) := (scheduleFintype I).elems.filter fun S' ↦ S'.IsFeasible
  have hSmem : S ∈ feas := Finset.mem_filter.mpr ⟨(scheduleFintype I).complete S, hS⟩
  have hne : feas.Nonempty := ⟨S, hSmem⟩
  simp only [Instance.optCost]
  rw [dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem Schedule.cost hSmem)

/-- Every feasible schedule with any compatible power state has total power cost at least
`I.optCost`. -/
theorem Instance.optCost_le_totalPowerCost {J : Type*} [Fintype J] (I : Instance J)
    {S : Schedule I} (hS : S.IsFeasible) {on : Fin I.numProcs → Fin (I.horizon + 1) → Bool}
    (hcompat : ∀ k, PowerCompatible (S.busyPattern k) (on k)) :
    I.optCost ≤ totalPowerCost I.turnOnCost on := by
  refine le_trans (I.optCost_le_cost hS) ?_
  rw [Schedule.cost_eq_totalCost, totalCost_eq_sum, totalPowerCost_eq_sum]
  exact Finset.sum_le_sum fun k _ ↦ procCost_le_powerCost I.turnOnCost_nonneg (hcompat k)

/-- **Lemma `lemma:stair_property_opt`** (`main.tex:221–223, 769–780`): for every feasible
problem instance `I`, there exists an optimal feasible schedule `S_opt` achieving `I.optCost`
that fulfills the stair property (`def:stair_property`). -/
theorem lemma_stair_property_opt {J : Type*} [Fintype J] (I : Instance J)
    (hfeas : Schedule.InstanceFeasible I) :
    ∃ S_opt : Schedule I,
      S_opt.IsFeasible ∧
      HasStairProperty S_opt.busyPattern ∧
      S_opt.cost = I.optCost ∧
      ∀ S : Schedule I, S.IsFeasible → S_opt.cost ≤ S.cost := by
  classical
  obtain ⟨S0, hS0⟩ := (Schedule.instanceFeasible_iff I).mp hfeas
  let feas : Finset (Schedule I) := (scheduleFintype I).elems.filter fun S' ↦ S'.IsFeasible
  have hne : feas.Nonempty := ⟨S0, Finset.mem_filter.mpr ⟨(scheduleFintype I).complete S0, hS0⟩⟩
  have hmin_mem : (feas.image Schedule.cost).min' (hne.image _) ∈ feas.image Schedule.cost :=
    Finset.min'_mem _ _
  obtain ⟨S1, hS1_mem, hS1_cost⟩ := Finset.mem_image.mp hmin_mem
  have hS1_feas : S1.IsFeasible := (Finset.mem_filter.mp hS1_mem).2
  have hopt_eq : I.optCost = (feas.image Schedule.cost).min' (hne.image _) := by
    simp only [Instance.optCost]
    rw [dite_eq_left hne]
  let S_opt := S1.toStairSchedule
  have hfeas_opt : S_opt.IsFeasible := hS1_feas.toStairSchedule
  have hcost_eq : S_opt.cost = I.optCost :=
    le_antisymm (le_trans S1.cost_toStairSchedule_le (by rw [hS1_cost, ← hopt_eq]))
      (I.optCost_le_cost hfeas_opt)
  refine ⟨S_opt, hfeas_opt, S1.hasStairProperty_toStairSchedule, hcost_eq, fun S hS ↦ ?_⟩
  rw [hcost_eq]
  exact I.optCost_le_cost hS

attribute [nolint defsWithUnderscore]
  stairSort Schedule.toStairSchedule Instance.optCost

end Papers.arxiv_2307_00949

end
