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

public import Papers.arxiv_2307_00949.Algorithm
public import Papers.arxiv_2307_00949.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Basic
import Papers.arxiv_2307_00949.FlowFeasibility

/-!
# Tight Sets, Critical Set Families, and Criticality

This file formalizes the first part of Section 4 of Gunther Bidlingmaier, *Greedy Minimum-Energy
Scheduling* (`arXiv:2307.00949`, `main.tex:353–423`):

- Tight sets (`IsTightSet`) and Lemma `lemma:critical` (`lemma_critical`, `main.tex:357–385`).
- Nested critical set families (`CriticalSetFamily`, `exists_critical_set_family`,
  `main.tex:387–412`).
- Criticality of time slots and intervals (`CriticalSetFamily.crit`,
  `CriticalSetFamily.critInterval`, `main.tex:416–423`).

## References

* Gunther Bidlingmaier, *Greedy Minimum-Energy Scheduling*, `arXiv:2307.00949`.
-/

public section

namespace Papers.arxiv_2307_00949

/-! ### Tight Sets and Lemma `lemma:critical` (`main.tex:357–385`) -/

/-- A subset `Q ⊆ T` is a *tight set* for engagement `t` of 1-indexed processor `k` in schedule `S`
(`main.tex:359–364`). -/
def IsTightSet {J : Type*} [Fintype J] {I : Instance J} (S : Schedule I) (k : ℕ)
    (t : Fin (I.horizon + 1)) (Q : Finset (Fin (I.horizon + 1))) : Prop :=
  t ∈ Q ∧
  I.fv Q = S.vol Q ∧
  (∀ t' ∈ Q, k - 1 ≤ busyCount S.busyPattern t') ∧
  (∀ t' ∈ Q, t ≤ t' → k ≤ busyCount S.busyPattern t')

/-- Characterization of `IsTightSet`. -/
theorem isTightSet_iff {J : Type*} [Fintype J] {I : Instance J} {S : Schedule I} {k : ℕ}
    {t : Fin (I.horizon + 1)} {Q : Finset (Fin (I.horizon + 1))} :
    IsTightSet S k t Q ↔
      t ∈ Q ∧ I.fv Q = S.vol Q ∧
      (∀ t' ∈ Q, k - 1 ≤ busyCount S.busyPattern t') ∧
      (∀ t' ∈ Q, t ≤ t' → k ≤ busyCount S.busyPattern t') := by
  exact Iff.rfl

/-- **Lemma `lemma:critical`** (`main.tex:357–385`): for every engagement `t` of processor `p`
(1-indexed processor `p.val + 1`) in `S_pltr`, there exists a tight set `Q` for engagement `t`
of processor `p.val + 1`. -/
theorem lemma_critical {J : Type*} [Fintype J] (I : Instance J)
    (hfeas : Schedule.InstanceFeasible I) (p : Fin I.numProcs) (t : Fin (I.horizon + 1))
    (heng : IsEngagement ((pltrSchedule I).busyPattern p) t) :
    ∃ Q : Finset (Fin (I.horizon + 1)), IsTightSet (pltrSchedule I) (p.val + 1) t Q := by
  have htf := theorem_feasibility I hfeas
  have hspec := pltrBounds_spec I hfeas
  have hk_le_k' : p.val + 1 ≤ busyCount (pltrSchedule I).busyPattern t :=
    (htf.2.1.busy_iff_lt_busyCount p t).mp heng.1
  have hk'_pos : 1 ≤ busyCount (pltrSchedule I).busyPattern t := by omega
  have heng_top : ∀ hpos : 0 < t.val,
      busyCount (pltrSchedule I).busyPattern ⟨t.val - 1, by omega⟩ <
        busyCount (pltrSchedule I).busyPattern t := by
    intro hpos
    have hprev_false : (pltrSchedule I).busyPattern p ⟨t.val - 1, by omega⟩ = false := heng.2 hpos
    have hnot : ¬ p.val < busyCount (pltrSchedule I).busyPattern ⟨t.val - 1, by omega⟩ := by
      intro hlt
      have htrue := (htf.2.1.busy_iff_lt_busyCount p ⟨t.val - 1, by omega⟩).mpr hlt
      rw [hprev_false] at htrue
      exact absurd htrue (by decide)
    omega
  obtain ⟨b1, htight, hb1_feas, hb1_bnd, hb1_ge_pred, hb1_ge_from, hb1_lo_t, hb1_hi_t,
    hinfeas⟩ := pltr_engagement_bounds I hfeas hk'_pos heng_top
  let k' := busyCount (pltrSchedule I).busyPattern t
  let u' : Fin (I.horizon + 1) → ℕ := Function.update b1.hi t (k' - 1)
  have hlo_le_u' : ∀ s, b1.lo s ≤ u' s := by
    intro s
    by_cases hst : s = t
    · subst hst
      simp [u', hb1_lo_t]
    · simp only [u', Function.update_of_ne hst]
      exact (hb1_bnd s).1
  have hu'_le_m : ∀ s, u' s ≤ I.numProcs := by
    intro s
    by_cases hst : s = t
    · subst hst
      simp only [u', Function.update_self]
      have h1 := (hb1_bnd s).2
      change b1.hi s = k' at hb1_hi_t
      omega
    · simp only [u', Function.update_of_ne hst]
      exact (hb1_bnd s).2
  have hfeas_cond := (lemma_feasibility I (fun s ↦ (hb1_bnd s).1) (fun s ↦ (hb1_bnd s).2)).mp
    hb1_feas
  have hnot_cond : ¬ ∀ Q, I.deficiency u' Q ≤ 0 ∧ I.excess b1.lo Q ≤ 0 := by
    intro hall
    exact hinfeas ((lemma_feasibility I hlo_le_u' hu'_le_m).mpr hall)
  push Not at hnot_cond
  obtain ⟨Q, hQ⟩ := hnot_cond
  have hdef_pos : 0 < I.deficiency u' Q := by
    by_contra hle
    have hex := hQ (not_lt.mp hle)
    have hex_le := (hfeas_cond Q).2
    omega
  rw [Instance.deficiency_eq_sub] at hdef_pos
  have hsum_lt_fv : ∑ s ∈ Q, u' s < I.fv Q := by
    have h1 : (∑ s ∈ Q, (u' s : ℤ)) < (I.fv Q : ℤ) := by omega
    rw [← Nat.cast_sum] at h1
    exact_mod_cast h1
  have hvol_le_b1 : ∀ s, busyCount (pltrSchedule I).busyPattern s ≤ b1.hi s := by
    intro s
    have h1 := htf.2.2 s
    have h2 := hspec.2.1 s
    have h3 := (htight.bounds s).2
    omega
  have hfv_le_vol : I.fv Q ≤ (pltrSchedule I).vol Q := htf.1.fv_le_vol Q
  have hvol_le_sum : (pltrSchedule I).vol Q ≤ ∑ s ∈ Q, b1.hi s := by
    rw [htf.1.vol_eq_sum_busyCount]
    exact Finset.sum_le_sum fun s _ ↦ hvol_le_b1 s
  have ht_mem : t ∈ Q := by
    by_contra ht_not
    have hsum_eq : ∑ s ∈ Q, u' s = ∑ s ∈ Q, b1.hi s := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hne : s ≠ t := fun h ↦ ht_not (h ▸ hs)
      simp [u', Function.update_of_ne hne]
    omega
  have hsum_u'_eq : ∑ s ∈ Q, u' s + 1 = ∑ s ∈ Q, b1.hi s := by
    have h1 := Finset.add_sum_erase Q u' ht_mem
    have h2 := Finset.add_sum_erase Q b1.hi ht_mem
    have herase : ∑ s ∈ Q.erase t, u' s = ∑ s ∈ Q.erase t, b1.hi s := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp [u', Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    have hu't : u' t = k' - 1 := by simp [u']
    change b1.hi t = k' at hb1_hi_t
    omega
  have hfv_eq_vol : I.fv Q = (pltrSchedule I).vol Q := by omega
  have hvol_eq_sum : ∑ s ∈ Q, busyCount (pltrSchedule I).busyPattern s = ∑ s ∈ Q, b1.hi s := by
    rw [← htf.1.vol_eq_sum_busyCount]
    omega
  have hvol_eq_pt : ∀ s ∈ Q, busyCount (pltrSchedule I).busyPattern s = b1.hi s := by
    intro s hs
    exact (Finset.sum_eq_sum_iff_of_le fun x _ ↦ hvol_le_b1 x).mp hvol_eq_sum s hs
  refine ⟨Q, ht_mem, hfv_eq_vol, ?_, ?_⟩
  · intro s hs
    rw [hvol_eq_pt s hs]
    have h1 : k' - 1 ≤ b1.hi s := hb1_ge_pred s
    omega
  · intro s hs hts
    rw [hvol_eq_pt s hs]
    have h1 : k' ≤ b1.hi s := hb1_ge_from s hts
    omega

/-! ### Nested Family of Critical Sets (`main.tex:387–412`) -/

/-- Maximum number of simultaneously busy processors across all time slots. -/
def maxBusyCount {m d : ℕ} (b : Fin m → Fin (d + 1) → Bool) : ℕ :=
  Finset.univ.sup fun t : Fin (d + 1) ↦ busyCount b t

/-- Every slot has `busyCount ≤ maxBusyCount`. -/
theorem busyCount_le_maxBusyCount {m d : ℕ} (b : Fin m → Fin (d + 1) → Bool)
    (t : Fin (d + 1)) :
    busyCount b t ≤ maxBusyCount b :=
  Finset.le_sup (f := fun s ↦ busyCount b s) (Finset.mem_univ t)

/-- `maxBusyCount` is at most the number of processors `m`. -/
theorem maxBusyCount_le {m d : ℕ} (b : Fin m → Fin (d + 1) → Bool) :
    maxBusyCount b ≤ m := by
  unfold maxBusyCount
  exact Finset.sup_le fun t _ ↦ busyCount_le b t

/-- For `1 ≤ k`, `k ≤ maxBusyCount b` iff some slot has at least `k` busy processors. -/
theorem le_maxBusyCount_iff {m d : ℕ} {b : Fin m → Fin (d + 1) → Bool} {k : ℕ} (hk : 1 ≤ k) :
    k ≤ maxBusyCount b ↔ ∃ t : Fin (d + 1), k ≤ busyCount b t := by
  constructor
  · intro hle
    by_contra hall
    push Not at hall
    have hsup : maxBusyCount b ≤ k - 1 := by
      unfold maxBusyCount
      exact Finset.sup_le fun t _ ↦ Nat.le_sub_one_of_lt (hall t)
    omega
  · rintro ⟨t, ht⟩
    exact le_trans ht (busyCount_le_maxBusyCount b t)

/-- If a stair-property pattern `b` has `1 ≤ k ≤ maxBusyCount b`, then 1-indexed processor `k`
has at least one engagement. -/
theorem exists_engagement_of_le_maxBusyCount {m d : ℕ} {b : Fin m → Fin (d + 1) → Bool}
    (hstair : HasStairProperty b) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ maxBusyCount b) :
    ∃ t : Fin (d + 1), IsEngagement (b ⟨k - 1, lt_of_lt_of_le (by omega) (maxBusyCount_le b)⟩)
      t := by
  have hlt_m : k - 1 < m := lt_of_lt_of_le (by omega) (maxBusyCount_le b)
  let p : Fin m := ⟨k - 1, hlt_m⟩
  obtain ⟨t0, ht0⟩ := (le_maxBusyCount_iff hk1).mp hkm
  let busySet : Finset (Fin (d + 1)) := Finset.univ.filter fun t ↦ b p t = true
  have hne : busySet.Nonempty := by
    refine ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ t0, ?_⟩⟩
    exact (hstair.busy_iff_lt_busyCount p t0).mpr (by dsimp only [p]; omega)
  let t := busySet.min' hne
  have ht_mem : t ∈ busySet := Finset.min'_mem busySet hne
  refine ⟨t, (Finset.mem_filter.mp ht_mem).2, fun hpos ↦ ?_⟩
  by_contra htrue
  have hprev_true : b p ⟨t.val - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false htrue
  have hprev_mem : (⟨t.val - 1, by omega⟩ : Fin (d + 1)) ∈ busySet :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev_true⟩
  have hle : t.val ≤ t.val - 1 := Finset.min'_le busySet ⟨t.val - 1, by omega⟩ hprev_mem
  omega

/-- A nested family of critical sets `C_k` (`1 ≤ k ≤ mUsed`) for `S_pltr` (`main.tex:387–402`).
By convention `set k = ∅` for `k = 0` or `k > maxBusyCount (pltrSchedule I).busyPattern`. -/
structure CriticalSetFamily {J : Type*} [Fintype J] (I : Instance J) where
  /-- Critical set `C_k` for 1-indexed processor `k`. -/
  set : ℕ → Finset (Fin (I.horizon + 1))
  /-- Critical sets outside active processors `1 ≤ k ≤ mUsed` are empty. -/
  eq_empty_of_not_active : ∀ k, ¬ (1 ≤ k ∧ k ≤ maxBusyCount (pltrSchedule I).busyPattern) →
    set k = ∅
  /-- Nesting property (`main.tex:391`): `C_{k₂} ⊆ C_{k₁}` for `1 ≤ k₁ ≤ k₂`. -/
  antitone : ∀ k₁ k₂, 1 ≤ k₁ → k₁ ≤ k₂ → set k₂ ⊆ set k₁
  /-- Every engagement of processor `p` belongs to `C_{p.val + 1}` (`main.tex:393`). -/
  engagements_mem : ∀ (p : Fin I.numProcs) (t : Fin (I.horizon + 1)),
    IsEngagement ((pltrSchedule I).busyPattern p) t → t ∈ set (p.val + 1)
  /-- Tight forced volume on every critical set (`main.tex:395`). -/
  fv_eq_vol : ∀ k, I.fv (set k) = (pltrSchedule I).vol (set k)
  /-- Minimum slot volume in `C_k` is `k - 1` (`main.tex:397`). -/
  vol_ge : ∀ k, ∀ t ∈ set k, k - 1 ≤ busyCount (pltrSchedule I).busyPattern t
  /-- Density maximality among admissible sets (`main.tex:399`). -/
  density_max : ∀ k, 1 ≤ k → k ≤ maxBusyCount (pltrSchedule I).busyPattern →
    ∀ Q : Finset (Fin (I.horizon + 1)),
      set (k + 1) ⊆ Q →
      (∀ (p : Fin I.numProcs) (t : Fin (I.horizon + 1)),
        p.val + 1 = k → IsEngagement ((pltrSchedule I).busyPattern p) t → t ∈ Q) →
      I.fv Q = (pltrSchedule I).vol Q →
      (∀ t ∈ Q, k - 1 ≤ busyCount (pltrSchedule I).busyPattern t) →
      I.density Q ≤ I.density (set k)

/-- Existence of a nested critical set family (`main.tex:387–412`). -/
theorem exists_critical_set_family {J : Type*} [Fintype J] (I : Instance J)
    (hfeas : Schedule.InstanceFeasible I) :
    Nonempty (CriticalSetFamily I) := by
  classical
  have htf := theorem_feasibility I hfeas
  set S := pltrSchedule I
  set mUsed := maxBusyCount S.busyPattern
  have hmUsed_le : mUsed ≤ I.numProcs := maxBusyCount_le S.busyPattern
  have hstep : ∀ (k : ℕ) (upper : Finset (Fin (I.horizon + 1))),
      1 ≤ k → k ≤ mUsed →
      I.fv upper = S.vol upper →
      (∀ t ∈ upper, k ≤ busyCount S.busyPattern t) →
      ∃ Ck : Finset (Fin (I.horizon + 1)),
        upper ⊆ Ck ∧
        (∀ (p : Fin I.numProcs) (t : Fin (I.horizon + 1)),
          p.val + 1 = k → IsEngagement (S.busyPattern p) t → t ∈ Ck) ∧
        I.fv Ck = S.vol Ck ∧
        (∀ t ∈ Ck, k - 1 ≤ busyCount S.busyPattern t) ∧
        ∀ Q : Finset (Fin (I.horizon + 1)),
          upper ⊆ Q →
          (∀ (p : Fin I.numProcs) (t : Fin (I.horizon + 1)),
            p.val + 1 = k → IsEngagement (S.busyPattern p) t → t ∈ Q) →
          I.fv Q = S.vol Q →
          (∀ t ∈ Q, k - 1 ≤ busyCount S.busyPattern t) →
          I.density Q ≤ I.density Ck := by
    intro k upper hk1 hkm hfv_u hvol_u
    let p : Fin I.numProcs := ⟨k - 1, by omega⟩
    let engs : Finset (Fin (I.horizon + 1)) :=
      Finset.univ.filter fun t ↦ IsEngagement (S.busyPattern p) t
    have htight_ex : ∀ t ∈ engs, ∃ Q, IsTightSet S k t Q := by
      intro t ht
      have heng : IsEngagement (S.busyPattern p) t := (Finset.mem_filter.mp ht).2
      have hcrit := lemma_critical I hfeas p t heng
      have hpval : p.val + 1 = k := by simp [p]; omega
      rwa [hpval] at hcrit
    have hex_base : ∀ (E : Finset (Fin (I.horizon + 1))),
        (∀ t ∈ E, ∃ Q, IsTightSet S k t Q) →
        ∃ Q₀ : Finset (Fin (I.horizon + 1)),
          upper ⊆ Q₀ ∧
          (∀ t ∈ E, t ∈ Q₀) ∧
          I.fv Q₀ = S.vol Q₀ ∧
          (∀ t ∈ Q₀, k - 1 ≤ busyCount S.busyPattern t) := by
      intro E
      induction E using Finset.induction_on with
      | empty =>
        intro _
        refine ⟨upper, le_rfl, fun _ h ↦ absurd h (Finset.notMem_empty _), hfv_u, ?_⟩
        intro t ht
        have := hvol_u t ht
        omega
      | @insert a E' ha ih =>
        intro hex
        obtain ⟨Q₁, hsub1, hmem1, hfv1, hvol1⟩ :=
          ih fun t ht ↦ hex t (Finset.mem_insert_of_mem ht)
        obtain ⟨Qa, ha_mem, hfv_a, hvol_a, _⟩ := hex a (Finset.mem_insert_self a E')
        refine ⟨Q₁ ∪ Qa, hsub1.trans Finset.subset_union_left, ?_,
          htf.1.fv_union_eq_vol_union hfv1 hfv_a, ?_⟩
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact Finset.mem_union_right _ ha_mem
          · exact Finset.mem_union_left _ (hmem1 t ht')
        · intro t ht
          rcases Finset.mem_union.mp ht with ht1 | hta
          · exact hvol1 t ht1
          · exact hvol_a t hta
    obtain ⟨Q₀, hsub0, heng0, hfv0, hvol0⟩ := hex_base engs htight_ex
    let adm : Finset (Finset (Fin (I.horizon + 1))) :=
      Finset.univ.filter fun Q ↦
        upper ⊆ Q ∧
        (∀ (p' : Fin I.numProcs) (t : Fin (I.horizon + 1)),
          p'.val + 1 = k → IsEngagement (S.busyPattern p') t → t ∈ Q) ∧
        I.fv Q = S.vol Q ∧
        (∀ t ∈ Q, k - 1 ≤ busyCount S.busyPattern t)
    have hQ0_mem : Q₀ ∈ adm := by
      simp only [adm, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hsub0, ?_, hfv0, hvol0⟩
      intro p' t hp' heng'
      have hp_eq : p' = p := Fin.ext (by simp [p]; omega)
      subst hp_eq
      exact heng0 t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, heng'⟩)
    obtain ⟨Ck, hCk_mem, hCk_max⟩ := Finset.exists_max_image adm I.density ⟨Q₀, hQ0_mem⟩
    simp only [adm, Finset.mem_filter, Finset.mem_univ, true_and] at hCk_mem
    refine ⟨Ck, hCk_mem.1, hCk_mem.2.1, hCk_mem.2.2.1, hCk_mem.2.2.2, ?_⟩
    intro Q h1 h2 h3 h4
    refine hCk_max Q ?_
    simp only [adm, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h1, h2, h3, h4⟩
  have hchain : ∀ r : ℕ, r ≤ mUsed →
      ∃ f : ℕ → Finset (Fin (I.horizon + 1)),
        (∀ k, mUsed + 1 - r ≤ k → mUsed < k → f k = ∅) ∧
        (∀ k, mUsed + 1 - r ≤ k → f (k + 1) ⊆ f k) ∧
        (∀ k, mUsed + 1 - r ≤ k → k ≤ mUsed →
          ∀ (p : Fin I.numProcs) (t : Fin (I.horizon + 1)),
            p.val + 1 = k → IsEngagement (S.busyPattern p) t → t ∈ f k) ∧
        (∀ k, mUsed + 1 - r ≤ k → I.fv (f k) = S.vol (f k)) ∧
        (∀ k, mUsed + 1 - r ≤ k → ∀ t ∈ f k, k - 1 ≤ busyCount S.busyPattern t) ∧
        (∀ k, mUsed + 1 - r ≤ k → k ≤ mUsed →
          ∀ Q : Finset (Fin (I.horizon + 1)),
            f (k + 1) ⊆ Q →
            (∀ (p : Fin I.numProcs) (t : Fin (I.horizon + 1)),
              p.val + 1 = k → IsEngagement (S.busyPattern p) t → t ∈ Q) →
            I.fv Q = S.vol Q →
            (∀ t ∈ Q, k - 1 ≤ busyCount S.busyPattern t) →
            I.density Q ≤ I.density (f k)) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun _ ↦ ∅, fun _ _ _ ↦ rfl, fun _ _ ↦ le_rfl, fun _ h1 h2 ↦ by omega, ?_,
        fun _ _ _ ht ↦ absurd ht (Finset.notMem_empty _), fun _ h1 h2 ↦ by omega⟩
      intro _ _
      dsimp only
      have h1 : I.fv ∅ ≤ S.vol ∅ := htf.1.fv_le_vol ∅
      have h2 : S.vol ∅ = 0 := by rw [htf.1.vol_eq_sum_busyCount]; simp
      omega
    | succ r ih =>
      intro hr
      obtain ⟨f, hempty, hanti, heng, hfv, hvol, hmax⟩ := ih (by omega)
      set k0 := mUsed - r
      have hk0_ge : 1 ≤ k0 := by omega
      have hk0_le : k0 ≤ mUsed := by omega
      have hvol_succ : ∀ t ∈ f (k0 + 1), k0 ≤ busyCount S.busyPattern t := by
        intro t ht
        have := hvol (k0 + 1) (by omega) t ht
        omega
      obtain ⟨Ck0, hsub0, heng0, hfv0, hvol0, hmax0⟩ :=
        hstep k0 (f (k0 + 1)) hk0_ge hk0_le (hfv (k0 + 1) (by omega)) hvol_succ
      let f' : ℕ → Finset (Fin (I.horizon + 1)) := fun k ↦ if k = k0 then Ck0 else f k
      refine ⟨f', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk1 hk2
        simp only [f']
        rw [ite_eq_right (by omega : k ≠ k0)]
        exact hempty k (by omega) hk2
      · intro k hk1
        by_cases hkeq : k = k0
        · rw [hkeq]
          simp only [f', ite_true]
          rw [ite_eq_right (by omega : k0 + 1 ≠ k0)]
          exact hsub0
        · simp only [f']
          rw [ite_eq_right (by omega : k + 1 ≠ k0), ite_eq_right hkeq]
          exact hanti k (by omega)
      · intro k hk1 hk2 p t hp ht
        by_cases hkeq : k = k0
        · rw [hkeq] at hp ⊢
          simp only [f', ite_true]
          exact heng0 p t hp ht
        · simp only [f', ite_eq_right hkeq]
          exact heng k (by omega) hk2 p t hp ht
      · intro k hk1
        by_cases hkeq : k = k0
        · rw [hkeq]
          simp only [f', ite_true]
          exact hfv0
        · simp only [f', ite_eq_right hkeq]
          exact hfv k (by omega)
      · intro k hk1 t ht
        by_cases hkeq : k = k0
        · rw [hkeq] at ht ⊢
          simp only [f', ite_true] at ht
          exact hvol0 t ht
        · simp only [f', ite_eq_right hkeq] at ht
          exact hvol k (by omega) t ht
      · intro k hk1 hk2 Q hQ1 hQ2 hQ3 hQ4
        by_cases hkeq : k = k0
        · rw [hkeq] at hQ1 hQ2 hQ4 ⊢
          simp only [f', ite_true] at hQ1 ⊢
          rw [ite_eq_right (by omega : k0 + 1 ≠ k0)] at hQ1
          exact hmax0 Q hQ1 hQ2 hQ3 hQ4
        · simp only [f', ite_eq_right hkeq] at hQ1 ⊢
          rw [ite_eq_right (by omega : k + 1 ≠ k0)] at hQ1
          exact hmax k (by omega) hk2 Q hQ1 hQ2 hQ3 hQ4
  obtain ⟨f, hempty, hanti, heng, hfv, hvol, hmax⟩ := hchain mUsed le_rfl
  let g : ℕ → Finset (Fin (I.horizon + 1)) := fun k ↦ if 1 ≤ k ∧ k ≤ mUsed then f k else ∅
  have hg_eq_f : ∀ k, 1 ≤ k → g k = f k := by
    intro k hk1
    simp only [g]
    by_cases hkm : k ≤ mUsed
    · exact ite_eq_left ⟨hk1, hkm⟩
    · rw [ite_eq_right (by omega)]
      exact (hempty k (by omega) (by omega)).symm
  refine ⟨⟨g, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k hnot
    exact ite_eq_right hnot
  · intro k₁ k₂ hk1 hle
    rw [hg_eq_f k₁ hk1, hg_eq_f k₂ (by omega)]
    have hstep_sub : ∀ d : ℕ, f (k₁ + d) ⊆ f k₁ := by
      intro d
      induction d with
      | zero => exact le_rfl
      | succ d ihd => exact (hanti (k₁ + d) (by omega)).trans ihd
    have heq : k₁ + (k₂ - k₁) = k₂ := by omega
    simpa only [heq] using hstep_sub (k₂ - k₁)
  · intro p t ht
    have hp_busy : p.val + 1 ≤ busyCount S.busyPattern t :=
      (htf.2.1.busy_iff_lt_busyCount p t).mp ht.1
    have hp_le : p.val + 1 ≤ mUsed := le_trans hp_busy (busyCount_le_maxBusyCount S.busyPattern t)
    rw [hg_eq_f (p.val + 1) (Nat.succ_pos _)]
    exact heng (p.val + 1) (by omega) hp_le p t rfl ht
  · intro k
    by_cases hk1 : 1 ≤ k
    · rw [hg_eq_f k hk1]
      exact hfv k (by omega)
    · have hk0 : k = 0 := by omega
      subst hk0
      have hg0 : g 0 = ∅ := ite_eq_right (by omega)
      rw [hg0]
      change I.fv ∅ = S.vol ∅
      have h1 : I.fv ∅ ≤ S.vol ∅ := htf.1.fv_le_vol ∅
      have h2 : S.vol ∅ = 0 := by rw [htf.1.vol_eq_sum_busyCount]; simp
      omega
  · intro k t ht
    by_cases hk1 : 1 ≤ k
    · rw [hg_eq_f k hk1] at ht
      exact hvol k (by omega) t ht
    · have hk0 : k = 0 := by omega
      subst hk0
      have hg0 : g 0 = ∅ := ite_eq_right (by omega)
      rw [hg0] at ht
      exact absurd ht (Finset.notMem_empty _)
  · intro k hk1 hkm Q hQ1 hQ2 hQ3 hQ4
    rw [hg_eq_f k hk1]
    rw [hg_eq_f (k + 1) (by omega)] at hQ1
    exact hmax k (by omega) hkm Q hQ1 hQ2 hQ3 hQ4

/-! ### Criticality of Time Slots and Intervals (`main.tex:416–423`) -/

namespace CriticalSetFamily

variable {J : Type*} [Fintype J] {I : Instance J} (C : CriticalSetFamily I)

/-- Criticality `crit(t)` of a time slot `t` (`main.tex:420–421`): maximum `k ≥ 1` such that
`t ∈ C_k`, or `0` if `t` lies in no critical set. -/
def crit (t : Fin (I.horizon + 1)) : ℕ :=
  ((Finset.Icc 1 I.numProcs).filter fun k ↦ t ∈ C.set k).sup id

/-- `crit t` is at most `maxBusyCount (pltrSchedule I).busyPattern`. -/
theorem crit_le_maxBusyCount (t : Fin (I.horizon + 1)) :
    C.crit t ≤ maxBusyCount (pltrSchedule I).busyPattern := by
  unfold crit
  refine Finset.sup_le fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hk
  dsimp only [id]
  by_contra hgt
  have hempty := C.eq_empty_of_not_active k (by omega)
  rw [hempty] at hk
  exact Finset.notMem_empty t hk.2

/-- `crit t` is at most `I.numProcs`. -/
theorem crit_le_numProcs (t : Fin (I.horizon + 1)) : C.crit t ≤ I.numProcs :=
  le_trans (C.crit_le_maxBusyCount t) (maxBusyCount_le _)

/-- Fundamental characterization: for `1 ≤ k`, `t ∈ C_k` iff `k ≤ crit t`. -/
theorem mem_set_iff_le_crit {k : ℕ} (hk : 1 ≤ k) (t : Fin (I.horizon + 1)) :
    t ∈ C.set k ↔ k ≤ C.crit t := by
  constructor
  · intro ht
    have hkm : k ≤ maxBusyCount (pltrSchedule I).busyPattern := by
      by_contra hgt
      have hempty := C.eq_empty_of_not_active k (by omega)
      rw [hempty] at ht
      exact Finset.notMem_empty t ht
    have hk_le_m : k ≤ I.numProcs := le_trans hkm (maxBusyCount_le _)
    have hmem : k ∈ (Finset.Icc 1 I.numProcs).filter fun r ↦ t ∈ C.set r := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hk, hk_le_m⟩, ht⟩
    exact Finset.le_sup (f := id) hmem
  · intro hle
    have hex : ∃ r ∈ (Finset.Icc 1 I.numProcs).filter (fun r ↦ t ∈ C.set r), k ≤ r := by
      by_contra hall
      push Not at hall
      have hsup : C.crit t ≤ k - 1 := by
        unfold crit
        exact Finset.sup_le fun r hr ↦ Nat.le_sub_one_of_lt (hall r hr)
      omega
    obtain ⟨r, hr_mem, hkr⟩ := hex
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr_mem
    exact C.antitone k r hk hkr hr_mem.2

/-- For every slot `t`, `crit t - 1 ≤ busyCount (pltrSchedule I).busyPattern t`. -/
theorem crit_sub_one_le_busyCount (t : Fin (I.horizon + 1)) :
    C.crit t - 1 ≤ busyCount (pltrSchedule I).busyPattern t := by
  by_cases h0 : C.crit t = 0
  · simp [h0]
  · have hmem : t ∈ C.set (C.crit t) := (C.mem_set_iff_le_crit (by omega) t).mpr le_rfl
    exact C.vol_ge (C.crit t) t hmem

/-- Criticality `crit(D)` of a time interval `D` (`main.tex:422`). -/
def critInterval (D : TimeInterval I.horizon) : ℕ :=
  D.toFinset.sup C.crit

/-- Every slot in `D` has `crit t ≤ critInterval D`. -/
theorem crit_le_critInterval {D : TimeInterval I.horizon} {t : Fin (I.horizon + 1)}
    (ht : t ∈ D.toFinset) :
    C.crit t ≤ C.critInterval D :=
  Finset.le_sup (f := C.crit) ht

/-- `critInterval D ≤ k` iff every slot `t ∈ D` has `crit t ≤ k`. -/
theorem critInterval_le_iff {D : TimeInterval I.horizon} {k : ℕ} :
    C.critInterval D ≤ k ↔ ∀ t ∈ D.toFinset, C.crit t ≤ k := by
  unfold critInterval
  exact Finset.sup_le_iff

/-- `critInterval D` is attained at some slot `t ∈ D`. -/
theorem exists_mem_crit_eq_critInterval (D : TimeInterval I.horizon) :
    ∃ t ∈ D.toFinset, C.crit t = C.critInterval D := by
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image D.toFinset C.crit D.toFinset_nonempty
  refine ⟨t, ht, le_antisymm (C.crit_le_critInterval ht) ?_⟩
  exact Finset.sup_le fun s hs ↦ hmax s hs

/-- `critInterval` is monotone under interval inclusion. -/
theorem critInterval_mono {D₁ D₂ : TimeInterval I.horizon}
    (hsub : D₁.toFinset ⊆ D₂.toFinset) :
    C.critInterval D₁ ≤ C.critInterval D₂ :=
  Finset.sup_mono hsub

/-- `critInterval D ≤ c` iff `D` is disjoint from `C_{c + 1}`. -/
theorem critInterval_le_iff_disjoint (D : TimeInterval I.horizon) (c : ℕ) :
    C.critInterval D ≤ c ↔ Disjoint D.toFinset (C.set (c + 1)) := by
  rw [Finset.disjoint_left]
  constructor
  · intro hle t ht hmem
    have h1 : c + 1 ≤ C.crit t := (C.mem_set_iff_le_crit (Nat.succ_pos c) t).mp hmem
    have h2 : C.crit t ≤ C.critInterval D := C.crit_le_critInterval ht
    omega
  · intro hdisj
    unfold critInterval
    refine Finset.sup_le fun t ht ↦ ?_
    by_contra hgt
    have hmem : t ∈ C.set (c + 1) := (C.mem_set_iff_le_crit (Nat.succ_pos c) t).mpr (by omega)
    exact hdisj ht hmem

/-- `critInterval D` is at most `maxBusyCount (pltrSchedule I).busyPattern`. -/
theorem critInterval_le_maxBusyCount (D : TimeInterval I.horizon) :
    C.critInterval D ≤ maxBusyCount (pltrSchedule I).busyPattern := by
  change D.toFinset.sup C.crit ≤ maxBusyCount (pltrSchedule I).busyPattern
  exact Finset.sup_le fun t _ ↦ C.crit_le_maxBusyCount t

/-- `critInterval (TimeInterval.full I.horizon)` equals `maxBusyCount (pltrSchedule I).busyPattern`
whenever `S_pltr` has the stair property. -/
theorem critInterval_full (hstair : HasStairProperty (pltrSchedule I).busyPattern) :
    C.critInterval (TimeInterval.full I.horizon) =
      maxBusyCount (pltrSchedule I).busyPattern := by
  apply le_antisymm (C.critInterval_le_maxBusyCount _)
  by_cases h0 : maxBusyCount (pltrSchedule I).busyPattern = 0
  · omega
  · obtain ⟨t, ht⟩ := exists_engagement_of_le_maxBusyCount hstair (by omega) le_rfl
    have hmem : t ∈ C.set (maxBusyCount (pltrSchedule I).busyPattern) := by
      have hp : (⟨maxBusyCount (pltrSchedule I).busyPattern - 1,
          lt_of_lt_of_le (by omega) (maxBusyCount_le (pltrSchedule I).busyPattern)⟩ :
          Fin I.numProcs).val + 1 =
          maxBusyCount (pltrSchedule I).busyPattern := by dsimp; omega
      simpa only [hp] using C.engagements_mem _ t ht
    have hle : maxBusyCount (pltrSchedule I).busyPattern ≤ C.crit t :=
      (C.mem_set_iff_le_crit (by omega) t).mp hmem
    have ht_full : t ∈ (TimeInterval.full I.horizon).toFinset := by
      rw [TimeInterval.toFinset_full]
      exact Finset.mem_univ t
    exact le_trans hle (C.crit_le_critInterval ht_full)

end CriticalSetFamily

attribute [nolint defsWithUnderscore]
  maxBusyCount IsTightSet CriticalSetFamily.crit CriticalSetFamily.set
  CriticalSetFamily.critInterval

end Papers.arxiv_2307_00949

end
