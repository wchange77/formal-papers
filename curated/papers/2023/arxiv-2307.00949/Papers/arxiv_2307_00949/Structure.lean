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

public import Papers.arxiv_2307_00949.CriticalSets
public import Papers.arxiv_2307_00949.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Valleys, Sections, and Lemma `lemma:valley`

This file formalizes the second part of Section 4 of Gunther Bidlingmaier, *Greedy Minimum-Energy
Scheduling* (`arXiv:2307.00949`, `main.tex:425–478`):

- Valleys (`CriticalSetFamily.IsValley`), laminarity of valleys, valleys of a critical set
  (`CriticalSetFamily.IsValleyOf`), and child valleys (`CriticalSetFamily.IsChildValley`,
  `CriticalSetFamily.childValleys`).
- Sections (`CriticalSetFamily.IsSection`), left/right valleys (`CriticalSetFamily.leftValley`,
  `CriticalSetFamily.rightValley`), and valley jobs (`valleyJobs`, `optValleyJobsCount`).
- Lemma `lemma:valley` (`lemma_valley`, `main.tex:445–478`).

## References

* Gunther Bidlingmaier, *Greedy Minimum-Energy Scheduling*, `arXiv:2307.00949`.
-/

public section

namespace Papers.arxiv_2307_00949

namespace CriticalSetFamily

variable {J : Type*} [Fintype J] {I : Instance J} (C : CriticalSetFamily I)

/-- An interval `V` is a *valley* (`main.tex:426`) if extending it by one slot on either side
strictly increases its criticality (equivalently, `V` is inclusion-maximal among intervals with
the same criticality). -/
@[expose] def IsValley (V : TimeInterval I.horizon) : Prop :=
  (∀ h : 0 < V.lo.val, C.critInterval V < C.crit ⟨V.lo.val - 1, by omega⟩) ∧
  (∀ h : V.hi.val + 1 ≤ I.horizon, C.critInterval V < C.crit ⟨V.hi.val + 1, by omega⟩)

/-- Decidability of `IsValley`. -/
instance instDecidableIsValley (V : TimeInterval I.horizon) : Decidable (C.IsValley V) := by
  unfold IsValley
  infer_instance

/-- Characterization matching `main.tex:426`: `V` is a valley iff `V` is inclusion-maximal among
intervals with criticality equal to `critInterval V`. -/
theorem isValley_iff_maximal (V : TimeInterval I.horizon) :
    C.IsValley V ↔
      ∀ V' : TimeInterval I.horizon,
        V.toFinset ⊆ V'.toFinset → C.critInterval V' = C.critInterval V → V' = V := by
  constructor
  · intro hV V' hsub hcrit
    have hlo_le : V'.lo ≤ V.lo := ((TimeInterval.mem_toFinset_iff V').mp (hsub V.lo_mem_toFinset)).1
    have hhi_le : V.hi ≤ V'.hi := ((TimeInterval.mem_toFinset_iff V').mp (hsub V.hi_mem_toFinset)).2
    have hlo_eq : V'.lo = V.lo := by
      apply Fin.ext
      by_contra hne
      have hlt : V'.lo.val < V.lo.val := lt_of_le_of_ne hlo_le hne
      have hpos : 0 < V.lo.val := by omega
      have hmem : (⟨V.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∈ V'.toFinset := by
        rw [TimeInterval.mem_toFinset_iff]
        have h1 : V.lo.val ≤ V.hi.val := V.lo_le_hi
        have h2 : V.hi.val ≤ V'.hi.val := hhi_le
        exact ⟨show V'.lo.val ≤ V.lo.val - 1 by omega, show V.lo.val - 1 ≤ V'.hi.val by omega⟩
      have h1 := C.crit_le_critInterval hmem
      have h2 := hV.1 hpos
      omega
    have hhi_eq : V'.hi = V.hi := by
      apply Fin.ext
      by_contra hne
      have hlt : V.hi.val < V'.hi.val := lt_of_le_of_ne hhi_le (Ne.symm hne)
      have hlt_d : V.hi.val + 1 ≤ I.horizon := by omega
      have hmem : (⟨V.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∈ V'.toFinset := by
        rw [TimeInterval.mem_toFinset_iff]
        have h1 : V.lo.val ≤ V.hi.val := V.lo_le_hi
        have h2 : V'.lo.val ≤ V.lo.val := hlo_le
        exact ⟨show V'.lo.val ≤ V.hi.val + 1 by omega, show V.hi.val + 1 ≤ V'.hi.val by omega⟩
      have h1 := C.crit_le_critInterval hmem
      have h2 := hV.2 hlt_d
      omega
    exact TimeInterval.ext hlo_eq hhi_eq
  · intro hmax
    constructor
    · intro hpos
      by_contra hle
      push Not at hle
      let V' : TimeInterval I.horizon :=
        ⟨⟨V.lo.val - 1, by omega⟩, V.hi,
          by have := V.lo_le_hi; change V.lo.val - 1 ≤ V.hi.val; omega⟩
      have hsub : V.toFinset ⊆ V'.toFinset := by
        intro s hs
        rw [TimeInterval.mem_toFinset_iff] at hs ⊢
        exact ⟨show V.lo.val - 1 ≤ s.val by have : V.lo.val ≤ s.val := hs.1; omega, hs.2⟩
      have hcrit : C.critInterval V' = C.critInterval V := by
        apply le_antisymm _ (C.critInterval_mono hsub)
        refine C.critInterval_le_iff.mpr fun s hs ↦ ?_
        rw [TimeInterval.mem_toFinset_iff] at hs
        by_cases hs_eq : s.val = V.lo.val - 1
        · have heq : s = ⟨V.lo.val - 1, by omega⟩ := Fin.ext hs_eq
          rw [heq]
          exact hle
        · have hsV : s ∈ V.toFinset := by
            rw [TimeInterval.mem_toFinset_iff]
            have h1 : V.lo.val - 1 ≤ s.val := hs.1
            exact ⟨show V.lo.val ≤ s.val by omega, hs.2⟩
          exact C.crit_le_critInterval hsV
      have heq := hmax V' hsub hcrit
      have hlo : V'.lo.val = V.lo.val := congrArg (fun X ↦ X.lo.val) heq
      simp only [V'] at hlo
      omega
    · intro hlt_d
      by_contra hle
      push Not at hle
      let V' : TimeInterval I.horizon :=
        ⟨V.lo, ⟨V.hi.val + 1, by omega⟩,
          by have := V.lo_le_hi; change V.lo.val ≤ V.hi.val + 1; omega⟩
      have hsub : V.toFinset ⊆ V'.toFinset := by
        intro s hs
        rw [TimeInterval.mem_toFinset_iff] at hs ⊢
        exact ⟨hs.1, show s.val ≤ V.hi.val + 1 by have : s.val ≤ V.hi.val := hs.2; omega⟩
      have hcrit : C.critInterval V' = C.critInterval V := by
        apply le_antisymm _ (C.critInterval_mono hsub)
        refine C.critInterval_le_iff.mpr fun s hs ↦ ?_
        rw [TimeInterval.mem_toFinset_iff] at hs
        by_cases hs_eq : s.val = V.hi.val + 1
        · have heq : s = ⟨V.hi.val + 1, by omega⟩ := Fin.ext hs_eq
          rw [heq]
          exact hle
        · have hsV : s ∈ V.toFinset := by
            rw [TimeInterval.mem_toFinset_iff]
            have h2 : s.val ≤ V.hi.val + 1 := hs.2
            exact ⟨hs.1, show s.val ≤ V.hi.val by omega⟩
          exact C.crit_le_critInterval hsV
      have heq := hmax V' hsub hcrit
      have hhi : V'.hi.val = V.hi.val := congrArg (fun X ↦ X.hi.val) heq
      simp only [V'] at hhi
      omega

/-- The full horizon `T` is always a valley. -/
theorem isValley_full : C.IsValley (TimeInterval.full I.horizon) := by
  constructor
  · intro h
    have hmem : (⟨0, Nat.zero_lt_succ I.horizon⟩ : Fin (I.horizon + 1)) ∈
        (TimeInterval.full I.horizon).toFinset := by
      rw [TimeInterval.toFinset_full]
      exact Finset.mem_univ _
    have hle : (TimeInterval.full I.horizon).lo.val ≤ 0 :=
      ((TimeInterval.mem_toFinset_iff _).mp hmem).1
    omega
  · intro h
    have hmem : (⟨I.horizon, Nat.lt_succ_self I.horizon⟩ : Fin (I.horizon + 1)) ∈
        (TimeInterval.full I.horizon).toFinset := by
      rw [TimeInterval.toFinset_full]
      exact Finset.mem_univ _
    have hle : I.horizon ≤ (TimeInterval.full I.horizon).hi.val :=
      ((TimeInterval.mem_toFinset_iff _).mp hmem).2
    omega

/-- **Laminarity of valleys**: if an interval `V₁` intersects a valley `V₂` and
`critInterval V₁ ≤ critInterval V₂`, then `V₁ ⊆ V₂`. -/
theorem subset_isValley_of_inter {V₁ V₂ : TimeInterval I.horizon}
    (hV₂ : C.IsValley V₂)
    (hinter : (V₁.toFinset ∩ V₂.toFinset).Nonempty)
    (hcrit : C.critInterval V₁ ≤ C.critInterval V₂) :
    V₁.toFinset ⊆ V₂.toFinset := by
  obtain ⟨t, ht⟩ := hinter
  rw [Finset.mem_inter, TimeInterval.mem_toFinset_iff, TimeInterval.mem_toFinset_iff] at ht
  have hlo : V₂.lo ≤ V₁.lo := by
    by_contra hlt
    have hlt' : V₁.lo.val < V₂.lo.val := lt_of_not_ge hlt
    have hpos : 0 < V₂.lo.val := by omega
    have hmem : (⟨V₂.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∈ V₁.toFinset := by
      rw [TimeInterval.mem_toFinset_iff]
      have htv1 : t.val ≤ V₁.hi.val := ht.1.2
      have htv2 : V₂.lo.val ≤ t.val := ht.2.1
      exact ⟨show V₁.lo.val ≤ V₂.lo.val - 1 by omega, show V₂.lo.val - 1 ≤ V₁.hi.val by omega⟩
    have h1 := C.crit_le_critInterval hmem
    have h2 := hV₂.1 hpos
    omega
  have hhi : V₁.hi ≤ V₂.hi := by
    by_contra hlt
    have hlt' : V₂.hi.val < V₁.hi.val := lt_of_not_ge hlt
    have hlt_d : V₂.hi.val + 1 ≤ I.horizon := by omega
    have hmem : (⟨V₂.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∈ V₁.toFinset := by
      rw [TimeInterval.mem_toFinset_iff]
      have htv1 : V₁.lo.val ≤ t.val := ht.1.1
      have htv2 : t.val ≤ V₂.hi.val := ht.2.2
      exact ⟨show V₁.lo.val ≤ V₂.hi.val + 1 by omega, show V₂.hi.val + 1 ≤ V₁.hi.val by omega⟩
    have h1 := C.crit_le_critInterval hmem
    have h2 := hV₂.2 hlt_d
    omega
  intro s hs
  rw [TimeInterval.mem_toFinset_iff] at hs ⊢
  exact ⟨le_trans hlo hs.1, le_trans hs.2 hhi⟩

/-- Two intersecting valleys with the same criticality are equal. -/
theorem isValley_eq_of_inter_of_crit_eq {V₁ V₂ : TimeInterval I.horizon}
    (hV₁ : C.IsValley V₁) (hV₂ : C.IsValley V₂)
    (hinter : (V₁.toFinset ∩ V₂.toFinset).Nonempty)
    (hcrit : C.critInterval V₁ = C.critInterval V₂) :
    V₁ = V₂ := by
  have h12 := C.subset_isValley_of_inter hV₂ hinter (le_of_eq hcrit)
  have h21 := C.subset_isValley_of_inter hV₁ (by rwa [Finset.inter_comm]) (le_of_eq hcrit.symm)
  exact TimeInterval.toFinset_injective (Finset.Subset.antisymm h12 h21)

/-- Two valleys are either disjoint or nested. -/
theorem isValley_laminar {V₁ V₂ : TimeInterval I.horizon}
    (hV₁ : C.IsValley V₁) (hV₂ : C.IsValley V₂) :
    Disjoint V₁.toFinset V₂.toFinset ∨ V₁.toFinset ⊆ V₂.toFinset ∨ V₂.toFinset ⊆ V₁.toFinset := by
  by_cases hinter : (V₁.toFinset ∩ V₂.toFinset).Nonempty
  · rcases le_total (C.critInterval V₁) (C.critInterval V₂) with hle | hge
    · exact Or.inr (Or.inl (C.subset_isValley_of_inter hV₂ hinter hle))
    · exact Or.inr (Or.inr (C.subset_isValley_of_inter hV₁ (by rwa [Finset.inter_comm]) hge))
  · exact Or.inl (Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp hinter))

/-- Every interval `D` is contained in a unique valley `V` with `critInterval V = critInterval D`.
-/
theorem existsUnique_isValley_supset_same_crit (D : TimeInterval I.horizon) :
    ∃! V : TimeInterval I.horizon,
      C.IsValley V ∧ D.toFinset ⊆ V.toFinset ∧ C.critInterval V = C.critInterval D := by
  let c := C.critInterval D
  have hD_idle : ∀ t ∈ D.toFinset, decide (t ∈ C.set (c + 1)) = false := by
    intro t ht
    have hdisj := (C.critInterval_le_iff_disjoint D c).mp le_rfl
    have hnot := Finset.disjoint_left.mp hdisj ht
    simp [hnot]
  obtain ⟨V, ⟨hV_idle, hloV⟩, _⟩ := existsUnique_isIdleInterval_of_idle
    (b := fun t ↦ decide (t ∈ C.set (c + 1))) (hD_idle D.lo D.lo_mem_toFinset)
  have hD_sub_V : D.toFinset ⊆ V.toFinset := by
    have hlo_le : V.lo ≤ D.lo := ((TimeInterval.mem_toFinset_iff V).mp hloV).1
    have hhi_ge : D.hi ≤ V.hi := by
      by_contra hlt
      have hlt' : V.hi.val < D.hi.val := lt_of_not_ge hlt
      have hlt_d : V.hi.val + 1 ≤ I.horizon := by omega
      have hmemD : (⟨V.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∈ D.toFinset := by
        rw [TimeInterval.mem_toFinset_iff]
        have h1 : D.lo.val ≤ V.hi.val := ((TimeInterval.mem_toFinset_iff V).mp hloV).2
        exact ⟨show D.lo.val ≤ V.hi.val + 1 by omega, show V.hi.val + 1 ≤ D.hi.val by omega⟩
      have hf := hD_idle _ hmemD
      have ht := (isIdleInterval_iff.mp hV_idle).2.2 hlt_d
      rw [hf] at ht
      exact absurd ht (by decide)
    intro s hs
    rw [TimeInterval.mem_toFinset_iff] at hs ⊢
    exact ⟨le_trans hlo_le hs.1, le_trans hs.2 hhi_ge⟩
  have hcrit_V : C.critInterval V = c := by
    apply le_antisymm _ (C.critInterval_mono hD_sub_V)
    rw [C.critInterval_le_iff_disjoint, Finset.disjoint_left]
    intro t ht
    simpa using (isIdleInterval_iff.mp hV_idle).1 t ht
  have hV_val : C.IsValley V := by
    constructor
    · intro hpos
      rw [hcrit_V]
      have hmem : (⟨V.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∈ C.set (c + 1) := by
        simpa using (isIdleInterval_iff.mp hV_idle).2.1 hpos
      have hge := (C.mem_set_iff_le_crit (Nat.succ_pos c) _).mp hmem
      omega
    · intro hlt_d
      rw [hcrit_V]
      have hmem : (⟨V.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∈ C.set (c + 1) := by
        simpa using (isIdleInterval_iff.mp hV_idle).2.2 hlt_d
      have hge := (C.mem_set_iff_le_crit (Nat.succ_pos c) _).mp hmem
      omega
  refine ⟨V, ⟨hV_val, hD_sub_V, hcrit_V⟩, ?_⟩
  rintro V' ⟨hV', hDV', hcrit'⟩
  exact C.isValley_eq_of_inter_of_crit_eq hV' hV_val
    ⟨D.lo, Finset.mem_inter.mpr ⟨hDV' D.lo_mem_toFinset, hD_sub_V D.lo_mem_toFinset⟩⟩
    (hcrit'.trans hcrit_V.symm)

/-- A valley `V` of critical set `C_c` (`main.tex:428`): an internal idle interval of the
indicator of `C_c` (lying strictly between two consecutive maximal intervals of `C_c`). -/
@[expose] def IsValleyOf (c : ℕ) (V : TimeInterval I.horizon) : Prop :=
  IsIdleInterval (fun t ↦ decide (t ∈ C.set c)) V ∧ 0 < V.lo.val ∧ V.hi.val < I.horizon

/-- Decidability of `IsValleyOf`. -/
instance instDecidableIsValleyOf (c : ℕ) (V : TimeInterval I.horizon) :
    Decidable (C.IsValleyOf c V) := by
  unfold IsValleyOf
  infer_instance

/-- Every valley of `C_c` (`1 ≤ c`) has criticality strictly less than `c` and is a valley
(`main.tex:429`). -/
theorem isValley_and_crit_lt_of_isValleyOf {c : ℕ} (hc : 1 ≤ c) {V : TimeInterval I.horizon}
    (hV : C.IsValleyOf c V) :
    C.IsValley V ∧ C.critInterval V < c := by
  have hidle := isIdleInterval_iff.mp hV.1
  have hcrit_lt : C.critInterval V < c := by
    have hle : C.critInterval V ≤ c - 1 := by
      refine C.critInterval_le_iff.mpr fun t ht ↦ ?_
      have hnot : t ∉ C.set c := by simpa using hidle.1 t ht
      by_contra hgt
      exact hnot ((C.mem_set_iff_le_crit hc t).mpr (by omega))
    omega
  refine ⟨⟨fun hpos ↦ ?_, fun hlt_d ↦ ?_⟩, hcrit_lt⟩
  · have hmem : (⟨V.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∈ C.set c := by
      simpa using hidle.2.1 hpos
    have hge := (C.mem_set_iff_le_crit hc _).mp hmem
    omega
  · have hmem : (⟨V.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∈ C.set c := by
      simpa using hidle.2.2 hlt_d
    have hge := (C.mem_set_iff_le_crit hc _).mp hmem
    omega

/-- Maximal subintervals of `U \ C_{crit(U)}` (child valleys of `U` in the laminar valley tree;
includes internal valleys of `C_{crit(U)}` inside `U` as well as boundary components of
`U \ C_{crit(U)}`). -/
@[expose] def IsChildValley (U V : TimeInterval I.horizon) : Prop :=
  IsIdleInterval (fun t ↦ decide (t ∉ U.toFinset ∨ t ∈ C.set (C.critInterval U))) V

/-- Decidability of `IsChildValley`. -/
instance instDecidableIsChildValley (U V : TimeInterval I.horizon) :
    Decidable (C.IsChildValley U V) := by
  unfold IsChildValley
  infer_instance

/-- The finite set of all child valleys of `U`. -/
def childValleys (U : TimeInterval I.horizon) : Finset (TimeInterval I.horizon) :=
  Finset.univ.filter fun V ↦ C.IsChildValley U V

/-- Membership characterization for `childValleys`. -/
theorem mem_childValleys_iff {U V : TimeInterval I.horizon} :
    V ∈ C.childValleys U ↔ C.IsChildValley U V := by
  simp [childValleys]

/-- Every child valley `V` of a valley `U` (with `1 ≤ critInterval U`) satisfies `V ⊆ U`,
`Disjoint V C_{crit(U)}`, `critInterval V < critInterval U`, and `IsValley C V`. -/
theorem isChildValley_props {U V : TimeInterval I.horizon}
    (hU : C.IsValley U) (hU_pos : 1 ≤ C.critInterval U) (hV : C.IsChildValley U V) :
    V.toFinset ⊆ U.toFinset ∧ Disjoint V.toFinset (C.set (C.critInterval U)) ∧
      C.critInterval V < C.critInterval U ∧ C.IsValley V := by
  have hidle := isIdleInterval_iff.mp hV
  have hsub : V.toFinset ⊆ U.toFinset := by
    intro t ht
    have h := hidle.1 t ht
    simp only [decide_eq_false_iff_not, not_or, not_not] at h
    exact h.1
  have hdisj : Disjoint V.toFinset (C.set (C.critInterval U)) := by
    rw [Finset.disjoint_left]
    intro t ht
    have h := hidle.1 t ht
    simp only [decide_eq_false_iff_not, not_or, not_not] at h
    exact h.2
  have hcrit_lt : C.critInterval V < C.critInterval U := by
    have hle : C.critInterval V ≤ C.critInterval U - 1 := by
      refine C.critInterval_le_iff.mpr fun t ht ↦ ?_
      have hnot := Finset.disjoint_left.mp hdisj ht
      by_contra hgt
      exact hnot ((C.mem_set_iff_le_crit hU_pos t).mpr (by omega))
    omega
  have hV_val : C.IsValley V := by
    constructor
    · intro hpos
      have hprev := hidle.2.1 hpos
      simp only [decide_eq_true_eq] at hprev
      rcases hprev with hnotU | hinC
      · have hlo_eq : V.lo = U.lo := by
          have hlo_ge : U.lo ≤ V.lo :=
            ((TimeInterval.mem_toFinset_iff U).mp (hsub V.lo_mem_toFinset)).1
          apply Fin.ext
          by_contra hne
          have hlt : U.lo.val < V.lo.val := lt_of_le_of_ne hlo_ge (Ne.symm hne)
          have hhi_le : V.lo.val ≤ U.hi.val :=
            ((TimeInterval.mem_toFinset_iff U).mp (hsub V.lo_mem_toFinset)).2
          exact hnotU ((TimeInterval.mem_toFinset_iff U).mpr
            ⟨show U.lo.val ≤ V.lo.val - 1 by omega, show V.lo.val - 1 ≤ U.hi.val by omega⟩)
        have hposU : 0 < U.lo.val := by rw [← hlo_eq]; exact hpos
        have hUprev := hU.1 hposU
        have hfin : (⟨V.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) =
            ⟨U.lo.val - 1, by omega⟩ := Fin.ext (by simp [hlo_eq])
        rw [hfin]
        omega
      · have hge := (C.mem_set_iff_le_crit hU_pos _).mp hinC
        omega
    · intro hlt_d
      have hnext := hidle.2.2 hlt_d
      simp only [decide_eq_true_eq] at hnext
      rcases hnext with hnotU | hinC
      · have hhi_eq : V.hi = U.hi := by
          have hhi_le : V.hi ≤ U.hi :=
            ((TimeInterval.mem_toFinset_iff U).mp (hsub V.hi_mem_toFinset)).2
          apply Fin.ext
          by_contra hne
          have hlt : V.hi.val < U.hi.val := lt_of_le_of_ne hhi_le hne
          have hlo_le : U.lo.val ≤ V.hi.val :=
            ((TimeInterval.mem_toFinset_iff U).mp (hsub V.hi_mem_toFinset)).1
          exact hnotU ((TimeInterval.mem_toFinset_iff U).mpr
            ⟨show U.lo.val ≤ V.hi.val + 1 by omega, show V.hi.val + 1 ≤ U.hi.val by omega⟩)
        have hltU : U.hi.val + 1 ≤ I.horizon := by rw [← hhi_eq]; exact hlt_d
        have hUnext := hU.2 hltU
        have hfin : (⟨V.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) =
            ⟨U.hi.val + 1, by omega⟩ := Fin.ext (by simp [hhi_eq])
        rw [hfin]
        omega
      · have hge := (C.mem_set_iff_le_crit hU_pos _).mp hinC
        omega
  exact ⟨hsub, hdisj, hcrit_lt, hV_val⟩

/-- Every valley `V` of `C_{crit(U)}` contained in `U` is a child valley of `U`. -/
theorem isChildValley_of_isValleyOf {U V : TimeInterval I.horizon}
    (hsub : V.toFinset ⊆ U.toFinset) (hV : C.IsValleyOf (C.critInterval U) V) :
    C.IsChildValley U V := by
  have hidle := isIdleInterval_iff.mp hV.1
  rw [IsChildValley, isIdleInterval_iff]
  refine ⟨fun t ht ↦ ?_, fun hpos ↦ ?_, fun hlt_d ↦ ?_⟩
  · have hnot : t ∉ C.set (C.critInterval U) := by simpa using hidle.1 t ht
    simp [hsub ht, hnot]
  · have hmem : (⟨V.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∈ C.set (C.critInterval U) := by
      simpa using hidle.2.1 hpos
    simp [hmem]
  · have hmem : (⟨V.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∈ C.set (C.critInterval U) := by
      simpa using hidle.2.2 hlt_d
    simp [hmem]

/-- Every valley `W` strictly contained in a valley `U` (equivalently `W ⊆ U` with
`critInterval W < critInterval U`) is contained in a unique child valley `V ∈ childValleys U`. -/
theorem existsUnique_childValley_supset {U W : TimeInterval I.horizon}
    (hsub : W.toFinset ⊆ U.toFinset) (hlt : C.critInterval W < C.critInterval U) :
    ∃! V : TimeInterval I.horizon, C.IsChildValley U V ∧ W.toFinset ⊆ V.toFinset := by
  have hU_pos : 1 ≤ C.critInterval U := by omega
  have hall_idle : ∀ s ∈ W.toFinset,
      decide (s ∉ U.toFinset ∨ s ∈ C.set (C.critInterval U)) = false := by
    intro s hs
    have hsU : s ∈ U.toFinset := hsub hs
    have hsC : s ∉ C.set (C.critInterval U) := by
      intro hmem
      have h1 := (C.mem_set_iff_le_crit hU_pos s).mp hmem
      have h2 := C.crit_le_critInterval hs
      omega
    simp [hsU, hsC]
  obtain ⟨V, ⟨hV, hloV⟩, huniq⟩ := existsUnique_isIdleInterval_of_idle
    (b := fun t ↦ decide (t ∉ U.toFinset ∨ t ∈ C.set (C.critInterval U)))
    (hall_idle W.lo W.lo_mem_toFinset)
  have hW_sub_V : W.toFinset ⊆ V.toFinset := by
    have hlo_le : V.lo ≤ W.lo := ((TimeInterval.mem_toFinset_iff V).mp hloV).1
    have hhi_ge : W.hi ≤ V.hi := by
      by_contra hlt_hi
      have hlt_hi' : V.hi.val < W.hi.val := lt_of_not_ge hlt_hi
      have hlt_d : V.hi.val + 1 ≤ I.horizon := by omega
      have hnext_mem : (⟨V.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∈ W.toFinset := by
        rw [TimeInterval.mem_toFinset_iff]
        have h1 : W.lo.val ≤ V.hi.val := ((TimeInterval.mem_toFinset_iff V).mp hloV).2
        exact ⟨show W.lo.val ≤ V.hi.val + 1 by omega, show V.hi.val + 1 ≤ W.hi.val by omega⟩
      have hf := hall_idle _ hnext_mem
      have ht' := (isIdleInterval_iff.mp hV).2.2 hlt_d
      rw [hf] at ht'
      exact absurd ht' (by decide)
    intro t ht
    rw [TimeInterval.mem_toFinset_iff] at ht ⊢
    exact ⟨le_trans hlo_le ht.1, le_trans ht.2 hhi_ge⟩
  refine ⟨V, ⟨hV, hW_sub_V⟩, ?_⟩
  rintro V' ⟨hV', hW_sub_V'⟩
  exact huniq V' ⟨hV', hW_sub_V' W.lo_mem_toFinset⟩

/-- An interval `D` is a *section* of `C_c` (`main.tex:439`) if `D ∩ C_c` is nonempty and
contains only full maximal intervals of `C_c`. -/
def IsSection (c : ℕ) (D : TimeInterval I.horizon) : Prop :=
  (D.toFinset ∩ C.set c).Nonempty ∧
  (D.lo ∈ C.set c → ∀ h : 0 < D.lo.val, (⟨D.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∉
    C.set c) ∧
  (D.hi ∈ C.set c → ∀ h : D.hi.val + 1 ≤ I.horizon,
    (⟨D.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∉ C.set c)

/-- Characterization of `IsSection`. -/
theorem isSection_iff {c : ℕ} {D : TimeInterval I.horizon} :
    C.IsSection c D ↔
      (D.toFinset ∩ C.set c).Nonempty ∧
      (D.lo ∈ C.set c → ∀ h : 0 < D.lo.val,
        (⟨D.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∉ C.set c) ∧
      (D.hi ∈ C.set c → ∀ h : D.hi.val + 1 ≤ I.horizon,
        (⟨D.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∉ C.set c) := by
  exact Iff.rfl

/-- Equivalent formulation of `IsSection`: `D ∩ C_c` is nonempty and every maximal interval of
`C_c` intersecting `D` is contained in `D` (`main.tex:439`). -/
theorem isSection_iff_full_subintervals {c : ℕ} {D : TimeInterval I.horizon} :
    C.IsSection c D ↔
      (D.toFinset ∩ C.set c).Nonempty ∧
      ∀ E : TimeInterval I.horizon,
        IsBusyInterval (fun t ↦ decide (t ∈ C.set c)) E →
        (E.toFinset ∩ D.toFinset).Nonempty → E.toFinset ⊆ D.toFinset := by
  constructor
  · intro ⟨hne, hlo, hhi⟩
    refine ⟨hne, fun E hE hinter ↦ ?_⟩
    obtain ⟨t, ht⟩ := hinter
    rw [Finset.mem_inter, TimeInterval.mem_toFinset_iff, TimeInterval.mem_toFinset_iff] at ht
    have hElo : D.lo ≤ E.lo := by
      by_contra hlt
      have hlt' : E.lo.val < D.lo.val := lt_of_not_ge hlt
      have hpos : 0 < D.lo.val := by omega
      have hDlo_E : D.lo ∈ E.toFinset :=
        (TimeInterval.mem_toFinset_iff E).mpr ⟨le_of_lt hlt', le_trans ht.2.1 ht.1.2⟩
      have hprev_E : (⟨D.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∈ E.toFinset := by
        rw [TimeInterval.mem_toFinset_iff]
        have htv : D.lo.val ≤ E.hi.val := le_trans ht.2.1 ht.1.2
        exact ⟨show E.lo.val ≤ D.lo.val - 1 by omega, show D.lo.val - 1 ≤ E.hi.val by omega⟩
      have h1 : D.lo ∈ C.set c := by simpa using hE.1 D.lo hDlo_E
      have h2 : (⟨D.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∈ C.set c := by
        simpa using hE.1 _ hprev_E
      exact hlo h1 hpos h2
    have hEhi : E.hi ≤ D.hi := by
      by_contra hlt
      have hlt' : D.hi.val < E.hi.val := lt_of_not_ge hlt
      have hlt_d : D.hi.val + 1 ≤ I.horizon := by omega
      have hDhi_E : D.hi ∈ E.toFinset :=
        (TimeInterval.mem_toFinset_iff E).mpr ⟨le_trans ht.1.1 ht.2.2, le_of_lt hlt'⟩
      have hnext_E : (⟨D.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∈ E.toFinset := by
        rw [TimeInterval.mem_toFinset_iff]
        have htv : E.lo.val ≤ D.hi.val := le_trans ht.1.1 ht.2.2
        exact ⟨show E.lo.val ≤ D.hi.val + 1 by omega, show D.hi.val + 1 ≤ E.hi.val by omega⟩
      have h1 : D.hi ∈ C.set c := by simpa using hE.1 D.hi hDhi_E
      have h2 : (⟨D.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∈ C.set c := by
        simpa using hE.1 _ hnext_E
      exact hhi h1 hlt_d h2
    intro s hs
    rw [TimeInterval.mem_toFinset_iff] at hs ⊢
    exact ⟨le_trans hElo hs.1, le_trans hs.2 hEhi⟩
  · intro ⟨hne, hfull⟩
    refine ⟨hne, fun hlo hpos hprev ↦ ?_, fun hhi hlt_d hnext ↦ ?_⟩
    · obtain ⟨E, ⟨hE, hloE⟩, _⟩ := existsUnique_isBusyInterval_of_busy
        (b := fun t ↦ decide (t ∈ C.set c)) (t := D.lo) (by simpa using hlo)
      have hsub := hfull E hE ⟨D.lo, Finset.mem_inter.mpr ⟨hloE, D.lo_mem_toFinset⟩⟩
      have hElo : E.lo = D.lo :=
        le_antisymm ((TimeInterval.mem_toFinset_iff E).mp hloE).1
          ((TimeInterval.mem_toFinset_iff D).mp (hsub E.lo_mem_toFinset)).1
      have hnot : (⟨E.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∉ C.set c := by
        simpa using hE.2.1 (by rw [hElo]; exact hpos)
      have hfin : (⟨E.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) =
          ⟨D.lo.val - 1, by omega⟩ := Fin.ext (by simp [hElo])
      rw [hfin] at hnot
      exact hnot hprev
    · obtain ⟨E, ⟨hE, hhiE⟩, _⟩ := existsUnique_isBusyInterval_of_busy
        (b := fun t ↦ decide (t ∈ C.set c)) (t := D.hi) (by simpa using hhi)
      have hsub := hfull E hE ⟨D.hi, Finset.mem_inter.mpr ⟨hhiE, D.hi_mem_toFinset⟩⟩
      have hEhi : E.hi = D.hi :=
        le_antisymm ((TimeInterval.mem_toFinset_iff D).mp (hsub E.hi_mem_toFinset)).2
          ((TimeInterval.mem_toFinset_iff E).mp hhiE).2
      have hnot : (⟨E.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∉ C.set c := by
        simpa using hE.2.2 (by rw [hEhi]; exact hlt_d)
      have hfin : (⟨E.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) =
          ⟨D.hi.val + 1, by omega⟩ := Fin.ext (by simp [hEhi])
      rw [hfin] at hnot
      exact hnot hnext

/-- The left valley `V_l` of `C_c` and `D` (`main.tex:440`): the unique valley of `C_c` ending
at `min (C_c ∩ D) - 1`, if such a valley exists. -/
noncomputable def leftValley (c : ℕ) (D : TimeInterval I.horizon) :
    Option (TimeInterval I.horizon) := by
  classical
  exact if h : (D.toFinset ∩ C.set c).Nonempty then
    let tMin := (D.toFinset ∩ C.set c).min' h
    if hv : ∃ V : TimeInterval I.horizon, C.IsValleyOf c V ∧ V.hi.val + 1 = tMin.val then
      some (Classical.choose hv)
    else none
  else none

/-- The right valley `V_r` of `C_c` and `D` (`main.tex:441`): the unique valley of `C_c` starting
at `max (C_c ∩ D) + 1`, if such a valley exists. -/
noncomputable def rightValley (c : ℕ) (D : TimeInterval I.horizon) :
    Option (TimeInterval I.horizon) := by
  classical
  exact if h : (D.toFinset ∩ C.set c).Nonempty then
    let tMax := (D.toFinset ∩ C.set c).max' h
    if hv : ∃ V : TimeInterval I.horizon, C.IsValleyOf c V ∧ V.lo.val = tMax.val + 1 then
      some (Classical.choose hv)
    else none
  else none

/-- Specification of `leftValley`: if `leftValley c D = some V`, then `V` is a valley of `C_c`
ending immediately before `min (D ∩ C_c)`. -/
theorem leftValley_eq_some_iff {c : ℕ} {D V : TimeInterval I.horizon} :
    C.leftValley c D = some V ↔
      ∃ h : (D.toFinset ∩ C.set c).Nonempty,
        C.IsValleyOf c V ∧ V.hi.val + 1 = ((D.toFinset ∩ C.set c).min' h).val := by
  classical
  constructor
  · intro heq
    unfold leftValley at heq
    by_cases h : (D.toFinset ∩ C.set c).Nonempty
    · rw [dite_eq_left h] at heq
      dsimp only at heq
      by_cases hv : ∃ V' : TimeInterval I.horizon,
          C.IsValleyOf c V' ∧ V'.hi.val + 1 = ((D.toFinset ∩ C.set c).min' h).val
      · rw [dite_eq_left hv] at heq
        have hspec := Classical.choose_spec hv
        have hVeq : Classical.choose hv = V := Option.some.inj heq
        rw [← hVeq]
        exact ⟨h, hspec⟩
      · rw [dite_eq_right hv] at heq
        cases heq
    · rw [dite_eq_right h] at heq
      cases heq
  · rintro ⟨h, hV, hhi⟩
    unfold leftValley
    rw [dite_eq_left h]
    dsimp only
    have hv : ∃ V' : TimeInterval I.horizon,
        C.IsValleyOf c V' ∧ V'.hi.val + 1 = ((D.toFinset ∩ C.set c).min' h).val := ⟨V, hV, hhi⟩
    rw [dite_eq_left hv]
    congr 1
    have hspec := Classical.choose_spec hv
    by_contra hne
    have hdisj := IsIdleInterval.disjoint_of_ne hspec.1.1 hV.1 hne
    have hhi_eq : (Classical.choose hv).hi = V.hi := Fin.ext (by omega)
    exact Finset.disjoint_left.mp hdisj (Classical.choose hv).hi_mem_toFinset
      (hhi_eq ▸ V.hi_mem_toFinset)

/-- Specification of `rightValley`: if `rightValley c D = some V`, then `V` is a valley of `C_c`
starting immediately after `max (D ∩ C_c)`. -/
theorem rightValley_eq_some_iff {c : ℕ} {D V : TimeInterval I.horizon} :
    C.rightValley c D = some V ↔
      ∃ h : (D.toFinset ∩ C.set c).Nonempty,
        C.IsValleyOf c V ∧ V.lo.val = ((D.toFinset ∩ C.set c).max' h).val + 1 := by
  classical
  constructor
  · intro heq
    unfold rightValley at heq
    by_cases h : (D.toFinset ∩ C.set c).Nonempty
    · rw [dite_eq_left h] at heq
      dsimp only at heq
      by_cases hv : ∃ V' : TimeInterval I.horizon,
          C.IsValleyOf c V' ∧ V'.lo.val = ((D.toFinset ∩ C.set c).max' h).val + 1
      · rw [dite_eq_left hv] at heq
        have hspec := Classical.choose_spec hv
        have hVeq : Classical.choose hv = V := Option.some.inj heq
        rw [← hVeq]
        exact ⟨h, hspec⟩
      · rw [dite_eq_right hv] at heq
        cases heq
    · rw [dite_eq_right h] at heq
      cases heq
  · rintro ⟨h, hV, hlo⟩
    unfold rightValley
    rw [dite_eq_left h]
    dsimp only
    have hv : ∃ V' : TimeInterval I.horizon,
        C.IsValleyOf c V' ∧ V'.lo.val = ((D.toFinset ∩ C.set c).max' h).val + 1 := ⟨V, hV, hlo⟩
    rw [dite_eq_left hv]
    congr 1
    have hspec := Classical.choose_spec hv
    by_contra hne
    have hdisj := IsIdleInterval.disjoint_of_ne hspec.1.1 hV.1 hne
    have hlo_eq : (Classical.choose hv).lo = V.lo := Fin.ext (by omega)
    exact Finset.disjoint_left.mp hdisj (Classical.choose hv).lo_mem_toFinset
      (hlo_eq ▸ V.lo_mem_toFinset)

/-- If `U` is a valley with `c = critInterval U ≥ 1` and `D ⊆ U`, then any defined `leftValley`
of `C_c` and `D` is contained in `U` (and is a child valley of `U`). -/
theorem leftValley_subset_valley {U D V : TimeInterval I.horizon}
    (hU : C.IsValley U) (hU_pos : 1 ≤ C.critInterval U)
    (hDU : D.toFinset ⊆ U.toFinset) (hVl : C.leftValley (C.critInterval U) D = some V) :
    V.toFinset ⊆ U.toFinset ∧ C.IsChildValley U V := by
  obtain ⟨hne, hVof, hhi⟩ := C.leftValley_eq_some_iff.mp hVl
  set tMin := (D.toFinset ∩ C.set (C.critInterval U)).min' hne
  have htMin_U : tMin ∈ U.toFinset := hDU (Finset.mem_inter.mp (Finset.min'_mem _ hne)).1
  have hV_hi_U : V.hi ∈ U.toFinset := by
    rw [TimeInterval.mem_toFinset_iff] at htMin_U ⊢
    refine ⟨?_, by have : tMin.val ≤ U.hi.val := htMin_U.2; change V.hi.val ≤ U.hi.val; omega⟩
    by_contra hlt
    have hlt' : V.hi.val < U.lo.val := lt_of_not_ge hlt
    have hUlo_eq : U.lo.val = tMin.val := by have : U.lo.val ≤ tMin.val := htMin_U.1; omega
    have hposU : 0 < U.lo.val := by omega
    have hcrit_gt := hU.1 hposU
    have hmemC : (⟨U.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∈ C.set (C.critInterval U) :=
      (C.mem_set_iff_le_crit hU_pos _).mpr (by omega)
    have hfin : (⟨U.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) = V.hi :=
      Fin.ext (by dsimp; omega)
    rw [hfin] at hmemC
    have hnotC : V.hi ∉ C.set (C.critInterval U) := by
      simpa using (isIdleInterval_iff.mp hVof.1).1 V.hi V.hi_mem_toFinset
    exact hnotC hmemC
  have hV_val := C.isValley_and_crit_lt_of_isValleyOf hU_pos hVof
  have hsub := C.subset_isValley_of_inter hU
    ⟨V.hi, Finset.mem_inter.mpr ⟨V.hi_mem_toFinset, hV_hi_U⟩⟩ (le_of_lt hV_val.2)
  exact ⟨hsub, C.isChildValley_of_isValleyOf hsub hVof⟩

/-- Symmetric to `leftValley_subset_valley`: any defined `rightValley` of `C_c` and `D ⊆ U` is
contained in `U` and is a child valley of `U`. -/
theorem rightValley_subset_valley {U D V : TimeInterval I.horizon}
    (hU : C.IsValley U) (hU_pos : 1 ≤ C.critInterval U)
    (hDU : D.toFinset ⊆ U.toFinset) (hVr : C.rightValley (C.critInterval U) D = some V) :
    V.toFinset ⊆ U.toFinset ∧ C.IsChildValley U V := by
  obtain ⟨hne, hVof, hlo⟩ := C.rightValley_eq_some_iff.mp hVr
  set tMax := (D.toFinset ∩ C.set (C.critInterval U)).max' hne
  have htMax_U : tMax ∈ U.toFinset := hDU (Finset.mem_inter.mp (Finset.max'_mem _ hne)).1
  have hV_lo_U : V.lo ∈ U.toFinset := by
    rw [TimeInterval.mem_toFinset_iff] at htMax_U ⊢
    refine ⟨by have : U.lo.val ≤ tMax.val := htMax_U.1; change U.lo.val ≤ V.lo.val; omega, ?_⟩
    by_contra hlt
    have hlt' : U.hi.val < V.lo.val := lt_of_not_ge hlt
    have hUhi_eq : U.hi.val = tMax.val := by have : tMax.val ≤ U.hi.val := htMax_U.2; omega
    have hltU : U.hi.val + 1 ≤ I.horizon := by omega
    have hcrit_gt := hU.2 hltU
    have hmemC : (⟨U.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∈ C.set (C.critInterval U) :=
      (C.mem_set_iff_le_crit hU_pos _).mpr (by omega)
    have hfin : (⟨U.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) = V.lo :=
      Fin.ext (by dsimp; omega)
    rw [hfin] at hmemC
    have hnotC : V.lo ∉ C.set (C.critInterval U) := by
      simpa using (isIdleInterval_iff.mp hVof.1).1 V.lo V.lo_mem_toFinset
    exact hnotC hmemC
  have hV_val := C.isValley_and_crit_lt_of_isValleyOf hU_pos hVof
  have hsub := C.subset_isValley_of_inter hU
    ⟨V.lo, Finset.mem_inter.mpr ⟨V.lo_mem_toFinset, hV_lo_U⟩⟩ (le_of_lt hV_val.2)
  exact ⟨hsub, C.isChildValley_of_isValleyOf hsub hVof⟩

end CriticalSetFamily

/-- The set `J(V)` of jobs scheduled by `S` in every time slot of valley `V` (`main.tex:430`). -/
noncomputable def valleyJobs {J : Type*} [Fintype J] {I : Instance J}
    (S : Schedule I) (V : TimeInterval I.horizon) : Finset J := by
  classical
  exact Finset.univ.filter fun j ↦ ∀ t ∈ V.toFinset, S.runsAt j t

/-- Membership characterization of `valleyJobs`. -/
theorem mem_valleyJobs_iff {J : Type*} [Fintype J] {I : Instance J} {S : Schedule I}
    {V : TimeInterval I.horizon} {j : J} :
    j ∈ valleyJobs S V ↔ ∀ t ∈ V.toFinset, S.runsAt j t := by
  classical
  simp [valleyJobs]

/-- Optional valley-job count `|J(V)|` (taking `0` when `V` is `none`, `main.tex:447`). -/
noncomputable def optValleyJobsCount {J : Type*} [Fintype J] {I : Instance J}
    (S : Schedule I) : Option (TimeInterval I.horizon) → ℕ
  | none => 0
  | some V => (valleyJobs S V).card

/-- `optValleyJobsCount` on `none` is `0`. -/
theorem optValleyJobsCount_none {J : Type*} [Fintype J] {I : Instance J} (S : Schedule I) :
    optValleyJobsCount S none = 0 := by
  rfl

/-- `optValleyJobsCount` on `some V` is `(valleyJobs S V).card`. -/
theorem optValleyJobsCount_some {J : Type*} [Fintype J] {I : Instance J} (S : Schedule I)
    (V : TimeInterval I.horizon) :
    optValleyJobsCount S (some V) = (valleyJobs S V).card := by rfl

/-- At every slot `t ∈ V`, the number of busy processors in a schedule `S` is at least `|J(V)|`.
-/
theorem card_valleyJobs_le_busyCount {J : Type*} [Fintype J] {I : Instance J} {S : Schedule I}
    (V : TimeInterval I.horizon) {t : Fin (I.horizon + 1)} (ht : t ∈ V.toFinset) :
    (valleyJobs S V).card ≤ busyCount S.busyPattern t := by
  classical
  rw [busyCount_eq_card]
  refine Finset.card_le_card_of_injOn
    (fun j ↦ if h : S.runsAt j t then Classical.choose h else ⟨0, I.numProcs_pos⟩) ?_ ?_
  · intro j hj
    have hrun : S.runsAt j t := (mem_valleyJobs_iff.mp hj) t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [dite_eq_left hrun]
    have hspec := Classical.choose_spec hrun
    simp [Schedule.busyPattern_eq_isSome, hspec]
  · intro j₁ hj₁ j₂ hj₂ heq
    have hrun₁ : S.runsAt j₁ t := (mem_valleyJobs_iff.mp hj₁) t ht
    have hrun₂ : S.runsAt j₂ t := (mem_valleyJobs_iff.mp hj₂) t ht
    simp only [dite_eq_left hrun₁, dite_eq_left hrun₂] at heq
    have h1 := Classical.choose_spec hrun₁
    have h2 := Classical.choose_spec hrun₂
    rw [heq] at h1
    rw [h1] at h2
    exact Option.some.inj h2

/-! ### Lemma `lemma:valley` (`main.tex:445–478`) -/

/-- Helper for `lemma_valley`: if a job `j` runs in every slot of `E_j \ C_c` and its execution
interval intersects both `C_c ∩ D` and `C_c \ D` (for a section `D` of `C_c`), then either
`leftValley c D = some V_l` with `j ∈ J(V_l)` or `rightValley c D = some V_r` with
`j ∈ J(V_r)`. -/
private theorem job_mem_left_or_right_valley {J : Type*} [Fintype J] {I : Instance J}
    (C : CriticalSetFamily I) {S : Schedule I} {c : ℕ} {D : TimeInterval I.horizon}
    (hsec : C.IsSection c D) {j : J}
    (hrun_out : ∀ t ∈ I.execInterval j \ C.set c, S.runsAt j t)
    (hin : (I.execInterval j ∩ (C.set c ∩ D.toFinset)).Nonempty)
    (hout : (I.execInterval j ∩ (C.set c \ D.toFinset)).Nonempty) :
    (∃ V, C.leftValley c D = some V ∧ j ∈ valleyJobs S V) ∨
      (∃ V, C.rightValley c D = some V ∧ j ∈ valleyJobs S V) := by
  obtain ⟨t_in, ht_in⟩ := hin
  obtain ⟨t_out, ht_out⟩ := hout
  rw [Finset.mem_inter, Finset.mem_inter] at ht_in
  rw [Finset.mem_inter, Finset.mem_sdiff] at ht_out
  have hne : (D.toFinset ∩ C.set c).Nonempty := hsec.1
  set tMin := (D.toFinset ∩ C.set c).min' hne
  set tMax := (D.toFinset ∩ C.set c).max' hne
  have htMin_mem : tMin ∈ D.toFinset ∩ C.set c := Finset.min'_mem _ hne
  have htMax_mem : tMax ∈ D.toFinset ∩ C.set c := Finset.max'_mem _ hne
  have hnotD : ¬ (D.lo ≤ t_out ∧ t_out ≤ D.hi) := by
    intro h
    exact ht_out.2.2 ((TimeInterval.mem_toFinset_iff D).mpr h)
  rcases lt_or_ge t_out D.lo with hlt | hge
  · left
    have hlt_min : t_out < tMin := lt_of_lt_of_le hlt
      ((TimeInterval.mem_toFinset_iff D).mp (Finset.mem_inter.mp htMin_mem).1).1
    have hpos_min : 0 < tMin.val := by
      have : t_out.val < tMin.val := hlt_min
      omega
    have hprev_notC : (⟨tMin.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∉ C.set c := by
      by_cases hDlo : tMin = D.lo
      · have hDloC : D.lo ∈ C.set c := hDlo ▸ (Finset.mem_inter.mp htMin_mem).2
        have h := hsec.2.1 hDloC (by rw [← hDlo]; exact hpos_min)
        have hfin : (⟨D.lo.val - 1, by omega⟩ : Fin (I.horizon + 1)) =
            ⟨tMin.val - 1, by omega⟩ := Fin.ext (by simp [hDlo])
        rwa [← hfin]
      · intro hmemC
        have hlo_le : D.lo.val ≤ tMin.val :=
          ((TimeInterval.mem_toFinset_iff D).mp (Finset.mem_inter.mp htMin_mem).1).1
        have hlo_lt : D.lo.val < tMin.val := lt_of_le_of_ne hlo_le (fun h ↦ hDlo (Fin.ext h.symm))
        have hhi_le : tMin.val ≤ D.hi.val :=
          ((TimeInterval.mem_toFinset_iff D).mp (Finset.mem_inter.mp htMin_mem).1).2
        have hprevD : (⟨tMin.val - 1, by omega⟩ : Fin (I.horizon + 1)) ∈ D.toFinset :=
          (TimeInterval.mem_toFinset_iff D).mpr
            ⟨show D.lo.val ≤ tMin.val - 1 by omega, show tMin.val - 1 ≤ D.hi.val by omega⟩
        have hle := Finset.min'_le (D.toFinset ∩ C.set c) ⟨tMin.val - 1, by omega⟩
          (Finset.mem_inter.mpr ⟨hprevD, hmemC⟩)
        change tMin.val ≤ tMin.val - 1 at hle
        omega
    obtain ⟨V, ⟨hV_idle, hprev_V⟩, _⟩ := existsUnique_isIdleInterval_of_idle
      (b := fun t ↦ decide (t ∈ C.set c)) (t := ⟨tMin.val - 1, by omega⟩)
      (by simpa using hprev_notC)
    have hV_hi : V.hi.val + 1 = tMin.val := by
      have hhi_ge : tMin.val - 1 ≤ V.hi.val := ((TimeInterval.mem_toFinset_iff V).mp hprev_V).2
      have hhi_lt : V.hi.val < tMin.val := by
        by_contra hge'
        have htMin_V : tMin ∈ V.toFinset := by
          rw [TimeInterval.mem_toFinset_iff]
          have hlo_le : V.lo.val ≤ tMin.val - 1 := ((TimeInterval.mem_toFinset_iff V).mp hprev_V).1
          exact ⟨show V.lo.val ≤ tMin.val by omega, show tMin.val ≤ V.hi.val by omega⟩
        have hnot : tMin ∉ C.set c := by simpa using (isIdleInterval_iff.mp hV_idle).1 tMin htMin_V
        exact hnot (Finset.mem_inter.mp htMin_mem).2
      omega
    have hV_lo_gt : t_out.val < V.lo.val := by
      by_contra hle'
      have ht_out_V : t_out ∈ V.toFinset := by
        rw [TimeInterval.mem_toFinset_iff]
        have h1 : t_out.val ≤ tMin.val - 1 := by
          have : t_out.val < tMin.val := hlt_min
          omega
        exact ⟨show V.lo.val ≤ t_out.val by omega, show t_out.val ≤ V.hi.val by omega⟩
      have hnot : t_out ∉ C.set c := by simpa using (isIdleInterval_iff.mp hV_idle).1 t_out ht_out_V
      exact hnot ht_out.2.1
    have hVof : C.IsValleyOf c V := ⟨hV_idle, by omega, by omega⟩
    have hVl : C.leftValley c D = some V := C.leftValley_eq_some_iff.mpr ⟨hne, hVof, hV_hi⟩
    refine ⟨V, hVl, mem_valleyJobs_iff.mpr fun s hs ↦ ?_⟩
    have hs_notC : s ∉ C.set c := by simpa using (isIdleInterval_iff.mp hV_idle).1 s hs
    have hs_E : s ∈ I.execInterval j := by
      rw [Instance.mem_execInterval_iff]
      have h1 := (Instance.mem_execInterval_iff I).mp ht_out.1
      have h2 := (Instance.mem_execInterval_iff I).mp ht_in.1
      have h3 := (TimeInterval.mem_toFinset_iff V).mp hs
      have htMin_le : tMin ≤ t_in :=
        Finset.min'_le _ t_in (Finset.mem_inter.mpr ⟨ht_in.2.2, ht_in.2.1⟩)
      have hlo_v : V.lo.val ≤ s.val := h3.1
      have hhi_v : s.val ≤ V.hi.val := h3.2
      have hmin_in : tMin.val ≤ t_in.val := htMin_le
      have hr : I.release j ≤ t_out.val := h1.1
      have hd : t_in.val ≤ I.deadline j := h2.2
      exact ⟨show I.release j ≤ s.val by omega, show s.val ≤ I.deadline j by omega⟩
    exact hrun_out s (Finset.mem_sdiff.mpr ⟨hs_E, hs_notC⟩)
  · right
    have hgt_hi : D.hi < t_out := lt_of_not_ge fun hle ↦ hnotD ⟨hge, hle⟩
    have hgt_max : tMax < t_out := lt_of_le_of_lt
      ((TimeInterval.mem_toFinset_iff D).mp (Finset.mem_inter.mp htMax_mem).1).2 hgt_hi
    have hlt_d : tMax.val + 1 ≤ I.horizon := by
      have : tMax.val < t_out.val := hgt_max
      omega
    have hnext_notC : (⟨tMax.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∉ C.set c := by
      by_cases hDhi : tMax = D.hi
      · have hDhiC : D.hi ∈ C.set c := hDhi ▸ (Finset.mem_inter.mp htMax_mem).2
        have h := hsec.2.2 hDhiC (by rw [← hDhi]; exact hlt_d)
        have hfin : (⟨D.hi.val + 1, by omega⟩ : Fin (I.horizon + 1)) =
            ⟨tMax.val + 1, by omega⟩ := Fin.ext (by simp [hDhi])
        rwa [← hfin]
      · intro hmemC
        have hhi_le : tMax.val ≤ D.hi.val :=
          ((TimeInterval.mem_toFinset_iff D).mp (Finset.mem_inter.mp htMax_mem).1).2
        have hhi_lt : tMax.val < D.hi.val := lt_of_le_of_ne hhi_le (fun h ↦ hDhi (Fin.ext h))
        have hlo_le : D.lo.val ≤ tMax.val :=
          ((TimeInterval.mem_toFinset_iff D).mp (Finset.mem_inter.mp htMax_mem).1).1
        have hnextD : (⟨tMax.val + 1, by omega⟩ : Fin (I.horizon + 1)) ∈ D.toFinset :=
          (TimeInterval.mem_toFinset_iff D).mpr
            ⟨show D.lo.val ≤ tMax.val + 1 by omega, show tMax.val + 1 ≤ D.hi.val by omega⟩
        have hle := Finset.le_max' (D.toFinset ∩ C.set c) ⟨tMax.val + 1, by omega⟩
          (Finset.mem_inter.mpr ⟨hnextD, hmemC⟩)
        change tMax.val + 1 ≤ tMax.val at hle
        omega
    obtain ⟨V, ⟨hV_idle, hnext_V⟩, _⟩ := existsUnique_isIdleInterval_of_idle
      (b := fun t ↦ decide (t ∈ C.set c)) (t := ⟨tMax.val + 1, by omega⟩)
      (by simpa using hnext_notC)
    have hV_lo : V.lo.val = tMax.val + 1 := by
      have hlo_le : V.lo.val ≤ tMax.val + 1 := ((TimeInterval.mem_toFinset_iff V).mp hnext_V).1
      have hlo_gt : tMax.val < V.lo.val := by
        by_contra hle'
        have htMax_V : tMax ∈ V.toFinset := by
          rw [TimeInterval.mem_toFinset_iff]
          have hhi_ge : tMax.val + 1 ≤ V.hi.val := ((TimeInterval.mem_toFinset_iff V).mp hnext_V).2
          exact ⟨show V.lo.val ≤ tMax.val by omega, show tMax.val ≤ V.hi.val by omega⟩
        have hnot : tMax ∉ C.set c := by simpa using (isIdleInterval_iff.mp hV_idle).1 tMax htMax_V
        exact hnot (Finset.mem_inter.mp htMax_mem).2
      omega
    have hV_hi_lt : V.hi.val < t_out.val := by
      by_contra hge'
      have ht_out_V : t_out ∈ V.toFinset := by
        rw [TimeInterval.mem_toFinset_iff]
        have h1 : tMax.val + 1 ≤ t_out.val := by
          have : tMax.val < t_out.val := hgt_max
          omega
        exact ⟨show V.lo.val ≤ t_out.val by omega, show t_out.val ≤ V.hi.val by omega⟩
      have hnot : t_out ∉ C.set c := by simpa using (isIdleInterval_iff.mp hV_idle).1 t_out ht_out_V
      exact hnot ht_out.2.1
    have hVof : C.IsValleyOf c V := ⟨hV_idle, by omega, by omega⟩
    have hVr : C.rightValley c D = some V := C.rightValley_eq_some_iff.mpr ⟨hne, hVof, hV_lo⟩
    refine ⟨V, hVr, mem_valleyJobs_iff.mpr fun s hs ↦ ?_⟩
    have hs_notC : s ∉ C.set c := by simpa using (isIdleInterval_iff.mp hV_idle).1 s hs
    have hs_E : s ∈ I.execInterval j := by
      rw [Instance.mem_execInterval_iff]
      have h1 := (Instance.mem_execInterval_iff I).mp ht_in.1
      have h2 := (Instance.mem_execInterval_iff I).mp ht_out.1
      have h3 := (TimeInterval.mem_toFinset_iff V).mp hs
      have htMax_ge : t_in ≤ tMax :=
        Finset.le_max' _ t_in (Finset.mem_inter.mpr ⟨ht_in.2.2, ht_in.2.1⟩)
      have hlo_v : V.lo.val ≤ s.val := h3.1
      have hhi_v : s.val ≤ V.hi.val := h3.2
      have hin_max : t_in.val ≤ tMax.val := htMax_ge
      have hr : I.release j ≤ t_in.val := h1.1
      have hd : t_out.val ≤ I.deadline j := h2.2
      exact ⟨show I.release j ≤ s.val by omega, show s.val ≤ I.deadline j by omega⟩
    exact hrun_out s (Finset.mem_sdiff.mpr ⟨hs_E, hs_notC⟩)

/-- **Lemma `lemma:valley`** (`main.tex:445–478`): for any active critical set `C_c`, section
`D` of `C_c`, and `δ ≥ 1`, if `φ(C_c ∩ D) ≤ c - δ`, then at least one of the left or right
valley `V_l`, `V_r` of `C_c` and `D` exists and `|J(V_l)| + |J(V_r)| ≥ δ`. -/
theorem lemma_valley {J : Type*} [Fintype J] (I : Instance J)
    (hfeas : Schedule.InstanceFeasible I) (C : CriticalSetFamily I)
    {c δ : ℕ} (hc1 : 1 ≤ c) (hcm : c ≤ maxBusyCount (pltrSchedule I).busyPattern)
    (hδ : 1 ≤ δ) {D : TimeInterval I.horizon} (hsec : C.IsSection c D)
    (hdens : I.density (C.set c ∩ D.toFinset) ≤ (c : ℝ) - (δ : ℝ)) :
    ((C.leftValley c D).isSome ∨ (C.rightValley c D).isSome) ∧
      δ ≤ optValleyJobsCount (pltrSchedule I) (C.leftValley c D) +
          optValleyJobsCount (pltrSchedule I) (C.rightValley c D) := by
  classical
  have htf := theorem_feasibility I hfeas
  set S := pltrSchedule I
  set CD : Finset (Fin (I.horizon + 1)) := C.set c ∩ D.toFinset
  have hCD_ne : CD.Nonempty := by
    dsimp only [CD]
    rw [Finset.inter_comm]
    exact hsec.1
  have hCD_pos : 0 < CD.card := hCD_ne.card_pos
  have hCD_pos_real : (0 : ℝ) < (CD.card : ℝ) := by exact_mod_cast hCD_pos
  have hδ_le_c : δ ≤ c := by
    have hnn := I.density_nonneg CD
    have : (0 : ℝ) ≤ (c : ℝ) - (δ : ℝ) := le_trans hnn hdens
    have : (δ : ℝ) ≤ (c : ℝ) := by linarith
    exact_mod_cast this
  have hfv_le_nat : I.fv CD ≤ (c - δ) * CD.card := by
    rw [Instance.density_eq_div, div_le_iff₀ hCD_pos_real] at hdens
    have hcast : ((c - δ : ℕ) : ℝ) = (c : ℝ) - (δ : ℝ) := by
      rw [Nat.cast_sub hδ_le_c]
    have hreal : (I.fv CD : ℝ) ≤ ((c - δ : ℕ) : ℝ) * (CD.card : ℝ) := by
      rw [hcast]
      exact hdens
    exact_mod_cast hreal
  have hvol_ge : (c - 1) * CD.card ≤ S.vol CD := by
    rw [htf.1.vol_eq_sum_busyCount]
    calc (c - 1) * CD.card
        = ∑ _t ∈ CD, (c - 1) := by simp [mul_comm]
      _ ≤ ∑ t ∈ CD, busyCount S.busyPattern t :=
        Finset.sum_le_sum fun t ht ↦ C.vol_ge c t (Finset.mem_inter.mp ht).1
  let J_uv : Finset J := Finset.univ.filter fun j ↦ 0 < S.uvJob j CD
  let J_val : Finset J :=
    (match C.leftValley c D with | none => ∅ | some V => valleyJobs S V) ∪
    (match C.rightValley c D with | none => ∅ | some V => valleyJobs S V)
  have hJ_val_card_le : J_val.card ≤
      optValleyJobsCount S (C.leftValley c D) + optValleyJobsCount S (C.rightValley c D) := by
    calc J_val.card
        ≤ (match C.leftValley c D with | none => ∅ | some V => valleyJobs S V).card +
            (match C.rightValley c D with | none => ∅ | some V => valleyJobs S V).card :=
          Finset.card_union_le _ _
      _ = optValleyJobsCount S (C.leftValley c D) + optValleyJobsCount S (C.rightValley c D) := by
          cases C.leftValley c D <;> cases C.rightValley c D <;> rfl
  suffices hcard_J_val : δ ≤ J_val.card by
    have hsum_ge : δ ≤ optValleyJobsCount S (C.leftValley c D) +
        optValleyJobsCount S (C.rightValley c D) := le_trans hcard_J_val hJ_val_card_le
    refine ⟨?_, hsum_ge⟩
    by_contra hboth
    push Not at hboth
    have hl : C.leftValley c D = none := Option.not_isSome_iff_eq_none.mp hboth.1
    have hr : C.rightValley c D = none := Option.not_isSome_iff_eq_none.mp hboth.2
    rw [hl, hr, optValleyJobsCount_none] at hsum_ge
    omega
  have hJuv_sub_Jval : J_uv ⊆ J_val := by
    intro j hj
    have huv_pos : 0 < S.uvJob j CD := (Finset.mem_filter.mp hj).2
    have hvol_pos : 0 < S.volJob j CD := by
      rw [Schedule.uvJob_eq_sub] at huv_pos
      omega
    have hvol_C_pos : 0 < S.volJob j (C.set c) := by
      have hsub : CD.filter (fun t ↦ S.runsAt j t) ⊆ (C.set c).filter (fun t ↦ S.runsAt j t) :=
        Finset.filter_subset_filter _ Finset.inter_subset_left
      have hle : S.volJob j CD ≤ S.volJob j (C.set c) := by
        rw [Schedule.volJob_eq_card, Schedule.volJob_eq_card]
        exact Finset.card_le_card hsub
      omega
    have hfv_C_j : I.fvJob j (C.set c) = S.volJob j (C.set c) :=
      (htf.1.fv_eq_vol_iff.mp (C.fv_eq_vol c)) j
    have hrun_out : ∀ t ∈ I.execInterval j \ C.set c, S.runsAt j t := by
      rcases htf.1.fvJob_eq_volJob_iff.mp hfv_C_j with h0 | hall
      · omega
      · exact hall
    have hin : (I.execInterval j ∩ CD).Nonempty := by
      rw [Schedule.volJob_eq_card] at hvol_pos
      obtain ⟨t, ht⟩ := Finset.card_pos.mp hvol_pos
      simp only [Finset.mem_filter] at ht
      obtain ⟨k, hk⟩ := ht.2
      exact ⟨t, Finset.mem_inter.mpr ⟨htf.1.in_exec k t j hk, ht.1⟩⟩
    have hout : (I.execInterval j ∩ (C.set c \ D.toFinset)).Nonempty := by
      have hne_fv : I.fvJob j CD ≠ S.volJob j CD := by
        rw [Schedule.uvJob_eq_sub] at huv_pos
        omega
      have hnot_all : ¬ ∀ t ∈ I.execInterval j \ CD, S.runsAt j t := by
        intro hall
        exact hne_fv (htf.1.fvJob_eq_volJob_iff.mpr (Or.inr hall))
      push Not at hnot_all
      obtain ⟨t, ht_sdiff, hnot_run⟩ := hnot_all
      rw [Finset.mem_sdiff] at ht_sdiff
      have ht_C : t ∈ C.set c := by
        by_contra hnotC
        exact hnot_run (hrun_out t (Finset.mem_sdiff.mpr ⟨ht_sdiff.1, hnotC⟩))
      have ht_notD : t ∉ D.toFinset := fun htD ↦
        ht_sdiff.2 (Finset.mem_inter.mpr ⟨ht_C, htD⟩)
      exact ⟨t, Finset.mem_inter.mpr ⟨ht_sdiff.1, Finset.mem_sdiff.mpr ⟨ht_C, ht_notD⟩⟩⟩
    rcases job_mem_left_or_right_valley C hsec hrun_out hin hout with
      ⟨V, hVl, hjV⟩ | ⟨V, hVr, hjV⟩
    · apply Finset.mem_union_left
      simpa [hVl] using hjV
    · apply Finset.mem_union_right
      simpa [hVr] using hjV
  have huv_eq_sum : S.uv CD = ∑ j ∈ J_uv, S.uvJob j CD := by
    rw [Schedule.uv_eq_sum]
    symm
    refine Finset.sum_subset (Finset.subset_univ J_uv) fun j _ hnot ↦ ?_
    simp only [J_uv, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hnot
    exact hnot
  have huv_le_card_j : ∀ j : J, S.uvJob j CD ≤ CD.card := fun j ↦ by
    rw [Schedule.uvJob_eq_sub]
    exact le_trans (Nat.sub_le _ _) (S.volJob_le_card j CD)
  have huv_le_card : S.uv CD ≤ J_uv.card * CD.card := by
    rw [huv_eq_sum]
    calc ∑ j ∈ J_uv, S.uvJob j CD
        ≤ ∑ _j ∈ J_uv, CD.card := Finset.sum_le_sum fun j _ ↦ huv_le_card_j j
      _ = J_uv.card * CD.card := by simp
  have hadd := htf.1.fv_add_uv_eq_vol CD
  rcases lt_or_eq_of_le hvol_ge with hstrict | heq_vol
  · have huv_gt : (δ - 1) * CD.card < S.uv CD := by
      have h1 : (c - δ) * CD.card + (δ - 1) * CD.card = (c - 1) * CD.card := by
        rw [← Nat.add_mul]
        congr 1
        omega
      omega
    have hlt_card : δ - 1 < J_uv.card := by
      by_contra hle
      have : J_uv.card * CD.card ≤ (δ - 1) * CD.card :=
        Nat.mul_le_mul_right CD.card (not_lt.mp hle)
      omega
    exact le_trans (by omega) (Finset.card_le_card hJuv_sub_Jval)
  · have huv_ge : (δ - 1) * CD.card ≤ S.uv CD := by
      have h1 : (c - δ) * CD.card + (δ - 1) * CD.card = (c - 1) * CD.card := by
        rw [← Nat.add_mul]
        congr 1
        omega
      omega
    have hcard_ge : δ - 1 ≤ J_uv.card := by
      by_contra hlt
      have : J_uv.card * CD.card < (δ - 1) * CD.card :=
        Nat.mul_lt_mul_of_pos_right (not_le.mp hlt) hCD_pos
      omega
    by_cases hgt_card : δ ≤ J_uv.card
    · exact le_trans hgt_card (Finset.card_le_card hJuv_sub_Jval)
    · have hJuv_eq : J_uv.card = δ - 1 := by omega
      have huv_eq_max : ∑ j ∈ J_uv, S.uvJob j CD = ∑ _j ∈ J_uv, CD.card := by
        have h1 : ∑ _j ∈ J_uv, CD.card = J_uv.card * CD.card := by simp
        rw [← huv_eq_sum, h1, hJuv_eq]
        rw [hJuv_eq] at huv_le_card
        omega
      have hall_run_CD : ∀ j ∈ J_uv, ∀ t ∈ CD, S.runsAt j t := by
        intro j hj
        have huv_j_eq : S.uvJob j CD = CD.card :=
          (Finset.sum_eq_sum_iff_of_le fun j' _ ↦ huv_le_card_j j').mp huv_eq_max j hj
        have hvol_j_eq : S.volJob j CD = CD.card := by
          have hle := S.volJob_le_card j CD
          rw [Schedule.uvJob_eq_sub] at huv_j_eq
          omega
        rw [Schedule.volJob_eq_card] at hvol_j_eq
        have heq_f := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ CD)
          (le_of_eq hvol_j_eq.symm)
        intro t ht
        rw [← heq_f, Finset.mem_filter] at ht
        exact ht.2
      have hvol_CD_pt : ∀ t ∈ CD, busyCount S.busyPattern t = c - 1 := by
        have hsum_eq : ∑ _t ∈ CD, (c - 1) = ∑ t ∈ CD, busyCount S.busyPattern t := by
          rw [← htf.1.vol_eq_sum_busyCount, ← heq_vol]
          simp [mul_comm]
        intro t ht
        exact ((Finset.sum_eq_sum_iff_of_le fun s hs ↦
          C.vol_ge c s (Finset.mem_inter.mp hs).1).mp hsum_eq t ht).symm
      set C_rem : Finset (Fin (I.horizon + 1)) := C.set c \ D.toFinset
      have hex_extra : ∃ j₀ : J, j₀ ∉ J_uv ∧ 0 < S.volJob j₀ C_rem ∧
          (I.execInterval j₀ ∩ CD).Nonempty := by
        by_contra hno
        push Not at hno
        have hfv_rem : I.fv C_rem = S.vol C_rem := by
          rw [htf.1.fv_eq_vol_iff]
          intro j
          rw [htf.1.fvJob_eq_volJob_iff]
          by_cases hj_in : j ∈ J_uv
          · right
            intro t ht
            rw [Finset.mem_sdiff] at ht
            by_cases htC : t ∈ C.set c
            · have htD : t ∈ D.toFinset := by
                by_contra hnotD
                exact ht.2 (Finset.mem_sdiff.mpr ⟨htC, hnotD⟩)
              exact hall_run_CD j hj_in t (Finset.mem_inter.mpr ⟨htC, htD⟩)
            · have hfv_C_j : I.fvJob j (C.set c) = S.volJob j (C.set c) :=
                (htf.1.fv_eq_vol_iff.mp (C.fv_eq_vol c)) j
              have hvol_pos : 0 < S.volJob j (C.set c) := by
                have h1 : 0 < S.volJob j CD := by
                  have := (Finset.mem_filter.mp hj_in).2
                  rw [Schedule.uvJob_eq_sub] at this
                  omega
                have hle : S.volJob j CD ≤ S.volJob j (C.set c) := by
                  rw [Schedule.volJob_eq_card, Schedule.volJob_eq_card]
                  exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)
                omega
              rcases htf.1.fvJob_eq_volJob_iff.mp hfv_C_j with h0 | hall
              · omega
              · exact hall t (Finset.mem_sdiff.mpr ⟨ht.1, htC⟩)
          · by_cases hrem0 : S.volJob j C_rem = 0
            · exact Or.inl hrem0
            · right
              have hrem_pos : 0 < S.volJob j C_rem := Nat.pos_of_ne_zero hrem0
              have hdisj_CD : I.execInterval j ∩ CD = ∅ := hno j hj_in hrem_pos
              have hvol_C_pos : 0 < S.volJob j (C.set c) := by
                have hle : S.volJob j C_rem ≤ S.volJob j (C.set c) := by
                  rw [Schedule.volJob_eq_card, Schedule.volJob_eq_card]
                  exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
                omega
              have hfv_C_j : I.fvJob j (C.set c) = S.volJob j (C.set c) :=
                (htf.1.fv_eq_vol_iff.mp (C.fv_eq_vol c)) j
              rcases htf.1.fvJob_eq_volJob_iff.mp hfv_C_j with h0 | hall
              · omega
              · intro t ht
                rw [Finset.mem_sdiff] at ht
                have ht_notC : t ∉ C.set c := by
                  intro htC
                  have htD : t ∈ D.toFinset := by
                    by_contra hnotD
                    exact ht.2 (Finset.mem_sdiff.mpr ⟨htC, hnotD⟩)
                  have hmem : t ∈ I.execInterval j ∩ CD :=
                    Finset.mem_inter.mpr ⟨ht.1, Finset.mem_inter.mpr ⟨htC, htD⟩⟩
                  rw [hdisj_CD] at hmem
                  exact Finset.notMem_empty t hmem
                exact hall t (Finset.mem_sdiff.mpr ⟨ht.1, ht_notC⟩)
        have hsub_succ : C.set (c + 1) ⊆ C_rem := by
          intro t ht
          refine Finset.mem_sdiff.mpr ⟨C.antitone c (c + 1) hc1 (Nat.le_succ c) ht, ?_⟩
          intro htD
          have h1 : c ≤ busyCount S.busyPattern t := by
            simpa only [Nat.add_sub_cancel] using C.vol_ge (c + 1) t ht
          have h2 := hvol_CD_pt t (Finset.mem_inter.mpr
            ⟨C.antitone c (c + 1) hc1 (Nat.le_succ c) ht, htD⟩)
          omega
        have heng_rem : ∀ (p : Fin I.numProcs) (t : Fin (I.horizon + 1)),
            p.val + 1 = c → IsEngagement (S.busyPattern p) t → t ∈ C_rem := by
          intro p t hp heng
          refine Finset.mem_sdiff.mpr ⟨hp ▸ C.engagements_mem p t heng, ?_⟩
          intro htD
          have h1 : c ≤ busyCount S.busyPattern t := by
            have := (htf.2.1.busy_iff_lt_busyCount p t).mp heng.1
            omega
          have h2 := hvol_CD_pt t (Finset.mem_inter.mpr
            ⟨hp ▸ C.engagements_mem p t heng, htD⟩)
          omega
        have hvol_rem : ∀ t ∈ C_rem, c - 1 ≤ busyCount S.busyPattern t := fun t ht ↦
          C.vol_ge c t (Finset.mem_sdiff.mp ht).1
        have hdens_le := C.density_max c hc1 hcm C_rem hsub_succ heng_rem hfv_rem hvol_rem
        obtain ⟨t_eng, ht_eng⟩ := exists_engagement_of_le_maxBusyCount htf.2.1 hc1 hcm
        have hcm_lt : c - 1 < I.numProcs :=
          lt_of_lt_of_le (by omega) (maxBusyCount_le S.busyPattern)
        have ht_eng_C : t_eng ∈ C.set c := by
          have hp_eq : (⟨c - 1, hcm_lt⟩ : Fin I.numProcs).val + 1 = c := by dsimp; omega
          simpa only [hp_eq] using C.engagements_mem ⟨c - 1, hcm_lt⟩ t_eng ht_eng
        have ht_eng_rem : t_eng ∈ C_rem := by
          refine Finset.mem_sdiff.mpr ⟨ht_eng_C, ?_⟩
          intro htD
          have h1 : c ≤ busyCount S.busyPattern t_eng := by
            have := (htf.2.1.busy_iff_lt_busyCount _ t_eng).mp ht_eng.1
            dsimp at this
            omega
          have h2 := hvol_CD_pt t_eng (Finset.mem_inter.mpr ⟨ht_eng_C, htD⟩)
          omega
        have hCrem_pos : 0 < C_rem.card := Finset.card_pos.mpr ⟨t_eng, ht_eng_rem⟩
        have hpart : C_rem ∪ CD = C.set c := by
          ext t
          simp only [C_rem, CD, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          tauto
        have hdisj_part : Disjoint C_rem CD := by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          exact (Finset.mem_sdiff.mp ht1).2 (Finset.mem_inter.mp ht2).2
        have hcard_part : C_rem.card + CD.card = (C.set c).card := by
          rw [← Finset.card_union_of_disjoint hdisj_part, hpart]
        have hvol_part : S.vol C_rem + S.vol CD = S.vol (C.set c) := by
          rw [htf.1.vol_eq_sum_busyCount, htf.1.vol_eq_sum_busyCount, htf.1.vol_eq_sum_busyCount,
            ← Finset.sum_union hdisj_part, hpart]
        have hvol_C_gt : (c - 1) * (C.set c).card < S.vol (C.set c) := by
          rw [htf.1.vol_eq_sum_busyCount]
          have h1 : ∑ _t ∈ C.set c, (c - 1) = (c - 1) * (C.set c).card := by simp [mul_comm]
          rw [← h1]
          refine Finset.sum_lt_sum (fun t ht ↦ C.vol_ge c t ht) ⟨t_eng, ht_eng_C, ?_⟩
          have := (htf.2.1.busy_iff_lt_busyCount _ t_eng).mp ht_eng.1
          dsimp at this
          omega
        have hC_pos_real : (0 : ℝ) < ((C.set c).card : ℝ) := by
          have : 0 < (C.set c).card := by omega
          exact_mod_cast this
        have hCrem_pos_real : (0 : ℝ) < (C_rem.card : ℝ) := by exact_mod_cast hCrem_pos
        rw [Instance.density_eq_div, Instance.density_eq_div, hfv_rem, C.fv_eq_vol c,
          div_le_div_iff₀ hCrem_pos_real hC_pos_real] at hdens_le
        have hnat_le : S.vol C_rem * (C.set c).card ≤ S.vol (C.set c) * C_rem.card := by
          exact_mod_cast hdens_le
        have hcross : S.vol (C.set c) * C_rem.card < S.vol C_rem * (C.set c).card := by
          have h1 : (c - 1) * (C.set c).card * CD.card < S.vol (C.set c) * CD.card :=
            Nat.mul_lt_mul_of_pos_right hvol_C_gt hCD_pos
          have h2 : S.vol C_rem * (C.set c).card + (c - 1) * CD.card * (C.set c).card =
              S.vol (C.set c) * (C.set c).card := by
            rw [← Nat.add_mul, heq_vol, hvol_part]
          have h3 : S.vol (C.set c) * C_rem.card + S.vol (C.set c) * CD.card =
              S.vol (C.set c) * (C.set c).card := by
            rw [← Nat.mul_add, hcard_part]
          have h4 : (c - 1) * CD.card * (C.set c).card = (c - 1) * (C.set c).card * CD.card := by
            ring
          omega
        omega
      obtain ⟨j₀, hj₀_not, hj₀_rem_pos, hj₀_in⟩ := hex_extra
      have hj₀_val : j₀ ∈ J_val := by
        have hvol_C_pos : 0 < S.volJob j₀ (C.set c) := by
          have hle : S.volJob j₀ C_rem ≤ S.volJob j₀ (C.set c) := by
            rw [Schedule.volJob_eq_card, Schedule.volJob_eq_card]
            exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
          omega
        have hfv_C_j : I.fvJob j₀ (C.set c) = S.volJob j₀ (C.set c) :=
          (htf.1.fv_eq_vol_iff.mp (C.fv_eq_vol c)) j₀
        have hrun_out : ∀ t ∈ I.execInterval j₀ \ C.set c, S.runsAt j₀ t := by
          rcases htf.1.fvJob_eq_volJob_iff.mp hfv_C_j with h0 | hall
          · omega
          · exact hall
        have hj₀_out : (I.execInterval j₀ ∩ C_rem).Nonempty := by
          rw [Schedule.volJob_eq_card] at hj₀_rem_pos
          obtain ⟨t, ht⟩ := Finset.card_pos.mp hj₀_rem_pos
          simp only [Finset.mem_filter] at ht
          obtain ⟨k, hk⟩ := ht.2
          exact ⟨t, Finset.mem_inter.mpr ⟨htf.1.in_exec k t j₀ hk, ht.1⟩⟩
        rcases job_mem_left_or_right_valley C hsec hrun_out hj₀_in hj₀_out with
          ⟨V, hVl, hjV⟩ | ⟨V, hVr, hjV⟩
        · apply Finset.mem_union_left
          simpa [hVl] using hjV
        · apply Finset.mem_union_right
          simpa [hVr] using hjV
      have hsub_ins : insert j₀ J_uv ⊆ J_val :=
        Finset.insert_subset_iff.mpr ⟨hj₀_val, hJuv_sub_Jval⟩
      have hcard_ins := Finset.card_le_card hsub_ins
      rw [Finset.card_insert_of_notMem hj₀_not, hJuv_eq] at hcard_ins
      omega

attribute [nolint defsWithUnderscore]
  CriticalSetFamily.IsValley CriticalSetFamily.instDecidableIsValley
  CriticalSetFamily.IsValleyOf CriticalSetFamily.instDecidableIsValleyOf
  CriticalSetFamily.IsChildValley CriticalSetFamily.instDecidableIsChildValley
  CriticalSetFamily.childValleys CriticalSetFamily.IsSection
  CriticalSetFamily.leftValley CriticalSetFamily.rightValley
  valleyJobs optValleyJobsCount

end Papers.arxiv_2307_00949

end
