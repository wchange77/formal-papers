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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Greedy Minimum-Energy Scheduling (`arXiv:2307.00949`)

Core types, schedules, power-state energy costs, discrete intervals, the stair property
(Definition `def:stair_property`, `main.tex:216–219`), volume measures (`main.tex:299–312`),
density, peak density, deficiency, and excess (`main.tex:320–333`), and processor-engagement
predicates (`main.tex:353–356`) for Gunther Bidlingmaier, *Greedy Minimum-Energy Scheduling*
(`arXiv:2307.00949`).

## Main definitions

- `Instance`: a multi-processor minimum-energy deadline scheduling instance.
- `TimeInterval`: nonempty discrete subinterval `[lo, hi] ⊆ {0, ..., d}`.
- `Schedule`, `Schedule.IsFeasible`, `Schedule.IsBoundedFeasible`: feasible schedules and
  solutions to *deadline-scheduling-with-processor-bounds*.
- `HasStairProperty`: stair-property predicate (`def:stair_property`).
- `IsBusyInterval`, `IsIdleInterval`, `IsEngagement`: inclusion-maximal busy/idle intervals
  and engagement time slots.
- `onCost`, `offCost`, `powerCost`, `optPowerState`, `procCost`, `totalCost`: physical
  on/off energy cost model.
- `Schedule.volJob`, `Instance.fvJob`, `Schedule.uvJob`, `Instance.pvJob`,
  `Instance.density`, `Instance.peakDensity`, `Instance.deficiency`, `Instance.excess`.
-/

public section

namespace Papers.arxiv_2307_00949

/-! ### Scheduling Instances and Discrete Time Intervals -/

/-- A multi-processor minimum-energy deadline scheduling instance with `numProcs ≥ 1` parallel
processors, discrete time horizon `T = {0, ..., horizon}`, turn-on energy `turnOnCost ≥ 0`,
and jobs indexed by `J` with release times, deadlines, and processing volumes (`main.tex:172–187`).
-/
@[ext]
structure Instance (J : Type*) where
  /-- Number of parallel processors `m ≥ 1`. -/
  numProcs : ℕ
  /-- At least one processor is available. -/
  numProcs_pos : 1 ≤ numProcs
  /-- Last deadline `d`, defining discrete time slots `T = {0, ..., d}`. -/
  horizon : ℕ
  /-- Turn-on energy cost `q ≥ 0`. -/
  turnOnCost : ℝ
  /-- Turn-on energy cost is nonnegative. -/
  turnOnCost_nonneg : 0 ≤ turnOnCost
  /-- Release time `r_j` of job `j`. -/
  release : J → ℕ
  /-- Deadline `d_j` of job `j`. -/
  deadline : J → ℕ
  /-- Processing volume `p_j` of job `j`. -/
  procVol : J → ℕ
  /-- Each job's release time is at most its deadline. -/
  release_le_deadline : ∀ j, release j ≤ deadline j
  /-- Each job's deadline lies within `{0, ..., horizon}`. -/
  deadline_le_horizon : ∀ j, deadline j ≤ horizon

namespace Instance

variable {J : Type*} (I : Instance J)

/-- Execution interval `E_j = [r_j, d_j] ⊆ T` of job `j` (`main.tex:174`). -/
def execInterval (j : J) : Finset (Fin (I.horizon + 1)) :=
  Finset.univ.filter fun t ↦ I.release j ≤ t.val ∧ t.val ≤ I.deadline j

/-- Membership characterization for `execInterval`. -/
theorem mem_execInterval_iff {j : J} {t : Fin (I.horizon + 1)} :
    t ∈ I.execInterval j ↔ I.release j ≤ t.val ∧ t.val ≤ I.deadline j := by
  simp [execInterval]

/-- Execution intervals are order-convex. -/
theorem mem_execInterval_of_le_of_le {j : J} {t₁ t₂ t : Fin (I.horizon + 1)}
    (h₁ : t₁ ∈ I.execInterval j) (h₂ : t₂ ∈ I.execInterval j) (hle₁ : t₁ ≤ t) (hle₂ : t ≤ t₂) :
    t ∈ I.execInterval j := by
  rw [mem_execInterval_iff] at h₁ h₂ ⊢
  exact ⟨le_trans h₁.1 hle₁, le_trans hle₂ h₂.2⟩

/-- Every job's execution interval is nonempty. -/
theorem execInterval_nonempty (j : J) : (I.execInterval j).Nonempty :=
  ⟨⟨I.release j, Nat.lt_succ_of_le (le_trans (I.release_le_deadline j) (I.deadline_le_horizon j))⟩,
    by rw [mem_execInterval_iff]; exact ⟨le_rfl, I.release_le_deadline j⟩⟩

/-- Total processing volume `P = ∑_{j ∈ J} p_j` (`main.tex:178`). -/
def totalProcVol [Fintype J] : ℕ :=
  ∑ j : J, I.procVol j

/-- Expansion of `totalProcVol` as the sum of job processing volumes. -/
theorem totalProcVol_eq_sum [Fintype J] : I.totalProcVol = ∑ j : J, I.procVol j := by
  rfl

end Instance

/-- A nonempty discrete interval `[lo, hi] ⊆ {0, ..., d}` (`main.tex:193`). -/
@[ext]
structure TimeInterval (d : ℕ) where
  /-- Minimum time slot `min I`. -/
  lo : Fin (d + 1)
  /-- Maximum time slot `max I`. -/
  hi : Fin (d + 1)
  /-- Nonemptiness condition `lo ≤ hi`. -/
  lo_le_hi : lo ≤ hi
  deriving DecidableEq

namespace TimeInterval

variable {d : ℕ}

/-- The underlying finite set of time slots `Finset.Icc lo hi`. -/
@[expose] def toFinset (D : TimeInterval d) : Finset (Fin (d + 1)) :=
  Finset.Icc D.lo D.hi

/-- Length `|D| = hi - lo + 1` of a discrete interval. -/
@[expose] def len (D : TimeInterval d) : ℕ :=
  D.hi.val - D.lo.val + 1

/-- Membership in `D.toFinset`. -/
theorem mem_toFinset_iff (D : TimeInterval d) {t : Fin (d + 1)} :
    t ∈ D.toFinset ↔ D.lo ≤ t ∧ t ≤ D.hi :=
  show t ∈ Finset.Icc D.lo D.hi ↔ D.lo ≤ t ∧ t ≤ D.hi from Finset.mem_Icc

/-- `D.lo` belongs to `D.toFinset`. -/
@[simp]
theorem lo_mem_toFinset (D : TimeInterval d) : D.lo ∈ D.toFinset :=
  Finset.left_mem_Icc.mpr D.lo_le_hi

/-- `D.hi` belongs to `D.toFinset`. -/
@[simp]
theorem hi_mem_toFinset (D : TimeInterval d) : D.hi ∈ D.toFinset :=
  Finset.right_mem_Icc.mpr D.lo_le_hi

/-- Every `TimeInterval` is nonempty. -/
theorem toFinset_nonempty (D : TimeInterval d) : D.toFinset.Nonempty :=
  ⟨D.lo, D.lo_mem_toFinset⟩

/-- Cardinality of `D.toFinset` equals `D.len`. -/
theorem card_toFinset (D : TimeInterval d) : D.toFinset.card = D.len := by
  simp only [toFinset, len, Fin.card_Icc]
  have h : D.lo.val ≤ D.hi.val := D.lo_le_hi
  omega

/-- Every `TimeInterval` has positive length. -/
theorem len_pos (D : TimeInterval d) : 0 < D.len :=
  Nat.succ_pos (D.hi.val - D.lo.val)

/-- `toFinset` is injective on `TimeInterval d`. -/
theorem toFinset_injective : Function.Injective (toFinset (d := d)) := by
  intro D₁ D₂ h
  have hlo₁ : D₂.lo ≤ D₁.lo := ((mem_toFinset_iff D₂).mp (h ▸ D₁.lo_mem_toFinset)).1
  have hlo₂ : D₁.lo ≤ D₂.lo := ((mem_toFinset_iff D₁).mp (h.symm ▸ D₂.lo_mem_toFinset)).1
  have hhi₁ : D₁.hi ≤ D₂.hi := ((mem_toFinset_iff D₂).mp (h ▸ D₁.hi_mem_toFinset)).2
  have hhi₂ : D₂.hi ≤ D₁.hi := ((mem_toFinset_iff D₁).mp (h.symm ▸ D₂.hi_mem_toFinset)).2
  exact TimeInterval.ext (le_antisymm hlo₂ hlo₁) (le_antisymm hhi₁ hhi₂)

/-- Inclusion characterization on `TimeInterval d`. -/
theorem toFinset_subset_iff {D₁ D₂ : TimeInterval d} :
    D₁.toFinset ⊆ D₂.toFinset ↔ D₂.lo ≤ D₁.lo ∧ D₁.hi ≤ D₂.hi := by
  constructor
  · intro h
    exact ⟨((mem_toFinset_iff D₂).mp (h D₁.lo_mem_toFinset)).1,
      ((mem_toFinset_iff D₂).mp (h D₁.hi_mem_toFinset)).2⟩
  · rintro ⟨hlo, hhi⟩ t ht
    rw [mem_toFinset_iff] at ht ⊢
    exact ⟨le_trans hlo ht.1, le_trans ht.2 hhi⟩

/-- Disjointness characterization on `TimeInterval d`. -/
theorem disjoint_toFinset_iff {D₁ D₂ : TimeInterval d} :
    Disjoint D₁.toFinset D₂.toFinset ↔ D₁.hi < D₂.lo ∨ D₂.hi < D₁.lo := by
  rw [Finset.disjoint_left]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    let t : Fin (d + 1) := max D₁.lo D₂.lo
    have ht₁ : t ∈ D₁.toFinset := by
      rw [mem_toFinset_iff]
      exact ⟨le_max_left _ _, max_le D₁.lo_le_hi hnot.1⟩
    have ht₂ : t ∈ D₂.toFinset := by
      rw [mem_toFinset_iff]
      exact ⟨le_max_right _ _, max_le hnot.2 D₂.lo_le_hi⟩
    exact h ht₁ ht₂
  · rintro (h | h) t ht₁ ht₂
    · rw [mem_toFinset_iff] at ht₁ ht₂
      exact not_lt_of_ge (le_trans ht₂.1 ht₁.2) h
    · rw [mem_toFinset_iff] at ht₁ ht₂
      exact not_lt_of_ge (le_trans ht₁.1 ht₂.2) h

/-- The full horizon interval `T = [0, d]`. -/
def full (d : ℕ) : TimeInterval d where
  lo := ⟨0, Nat.zero_lt_succ d⟩
  hi := ⟨d, Nat.lt_succ_self d⟩
  lo_le_hi := Nat.zero_le d

/-- Every time slot belongs to `full d`. -/
@[simp]
theorem toFinset_full (d : ℕ) : (full d).toFinset = Finset.univ := by
  ext t
  simp only [toFinset, full, Finset.mem_Icc, Finset.mem_univ, iff_true]
  exact ⟨Nat.zero_le t.val, Nat.le_of_lt_succ t.isLt⟩

/-- Singleton interval `[t, t]`. -/
def singleton (t : Fin (d + 1)) : TimeInterval d where
  lo := t
  hi := t
  lo_le_hi := le_rfl

/-- `Fintype` instance on `TimeInterval d` via embedding into `Fin (d + 1) × Fin (d + 1)`. -/
instance instFintype : Fintype (TimeInterval d) :=
  let s : Finset (Fin (d + 1) × Fin (d + 1)) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let _ : Fintype { p : Fin (d + 1) × Fin (d + 1) // p.1 ≤ p.2 } :=
    Fintype.subtype s fun p ↦ by simp [s]
  Fintype.ofEquiv { p : Fin (d + 1) × Fin (d + 1) // p.1 ≤ p.2 }
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun D ↦ ⟨(D.lo, D.hi), D.lo_le_hi⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

end TimeInterval

/-! ### Busy Patterns, Intervals, Engagements, and the Stair Property -/

/-- Number of busy processors at time slot `t` in a multi-processor busy pattern `b`. -/
def busyCount {m d : ℕ} (b : Fin m → Fin (d + 1) → Bool) (t : Fin (d + 1)) : ℕ :=
  (Finset.univ.filter fun k : Fin m ↦ b k t = true).card

/-- Card formula for `busyCount`. -/
theorem busyCount_eq_card {m d : ℕ} (b : Fin m → Fin (d + 1) → Bool) (t : Fin (d + 1)) :
    busyCount b t = (Finset.univ.filter fun k : Fin m ↦ b k t = true).card := by
  rfl

/-- `busyCount` is always at most the number of processors `m`. -/
theorem busyCount_le {m d : ℕ} (b : Fin m → Fin (d + 1) → Bool) (t : Fin (d + 1)) :
    busyCount b t ≤ m := by
  simpa [busyCount] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin m)) fun k ↦ b k t = true)

/-- Total number of busy slots on a single processor busy pattern `b`. -/
def busySlots {d : ℕ} (b : Fin (d + 1) → Bool) : ℕ :=
  (Finset.univ.filter fun t : Fin (d + 1) ↦ b t = true).card

/-- Card formula for `busySlots`. -/
theorem busySlots_eq_card {d : ℕ} (b : Fin (d + 1) → Bool) :
    busySlots b = (Finset.univ.filter fun t : Fin (d + 1) ↦ b t = true).card := by
  rfl

/-- Total number of busy slots across all processors equals the sum of `busyCount` over time. -/
theorem sum_busySlots_eq_sum_busyCount {m d : ℕ} (b : Fin m → Fin (d + 1) → Bool) :
    ∑ k : Fin m, busySlots (b k) = ∑ t : Fin (d + 1), busyCount b t := by
  simp only [busySlots, busyCount, Finset.card_filter]
  exact Finset.sum_comm

/-- Definition `def:stair_property` (`main.tex:216–219`): a schedule/busy pattern fulfills the
stair-property if for every time slot `t`, whenever processor `k₂` is busy at `t`, every
lower-numbered processor `k₁ ≤ k₂` is also busy at `t`. -/
def HasStairProperty {m d : ℕ} (b : Fin m → Fin (d + 1) → Bool) : Prop :=
  ∀ (t : Fin (d + 1)) (k₁ k₂ : Fin m), k₁ ≤ k₂ → b k₂ t = true → b k₁ t = true

/-- Characterization of `HasStairProperty`. -/
theorem hasStairProperty_iff {m d : ℕ} {b : Fin m → Fin (d + 1) → Bool} :
    HasStairProperty b ↔
      ∀ (t : Fin (d + 1)) (k₁ k₂ : Fin m), k₁ ≤ k₂ → b k₂ t = true → b k₁ t = true := by
  exact Iff.rfl

/-- Equivalent characterization of `HasStairProperty`: processor `k` is busy at `t` iff
`k.val < busyCount b t`. -/
theorem HasStairProperty.busy_iff_lt_busyCount {m d : ℕ} {b : Fin m → Fin (d + 1) → Bool}
    (hb : HasStairProperty b) (k : Fin m) (t : Fin (d + 1)) :
    b k t = true ↔ k.val < busyCount b t := by
  constructor
  · intro hkt
    have hsub : (Finset.univ.filter fun j : Fin m ↦ j.val ≤ k.val) ⊆
        Finset.univ.filter fun j : Fin m ↦ b j t = true := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hb t j k hj hkt
    have hcard : (Finset.univ.filter fun j : Fin m ↦ j.val ≤ k.val).card = k.val + 1 := by
      have heq : (Finset.univ.filter fun j : Fin m ↦ j.val ≤ k.val) = Finset.Iic k := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
      rw [heq, Fin.card_Iic]
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    exact hle
  · intro hlt
    by_contra hfalse
    have hsub : (Finset.univ.filter fun j : Fin m ↦ b j t = true) ⊆
        Finset.univ.filter fun j : Fin m ↦ j.val < k.val := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      exact hfalse (hb t k j (Nat.le_of_not_lt hge) hj)
    have hcard : (Finset.univ.filter fun j : Fin m ↦ j.val < k.val).card = k.val := by
      have heq : (Finset.univ.filter fun j : Fin m ↦ j.val < k.val) = Finset.Iio k := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
      rw [heq, Fin.card_Iio]
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    exact not_lt_of_ge hle hlt

/-- Symmetry of `HasStairProperty`: if `k₁` is idle at `t` and `k₁ ≤ k₂`, then `k₂` is idle
at `t` (`main.tex:218`). -/
theorem HasStairProperty.idle_of_le {m d : ℕ} {b : Fin m → Fin (d + 1) → Bool}
    (hb : HasStairProperty b) {t : Fin (d + 1)} {k₁ k₂ : Fin m} (hle : k₁ ≤ k₂)
    (hidle : b k₁ t = false) : b k₂ t = false := by
  cases h : b k₂ t with
  | false => rfl
  | true =>
    have := hb t k₁ k₂ hle h
    rw [hidle] at this
    exact absurd this (by decide)

/-- Inclusion-maximal busy interval `B` for a single-processor boolean pattern `b`
(`main.tex:193`). -/
@[expose] def IsBusyInterval {d : ℕ} (b : Fin (d + 1) → Bool) (B : TimeInterval d) : Prop :=
  (∀ t ∈ B.toFinset, b t = true) ∧
  (∀ h : 0 < B.lo.val, b ⟨B.lo.val - 1, by omega⟩ = false) ∧
  (∀ h : B.hi.val + 1 ≤ d, b ⟨B.hi.val + 1, by omega⟩ = false)

/-- Decidability of `IsBusyInterval`. -/
instance instDecidableIsBusyInterval {d : ℕ} (b : Fin (d + 1) → Bool) (B : TimeInterval d) :
    Decidable (IsBusyInterval b B) := by
  unfold IsBusyInterval
  infer_instance

/-- Inclusion-maximal idle interval `I` for a single-processor boolean pattern `b`
(`main.tex:195`). -/
@[expose] def IsIdleInterval {d : ℕ} (b : Fin (d + 1) → Bool) (I : TimeInterval d) : Prop :=
  IsBusyInterval (fun t ↦ !(b t)) I

/-- Decidability of `IsIdleInterval`. -/
instance instDecidableIsIdleInterval {d : ℕ} (b : Fin (d + 1) → Bool) (I : TimeInterval d) :
    Decidable (IsIdleInterval b I) := by
  unfold IsIdleInterval
  infer_instance

/-- Characterization of `IsIdleInterval` directly in terms of `b`. -/
theorem isIdleInterval_iff {d : ℕ} {b : Fin (d + 1) → Bool} {I : TimeInterval d} :
    IsIdleInterval b I ↔
      (∀ t ∈ I.toFinset, b t = false) ∧
      (∀ h : 0 < I.lo.val, b ⟨I.lo.val - 1, by omega⟩ = true) ∧
      (∀ h : I.hi.val + 1 ≤ d, b ⟨I.hi.val + 1, by omega⟩ = true) := by
  simp [IsIdleInterval, IsBusyInterval]

/-- Distinct busy intervals of the same pattern `b` are disjoint (in fact separated by at least
one idle slot). -/
theorem IsBusyInterval.disjoint_of_ne {d : ℕ} {b : Fin (d + 1) → Bool}
    {B₁ B₂ : TimeInterval d} (h₁ : IsBusyInterval b B₁) (h₂ : IsBusyInterval b B₂)
    (hne : B₁ ≠ B₂) : Disjoint B₁.toFinset B₂.toFinset := by
  rw [TimeInterval.disjoint_toFinset_iff]
  by_contra hnot
  push Not at hnot
  have hlo : B₁.lo = B₂.lo := by
    apply Fin.ext
    by_contra hne_lo
    rcases lt_or_gt_of_ne hne_lo with hlt | hgt
    · have hpos : 0 < B₂.lo.val := by omega
      have hmem : (⟨B₂.lo.val - 1, by omega⟩ : Fin (d + 1)) ∈ B₁.toFinset := by
        rw [TimeInterval.mem_toFinset_iff]
        have hle1 : B₂.lo.val ≤ B₁.hi.val := hnot.1
        exact ⟨show B₁.lo.val ≤ B₂.lo.val - 1 by omega, show B₂.lo.val - 1 ≤ B₁.hi.val by omega⟩
      have ht := h₁.1 _ hmem
      have hf := h₂.2.1 hpos
      rw [hf] at ht
      exact absurd ht (by decide)
    · have hpos : 0 < B₁.lo.val := by omega
      have hmem : (⟨B₁.lo.val - 1, by omega⟩ : Fin (d + 1)) ∈ B₂.toFinset := by
        rw [TimeInterval.mem_toFinset_iff]
        have hle2 : B₁.lo.val ≤ B₂.hi.val := hnot.2
        exact ⟨show B₂.lo.val ≤ B₁.lo.val - 1 by omega, show B₁.lo.val - 1 ≤ B₂.hi.val by omega⟩
      have ht := h₂.1 _ hmem
      have hf := h₁.2.1 hpos
      rw [hf] at ht
      exact absurd ht (by decide)
  have hhi : B₁.hi = B₂.hi := by
    apply Fin.ext
    by_contra hne_hi
    rcases lt_or_gt_of_ne hne_hi with hlt | hgt
    · have hlt_d : B₁.hi.val + 1 ≤ d := by omega
      have hmem : (⟨B₁.hi.val + 1, by omega⟩ : Fin (d + 1)) ∈ B₂.toFinset := by
        rw [TimeInterval.mem_toFinset_iff]
        have hle1 : B₂.lo.val ≤ B₁.hi.val := hnot.1
        exact ⟨show B₂.lo.val ≤ B₁.hi.val + 1 by omega, show B₁.hi.val + 1 ≤ B₂.hi.val by omega⟩
      have ht := h₂.1 _ hmem
      have hf := h₁.2.2 hlt_d
      rw [hf] at ht
      exact absurd ht (by decide)
    · have hlt_d : B₂.hi.val + 1 ≤ d := by omega
      have hmem : (⟨B₂.hi.val + 1, by omega⟩ : Fin (d + 1)) ∈ B₁.toFinset := by
        rw [TimeInterval.mem_toFinset_iff]
        have hle2 : B₁.lo.val ≤ B₂.hi.val := hnot.2
        exact ⟨show B₁.lo.val ≤ B₂.hi.val + 1 by omega, show B₂.hi.val + 1 ≤ B₁.hi.val by omega⟩
      have ht := h₁.1 _ hmem
      have hf := h₂.2.2 hlt_d
      rw [hf] at ht
      exact absurd ht (by decide)
  exact hne (TimeInterval.ext hlo hhi)

/-- Distinct idle intervals of the same pattern `b` are disjoint. -/
theorem IsIdleInterval.disjoint_of_ne {d : ℕ} {b : Fin (d + 1) → Bool}
    {I₁ I₂ : TimeInterval d} (h₁ : IsIdleInterval b I₁) (h₂ : IsIdleInterval b I₂)
    (hne : I₁ ≠ I₂) : Disjoint I₁.toFinset I₂.toFinset :=
  IsBusyInterval.disjoint_of_ne h₁ h₂ hne

/-- Every busy slot `t` belongs to a unique inclusion-maximal busy interval of `b`. -/
theorem existsUnique_isBusyInterval_of_busy {d : ℕ} {b : Fin (d + 1) → Bool}
    {t : Fin (d + 1)} (ht : b t = true) :
    ∃! B : TimeInterval d, IsBusyInterval b B ∧ t ∈ B.toFinset := by
  let leftSet : Finset (Fin (d + 1)) :=
    Finset.univ.filter fun a ↦ a ≤ t ∧ ∀ s : Fin (d + 1), a ≤ s → s ≤ t → b s = true
  have hleft_ne : leftSet.Nonempty := ⟨t, by
    simp only [leftSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_rfl, fun s h1 h2 ↦ by rw [le_antisymm h2 h1]; exact ht⟩⟩
  let a := leftSet.min' hleft_ne
  have ha_mem : a ∈ leftSet := Finset.min'_mem leftSet hleft_ne
  simp only [leftSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem
  let rightSet : Finset (Fin (d + 1)) :=
    Finset.univ.filter fun c ↦ t ≤ c ∧ ∀ s : Fin (d + 1), t ≤ s → s ≤ c → b s = true
  have hright_ne : rightSet.Nonempty := ⟨t, by
    simp only [rightSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_rfl, fun s h1 h2 ↦ by rw [le_antisymm h2 h1]; exact ht⟩⟩
  let c := rightSet.max' hright_ne
  have hc_mem : c ∈ rightSet := Finset.max'_mem rightSet hright_ne
  simp only [rightSet, Finset.mem_filter, Finset.mem_univ, true_and] at hc_mem
  let B : TimeInterval d := ⟨a, c, le_trans ha_mem.1 hc_mem.1⟩
  have hB : IsBusyInterval b B := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      rw [TimeInterval.mem_toFinset_iff] at hs
      by_cases hst : s ≤ t
      · exact ha_mem.2 s hs.1 hst
      · exact hc_mem.2 s (le_of_not_ge hst) hs.2
    · intro hpos
      change 0 < a.val at hpos
      change b ⟨a.val - 1, _⟩ = false
      by_contra htrue
      have htrue' : b ⟨a.val - 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false htrue
      let a' : Fin (d + 1) := ⟨a.val - 1, by omega⟩
      have ha'_mem : a' ∈ leftSet := by
        simp only [leftSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨le_trans (show a' ≤ a from Nat.sub_le a.val 1) ha_mem.1, ?_⟩
        intro s h1 h2
        by_cases hsa : a ≤ s
        · exact ha_mem.2 s hsa h2
        · have hseq : s = a' := by
            apply Fin.ext
            have h1v : a.val - 1 ≤ s.val := h1
            have h2v : s.val < a.val := lt_of_not_ge hsa
            change s.val = a.val - 1
            omega
          rw [hseq]
          exact htrue'
      have hle : a.val ≤ a.val - 1 := Finset.min'_le leftSet a' ha'_mem
      omega
    · intro hlt_d
      change c.val + 1 ≤ d at hlt_d
      change b ⟨c.val + 1, _⟩ = false
      by_contra htrue
      have htrue' : b ⟨c.val + 1, by omega⟩ = true := Bool.eq_true_of_not_eq_false htrue
      let c' : Fin (d + 1) := ⟨c.val + 1, by omega⟩
      have hc'_mem : c' ∈ rightSet := by
        simp only [rightSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨le_trans hc_mem.1 (show c ≤ c' from Nat.le_succ c.val), ?_⟩
        intro s h1 h2
        by_cases hsc : s ≤ c
        · exact hc_mem.2 s h1 hsc
        · have hseq : s = c' := by
            apply Fin.ext
            have h1v : s.val ≤ c.val + 1 := h2
            have h2v : c.val < s.val := lt_of_not_ge hsc
            change s.val = c.val + 1
            omega
          rw [hseq]
          exact htrue'
      have hle : c.val + 1 ≤ c.val := Finset.le_max' rightSet c' hc'_mem
      omega
  have htB : t ∈ B.toFinset := (TimeInterval.mem_toFinset_iff B).mpr ⟨ha_mem.1, hc_mem.1⟩
  refine ⟨B, ⟨hB, htB⟩, ?_⟩
  rintro B' ⟨hB', ht'⟩
  by_contra hne
  exact Finset.disjoint_left.mp (IsBusyInterval.disjoint_of_ne hB' hB hne) ht' htB

/-- Every idle slot `t` belongs to a unique inclusion-maximal idle interval of `b`. -/
theorem existsUnique_isIdleInterval_of_idle {d : ℕ} {b : Fin (d + 1) → Bool}
    {t : Fin (d + 1)} (ht : b t = false) :
    ∃! I : TimeInterval d, IsIdleInterval b I ∧ t ∈ I.toFinset :=
  existsUnique_isBusyInterval_of_busy (b := fun s ↦ !(b s)) (by simp [ht])

/-- Engagement of a single processor (`main.tex:353–356`): `t` is busy and either `t = 0` or
`t - 1` is idle. -/
@[expose] def IsEngagement {d : ℕ} (b : Fin (d + 1) → Bool) (t : Fin (d + 1)) : Prop :=
  b t = true ∧ ∀ h : 0 < t.val, b ⟨t.val - 1, by omega⟩ = false

/-- Decidability of `IsEngagement`. -/
instance instDecidableIsEngagement {d : ℕ} (b : Fin (d + 1) → Bool) (t : Fin (d + 1)) :
    Decidable (IsEngagement b t) := by
  unfold IsEngagement
  infer_instance

/-- Characterization matching `main.tex:354`: `t` is an engagement of `b` iff `t = min B` for
some inclusion-maximal busy interval `B` of `b`. -/
theorem isEngagement_iff_exists_busyInterval {d : ℕ} {b : Fin (d + 1) → Bool} {t : Fin (d + 1)} :
    IsEngagement b t ↔ ∃ B : TimeInterval d, IsBusyInterval b B ∧ B.lo = t := by
  constructor
  · intro ⟨ht, hprev⟩
    obtain ⟨B, ⟨hB, htB⟩, _⟩ := existsUnique_isBusyInterval_of_busy ht
    refine ⟨B, hB, ?_⟩
    apply Fin.ext
    have hle : B.lo.val ≤ t.val := ((TimeInterval.mem_toFinset_iff B).mp htB).1
    by_contra hne
    have hlt : B.lo.val < t.val := lt_of_le_of_ne hle hne
    have hpos : 0 < t.val := by omega
    have hmem : (⟨t.val - 1, by omega⟩ : Fin (d + 1)) ∈ B.toFinset := by
      rw [TimeInterval.mem_toFinset_iff]
      have hhi : t.val ≤ B.hi.val := ((TimeInterval.mem_toFinset_iff B).mp htB).2
      exact ⟨show B.lo.val ≤ t.val - 1 by omega, show t.val - 1 ≤ B.hi.val by omega⟩
    have h1 := hB.1 _ hmem
    have h2 := hprev hpos
    rw [h2] at h1
    exact absurd h1 (by decide)
  · rintro ⟨B, hB, rfl⟩
    exact ⟨hB.1 _ B.lo_mem_toFinset, hB.2.1⟩

/-- The finite set of all inclusion-maximal busy intervals of a single-processor pattern `b`. -/
def busyIntervals {d : ℕ} (b : Fin (d + 1) → Bool) : Finset (TimeInterval d) :=
  Finset.univ.filter fun B ↦ IsBusyInterval b B

/-- Membership in `busyIntervals b`. -/
theorem mem_busyIntervals_iff {d : ℕ} {b : Fin (d + 1) → Bool} {B : TimeInterval d} :
    B ∈ busyIntervals b ↔ IsBusyInterval b B := by
  simp [busyIntervals]

/-- The finite set of all inclusion-maximal idle intervals of a single-processor pattern `b`. -/
def idleIntervals {d : ℕ} (b : Fin (d + 1) → Bool) : Finset (TimeInterval d) :=
  Finset.univ.filter fun I ↦ IsIdleInterval b I

/-- Membership in `idleIntervals b`. -/
theorem mem_idleIntervals_iff {d : ℕ} {b : Fin (d + 1) → Bool} {I : TimeInterval d} :
    I ∈ idleIntervals b ↔ IsIdleInterval b I := by
  simp [idleIntervals]

/-- The finite set of internal idle intervals (neither leading at `0` nor trailing at `d`). -/
def internalIdleIntervals {d : ℕ} (b : Fin (d + 1) → Bool) : Finset (TimeInterval d) :=
  (idleIntervals b).filter fun I ↦ 0 < I.lo.val ∧ I.hi.val < d

/-- Membership in `internalIdleIntervals b`. -/
theorem mem_internalIdleIntervals_iff {d : ℕ} {b : Fin (d + 1) → Bool} {I : TimeInterval d} :
    I ∈ internalIdleIntervals b ↔ IsIdleInterval b I ∧ 0 < I.lo.val ∧ I.hi.val < d := by
  simp [internalIdleIntervals, idleIntervals]

/-! ### Physical Energy / Power-State Cost Model (`main.tex:180–206`) -/

/-- A power-state assignment `on` is compatible with busy pattern `b` if the processor is on
whenever it is busy (`main.tex:181, 192`). -/
def PowerCompatible {d : ℕ} (b on : Fin (d + 1) → Bool) : Prop :=
  ∀ t, b t = true → on t = true

/-- Characterization of `PowerCompatible`. -/
theorem powerCompatible_iff {d : ℕ} {b on : Fin (d + 1) → Bool} :
    PowerCompatible b on ↔ ∀ t, b t = true → on t = true := by
  exact Iff.rfl

/-- Number of time slots in which a processor is in the on-state. -/
def onSlots {d : ℕ} (on : Fin (d + 1) → Bool) : ℕ :=
  busySlots on

/-- `onSlots` coincides with `busySlots`. -/
theorem onSlots_eq_busySlots {d : ℕ} (on : Fin (d + 1) → Bool) :
    onSlots on = busySlots on := by
  rfl

/-- Number of off-to-on transitions of a processor (starting from the off-state prior to `t = 0`,
`main.tex:183, 203`). -/
def turnOnCount {d : ℕ} (on : Fin (d + 1) → Bool) : ℕ :=
  (Finset.univ.filter fun t : Fin (d + 1) ↦ IsEngagement on t).card

/-- Card formula for `turnOnCount`. -/
theorem turnOnCount_eq_card {d : ℕ} (on : Fin (d + 1) → Bool) :
    turnOnCount on = (Finset.univ.filter fun t : Fin (d + 1) ↦ IsEngagement on t).card := by
  rfl

/-- Energy cost for residing in the on-state (`on(S^k)`, `main.tex:203`). -/
def onCost {d : ℕ} (on : Fin (d + 1) → Bool) : ℝ :=
  (onSlots on : ℝ)

/-- `onCost` equals `(onSlots on : ℝ)`. -/
theorem onCost_eq {d : ℕ} (on : Fin (d + 1) → Bool) : onCost on = (onSlots on : ℝ) := by
  rfl

/-- Energy cost for transitioning from off to on (`off(S^k)`, `main.tex:203`). -/
def offCost {d : ℕ} (q : ℝ) (on : Fin (d + 1) → Bool) : ℝ :=
  q * (turnOnCount on : ℝ)

/-- `offCost` equals `q * (turnOnCount on : ℝ)`. -/
theorem offCost_eq {d : ℕ} (q : ℝ) (on : Fin (d + 1) → Bool) :
    offCost q on = q * (turnOnCount on : ℝ) := by
  rfl

/-- Total energy cost of a single processor's power state (`main.tex:203`). -/
def powerCost {d : ℕ} (q : ℝ) (on : Fin (d + 1) → Bool) : ℝ :=
  onCost on + offCost q on

/-- `powerCost` equals `onCost + offCost`. -/
theorem powerCost_eq {d : ℕ} (q : ℝ) (on : Fin (d + 1) → Bool) :
    powerCost q on = (onSlots on : ℝ) + q * (turnOnCount on : ℝ) := by
  rfl

/-- `powerCost` is nonnegative when `0 ≤ q`. -/
theorem powerCost_nonneg {d : ℕ} {q : ℝ} (hq : 0 ≤ q) (on : Fin (d + 1) → Bool) :
    0 ≤ powerCost q on := by
  rw [powerCost_eq]
  positivity

/-- Total energy cost across all `m` processors for a multi-processor power state. -/
def totalPowerCost {m d : ℕ} (q : ℝ) (on : Fin m → Fin (d + 1) → Bool) : ℝ :=
  ∑ k : Fin m, powerCost q (on k)

/-- Sum formula for `totalPowerCost`. -/
theorem totalPowerCost_eq_sum {m d : ℕ} (q : ℝ) (on : Fin m → Fin (d + 1) → Bool) :
    totalPowerCost q on = ∑ k : Fin m, powerCost q (on k) := by
  rfl

/-- Canonical optimal power state for a single-processor busy pattern `b` and turn-on cost `q`
(`main.tex:196–198`): on when busy; off during leading and trailing idle intervals; and off
during internal idle intervals of length strictly exceeding `q` (on otherwise). -/
noncomputable def optPowerState {d : ℕ} (q : ℝ) (b : Fin (d + 1) → Bool) :
    Fin (d + 1) → Bool := by
  classical
  exact fun t ↦
    if b t = true then true
    else if ∃ I ∈ internalIdleIntervals b, t ∈ I.toFinset ∧ (I.len : ℝ) ≤ q then true
    else false

/-- `optPowerState q b` is always compatible with `b`. -/
theorem optPowerState_compatible {d : ℕ} (q : ℝ) (b : Fin (d + 1) → Bool) :
    PowerCompatible b (optPowerState q b) := by
  intro t ht
  simp [optPowerState, ht]

/-- Semantic characterization of when `optPowerState q b t = true`. -/
theorem optPowerState_eq_true_iff {d : ℕ} (q : ℝ) (b : Fin (d + 1) → Bool) (t : Fin (d + 1)) :
    optPowerState q b t = true ↔
      b t = true ∨ ∃ I ∈ internalIdleIntervals b, t ∈ I.toFinset ∧ (I.len : ℝ) ≤ q := by
  classical
  simp only [optPowerState]
  cases hb : b t with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, false_or]
    split_ifs with h
    · simp [h]
    · simp [h]

/-- Minimum energy cost of a single-processor busy pattern `b` (`main.tex:198–204`). -/
noncomputable def procCost {d : ℕ} (q : ℝ) (b : Fin (d + 1) → Bool) : ℝ :=
  powerCost q (optPowerState q b)

/-- `procCost q b` equals `powerCost q (optPowerState q b)`. -/
theorem procCost_eq_powerCost {d : ℕ} (q : ℝ) (b : Fin (d + 1) → Bool) :
    procCost q b = powerCost q (optPowerState q b) := by
  rfl

/-- Total energy cost of a multi-processor busy pattern `b` (`main.tex:205`). -/
noncomputable def totalCost {m d : ℕ} (q : ℝ) (b : Fin m → Fin (d + 1) → Bool) : ℝ :=
  ∑ k : Fin m, procCost q (b k)

/-- Sum formula for `totalCost`. -/
theorem totalCost_eq_sum {m d : ℕ} (q : ℝ) (b : Fin m → Fin (d + 1) → Bool) :
    totalCost q b = ∑ k : Fin m, procCost q (b k) := by
  rfl

/-! ### Multi-Processor Schedules and Bounded Feasibility -/

/-- A schedule assigns to each processor `k ∈ [m]` and discrete time slot `t ∈ T` either a job
`some j` or idle `none` (`main.tex:173–191`). -/
@[ext]
structure Schedule {J : Type*} (I : Instance J) where
  /-- Job (if any) executed by processor `k` at time slot `t`. -/
  assign : Fin I.numProcs → Fin (I.horizon + 1) → Option J

namespace Schedule

variable {J : Type*} {I : Instance J}

/-- Boolean busy pattern induced by a schedule `S`. -/
def busyPattern (S : Schedule I) : Fin I.numProcs → Fin (I.horizon + 1) → Bool :=
  fun k t ↦ (S.assign k t).isSome

/-- Pointwise evaluation of `Schedule.busyPattern`. -/
theorem busyPattern_eq_isSome (S : Schedule I) (k : Fin I.numProcs) (t : Fin (I.horizon + 1)) :
    S.busyPattern k t = (S.assign k t).isSome := by
  rfl

/-- Whether job `j` is scheduled on some processor at time slot `t`. -/
@[expose] def runsAt (S : Schedule I) (j : J) (t : Fin (I.horizon + 1)) : Prop :=
  ∃ k : Fin I.numProcs, S.assign k t = some j

/-- Decidability of `runsAt` when `J` has decidable equality. -/
instance instDecidableRunsAt [DecidableEq J] (S : Schedule I) (j : J)
    (t : Fin (I.horizon + 1)) : Decidable (S.runsAt j t) := by
  unfold runsAt
  infer_instance

/-- Volume `vol_S(j, Q)`: number of time slots of `Q` in which job `j` is scheduled by `S`
(`main.tex:303`). -/
noncomputable def volJob (S : Schedule I) (j : J) (Q : Finset (Fin (I.horizon + 1))) : ℕ := by
  classical
  exact (Q.filter fun t ↦ S.runsAt j t).card

/-- Card characterization of `volJob`. -/
theorem volJob_eq_card (S : Schedule I) (j : J) (Q : Finset (Fin (I.horizon + 1)))
    [DecidablePred fun t ↦ S.runsAt j t] :
    S.volJob j Q = (Q.filter fun t ↦ S.runsAt j t).card := by
  classical
  simp only [volJob]
  congr 1
  ext t
  simp

/-- Volume `vol_S(J', Q) = ∑_{j ∈ J'} vol_S(j, Q)` (`main.tex:315`). -/
noncomputable def volJobs (S : Schedule I) (J' : Finset J)
    (Q : Finset (Fin (I.horizon + 1))) : ℕ :=
  ∑ j ∈ J', S.volJob j Q

/-- Total volume `vol_S(Q) = vol_S(J, Q)` (`main.tex:316`). -/
noncomputable def vol [Fintype J] (S : Schedule I) (Q : Finset (Fin (I.horizon + 1))) : ℕ :=
  S.volJobs Finset.univ Q

/-- Sum formula for `Schedule.vol`. -/
theorem vol_eq_sum [Fintype J] (S : Schedule I) (Q : Finset (Fin (I.horizon + 1))) :
    S.vol Q = ∑ j : J, S.volJob j Q := by
  rfl

/-- Feasibility of a schedule `S` (`main.tex:174–175`):
1. Every job runs only inside its execution interval `E_j`.
2. At most one processor processes any given job `j` at any time slot `t`.
3. Every job `j` is processed for exactly `p_j` time slots. -/
structure IsFeasible (S : Schedule I) : Prop where
  /-- Every scheduled slot for `j` lies in `E_j`. -/
  in_exec : ∀ k t j, S.assign k t = some j → t ∈ I.execInterval j
  /-- No job runs simultaneously on two distinct processors. -/
  no_parallel : ∀ t k₁ k₂ j, S.assign k₁ t = some j → S.assign k₂ t = some j → k₁ = k₂
  /-- Each job `j` is processed for exactly `p_j` slots. -/
  complete : ∀ j, S.volJob j Finset.univ = I.procVol j

/-- Feasibility for *deadline-scheduling-with-processor-bounds* (`main.tex:209–212`): `S` is
feasible and `l t ≤ busyCount S.busyPattern t ≤ u t` for every `t ∈ T`. -/
structure IsBoundedFeasible (S : Schedule I) (l u : Fin (I.horizon + 1) → ℕ) : Prop where
  /-- The underlying schedule is feasible. -/
  feasible : S.IsFeasible
  /-- The number of busy processors at every slot `t` lies in `[l t, u t]`. -/
  bounds : ∀ t, l t ≤ busyCount S.busyPattern t ∧ busyCount S.busyPattern t ≤ u t

/-- An instance is feasible if it admits at least one feasible schedule. -/
def InstanceFeasible (I : Instance J) : Prop :=
  ∃ S : Schedule I, S.IsFeasible

/-- Characterization of `InstanceFeasible`. -/
theorem instanceFeasible_iff (I : Instance J) :
    InstanceFeasible I ↔ ∃ S : Schedule I, S.IsFeasible :=
  show (∃ S : Schedule I, S.IsFeasible) ↔ _ from Iff.rfl

/-- An instance of *deadline-scheduling-with-processor-bounds* is feasible if it admits a
feasible schedule respecting `l` and `u`. -/
def BoundedInstanceFeasible (I : Instance J) (l u : Fin (I.horizon + 1) → ℕ) : Prop :=
  ∃ S : Schedule I, S.IsBoundedFeasible l u

/-- Characterization of `BoundedInstanceFeasible`. -/
theorem boundedInstanceFeasible_iff (I : Instance J) (l u : Fin (I.horizon + 1) → ℕ) :
    BoundedInstanceFeasible I l u ↔ ∃ S : Schedule I, S.IsBoundedFeasible l u :=
  show (∃ S : Schedule I, S.IsBoundedFeasible l u) ↔ _ from Iff.rfl

/-- Total energy cost of a schedule `S`. -/
noncomputable def cost (S : Schedule I) : ℝ :=
  totalCost I.turnOnCost S.busyPattern

/-- Expansion of `Schedule.cost` in terms of `totalCost`. -/
theorem cost_eq_totalCost (S : Schedule I) : S.cost = totalCost I.turnOnCost S.busyPattern := by
  rfl

/-! ### Types of Volume (`main.tex:299–318`) -/

/-- For any feasible schedule `S`, the volume `vol_S(Q)` equals the sum of `busyCount` over `Q`.
-/
theorem IsFeasible.vol_eq_sum_busyCount [Fintype J] {S : Schedule I} (hS : S.IsFeasible)
    (Q : Finset (Fin (I.horizon + 1))) :
    S.vol Q = ∑ t ∈ Q, busyCount S.busyPattern t := by
  classical
  simp only [vol, volJobs, volJob, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [busyCount, ← Finset.card_filter]
  refine Finset.card_bij (fun j hj ↦ Classical.choose (Finset.mem_filter.mp hj).2) ?_ ?_ ?_
  · intro j hj
    have hrun : S.runsAt j t := (Finset.mem_filter.mp hj).2
    have hspec := Classical.choose_spec hrun
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [busyPattern, hspec]⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 := Classical.choose_spec (Finset.mem_filter.mp hj₁).2
    have h2 := Classical.choose_spec (Finset.mem_filter.mp hj₂).2
    rw [heq] at h1
    rw [h1] at h2
    exact Option.some.inj h2
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, busyPattern,
      Option.isSome_iff_exists] at hk
    obtain ⟨j, hj⟩ := hk
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨k, hj⟩⟩, ?_⟩
    exact hS.no_parallel t _ k j (Classical.choose_spec (⟨k, hj⟩ : S.runsAt j t)) hj

/-- Single-slot volume `vol_S({t})` equals `busyCount S.busyPattern t` (`main.tex:317`). -/
theorem IsFeasible.vol_singleton [Fintype J] {S : Schedule I} (hS : S.IsFeasible)
    (t : Fin (I.horizon + 1)) :
    S.vol {t} = busyCount S.busyPattern t := by
  rw [hS.vol_eq_sum_busyCount, Finset.sum_singleton]

/-- Total volume of a feasible schedule over `T` equals `P = totalProcVol` (`main.tex:206`). -/
theorem IsFeasible.vol_univ [Fintype J] {S : Schedule I} (hS : S.IsFeasible) :
    S.vol Finset.univ = I.totalProcVol := by
  simp only [vol, volJobs, Instance.totalProcVol]
  exact Finset.sum_congr rfl fun j _ ↦ hS.complete j

/-- Total busy slots of a feasible schedule across all processors equals `P` (`main.tex:206`). -/
theorem IsFeasible.sum_busySlots_eq_totalProcVol [Fintype J] {S : Schedule I}
    (hS : S.IsFeasible) :
    ∑ k : Fin I.numProcs, busySlots (S.busyPattern k) = I.totalProcVol := by
  rw [sum_busySlots_eq_sum_busyCount, ← hS.vol_eq_sum_busyCount, hS.vol_univ]

/-- Total `volJob` of a job `j` over all of `T` equals `p_j`. -/
theorem IsFeasible.volJob_univ {S : Schedule I} (hS : S.IsFeasible) (j : J) :
    S.volJob j Finset.univ = I.procVol j :=
  hS.complete j

/-- `volJob` is additive over disjoint sets of time slots. -/
theorem volJob_union_disjoint (S : Schedule I) (j : J)
    {Q₁ Q₂ : Finset (Fin (I.horizon + 1))} (hdisj : Disjoint Q₁ Q₂) :
    S.volJob j (Q₁ ∪ Q₂) = S.volJob j Q₁ + S.volJob j Q₂ := by
  classical
  simp only [volJob, Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hdisj)

/-- `volJob` over `Q` plus `volJob` over `Qᶜ` equals `p_j`. -/
theorem IsFeasible.volJob_add_compl {S : Schedule I} (hS : S.IsFeasible) (j : J)
    (Q : Finset (Fin (I.horizon + 1))) :
    S.volJob j Q + S.volJob j Qᶜ = I.procVol j := by
  rw [← volJob_union_disjoint S j disjoint_compl_right, Finset.union_compl, hS.volJob_univ]

/-- `volJob S j Q` is bounded by `|E_j ∩ Q|` for feasible `S`. -/
theorem IsFeasible.volJob_le_card_inter {S : Schedule I} (hS : S.IsFeasible) (j : J)
    (Q : Finset (Fin (I.horizon + 1))) :
    S.volJob j Q ≤ (I.execInterval j ∩ Q).card := by
  classical
  simp only [volJob]
  refine Finset.card_le_card fun t ht ↦ ?_
  simp only [Finset.mem_filter] at ht
  obtain ⟨k, hk⟩ := ht.2
  exact Finset.mem_inter.mpr ⟨hS.in_exec k t j hk, ht.1⟩

/-- `volJob S j Q` is bounded by `p_j` for feasible `S`. -/
theorem IsFeasible.volJob_le_procVol {S : Schedule I} (hS : S.IsFeasible) (j : J)
    (Q : Finset (Fin (I.horizon + 1))) :
    S.volJob j Q ≤ I.procVol j := by
  have h := hS.volJob_add_compl j Q
  omega

/-- `volJob S j Q` is bounded by `|Q|`. -/
theorem volJob_le_card (S : Schedule I) (j : J) (Q : Finset (Fin (I.horizon + 1))) :
    S.volJob j Q ≤ Q.card := by
  classical
  exact Finset.card_filter_le _ _

end Schedule

namespace Instance

variable {J : Type*} (I : Instance J)

/-- Forced volume `fv(j, Q) = max {0, p_j - |E_j \ Q|}` (`main.tex:305`). -/
def fvJob (j : J) (Q : Finset (Fin (I.horizon + 1))) : ℕ :=
  I.procVol j - (I.execInterval j \ Q).card

/-- Fundamental inequality `p_j ≤ |E_j \ Q| + fv(j, Q)`. -/
theorem procVol_le_card_sdiff_add_fvJob (j : J) (Q : Finset (Fin (I.horizon + 1))) :
    I.procVol j ≤ (I.execInterval j \ Q).card + I.fvJob j Q := by
  simp only [fvJob]
  omega

/-- Forced volume summed over a subset `J'` of jobs (`main.tex:315`). -/
def fvJobs (J' : Finset J) (Q : Finset (Fin (I.horizon + 1))) : ℕ :=
  ∑ j ∈ J', I.fvJob j Q

/-- Total forced volume `fv(Q) = fv(J, Q)` (`main.tex:316`). -/
def fv [Fintype J] (Q : Finset (Fin (I.horizon + 1))) : ℕ :=
  I.fvJobs Finset.univ Q

/-- Sum formula for `Instance.fv`. -/
theorem fv_eq_sum [Fintype J] (Q : Finset (Fin (I.horizon + 1))) :
    I.fv Q = ∑ j : J, I.fvJob j Q := by
  rfl

/-- Possible volume `pv(j, Q) = min {p_j, |E_j ∩ Q|}` (`main.tex:310`). -/
def pvJob (j : J) (Q : Finset (Fin (I.horizon + 1))) : ℕ :=
  min (I.procVol j) (I.execInterval j ∩ Q).card

/-- `pvJob j Q ≤ procVol j`. -/
theorem pvJob_le_procVol (j : J) (Q : Finset (Fin (I.horizon + 1))) :
    I.pvJob j Q ≤ I.procVol j := by
  exact min_le_left _ _

/-- `pvJob j Q ≤ |E_j ∩ Q|`. -/
theorem pvJob_le_card_inter (j : J) (Q : Finset (Fin (I.horizon + 1))) :
    I.pvJob j Q ≤ (I.execInterval j ∩ Q).card := by
  exact min_le_right _ _

/-- Total possible volume `pv(Q) = ∑_{j ∈ J} pv(j, Q)` (`main.tex:316`). -/
def pv [Fintype J] (Q : Finset (Fin (I.horizon + 1))) : ℕ :=
  ∑ j : J, I.pvJob j Q

/-- Sum formula for `Instance.pv`. -/
theorem pv_eq_sum [Fintype J] (Q : Finset (Fin (I.horizon + 1))) :
    I.pv Q = ∑ j : J, I.pvJob j Q := by
  rfl

/-- Density `φ(Q) = fv(Q) / |Q|` (`main.tex:325`). -/
noncomputable def density [Fintype J] (Q : Finset (Fin (I.horizon + 1))) : ℝ :=
  (I.fv Q : ℝ) / (Q.card : ℝ)

/-- Ratio formula for `Instance.density`. -/
theorem density_eq_div [Fintype J] (Q : Finset (Fin (I.horizon + 1))) :
    I.density Q = (I.fv Q : ℝ) / (Q.card : ℝ) := by
  rfl

/-- Peak density `φ̂(Q) = max_{Q' ⊆ Q} φ(Q')` (`main.tex:327`). -/
noncomputable def peakDensity [Fintype J] (Q : Finset (Fin (I.horizon + 1))) : ℝ :=
  Q.powerset.sup' ⟨∅, Finset.empty_mem_powerset Q⟩ fun Q' ↦ I.density Q'

/-- Deficiency `def(Q) = fv(Q) - ∑_{t ∈ Q} m_t` (`main.tex:329`). -/
def deficiency [Fintype J] (u : Fin (I.horizon + 1) → ℕ)
    (Q : Finset (Fin (I.horizon + 1))) : ℤ :=
  (I.fv Q : ℤ) - ∑ t ∈ Q, (u t : ℤ)

/-- Formula for `Instance.deficiency`. -/
theorem deficiency_eq_sub [Fintype J] (u : Fin (I.horizon + 1) → ℕ)
    (Q : Finset (Fin (I.horizon + 1))) :
    I.deficiency u Q = (I.fv Q : ℤ) - ∑ t ∈ Q, (u t : ℤ) := by
  rfl

/-- Excess `exc(Q) = ∑_{t ∈ Q} l_t - pv(Q)` (`main.tex:331`). -/
def excess [Fintype J] (l : Fin (I.horizon + 1) → ℕ)
    (Q : Finset (Fin (I.horizon + 1))) : ℤ :=
  (∑ t ∈ Q, (l t : ℤ)) - (I.pv Q : ℤ)

/-- Formula for `Instance.excess`. -/
theorem excess_eq_sub [Fintype J] (l : Fin (I.horizon + 1) → ℕ)
    (Q : Finset (Fin (I.horizon + 1))) :
    I.excess l Q = (∑ t ∈ Q, (l t : ℤ)) - (I.pv Q : ℤ) := by
  rfl

/-- Density is always nonnegative. -/
theorem density_nonneg [Fintype J] (Q : Finset (Fin (I.horizon + 1))) : 0 ≤ I.density Q := by
  unfold density
  positivity

/-- `density Q' ≤ peakDensity Q` whenever `Q' ⊆ Q`. -/
theorem density_le_peakDensity [Fintype J] {Q' Q : Finset (Fin (I.horizon + 1))} (h : Q' ⊆ Q) :
    I.density Q' ≤ I.peakDensity Q :=
  Finset.le_sup' (fun S ↦ I.density S) (Finset.mem_powerset.mpr h)

/-- Peak density is monotone under subset inclusion. -/
theorem peakDensity_mono [Fintype J] {Q₁ Q₂ : Finset (Fin (I.horizon + 1))} (h : Q₁ ⊆ Q₂) :
    I.peakDensity Q₁ ≤ I.peakDensity Q₂ := by
  unfold peakDensity
  refine Finset.sup'_le _ _ fun S hS ↦ ?_
  exact I.density_le_peakDensity (Finset.Subset.trans (Finset.mem_powerset.mp hS) h)

/-- If `x < peakDensity Q` and `0 ≤ x`, then some nonempty subset `Q' ⊆ Q` has `x < density Q'`.
-/
theorem exists_subset_density_gt_of_lt_peakDensity [Fintype J]
    {Q : Finset (Fin (I.horizon + 1))} {x : ℝ} (hx : 0 ≤ x) (hlt : x < I.peakDensity Q) :
    ∃ Q' ⊆ Q, Q'.Nonempty ∧ x < I.density Q' := by
  by_contra hall
  push Not at hall
  have hle : I.peakDensity Q ≤ x := by
    unfold peakDensity
    refine Finset.sup'_le _ _ fun Q' hQ'mem ↦ ?_
    have hQ'sub : Q' ⊆ Q := Finset.mem_powerset.mp hQ'mem
    by_cases hQ'ne : Q'.Nonempty
    · exact hall Q' hQ'sub hQ'ne
    · rw [Finset.not_nonempty_iff_eq_empty] at hQ'ne
      subst hQ'ne
      simpa [density] using hx
  exact not_le_of_gt hlt hle

end Instance

namespace Schedule

variable {J : Type*} {I : Instance J}

/-- Unnecessary volume `uv_S(j, Q) = vol_S(j, Q) - fv(j, Q)` (`main.tex:307`). -/
noncomputable def uvJob (S : Schedule I) (j : J) (Q : Finset (Fin (I.horizon + 1))) : ℕ :=
  S.volJob j Q - I.fvJob j Q

/-- Subtraction formula for `uvJob`. -/
theorem uvJob_eq_sub (S : Schedule I) (j : J) (Q : Finset (Fin (I.horizon + 1))) :
    S.uvJob j Q = S.volJob j Q - I.fvJob j Q := by
  rfl

/-- Unnecessary volume summed over a subset of jobs `J'`. -/
noncomputable def uvJobs (S : Schedule I) (J' : Finset J)
    (Q : Finset (Fin (I.horizon + 1))) : ℕ :=
  ∑ j ∈ J', S.uvJob j Q

/-- Total unnecessary volume `uv_S(Q) = uv_S(J, Q)`. -/
noncomputable def uv [Fintype J] (S : Schedule I) (Q : Finset (Fin (I.horizon + 1))) : ℕ :=
  S.uvJobs Finset.univ Q

/-- Sum formula for `Schedule.uv`. -/
theorem uv_eq_sum [Fintype J] (S : Schedule I) (Q : Finset (Fin (I.horizon + 1))) :
    S.uv Q = ∑ j : J, S.uvJob j Q := by
  rfl

/-- For every feasible schedule `S`, job `j`, and set `Q`, `fv(j, Q) ≤ vol_S(j, Q)`
(`main.tex:318`). -/
theorem IsFeasible.fvJob_le_volJob {S : Schedule I} (hS : S.IsFeasible) (j : J)
    (Q : Finset (Fin (I.horizon + 1))) :
    I.fvJob j Q ≤ S.volJob j Q := by
  have hcompl := hS.volJob_add_compl j Q
  have hle := hS.volJob_le_card_inter j Qᶜ
  have heq : I.execInterval j ∩ Qᶜ = I.execInterval j \ Q := by
    ext t
    simp [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl]
  rw [heq] at hle
  simp only [Instance.fvJob]
  omega

/-- For every feasible schedule `S`, job `j`, and set `Q`, `vol_S(j, Q) ≤ pv(j, Q)`
(`main.tex:318`). -/
theorem IsFeasible.volJob_le_pvJob {S : Schedule I} (hS : S.IsFeasible) (j : J)
    (Q : Finset (Fin (I.horizon + 1))) :
    S.volJob j Q ≤ I.pvJob j Q :=
  le_min (hS.volJob_le_procVol j Q) (hS.volJob_le_card_inter j Q)

/-- Total volume sandwiches between forced volume and possible volume (`main.tex:318`). -/
theorem IsFeasible.fv_le_vol [Fintype J] {S : Schedule I} (hS : S.IsFeasible)
    (Q : Finset (Fin (I.horizon + 1))) :
    I.fv Q ≤ S.vol Q :=
  Finset.sum_le_sum fun j _ ↦ hS.fvJob_le_volJob j Q

/-- Total volume is at most total possible volume (`main.tex:318`). -/
theorem IsFeasible.vol_le_pv [Fintype J] {S : Schedule I} (hS : S.IsFeasible)
    (Q : Finset (Fin (I.horizon + 1))) :
    S.vol Q ≤ I.pv Q :=
  Finset.sum_le_sum fun j _ ↦ hS.volJob_le_pvJob j Q

/-- `fv(Q) + uv_S(Q) = vol_S(Q)` for every feasible schedule `S`. -/
theorem IsFeasible.fv_add_uv_eq_vol [Fintype J] {S : Schedule I} (hS : S.IsFeasible)
    (Q : Finset (Fin (I.horizon + 1))) :
    I.fv Q + S.uv Q = S.vol Q := by
  simp only [Instance.fv, Instance.fvJobs, uv, uvJobs, uvJob, vol, volJobs,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Nat.add_sub_of_le (hS.fvJob_le_volJob j Q)

/-- Key characterization of tight forced volume for a single job `j`:
`fv(j, Q) = vol_S(j, Q)` iff either `vol_S(j, Q) = 0` or `j` runs in every slot of `E_j \ Q`. -/
theorem IsFeasible.fvJob_eq_volJob_iff {S : Schedule I} (hS : S.IsFeasible) {j : J}
    {Q : Finset (Fin (I.horizon + 1))} :
    I.fvJob j Q = S.volJob j Q ↔
      S.volJob j Q = 0 ∨ ∀ t ∈ I.execInterval j \ Q, S.runsAt j t := by
  classical
  have hcompl := hS.volJob_add_compl j Q
  have hsub : Qᶜ.filter (fun t ↦ S.runsAt j t) ⊆ I.execInterval j \ Q := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_compl] at ht
    obtain ⟨k, hk⟩ := ht.2
    exact Finset.mem_sdiff.mpr ⟨hS.in_exec k t j hk, ht.1⟩
  have hcard_le : S.volJob j Qᶜ ≤ (I.execInterval j \ Q).card := Finset.card_le_card hsub
  have hall_iff : (∀ t ∈ I.execInterval j \ Q, S.runsAt j t) ↔
      S.volJob j Qᶜ = (I.execInterval j \ Q).card := by
    constructor
    · intro hall
      have heq : Qᶜ.filter (fun t ↦ S.runsAt j t) = I.execInterval j \ Q := by
        ext t
        constructor
        · exact fun ht ↦ hsub ht
        · intro ht
          rw [Finset.mem_sdiff] at ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr ht.2, hall t (Finset.mem_sdiff.mpr ht)⟩
      simp only [volJob, heq]
    · intro hcard t ht
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      rw [← heq, Finset.mem_filter] at ht
      exact ht.2
  rw [hall_iff]
  simp only [Instance.fvJob]
  omega

/-- Total forced volume equals total volume iff it holds for every job `j`. -/
theorem IsFeasible.fv_eq_vol_iff [Fintype J] {S : Schedule I} (hS : S.IsFeasible)
    {Q : Finset (Fin (I.horizon + 1))} :
    I.fv Q = S.vol Q ↔ ∀ j : J, I.fvJob j Q = S.volJob j Q := by
  constructor
  · intro heq j
    have hle : ∀ j' ∈ (Finset.univ : Finset J), I.fvJob j' Q ≤ S.volJob j' Q :=
      fun j' _ ↦ hS.fvJob_le_volJob j' Q
    have hge := (Finset.sum_eq_sum_iff_of_le hle).mp heq
    exact hge j (Finset.mem_univ j)
  · intro hall
    exact Finset.sum_congr rfl fun j _ ↦ hall j

/-- Closure of `fv(Q) = vol_S(Q)` under binary union (`main.tex:411`). -/
theorem IsFeasible.fv_union_eq_vol_union [Fintype J] {S : Schedule I} (hS : S.IsFeasible)
    {Q₁ Q₂ : Finset (Fin (I.horizon + 1))}
    (h₁ : I.fv Q₁ = S.vol Q₁) (h₂ : I.fv Q₂ = S.vol Q₂) :
    I.fv (Q₁ ∪ Q₂) = S.vol (Q₁ ∪ Q₂) := by
  classical
  rw [hS.fv_eq_vol_iff] at h₁ h₂ ⊢
  intro j
  have hj₁ := (hS.fvJob_eq_volJob_iff).mp (h₁ j)
  have hj₂ := (hS.fvJob_eq_volJob_iff).mp (h₂ j)
  rw [hS.fvJob_eq_volJob_iff]
  rcases hj₁ with h1z | h1all
  · rcases hj₂ with h2z | h2all
    · left
      simp only [volJob, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1z h2z ⊢
      intro t ht
      rcases Finset.mem_union.mp ht with ht₁ | ht₂
      · exact h1z ht₁
      · exact h2z ht₂
    · right
      intro t ht
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at ht
      exact h2all t (Finset.mem_sdiff.mpr ⟨ht.1, ht.2.2⟩)
  · right
    intro t ht
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at ht
    exact h1all t (Finset.mem_sdiff.mpr ⟨ht.1, ht.2.1⟩)

/-- If `peakDensity Q > k - 1` (for `k ≥ 1`), then every feasible schedule must have at least
`k` busy processors at some slot `t ∈ Q` (`main.tex:334`). -/
theorem IsFeasible.exists_busyCount_ge_of_peakDensity_gt [Fintype J] {S : Schedule I}
    (hS : S.IsFeasible) {Q : Finset (Fin (I.horizon + 1))} {k : ℕ} (hk : 1 ≤ k)
    (hgt : (k : ℝ) - 1 < I.peakDensity Q) :
    ∃ t ∈ Q, k ≤ busyCount S.busyPattern t := by
  have hnonneg : 0 ≤ (k : ℝ) - 1 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  obtain ⟨Q', hQ'sub, hQ'ne, hQ'gt⟩ :=
    I.exists_subset_density_gt_of_lt_peakDensity hnonneg hgt
  have hcard_pos : (0 : ℝ) < (Q'.card : ℝ) := by exact_mod_cast hQ'ne.card_pos
  rw [Instance.density, lt_div_iff₀ hcard_pos] at hQ'gt
  have hfv_le_nat : I.fv Q' ≤ ∑ t ∈ Q', busyCount S.busyPattern t := by
    rw [← hS.vol_eq_sum_busyCount]
    exact hS.fv_le_vol Q'
  have hfv_le : (I.fv Q' : ℝ) ≤ ∑ t ∈ Q', (busyCount S.busyPattern t : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hfv_le_nat
  by_contra hall
  push Not at hall
  have hsum_le : ∑ t ∈ Q', busyCount S.busyPattern t ≤ Q'.card * (k - 1) := by
    calc ∑ t ∈ Q', busyCount S.busyPattern t
        ≤ ∑ _t ∈ Q', (k - 1) :=
          Finset.sum_le_sum fun t ht ↦ Nat.le_sub_one_of_lt (hall t (hQ'sub ht))
      _ = Q'.card * (k - 1) := by simp
  have hsum_le_real : ∑ t ∈ Q', (busyCount S.busyPattern t : ℝ) ≤
      ((k : ℝ) - 1) * (Q'.card : ℝ) := by
    rw [← Nat.cast_sum]
    have h1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
    have h2 : ((∑ t ∈ Q', busyCount S.busyPattern t : ℕ) : ℝ) ≤
        (Q'.card : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast hsum_le
    rw [h1] at h2
    linarith
  linarith

end Schedule

attribute [nolint defsWithUnderscore]
  TimeInterval.lo TimeInterval.hi TimeInterval.toFinset TimeInterval.len TimeInterval.singleton
  TimeInterval.full TimeInterval.instFintype instDecidableEqTimeInterval
  instDecidableEqTimeInterval.decEq Instance.horizon Instance.numProcs Instance.release
  Instance.deadline Instance.execInterval Instance.procVol Instance.totalProcVol
  Instance.turnOnCost Instance.fvJob Instance.fvJobs Instance.fv Instance.pvJob Instance.pv
  Instance.deficiency Instance.excess Instance.density Instance.peakDensity Schedule.assign
  Schedule.runsAt Schedule.busyPattern Schedule.instDecidableRunsAt Schedule.volJob
  Schedule.volJobs Schedule.vol Schedule.uvJob Schedule.uvJobs Schedule.uv
  Schedule.InstanceFeasible Schedule.BoundedInstanceFeasible Schedule.cost
  HasStairProperty busyCount busySlots busyIntervals idleIntervals internalIdleIntervals
  IsBusyInterval IsIdleInterval IsEngagement instDecidableIsBusyInterval
  instDecidableIsIdleInterval instDecidableIsEngagement optPowerState PowerCompatible
  onSlots turnOnCount onCost offCost powerCost procCost totalPowerCost totalCost

end Papers.arxiv_2307_00949

end
