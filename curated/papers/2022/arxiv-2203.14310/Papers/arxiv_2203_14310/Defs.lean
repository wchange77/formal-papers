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

public import CslibFrontier.DataStructure.StateTransition
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Dynamic Interval Scheduling (`arXiv:2203.14310`)

This module formalizes the foundational objects of Paweł Gawrychowski and Karol Pokorski,
*Sublinear Dynamic Interval Scheduling (on one or multiple machines)* (`arXiv:2203.14310`):

- Intervals `(s, f)` with `s < f` over any linear order `α`, compatibility, overlap,
  containment, and pairwise distinct endpoints (`main.tex:121-126, 307-316`).
- Static Interval Scheduling (`IS`), multi-machine Interval Scheduling (`IS+`), and Weighted
  Interval Scheduling (`WIS`), together with their dynamic `Cslib.DataStructure.StateTransitionSpec`
  specifications (`disSpec`, `dwisSpec`).
- Leftmost compatible interval `LC` (`main.tex:246-251`), the greedy chain, greedy depth and layers
  (`main.tex:588-592`), active and inactive intervals (`def:active_inactive`, `main.tex:400-405`),
  and `lemma:only_active` (`main.tex:407-411`).

## Main definitions

- `Interval`: interval `(start, finish)` with `start < finish`, ordered by `(finish, start)`.
- `StartOrd`: type synonym for `Interval` ordered by `(start, finish)`.
- `Compatible`, `Overlaps`, `ContainedIn`, `DistinctEndpoints`.
- `IsCompatibleSet`, `optIS`, `IsMultiSchedule`, `optISPlus`, `optWIS`.
- `DisOp`, `disSpec`, `DwisOp`, `dwisSpec`.
- `earliestInterval`, `leftmostCompatible`, `greedyChain`, `greedyDepth`, `greedyLayer`,
  `greedyIS`, `IsActive`, `activeSet`.

## Main results

- `activeSet_monotonic`: active intervals form a strictly monotonic collection under distinct
  endpoints (`main.tex:422-425`).
- `lemma_only_active`: the greedy algorithm resumed from `I ∈ S` selects only active intervals
  after `I` (`lemma:only_active`, `main.tex:407-411`).
- `greedyDepth_antitone`: depth in the greedy tree is antitone in finish time.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

universe u

/-! ### Intervals, Compatibility, Containment, and Distinct Endpoints -/

/-- A non-empty interval `(start, finish)` over a linear order `α`. -/
@[ext]
structure Interval (α : Type u) [LinearOrder α] where
  /-- Left endpoint `s_i`. -/
  start : α
  /-- Right endpoint `f_i`. -/
  finish : α
  /-- Strict ordering `s_i < f_i`. -/
  lt : start < finish
  deriving DecidableEq

namespace Interval

variable {α : Type u} [LinearOrder α]

/-- Primary ordering on intervals: increasing finish time, breaking ties by decreasing start time
(so shorter intervals come first and `earliestInterval` / `leftmostCompatible` are always active
even without distinct endpoints). Under `DistinctEndpoints`, `I < J ↔ I.finish < J.finish`. -/
instance instLinearOrder : LinearOrder (Interval α) where
  le I J := I.finish < J.finish ∨ (I.finish = J.finish ∧ J.start ≤ I.start)
  lt I J := I.finish < J.finish ∨ (I.finish = J.finish ∧ J.start < I.start)
  le_refl I := Or.inr ⟨rfl, le_rfl⟩
  le_trans I J K h1 h2 := by
    rcases h1 with h1 | ⟨hf1, hs1⟩
    · rcases h2 with h2 | ⟨hf2, _⟩
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl (hf2 ▸ h1)
    · rcases h2 with h2 | ⟨hf2, hs2⟩
      · exact Or.inl (hf1.symm ▸ h2)
      · exact Or.inr ⟨hf1.trans hf2, le_trans hs2 hs1⟩
  lt_iff_le_not_ge I J := by
    constructor
    · rintro (h | ⟨hf, hs⟩)
      · refine ⟨Or.inl h, ?_⟩
        rintro (h' | ⟨hf', _⟩)
        · exact lt_asymm h h'
        · exact ne_of_lt h hf'.symm
      · refine ⟨Or.inr ⟨hf, le_of_lt hs⟩, ?_⟩
        rintro (h' | ⟨_, hs'⟩)
        · exact ne_of_lt h' hf.symm
        · exact not_le_of_gt hs hs'
    · rintro ⟨h1 | ⟨hf, hs⟩, hnot⟩
      · exact Or.inl h1
      · refine Or.inr ⟨hf, lt_of_le_not_ge hs ?_⟩
        intro hs'
        exact hnot (Or.inr ⟨hf.symm, hs'⟩)
  le_antisymm I J h1 h2 := by
    ext
    · rcases h1 with h1 | ⟨hf1, hs1⟩
      · rcases h2 with h2 | ⟨hf2, _⟩
        · exact absurd h1 (not_lt_of_gt h2)
        · exact absurd hf2 (ne_of_gt h1)
      · rcases h2 with h2 | ⟨_, hs2⟩
        · exact absurd hf1 (ne_of_gt h2)
        · exact le_antisymm hs2 hs1
    · rcases h1 with h1 | ⟨hf1, _⟩
      · rcases h2 with h2 | ⟨hf2, _⟩
        · exact absurd h1 (not_lt_of_gt h2)
        · exact absurd hf2 (ne_of_gt h1)
      · exact hf1
  le_total I J := by
    rcases lt_trichotomy I.finish J.finish with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total J.start I.start with hs | hs
      · exact Or.inl (Or.inr ⟨h, hs⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hs⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE := fun I J => inferInstanceAs (Decidable (I.finish < J.finish ∨
    (I.finish = J.finish ∧ J.start ≤ I.start)))
  toDecidableEq := inferInstance
  toDecidableLT := fun I J => inferInstanceAs (Decidable (I.finish < J.finish ∨
    (I.finish = J.finish ∧ J.start < I.start)))

/-- Characterize `I ≤ J` by finish-first (shorter-first on ties) order. -/
theorem le_iff (I J : Interval α) :
    I ≤ J ↔ I.finish < J.finish ∨ (I.finish = J.finish ∧ J.start ≤ I.start) :=
  Iff.rfl

/-- Characterize `I < J` by finish-first (shorter-first on ties) order. -/
theorem lt_iff (I J : Interval α) :
    I < J ↔ I.finish < J.finish ∨ (I.finish = J.finish ∧ J.start < I.start) :=
  Iff.rfl

/-- `I ≤ J` implies `I.finish ≤ J.finish`. -/
theorem finish_le_of_le {I J : Interval α} (h : I ≤ J) : I.finish ≤ J.finish := by
  rcases h with h | ⟨hf, _⟩
  · exact le_of_lt h
  · exact le_of_eq hf

/-- `I.finish < J.finish` implies `I < J`. -/
theorem lt_of_finish_lt {I J : Interval α} (h : I.finish < J.finish) : I < J :=
  Or.inl h

/-- `I < J` implies `I.finish ≤ J.finish`. -/
theorem finish_le_of_lt {I J : Interval α} (h : I < J) : I.finish ≤ J.finish :=
  finish_le_of_le (le_of_lt h)

end Interval

/-- Type synonym for intervals ordered primarily by `(start, finish)`. -/
@[ext]
structure StartOrd (α : Type u) [LinearOrder α] where
  /-- The underlying interval. -/
  val : Interval α
  deriving DecidableEq

namespace StartOrd

variable {α : Type u} [LinearOrder α]

/-- Linear order on intervals sorted by `(start, finish)`. -/
instance instLinearOrder : LinearOrder (StartOrd α) where
  le a b := a.val.start < b.val.start ∨ (a.val.start = b.val.start ∧ a.val.finish ≤ b.val.finish)
  lt a b := a.val.start < b.val.start ∨ (a.val.start = b.val.start ∧ a.val.finish < b.val.finish)
  le_refl a := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c h1 h2 := by
    rcases h1 with h1 | ⟨hs1, hf1⟩
    · rcases h2 with h2 | ⟨hs2, _⟩
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl (hs2 ▸ h1)
    · rcases h2 with h2 | ⟨hs2, hf2⟩
      · exact Or.inl (hs1.symm ▸ h2)
      · exact Or.inr ⟨hs1.trans hs2, le_trans hf1 hf2⟩
  lt_iff_le_not_ge a b := by
    constructor
    · rintro (h | ⟨hs, hf⟩)
      · refine ⟨Or.inl h, ?_⟩
        rintro (h' | ⟨hs', _⟩)
        · exact lt_asymm h h'
        · exact ne_of_lt h hs'.symm
      · refine ⟨Or.inr ⟨hs, le_of_lt hf⟩, ?_⟩
        rintro (h' | ⟨_, hf'⟩)
        · exact ne_of_lt h' hs.symm
        · exact not_le_of_gt hf hf'
    · rintro ⟨h1 | ⟨hs, hf⟩, hnot⟩
      · exact Or.inl h1
      · refine Or.inr ⟨hs, lt_of_le_not_ge hf ?_⟩
        intro hf'
        exact hnot (Or.inr ⟨hs.symm, hf'⟩)
  le_antisymm a b h1 h2 := by
    ext
    · rcases h1 with h1 | ⟨hs1, _⟩
      · rcases h2 with h2 | ⟨hs2, _⟩
        · exact absurd h1 (not_lt_of_gt h2)
        · exact absurd hs2 (ne_of_gt h1)
      · exact hs1
    · rcases h1 with h1 | ⟨hs1, hf1⟩
      · rcases h2 with h2 | ⟨hs2, _⟩
        · exact absurd h1 (not_lt_of_gt h2)
        · exact absurd hs2 (ne_of_gt h1)
      · rcases h2 with h2 | ⟨_, hf2⟩
        · exact absurd hs1 (ne_of_gt h2)
        · exact le_antisymm hf1 hf2
  le_total a b := by
    rcases lt_trichotomy a.val.start b.val.start with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.val.finish b.val.finish with hf | hf
      · exact Or.inl (Or.inr ⟨h, hf⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hf⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE := fun a b => inferInstanceAs (Decidable (a.val.start < b.val.start ∨
    (a.val.start = b.val.start ∧ a.val.finish ≤ b.val.finish)))
  toDecidableEq := inferInstance
  toDecidableLT := fun a b => inferInstanceAs (Decidable (a.val.start < b.val.start ∨
    (a.val.start = b.val.start ∧ a.val.finish < b.val.finish)))

end StartOrd

section CorePredicates

variable {α : Type u} [LinearOrder α]

/-- Two intervals are *compatible* (disjoint as half-open intervals `[s, f)`) if one finishes at or
before the other starts (`main.tex:123-124, 249`). -/
@[expose] def Compatible (I J : Interval α) : Prop :=
  I.finish ≤ J.start ∨ J.finish ≤ I.start

/-- Endpoint characterization of interval compatibility. -/
theorem compatible_iff (I J : Interval α) :
    Compatible I J ↔ I.finish ≤ J.start ∨ J.finish ≤ I.start := Iff.rfl

instance instDecidableCompatible (I J : Interval α) : Decidable (Compatible I J) :=
  inferInstanceAs (Decidable (I.finish ≤ J.start ∨ J.finish ≤ I.start))

/-- Compatibility is symmetric. -/
theorem Compatible.symm {I J : Interval α} (h : Compatible I J) : Compatible J I :=
  h.elim Or.inr Or.inl

/-- No interval is compatible with itself. -/
theorem not_compatible_self (I : Interval α) : ¬ Compatible I I := by
  rintro (h | h) <;> exact not_le_of_gt I.lt h

/-- Two intervals *overlap* when they are not compatible. -/
@[expose] def Overlaps (I J : Interval α) : Prop :=
  ¬ Compatible I J

instance instDecidableOverlaps (I J : Interval α) : Decidable (Overlaps I J) :=
  inferInstanceAs (Decidable (¬ Compatible I J))

/-- Overlap characterization in terms of endpoints. -/
theorem overlaps_iff (I J : Interval α) :
    Overlaps I J ↔ I.start < J.finish ∧ J.start < I.finish := by
  simp only [Overlaps, Compatible, not_or, not_le, and_comm]

/-- `J` is contained inside `I` (`s_I ≤ s_J ≤ f_J ≤ f_I`). -/
@[expose] def ContainedIn (J I : Interval α) : Prop :=
  I.start ≤ J.start ∧ J.finish ≤ I.finish

/-- Endpoint characterization of interval containment. -/
theorem containedIn_iff (J I : Interval α) :
    ContainedIn J I ↔ I.start ≤ J.start ∧ J.finish ≤ I.finish := Iff.rfl

instance instDecidableContainedIn (J I : Interval α) : Decidable (ContainedIn J I) :=
  inferInstanceAs (Decidable (I.start ≤ J.start ∧ J.finish ≤ I.finish))

/-- If `J` is contained inside `I`, any interval compatible with `I` is also compatible with `J`. -/
theorem Compatible.of_containedIn {I J K : Interval α} (hc : ContainedIn J I)
    (h : Compatible I K) : Compatible J K := by
  rcases h with h | h
  · exact Or.inl (le_trans hc.2 h)
  · exact Or.inr (le_trans h hc.1)

/-- Pairwise distinct endpoints across a collection of intervals (`main.tex:315-316`):
distinct intervals have distinct start times and distinct finish times, and no start time equals
any finish time. -/
@[expose] def DistinctEndpoints (S : Finset (Interval α)) : Prop :=
  (∀ I ∈ S, ∀ J ∈ S, I.start = J.start → I = J) ∧
  (∀ I ∈ S, ∀ J ∈ S, I.finish = J.finish → I = J) ∧
  (∀ I ∈ S, ∀ J ∈ S, I.start ≠ J.finish)

/-- Distinctness of endpoints is inherited by subsets. -/
theorem DistinctEndpoints.subset {S T : Finset (Interval α)} (hT : T ⊆ S)
    (hS : DistinctEndpoints S) : DistinctEndpoints T :=
  ⟨fun _ h1 _ h2 => hS.1 _ (hT h1) _ (hT h2),
   fun _ h1 _ h2 => hS.2.1 _ (hT h1) _ (hT h2),
   fun _ h1 _ h2 => hS.2.2 _ (hT h1) _ (hT h2)⟩

/-- Under `DistinctEndpoints`, the interval order `<` agrees with strict finish-time order. -/
theorem DistinctEndpoints.lt_iff_finish_lt {S : Finset (Interval α)} (hS : DistinctEndpoints S)
    {I J : Interval α} (hI : I ∈ S) (hJ : J ∈ S) :
    I < J ↔ I.finish < J.finish := by
  constructor
  · rintro (h | ⟨hf, hs⟩)
    · exact h
    · exact absurd (hS.2.1 I hI J hJ hf) (by
        intro heq; subst heq; exact lt_irrefl _ hs)
  · exact Interval.lt_of_finish_lt

/-- Under `DistinctEndpoints`, `I ≤ J ↔ I.finish ≤ J.finish`. -/
theorem DistinctEndpoints.le_iff_finish_le {S : Finset (Interval α)} (hS : DistinctEndpoints S)
    {I J : Interval α} (hI : I ∈ S) (hJ : J ∈ S) :
    I ≤ J ↔ I.finish ≤ J.finish := by
  constructor
  · exact Interval.finish_le_of_le
  · intro hf
    rcases lt_or_eq_of_le hf with h | h
    · exact le_of_lt (Interval.lt_of_finish_lt h)
    · exact le_of_eq (hS.2.1 I hI J hJ h)

/-- Under `DistinctEndpoints`, `∅` has distinct endpoints. -/
theorem distinctEndpoints_empty : DistinctEndpoints (∅ : Finset (Interval α)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro _ h <;> cases h

/-! ### Static Interval Scheduling (`IS`, `IS+`, `WIS`) -/

/-- A set of intervals is compatible if its distinct elements are pairwise compatible. -/
@[expose] def IsCompatibleSet (T : Finset (Interval α)) : Prop :=
  (T : Set (Interval α)).Pairwise Compatible

instance instDecidableIsCompatibleSet (T : Finset (Interval α)) :
    Decidable (IsCompatibleSet T) := by
  have hiff : IsCompatibleSet T ↔ ∀ I ∈ T, ∀ J ∈ T, I ≠ J → Compatible I J := Iff.rfl
  exact decidable_of_iff (∀ I ∈ T, ∀ J ∈ T, I ≠ J → Compatible I J) hiff.symm

/-- Maximum cardinality of a pairwise compatible subset of `S` (1-machine `IS` optimum). -/
@[expose] def optIS (S : Finset (Interval α)) : ℕ :=
  (S.powerset.filter (fun T => IsCompatibleSet T)).sup Finset.card

/-- The empty collection has 1-machine optimum `0`. -/
theorem optIS_empty : optIS (∅ : Finset (Interval α)) = 0 := by
  simp [optIS]

/-- Every compatible subset of `S` has cardinality at most `optIS S`. -/
theorem card_le_optIS {S T : Finset (Interval α)} (hT : T ⊆ S) (hc : IsCompatibleSet T) :
    T.card ≤ optIS S :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT, hc⟩)

/-- There exists a compatible subset of `S` achieving `optIS S`. -/
theorem exists_isCompatibleSet_card_eq_optIS (S : Finset (Interval α)) :
    ∃ T ⊆ S, IsCompatibleSet T ∧ T.card = optIS S := by
  have hne : (S.powerset.filter (fun T => IsCompatibleSet T)).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset S), ?_⟩⟩
    intro _ h; simp at h
  obtain ⟨T, hTm, hTmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hTm
  exact ⟨T, hTm.1, hTm.2, hTmax.symm⟩

/-- An `m`-machine schedule assigns pairwise disjoint subsets of `S` to `Fin m`, each pairwise
compatible (`main.tex:191-194`). -/
@[expose] def IsMultiSchedule (m : ℕ) (S : Finset (Interval α))
    (sched : Fin m → Finset (Interval α)) : Prop :=
  (∀ j, sched j ⊆ S) ∧
  (∀ j, IsCompatibleSet (sched j)) ∧
  Pairwise (fun j₁ j₂ => Disjoint (sched j₁) (sched j₂))

/-- Total number of intervals scheduled across all `m` machines. -/
@[expose] def multiScheduleSize {m : ℕ} (sched : Fin m → Finset (Interval α)) : ℕ :=
  ∑ j : Fin m, (sched j).card

/-- Express `multiScheduleSize` as the sum of machine cardinalities. -/
theorem multiScheduleSize_eq_sum {m : ℕ} (sched : Fin m → Finset (Interval α)) :
    multiScheduleSize sched = ∑ j : Fin m, (sched j).card := rfl

/-- The empty `m`-machine schedule has total size `0`. -/
theorem multiScheduleSize_empty (m : ℕ) :
    multiScheduleSize (fun _ : Fin m => (∅ : Finset (Interval α))) = 0 := by
  simp [multiScheduleSize]

/-- Every `m`-machine schedule has total size at most `S.card`. -/
theorem multiScheduleSize_le_card {m : ℕ} {S : Finset (Interval α)}
    {sched : Fin m → Finset (Interval α)} (h : IsMultiSchedule m S sched) :
    multiScheduleSize sched ≤ S.card := by
  have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint sched :=
    fun _ _ _ _ hne => h.2.2 hne
  have hbi : (Finset.univ.biUnion sched).card = ∑ j : Fin m, (sched j).card :=
    Finset.card_biUnion hdisj
  rw [multiScheduleSize, ← hbi]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun j _ => h.1 j)

/-- Maximum number of intervals schedulable on `m` identical machines (`IS+` optimum). -/
noncomputable def optISPlus (m : ℕ) (S : Finset (Interval α)) : ℕ :=
  sSup {k : ℕ | ∃ sched : Fin m → Finset (Interval α),
    IsMultiSchedule m S sched ∧ multiScheduleSize sched = k}

/-- Every valid `m`-machine schedule has size at most `optISPlus m S`. -/
theorem multiScheduleSize_le_optISPlus {m : ℕ} {S : Finset (Interval α)}
    {sched : Fin m → Finset (Interval α)} (h : IsMultiSchedule m S sched) :
    multiScheduleSize sched ≤ optISPlus m S := by
  refine le_csSup ⟨S.card, ?_⟩ ⟨sched, h, rfl⟩
  rintro k ⟨sc, hsc, rfl⟩
  exact multiScheduleSize_le_card hsc

/-- There exists an `m`-machine schedule achieving `optISPlus m S`. -/
theorem exists_isMultiSchedule_size_eq_optISPlus (m : ℕ) (S : Finset (Interval α)) :
    ∃ sched : Fin m → Finset (Interval α),
      IsMultiSchedule m S sched ∧ multiScheduleSize sched = optISPlus m S := by
  have hne : {k : ℕ | ∃ sched : Fin m → Finset (Interval α),
      IsMultiSchedule m S sched ∧ multiScheduleSize sched = k}.Nonempty := by
    refine ⟨0, fun _ => ∅, ⟨fun _ => Finset.empty_subset S, fun _ _ h => by simp at h,
      fun _ _ _ => Finset.disjoint_empty_left ∅⟩, by simp [multiScheduleSize]⟩
  have hbdd : BddAbove {k : ℕ | ∃ sched : Fin m → Finset (Interval α),
      IsMultiSchedule m S sched ∧ multiScheduleSize sched = k} := by
    refine ⟨S.card, ?_⟩
    rintro k ⟨sc, hsc, rfl⟩
    exact multiScheduleSize_le_card hsc
  exact Nat.sSup_mem hne hbdd

/-- For `m = 1`, `optISPlus 1 S` equals `optIS S`. -/
theorem optISPlus_one_eq_optIS (S : Finset (Interval α)) :
    optISPlus 1 S = optIS S := by
  apply le_antisymm
  · obtain ⟨sched, hsched, hsz⟩ := exists_isMultiSchedule_size_eq_optISPlus 1 S
    rw [← hsz, multiScheduleSize, Fin.sum_univ_one]
    exact card_le_optIS (hsched.1 0) (hsched.2.1 0)
  · obtain ⟨T, hTS, hTc, hTcard⟩ := exists_isCompatibleSet_card_eq_optIS S
    rw [← hTcard]
    let sched : Fin 1 → Finset (Interval α) := fun _ => T
    have hsched : IsMultiSchedule 1 S sched :=
      ⟨fun _ => hTS, fun _ => hTc, fun i j hne => absurd (Subsingleton.elim i j) hne⟩
    have hsz : multiScheduleSize sched = T.card := by simp [multiScheduleSize, sched]
    rw [← hsz]
    exact multiScheduleSize_le_optISPlus hsched

/-- Maximum total weight of a pairwise compatible subset of `S` (1-machine `WIS` optimum). -/
@[expose] def optWIS (S : Finset (Interval α)) (w : Interval α → ℕ) : ℕ :=
  (S.powerset.filter (fun T => IsCompatibleSet T)).sup (fun T => ∑ I ∈ T, w I)

/-- `optWIS` equals the supremum of total weights over compatible subsets. -/
theorem optWIS_eq_sup (S : Finset (Interval α)) (w : Interval α → ℕ) :
    optWIS S w = (S.powerset.filter (fun T => IsCompatibleSet T)).sup (fun T => ∑ I ∈ T, w I) :=
  rfl

/-- Every compatible subset of `S` has total weight at most `optWIS S w`. -/
theorem sum_weight_le_optWIS {S T : Finset (Interval α)} {w : Interval α → ℕ}
    (hT : T ⊆ S) (hc : IsCompatibleSet T) :
    ∑ I ∈ T, w I ≤ optWIS S w :=
  Finset.le_sup (f := fun U => ∑ I ∈ U, w I)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT, hc⟩)

/-- There exists a compatible subset of `S` achieving `optWIS S w`. -/
theorem exists_isCompatibleSet_weight_eq_optWIS (S : Finset (Interval α)) (w : Interval α → ℕ) :
    ∃ T ⊆ S, IsCompatibleSet T ∧ ∑ I ∈ T, w I = optWIS S w := by
  have hne : (S.powerset.filter (fun T => IsCompatibleSet T)).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset S), ?_⟩⟩
    intro _ h; simp at h
  obtain ⟨T, hTm, hTmax⟩ := Finset.exists_mem_eq_sup _ hne (fun U => ∑ I ∈ U, w I)
  rw [Finset.mem_filter, Finset.mem_powerset] at hTm
  exact ⟨T, hTm.1, hTm.2, hTmax.symm⟩

/-! ### Leftmost Compatible Interval (`LC`), Greedy Tree Depth/Layers, and Active Intervals -/

/-- The earliest-ending interval in `S` (or `none` if `S` is empty). -/
@[expose] def earliestInterval (S : Finset (Interval α)) : Option (Interval α) :=
  if h : S.Nonempty then some (S.min' h) else none

/-- Membership of `earliestInterval S = some I`. -/
theorem earliestInterval_mem {S : Finset (Interval α)} {I : Interval α}
    (h : earliestInterval S = some I) : I ∈ S := by
  unfold earliestInterval at h
  split_ifs at h with hne
  · cases h; exact Finset.min'_mem S hne

/-- Minimality of `earliestInterval S = some I`. -/
theorem earliestInterval_le {S : Finset (Interval α)} {I J : Interval α}
    (h : earliestInterval S = some I) (hJ : J ∈ S) : I ≤ J := by
  unfold earliestInterval at h
  split_ifs at h with hne
  · cases h; exact Finset.min'_le S J hJ

/-- `earliestInterval S = none` iff `S = ∅`. -/
theorem earliestInterval_eq_none_iff {S : Finset (Interval α)} :
    earliestInterval S = none ↔ S = ∅ := by
  unfold earliestInterval
  split_ifs with hne
  · simp [hne.ne_empty]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- The empty collection has no earliest interval. -/
theorem earliestInterval_empty : earliestInterval (∅ : Finset (Interval α)) = none :=
  earliestInterval_eq_none_iff.mpr rfl

/-- On a nonempty collection `S`, `earliestInterval S` equals `some (S.min' h)`. -/
theorem earliestInterval_of_nonempty {S : Finset (Interval α)} (h : S.Nonempty) :
    earliestInterval S = some (S.min' h) := by
  simp [earliestInterval, h]

/-- Uniqueness characterization of `earliestInterval S = some I`. -/
theorem earliestInterval_eq_some_iff {S : Finset (Interval α)} {I : Interval α} :
    earliestInterval S = some I ↔ I ∈ S ∧ ∀ J ∈ S, I ≤ J := by
  constructor
  · intro h; exact ⟨earliestInterval_mem h, fun J hJ => earliestInterval_le h hJ⟩
  · rintro ⟨hI, hmin⟩
    have hne : S.Nonempty := ⟨I, hI⟩
    rw [earliestInterval_of_nonempty hne]
    congr 1
    exact le_antisymm (Finset.min'_le S I hI) (hmin _ (Finset.min'_mem S hne))

/-- Definition 2 (`main.tex:246-251`): the *leftmost compatible* interval `LC(I)` in `S` is the
interval `J ∈ S` with smallest finish time such that `I.finish ≤ J.start`, or `none` (`⊥`) if no
such interval exists. -/
@[expose] def leftmostCompatible (S : Finset (Interval α)) (I : Interval α) :
    Option (Interval α) :=
  earliestInterval (S.filter (fun J => I.finish ≤ J.start))

/-- If `leftmostCompatible S I = some J`, then `J ∈ S`. -/
theorem leftmostCompatible_mem {S : Finset (Interval α)} {I J : Interval α}
    (h : leftmostCompatible S I = some J) : J ∈ S :=
  (Finset.mem_filter.mp (earliestInterval_mem h)).1

/-- If `leftmostCompatible S I = some J`, then `I.finish ≤ J.start`. -/
theorem leftmostCompatible_start_ge {S : Finset (Interval α)} {I J : Interval α}
    (h : leftmostCompatible S I = some J) : I.finish ≤ J.start :=
  (Finset.mem_filter.mp (earliestInterval_mem h)).2

/-- If `leftmostCompatible S I = some J`, then `I.finish < J.finish`. -/
theorem leftmostCompatible_finish_lt {S : Finset (Interval α)} {I J : Interval α}
    (h : leftmostCompatible S I = some J) : I.finish < J.finish :=
  lt_of_le_of_lt (leftmostCompatible_start_ge h) J.lt

/-- If `leftmostCompatible S I = some J`, then `I < J`. -/
theorem leftmostCompatible_lt {S : Finset (Interval α)} {I J : Interval α}
    (h : leftmostCompatible S I = some J) : I < J :=
  Interval.lt_of_finish_lt (leftmostCompatible_finish_lt h)

/-- If `leftmostCompatible S I = some J`, then `I` and `J` are compatible. -/
theorem leftmostCompatible_compatible {S : Finset (Interval α)} {I J : Interval α}
    (h : leftmostCompatible S I = some J) : Compatible I J :=
  Or.inl (leftmostCompatible_start_ge h)

/-- Minimality of `leftmostCompatible S I`: any `K ∈ S` with `I.finish ≤ K.start` satisfies
`J ≤ K`. -/
theorem leftmostCompatible_le {S : Finset (Interval α)} {I J K : Interval α}
    (h : leftmostCompatible S I = some J) (hK : K ∈ S) (hcompat : I.finish ≤ K.start) :
    J ≤ K :=
  earliestInterval_le h (Finset.mem_filter.mpr ⟨hK, hcompat⟩)

/-- `leftmostCompatible S I = none` iff no interval in `S` starts at or after `I.finish`. -/
theorem leftmostCompatible_eq_none_iff {S : Finset (Interval α)} {I : Interval α} :
    leftmostCompatible S I = none ↔ ∀ K ∈ S, K.start < I.finish := by
  rw [leftmostCompatible, earliestInterval_eq_none_iff, Finset.filter_eq_empty_iff]
  simp only [not_le]

/-- Monotonicity of `leftmostCompatible`: if `I₁.finish ≤ I₂.finish` and `LC(I₂) = some J₂`, then
`LC(I₁) = some J₁` with `J₁ ≤ J₂`. -/
theorem leftmostCompatible_mono {S : Finset (Interval α)} {I₁ I₂ J₂ : Interval α}
    (hle : I₁.finish ≤ I₂.finish) (h2 : leftmostCompatible S I₂ = some J₂) :
    ∃ J₁, leftmostCompatible S I₁ = some J₁ ∧ J₁ ≤ J₂ := by
  have hmem := leftmostCompatible_mem h2
  have hst := le_trans hle (leftmostCompatible_start_ge h2)
  cases h1 : leftmostCompatible S I₁ with
  | none =>
    exact absurd hst (not_le_of_gt ((leftmostCompatible_eq_none_iff.mp h1) J₂ hmem))
  | some J₁ =>
    exact ⟨J₁, rfl, leftmostCompatible_le h1 hmem hst⟩

/-- Uniqueness characterization of `leftmostCompatible S I = some J`. -/
theorem leftmostCompatible_eq_some_iff {S : Finset (Interval α)} {I J : Interval α} :
    leftmostCompatible S I = some J ↔
      J ∈ S ∧ I.finish ≤ J.start ∧ ∀ K ∈ S, I.finish ≤ K.start → J ≤ K := by
  constructor
  · intro h
    exact ⟨leftmostCompatible_mem h, leftmostCompatible_start_ge h,
      fun K hK hs => leftmostCompatible_le h hK hs⟩
  · rintro ⟨hJ, hst, hmin⟩
    cases h : leftmostCompatible S I with
    | none => exact absurd hst (not_le_of_gt ((leftmostCompatible_eq_none_iff.mp h) J hJ))
    | some J' =>
      have h1 : J' ≤ J := leftmostCompatible_le h hJ hst
      have h2 : J ≤ J' := hmin J' (leftmostCompatible_mem h) (leftmostCompatible_start_ge h)
      rw [le_antisymm h1 h2]

/-- Definition 4 (`def:active_inactive`, `main.tex:400-405`): an interval `I` in a collection `C`
is *active* if `I ∈ C` and no other interval `J ∈ C` satisfies `I.start ≤ J.start` and
`J.finish ≤ I.finish`. Otherwise `I` is *inactive*. -/
@[expose] def IsActive (C : Finset (Interval α)) (I : Interval α) : Prop :=
  I ∈ C ∧ ∀ J ∈ C, J ≠ I → ¬ ContainedIn J I

/-- Semantic characterization of `IsActive C I`. -/
theorem isActive_iff (C : Finset (Interval α)) (I : Interval α) :
    IsActive C I ↔ I ∈ C ∧ ∀ J ∈ C, J ≠ I → ¬ ContainedIn J I := Iff.rfl

instance instDecidableIsActive (C : Finset (Interval α)) (I : Interval α) :
    Decidable (IsActive C I) :=
  inferInstanceAs (Decidable (I ∈ C ∧ ∀ J ∈ C, J ≠ I → ¬ ContainedIn J I))

/-- The subset of active intervals in `C`. -/
@[expose] def activeSet (C : Finset (Interval α)) : Finset (Interval α) :=
  C.filter (fun I => ∀ J ∈ C, J ≠ I → ¬ ContainedIn J I)

/-- The active set of `∅` is `∅`. -/
theorem activeSet_empty : activeSet (∅ : Finset (Interval α)) = ∅ := by
  simp [activeSet]

/-- Membership characterization of `activeSet C`. -/
theorem mem_activeSet_iff {C : Finset (Interval α)} {I : Interval α} :
    I ∈ activeSet C ↔ IsActive C I :=
  Finset.mem_filter

/-- `activeSet C` is a subset of `C`. -/
theorem activeSet_subset (C : Finset (Interval α)) : activeSet C ⊆ C :=
  Finset.filter_subset _ C

/-- Every interval `I ∈ C` contains some active interval `J ∈ activeSet C` (`ContainedIn J I`). -/
theorem exists_active_containedIn {C : Finset (Interval α)} {I : Interval α} (hI : I ∈ C) :
    ∃ J ∈ activeSet C, ContainedIn J I := by
  have hwf : ∀ n (K : Interval α), K ∈ C → ContainedIn K I →
      (C.filter (fun L => L ≠ K ∧ ContainedIn L K)).card = n →
      ∃ J ∈ activeSet C, ContainedIn J I := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro K hKC hKI hcard
      by_cases hact : IsActive C K
      · exact ⟨K, mem_activeSet_iff.mpr hact, hKI⟩
      · simp only [IsActive, hKC, true_and, not_forall, Classical.not_not] at hact
        obtain ⟨L, hLC, hneLK, hLK⟩ := hact
        have hLI : ContainedIn L I := ⟨le_trans hKI.1 hLK.1, le_trans hLK.2 hKI.2⟩
        have hsub : C.filter (fun M => M ≠ L ∧ ContainedIn M L) ⊂
            C.filter (fun M => M ≠ K ∧ ContainedIn M K) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨L, Finset.mem_filter.mpr ⟨hLC, hneLK, hLK⟩, ?_⟩
            simp
          · intro M hM
            rw [Finset.mem_filter] at hM ⊢
            refine ⟨hM.1, ?_, le_trans hLK.1 hM.2.2.1, le_trans hM.2.2.2 hLK.2⟩
            intro hMK
            subst hMK
            apply hneLK
            ext
            · exact le_antisymm hM.2.2.1 hLK.1
            · exact le_antisymm hLK.2 hM.2.2.2
        have hlt : (C.filter (fun M => M ≠ L ∧ ContainedIn M L)).card < n :=
          hcard ▸ Finset.card_lt_card hsub
        exact ih _ hlt L hLC hLI rfl
  exact hwf _ I hI ⟨le_rfl, le_rfl⟩ rfl

/-- Monotonicity of active intervals (`main.tex:422-425`): for any two active intervals
`I, J ∈ activeSet C`, `I.start < J.start ↔ I.finish < J.finish`. -/
theorem activeSet_monotonic {C : Finset (Interval α)}
    {I J : Interval α} (hI : I ∈ activeSet C) (hJ : J ∈ activeSet C) :
    I.start < J.start ↔ I.finish < J.finish := by
  have hI' := mem_activeSet_iff.mp hI
  have hJ' := mem_activeSet_iff.mp hJ
  constructor
  · intro hs
    by_contra hnf
    rw [not_lt] at hnf
    have hne : J ≠ I := fun heq => lt_irrefl _ (heq ▸ hs)
    exact hI'.2 J hJ'.1 hne ⟨le_of_lt hs, hnf⟩
  · intro hf
    by_contra hns
    rw [not_lt] at hns
    have hne : I ≠ J := fun heq => lt_irrefl _ (heq ▸ hf)
    exact hJ'.2 I hI'.1 hne ⟨hns, le_of_lt hf⟩

/-- Every `earliestInterval` of a nonempty collection `S` is active in `S`. -/
theorem earliestInterval_isActive {S : Finset (Interval α)} {I : Interval α}
    (h : earliestInterval S = some I) : IsActive S I := by
  have hIS := earliestInterval_mem h
  refine ⟨hIS, fun J hJS hne hc => ?_⟩
  have hle := earliestInterval_le h hJS
  rcases hle with hlt | ⟨hf, hs⟩
  · exact not_lt_of_ge hc.2 hlt
  · exact hne (Interval.ext (le_antisymm hs hc.1) hf.symm)

/-- Every `leftmostCompatible S I` result is active in `S`. -/
theorem leftmostCompatible_isActive {S : Finset (Interval α)} {I J : Interval α}
    (h : leftmostCompatible S I = some J) : IsActive S J := by
  have hJS := leftmostCompatible_mem h
  have hst := leftmostCompatible_start_ge h
  refine ⟨hJS, fun K hKS hne hc => ?_⟩
  have hKst : I.finish ≤ K.start := le_trans hst hc.1
  have hle := leftmostCompatible_le h hKS hKst
  rcases hle with hlt | ⟨hf, hs⟩
  · exact not_lt_of_ge hc.2 hlt
  · exact hne (Interval.ext (le_antisymm hs hc.1) hf.symm)

/-- `leftmostCompatible S I` equals `leftmostCompatible (activeSet S) I`. -/
theorem leftmostCompatible_activeSet (S : Finset (Interval α)) (I : Interval α) :
    leftmostCompatible (activeSet S) I = leftmostCompatible S I := by
  cases h : leftmostCompatible S I with
  | none =>
    rw [leftmostCompatible_eq_none_iff] at h ⊢
    exact fun K hK => h K (activeSet_subset S hK)
  | some J =>
    rw [leftmostCompatible_eq_some_iff]
    refine ⟨mem_activeSet_iff.mpr (leftmostCompatible_isActive h),
      leftmostCompatible_start_ge h, fun K hK hs =>
        leftmostCompatible_le h (activeSet_subset S hK) hs⟩

/-- `earliestInterval (activeSet S)` equals `earliestInterval S`. -/
theorem earliestInterval_activeSet (S : Finset (Interval α)) :
    earliestInterval (activeSet S) = earliestInterval S := by
  cases h : earliestInterval S with
  | none =>
    rw [earliestInterval_eq_none_iff] at h
    subst h
    simp [earliestInterval, activeSet]
  | some I =>
    have hIa : I ∈ activeSet S := mem_activeSet_iff.mpr (earliestInterval_isActive h)
    have hne : (activeSet S).Nonempty := ⟨I, hIa⟩
    unfold earliestInterval
    simp only [hne, ↓reduceDIte]
    congr 1
    exact le_antisymm (Finset.min'_le _ I hIa)
      (earliestInterval_le h (activeSet_subset S (Finset.min'_mem _ hne)))

/-- The greedy chain `{I, LC(I), LC²(I), ...}` resumed from `I` inside `S`. -/
def greedyChain (S : Finset (Interval α)) (I : Interval α) : List (Interval α) :=
  match _h : leftmostCompatible S I with
  | none => [I]
  | some J => I :: greedyChain S J
termination_by (S.filter (fun K => I.finish < K.finish)).card
decreasing_by
  have hlt := leftmostCompatible_finish_lt _h
  have hJ := leftmostCompatible_mem _h
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
  · intro K hK
    rw [Finset.mem_filter] at hK ⊢
    exact ⟨hK.1, lt_trans hlt hK.2⟩
  · exact ⟨J, Finset.mem_filter.mpr ⟨hJ, hlt⟩, by simp⟩

/-- Unfolding equation for `greedyChain` when `LC(I) = none`. -/
theorem greedyChain_of_none {S : Finset (Interval α)} {I : Interval α}
    (h : leftmostCompatible S I = none) : greedyChain S I = [I] := by
  rw [greedyChain.eq_def]
  split <;> simp_all

/-- Unfolding equation for `greedyChain` when `LC(I) = some J`. -/
theorem greedyChain_of_some {S : Finset (Interval α)} {I J : Interval α}
    (h : leftmostCompatible S I = some J) : greedyChain S I = I :: greedyChain S J := by
  rw [greedyChain.eq_def]
  split <;> simp_all

/-- `greedyChain S I` is always nonempty and starts with `I`. -/
theorem greedyChain_head? (S : Finset (Interval α)) (I : Interval α) :
    (greedyChain S I).head? = some I := by
  cases h : leftmostCompatible S I with
  | none => rw [greedyChain_of_none h]; rfl
  | some J => rw [greedyChain_of_some h]; rfl

/-- Lemma 5 (`lemma:only_active`, `main.tex:407-411`): for any set `S` of intervals and any
`I ∈ S`, the greedy algorithm for IS resumed from `I` chooses (after `I`) only active intervals
from `S`. -/
theorem lemma_only_active (S : Finset (Interval α)) (I : Interval α) :
    ∀ J ∈ (greedyChain S I).tail, IsActive S J := by
  induction hcard : (S.filter (fun K => I.finish < K.finish)).card using Nat.strongRecOn
    generalizing I with
  | ind n ih =>
    cases h : leftmostCompatible S I with
    | none =>
      rw [greedyChain_of_none h]
      simp
    | some J₀ =>
      rw [greedyChain_of_some h, List.tail_cons]
      intro K hK
      have hsub : (S.filter (fun M => J₀.finish < M.finish)).card < n := by
        rw [← hcard]
        have hlt := leftmostCompatible_finish_lt h
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
        · intro M hM; rw [Finset.mem_filter] at hM ⊢; exact ⟨hM.1, lt_trans hlt hM.2⟩
        · exact ⟨J₀, Finset.mem_filter.mpr ⟨leftmostCompatible_mem h, hlt⟩, by simp⟩
      cases hK' : greedyChain S J₀ with
      | nil =>
        have := greedyChain_head? S J₀
        rw [hK'] at this; cases this
      | cons hd tl =>
        have hhd : hd = J₀ := by
          have := greedyChain_head? S J₀
          rw [hK'] at this; exact Option.some.inj this
        rw [hhd] at hK'
        rw [hK'] at hK
        rcases List.mem_cons.mp hK with rfl | htl
        · exact leftmostCompatible_isActive h
        · exact ih _ hsub J₀ rfl K (by rw [hK']; exact htl)

/-- `greedyChain (activeSet S) I` equals `greedyChain S I`. -/
theorem greedyChain_activeSet (S : Finset (Interval α)) (I : Interval α) :
    greedyChain (activeSet S) I = greedyChain S I := by
  induction hcard : (S.filter (fun K => I.finish < K.finish)).card using Nat.strongRecOn
    generalizing I with
  | ind n ih =>
    cases h : leftmostCompatible S I with
    | none =>
      have ha : leftmostCompatible (activeSet S) I = none := by
        rw [leftmostCompatible_activeSet, h]
      rw [greedyChain_of_none ha, greedyChain_of_none h]
    | some J =>
      have ha : leftmostCompatible (activeSet S) I = some J := by
        rw [leftmostCompatible_activeSet, h]
      rw [greedyChain_of_some ha, greedyChain_of_some h]
      congr 1
      apply ih _ _ J rfl
      rw [← hcard]
      have hlt := leftmostCompatible_finish_lt h
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
      · intro M hM; rw [Finset.mem_filter] at hM ⊢; exact ⟨hM.1, lt_trans hlt hM.2⟩
      · exact ⟨J, Finset.mem_filter.mpr ⟨leftmostCompatible_mem h, hlt⟩, by simp⟩

/-- Definition 8 (`main.tex:588-592`): the *depth* of an interval `I` in the greedy tree of `S`
(length of its greedy path to the artificial root `⊥`; nodes with `LC(I) = ⊥` have depth `1`). -/
@[expose] def greedyDepth (S : Finset (Interval α)) (I : Interval α) : ℕ :=
  (greedyChain S I).length

/-- Express `greedyDepth S I` as the length of `greedyChain S I`. -/
theorem greedyDepth_eq_length (S : Finset (Interval α)) (I : Interval α) :
    greedyDepth S I = (greedyChain S I).length := rfl

/-- Unfolding `greedyDepth` when `LC(I) = none`. -/
theorem greedyDepth_of_none {S : Finset (Interval α)} {I : Interval α}
    (h : leftmostCompatible S I = none) : greedyDepth S I = 1 := by
  simp [greedyDepth, greedyChain_of_none h]

/-- Unfolding `greedyDepth` when `LC(I) = some J`. -/
theorem greedyDepth_of_some {S : Finset (Interval α)} {I J : Interval α}
    (h : leftmostCompatible S I = some J) : greedyDepth S I = greedyDepth S J + 1 := by
  simp [greedyDepth, greedyChain_of_some h]

/-- `greedyDepth` is always at least `1`. -/
theorem one_le_greedyDepth (S : Finset (Interval α)) (I : Interval α) :
    1 ≤ greedyDepth S I := by
  cases h : leftmostCompatible S I with
  | none => rw [greedyDepth_of_none h]
  | some J => rw [greedyDepth_of_some h]; omega

/-- `greedyDepth` is antitone in the finish time `I.finish`. -/
theorem greedyDepth_antitone {S : Finset (Interval α)} {I₁ I₂ : Interval α}
    (hle : I₁.finish ≤ I₂.finish) : greedyDepth S I₂ ≤ greedyDepth S I₁ := by
  induction hcard : (S.filter (fun K => I₂.finish < K.finish)).card using Nat.strongRecOn
    generalizing I₁ I₂ with
  | ind n ih =>
    cases h2 : leftmostCompatible S I₂ with
    | none =>
      rw [greedyDepth_of_none h2]
      exact one_le_greedyDepth S I₁
    | some J₂ =>
      obtain ⟨J₁, h1, hJle⟩ := leftmostCompatible_mono hle h2
      rw [greedyDepth_of_some h2, greedyDepth_of_some h1]
      have hlt : (S.filter (fun K => J₂.finish < K.finish)).card < n := by
        rw [← hcard]
        have hf := leftmostCompatible_finish_lt h2
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
        · intro K hK; rw [Finset.mem_filter] at hK ⊢; exact ⟨hK.1, lt_trans hf hK.2⟩
        · exact ⟨J₂, Finset.mem_filter.mpr ⟨leftmostCompatible_mem h2, hf⟩, by simp⟩
      exact Nat.add_le_add_right (ih _ hlt (Interval.finish_le_of_le hJle) rfl) 1

/-- Definition 8 (`main.tex:588-592`): *layer `d`* in the greedy tree of `S`. -/
@[expose] def greedyLayer (S : Finset (Interval α)) (d : ℕ) : Finset (Interval α) :=
  S.filter (fun I => greedyDepth S I = d)

/-- The 1-machine greedy algorithm (`main.tex:252-256`): start at `earliestInterval S` and iterate
`LC`. -/
@[expose] def greedyIS (S : Finset (Interval α)) : List (Interval α) :=
  match earliestInterval S with
  | none => []
  | some I => greedyChain S I

/-- `greedyIS S = []` when `earliestInterval S = none`. -/
theorem greedyIS_of_none {S : Finset (Interval α)} (h : earliestInterval S = none) :
    greedyIS S = [] := by
  simp [greedyIS, h]

/-- `greedyIS S = greedyChain S I` when `earliestInterval S = some I`. -/
theorem greedyIS_of_some {S : Finset (Interval α)} {I : Interval α}
    (h : earliestInterval S = some I) : greedyIS S = greedyChain S I := by
  simp [greedyIS, h]

/-- `greedyIS ∅ = []`. -/
theorem greedyIS_empty : greedyIS (∅ : Finset (Interval α)) = [] :=
  greedyIS_of_none earliestInterval_empty

/-- `greedyIS S` equals `[]` iff `S = ∅`. -/
theorem greedyIS_eq_nil_iff {S : Finset (Interval α)} : greedyIS S = [] ↔ S = ∅ := by
  cases h : earliestInterval S with
  | none => rw [greedyIS_of_none h, earliestInterval_eq_none_iff.mp h]; simp
  | some I =>
    rw [greedyIS_of_some h]
    have hne : S ≠ ∅ := fun hemp => by rw [hemp, earliestInterval_empty] at h; cases h
    have hlen : (greedyChain S I).length ≥ 1 := one_le_greedyDepth S I
    simp only [hne, iff_false]
    intro hnil; rw [hnil] at hlen; simp at hlen

end CorePredicates

/-! ### Dynamic Interval Scheduling Specifications (`StateTransitionSpec`) -/

/-- Operations for Dynamic Interval Scheduling (`DIS` / `DIS+`) on a set of intervals. -/
inductive DisOp (α : Type) [LinearOrder α] where
  /-- Insert an interval into the maintained collection. -/
  | insert (I : Interval α)
  /-- Delete an interval from the maintained collection. -/
  | delete (I : Interval α)
  /-- Query the maximum number of pairwise compatible intervals schedulable on `m` machines. -/
  | query
  deriving DecidableEq

/-- Result type for each `DisOp α`. -/
abbrev DisOp.Result {α : Type} [LinearOrder α] : DisOp α → Type
  | .insert _ => Unit
  | .delete _ => Unit
  | .query => ℕ

/-- Pure mathematical transition function for Dynamic Interval Scheduling on `m` machines. -/
@[expose] noncomputable def disStep (α : Type) [LinearOrder α] (m : ℕ) (S : Finset (Interval α)) :
    (o : DisOp α) → Finset (Interval α) × o.Result
  | .insert I => (insert I S, ())
  | .delete I => (S.erase I, ())
  | .query => (S, optISPlus m S)

/-- Admissibility condition for `DIS` / `DIS+`: endpoints remain pairwise distinct
(`main.tex:315-316`). -/
@[expose] def disValid {α : Type} [LinearOrder α] (S : Finset (Interval α)) : DisOp α → Prop
  | .insert I => DistinctEndpoints (insert I S)
  | .delete _ => DistinctEndpoints S
  | .query => DistinctEndpoints S

/-- Canonical `Cslib.DataStructure.StateTransitionSpec` for Dynamic Interval Scheduling on `m`
machines. -/
noncomputable abbrev disSpec (α : Type) [LinearOrder α] (m : ℕ) :
    StateTransitionSpec :=
  StateTransitionSpec.ofFn (disStep α m) disValid

/-- Transition equation of `disSpec` on `DisOp.insert`. -/
theorem disSpec_stepFn_insert {α : Type} [LinearOrder α] (m : ℕ) (S : Finset (Interval α))
    (I : Interval α) : (disSpec α m).stepFn S (.insert I) = (insert I S, ()) := rfl

/-- Transition equation of `disSpec` on `DisOp.delete`. -/
theorem disSpec_stepFn_delete {α : Type} [LinearOrder α] (m : ℕ) (S : Finset (Interval α))
    (I : Interval α) : (disSpec α m).stepFn S (.delete I) = (S.erase I, ()) := rfl

/-- Transition equation of `disSpec` on `DisOp.query`. -/
theorem disSpec_stepFn_query {α : Type} [LinearOrder α] (m : ℕ) (S : Finset (Interval α)) :
    (disSpec α m).stepFn S .query = (S, optISPlus m S) := rfl

/-- Operations for Dynamic Weighted Interval Scheduling (`DWIS`, `main.tex:180-183, 1347`). -/
inductive DwisOp where
  /-- Insert a weighted integer-endpoint interval `[start, finish)` with weight `weight`. -/
  | insert (I : Interval ℕ) (weight : ℕ)
  /-- Delete the interval `I` (if present). -/
  | delete (I : Interval ℕ)
  /-- Query the maximum total weight of a pairwise compatible subset. -/
  | query
  deriving DecidableEq

/-- Result type for each `DwisOp`. -/
abbrev DwisOp.Result : DwisOp → Type
  | .insert _ _ => Unit
  | .delete _ => Unit
  | .query => ℕ

/-- State of `DWIS`: a finite set of intervals together with a weight assignment. -/
@[ext]
structure DwisState where
  /-- Active set of intervals. -/
  intervals : Finset (Interval ℕ)
  /-- Weight function assigning a non-negative integer weight to each interval. -/
  weight : Interval ℕ → ℕ

/-- Pure transition function for `DWIS`. -/
@[expose] def dwisStep (st : DwisState) : (o : DwisOp) → DwisState × o.Result
  | .insert I w => (⟨insert I st.intervals, Function.update st.weight I w⟩, ())
  | .delete I => (⟨st.intervals.erase I, st.weight⟩, ())
  | .query => (st, optWIS st.intervals st.weight)

/-- Canonical `Cslib.DataStructure.StateTransitionSpec` for Dynamic Weighted Interval Scheduling. -/
abbrev dwisSpec : StateTransitionSpec :=
  StateTransitionSpec.ofFn dwisStep

end Papers.arxiv_2203_14310
