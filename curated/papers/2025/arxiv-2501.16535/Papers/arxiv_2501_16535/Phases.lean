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

public import Papers.arxiv_2501_16535.Model

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Phase and Superphase Partitions

This module formalizes Section 3.1 (Phases) and Section 3.2 (Superphases) of Keerthana
Gurushankar, Noah G. Singer, and Bernardo Subercaseaux, *Latency Guarantees for Caching with
Delayed Hits* (`arXiv:2501.16535`).

Half-open intervals `[start, stop)` represent contiguous subsets of time steps (for phases
`P^1, ..., P^ℓ` partitioning `{0, ..., T - 1}`) and contiguous subsets of phase indices (for
superphases `Q^1, ..., Q^m` partitioning `{0, ..., ℓ - 1}`).

## Main definitions

* `Papers.arxiv_2501_16535.TimeInterval`: half-open interval `[start, stop)`.
* `Papers.arxiv_2501_16535.IsContiguousPartition`: contiguous partition of `[lo, hi)` into
  nonempty intervals.
* `Papers.arxiv_2501_16535.phasePagesIn`: set of distinct pages requested in `[a, b)`.
* `Papers.arxiv_2501_16535.phases`: partition of `{0, ..., T - 1}` into phases (Section 3.1).
* `Papers.arxiv_2501_16535.IsFreshInPhase`: freshness of a page in phase `i + 1` (Section 3.1).
* `Papers.arxiv_2501_16535.superphases`: partition of phase indices `{0, ..., ℓ - 1}` into
  superphases depending only on the phase lengths and delay `Z` (Section 3.2).

## Main results

* `Papers.arxiv_2501_16535.phases_isContiguousPartition`: phases partition `[0, T)`.
* `Papers.arxiv_2501_16535.card_phasePages_le` and `card_phasePages_eq_of_lt_last`: at most `k`
  distinct pages in every phase, and exactly `k` in every phase except the last (`main.tex:392`).
* `Papers.arxiv_2501_16535.first_request_fresh`: the first request of every phase `i + 1` is
  fresh (`main.tex:392`).
* `Papers.arxiv_2501_16535.superphases_isContiguousPartition`: superphases partition `[0, ℓ)`.
* `Papers.arxiv_2501_16535.superphase_sum_min_le`: `∑_{i ∈ Q^j} min(Z, |P^i|) ≤ 4 Z` for every
  superphase `j` (`main.tex:460-463`).
* `Papers.arxiv_2501_16535.superphase_prefix_length_ge`: for every non-final superphase `Q^j`,
  `Q^j` has at least `3` phases and its prefix excluding the last two phases has length `≥ Z`
  (`main.tex:514`).
* `Papers.arxiv_2501_16535.example3_phases` and `example4_superphases`: exact ground checks for
  Example 3 (`main.tex:388-390`) and Example 4 (`main.tex:403-410`).
-/

public section

namespace Papers.arxiv_2501_16535

/-- A half-open interval `[start, stop)` of natural-number indices. -/
@[ext]
structure TimeInterval : Type where
  /-- Inclusive lower endpoint. -/
  start : ℕ
  /-- Exclusive upper endpoint. -/
  stop : ℕ
  deriving DecidableEq, Repr

/-- Number of elements in `[I.start, I.stop)`. -/
def TimeInterval.length (I : TimeInterval) : ℕ :=
  I.stop - I.start

/-- Explicit length formula `I.length = I.stop - I.start`. -/
theorem TimeInterval.length_eq (I : TimeInterval) : I.length = I.stop - I.start := by
  rfl

/-- Predicate asserting that `L` partitions `[lo, hi)` into nonempty contiguous half-open
intervals. -/
def IsContiguousPartition (L : List TimeInterval) (lo hi : ℕ) : Prop :=
  (∀ i (hiL : i < L.length), L[i].start < L[i].stop) ∧
  (∀ i (hiL : i + 1 < L.length), L[i].stop = L[i + 1].start) ∧
  (L = [] → lo = hi) ∧
  (∀ hne : L ≠ [], (L[0]'(List.length_pos_of_ne_nil hne)).start = lo ∧
    (L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)).stop = hi)

section ContiguousPartition

/-- Empty partition of an empty interval `[lo, lo)`. -/
theorem isContiguousPartition_nil (lo : ℕ) : IsContiguousPartition [] lo lo :=
  ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _),
    fun _ ↦ rfl, fun h ↦ absurd rfl h⟩

/-- Single-interval partition of `[lo, hi)` when `lo < hi`. -/
theorem isContiguousPartition_singleton {lo hi : ℕ} (hlt : lo < hi) :
    IsContiguousPartition [⟨lo, hi⟩] lo hi := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hiL
    have hi0 : i = 0 := by simp only [List.length_singleton] at hiL; omega
    subst hi0
    exact hlt
  · intro i hiL
    simp only [List.length_singleton] at hiL
    omega
  · intro h; exact absurd h (List.cons_ne_nil _ _)
  · intro _; exact ⟨rfl, rfl⟩

/-- Appending one contiguous interval `[mid, hi)` to a partition of `[lo, mid)`. -/
theorem IsContiguousPartition.append_one {L : List TimeInterval} {lo mid hi : ℕ}
    (hL : IsContiguousPartition L lo mid) (hlt : mid < hi) :
    IsContiguousPartition (L ++ [⟨mid, hi⟩]) lo hi := by
  obtain ⟨hpos, hadj, hnil, hne⟩ := hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hiL
    rw [List.length_append, List.length_singleton] at hiL
    by_cases hltL : i < L.length
    · rw [List.getElem_append_left hltL]
      exact hpos i hltL
    · have hiEq : i = L.length := by omega
      subst hiEq
      rw [List.getElem_append_right (le_refl L.length)]
      simpa only [Nat.sub_self, List.getElem_cons_zero] using hlt
  · intro i hiL
    rw [List.length_append, List.length_singleton] at hiL
    by_cases hltL : i + 1 < L.length
    · rw [List.getElem_append_left (by omega : i < L.length),
        List.getElem_append_left hltL]
      exact hadj i hltL
    · have hiEq : i + 1 = L.length := by omega
      have hLne : L ≠ [] := by intro h; rw [h, List.length_nil] at hiEq; omega
      have hi_lt : i < L.length := by omega
      rw [List.getElem_append_left hi_lt, List.getElem_append_right (by omega : L.length ≤ i + 1)]
      have hsub : i + 1 - L.length = 0 := by omega
      have hlast : i = L.length - 1 := by omega
      simp only [hsub, List.getElem_cons_zero]
      have hlastEq := (hne hLne).2
      have hidxEq : L[i] = L[L.length - 1] := by simp only [hlast]
      rw [hidxEq]
      exact hlastEq
  · intro h
    exact absurd (List.append_eq_nil_iff.mp h).2 (List.cons_ne_nil _ _)
  · intro _
    constructor
    · by_cases hL0 : L = []
      · subst hL0
        simp only [List.nil_append, List.getElem_cons_zero]
        exact (hnil rfl).symm
      · have hpos0 : 0 < L.length := List.length_pos_of_ne_nil hL0
        rw [List.getElem_append_left hpos0]
        exact (hne hL0).1
    · let L' := L ++ [(⟨mid, hi⟩ : TimeInterval)]
      have hlen : L'.length - 1 = L.length := by
        rw [List.length_append, List.length_singleton]; omega
      have hget : L'[L'.length - 1]'(by
          rw [List.length_append, List.length_singleton]; omega) = ⟨mid, hi⟩ := by
        simp only [L', hlen, List.getElem_append_right (le_refl L.length), Nat.sub_self,
          List.getElem_cons_zero]
      exact congrArg TimeInterval.stop hget

/-- Prepending one contiguous interval `[lo, mid)` to a partition of `[mid, hi)`. -/
theorem IsContiguousPartition.cons {L : List TimeInterval} {lo mid hi : ℕ}
    (hlt : lo < mid) (hL : IsContiguousPartition L mid hi) :
    IsContiguousPartition (⟨lo, mid⟩ :: L) lo hi := by
  obtain ⟨hpos, hadj, hnil, hne⟩ := hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hiL
    cases i with
    | zero => exact hlt
    | succ j =>
      simp only [List.getElem_cons_succ]
      exact hpos j (Nat.lt_of_succ_lt_succ hiL)
  · intro i hiL
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      have hLne : L ≠ [] := by
        intro h; rw [h, List.length_cons, List.length_nil] at hiL; omega
      exact (hne hLne).1.symm
    | succ j =>
      simp only [List.getElem_cons_succ]
      exact hadj j (Nat.lt_of_succ_lt_succ hiL)
  · intro h; exact absurd h (List.cons_ne_nil _ _)
  · intro _
    refine ⟨rfl, ?_⟩
    by_cases hL0 : L = []
    · subst hL0
      simp only [List.length_singleton, Nat.sub_self, List.getElem_cons_zero]
      exact hnil rfl
    · have hposL : 0 < L.length := List.length_pos_of_ne_nil hL0
      have hidx : (⟨lo, mid⟩ :: L).length - 1 = (L.length - 1) + 1 := by
        rw [List.length_cons]; omega
      simp only [hidx, List.getElem_cons_succ]
      exact (hne hL0).2

private theorem IsContiguousPartition.start_le_start_add {L : List TimeInterval} {lo hi : ℕ}
    (hL : IsContiguousPartition L lo hi) (i : ℕ) :
    ∀ d : ℕ, (hd : i + d < L.length) → (L[i]'(by omega)).start ≤ L[i + d].start := by
  intro d
  induction d with
  | zero => intro _; exact le_refl _
  | succ d ih =>
    intro hj
    have h1 : i + d + 1 < L.length := hj
    have h2 : i + d < L.length := by omega
    have hstep : L[i + d].start < L[i + d + 1].start := by
      rw [← hL.2.1 (i + d) h1]
      exact hL.1 (i + d) h2
    exact le_trans (ih h2) (Nat.le_of_lt hstep)

/-- Monotonicity of interval endpoints across a contiguous partition. -/
theorem IsContiguousPartition.start_le_start_of_le {L : List TimeInterval} {lo hi : ℕ}
    (hL : IsContiguousPartition L lo hi) {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) :
    (L[i]'(lt_of_le_of_lt hij hj)).start ≤ L[j].start := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact hL.start_le_start_add i d hj

/-- Every interval in a contiguous partition of `[lo, hi)` lies inside `[lo, hi]`. -/
theorem IsContiguousPartition.bounds {L : List TimeInterval} {lo hi : ℕ}
    (hL : IsContiguousPartition L lo hi) {i : ℕ} (hiL : i < L.length) :
    lo ≤ L[i].start ∧ L[i].start < L[i].stop ∧ L[i].stop ≤ hi := by
  have hne : L ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le i) hiL)
  refine ⟨?_, hL.1 i hiL, ?_⟩
  · rw [← (hL.2.2.2 hne).1]
    exact hL.start_le_start_of_le (Nat.zero_le i) hiL
  · by_cases hlast : i = L.length - 1
    · subst hlast
      exact le_of_eq (hL.2.2.2 hne).2
    · have hi1 : i + 1 < L.length := by omega
      rw [hL.2.1 i hi1]
      have hle := hL.start_le_start_of_le (by omega : i + 1 ≤ L.length - 1)
        (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)
      have hlt := hL.1 (L.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)
      rw [(hL.2.2.2 hne).2] at hlt
      exact le_trans hle (Nat.le_of_lt hlt)

private theorem IsContiguousPartition.sum_Ico_slice_add {L : List TimeInterval} {lo hi : ℕ}
    (hL : IsContiguousPartition L lo hi) (f : ℕ → ℕ) (a : ℕ) :
    ∀ d : ℕ, (hb : a + 1 + d ≤ L.length) →
      ∑ i ∈ Finset.Ico a (a + 1 + d),
          ∑ t ∈ Finset.Ico (L.getD i ⟨0, 0⟩).start (L.getD i ⟨0, 0⟩).stop, f t =
        ∑ t ∈ Finset.Ico (L[a]'(by omega)).start (L[a + d]'(by omega)).stop, f t := by
  intro d
  induction d with
  | zero =>
    intro hb
    have ha : a < L.length := by omega
    simp only [Nat.add_zero, Nat.Ico_succ_singleton, Finset.sum_singleton]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
  | succ d ih =>
    intro hb
    have hb1 : a + 1 + d ≤ L.length := by omega
    have hlast : a + 1 + d < L.length := by omega
    have hsplit : Finset.Ico a (a + 1 + (d + 1)) =
        insert (a + 1 + d) (Finset.Ico a (a + 1 + d)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : a + 1 + d ∉ Finset.Ico a (a + 1 + d) := by
      simp only [Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert hnotmem, ih hb1]
    have hget : L.getD (a + 1 + d) ⟨0, 0⟩ = L[a + 1 + d] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast, Option.getD_some]
    rw [hget]
    have hadj : L[a + d].stop = L[a + 1 + d].start := by
      have h1 : a + d + 1 < L.length := by omega
      have h2 := hL.2.1 (a + d) h1
      have hidx : a + d + 1 = a + 1 + d := by omega
      simpa only [hidx] using h2
    have hle1 : L[a].start ≤ L[a + 1 + d].start :=
      hL.start_le_start_of_le (by omega) hlast
    have hle2 : L[a + 1 + d].start ≤ L[a + 1 + d].stop :=
      Nat.le_of_lt (hL.1 (a + 1 + d) hlast)
    rw [hadj, Nat.add_comm]
    have hcat := Finset.sum_Ico_consecutive f hle1 hle2
    have hidx2 : a + (d + 1) = a + 1 + d := by omega
    simpa only [hidx2] using hcat

/-- Telescoping sum over any contiguous slice `[a, b)` of intervals in `L`. -/
theorem IsContiguousPartition.sum_Ico_slice {L : List TimeInterval} {lo hi : ℕ}
    (hL : IsContiguousPartition L lo hi) (f : ℕ → ℕ) {a b : ℕ} (hab : a < b) (hb : b ≤ L.length) :
    ∑ i ∈ Finset.Ico a b,
        ∑ t ∈ Finset.Ico (L.getD i ⟨0, 0⟩).start (L.getD i ⟨0, 0⟩).stop, f t =
      ∑ t ∈ Finset.Ico (L[a]'(lt_of_lt_of_le hab hb)).start
        (L[b - 1]'(by omega)).stop, f t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  have h1 := hL.sum_Ico_slice_add f a d hb
  have hsub : a + 1 + d - 1 = a + d := by omega
  simpa only [hsub] using h1

/-- Sum of `f` over all intervals in a contiguous partition of `[lo, hi)` equals
`∑_{t ∈ [lo, hi)} f t`. -/
theorem IsContiguousPartition.sum_eq_Ico {L : List TimeInterval} {lo hi : ℕ}
    (hL : IsContiguousPartition L lo hi) (f : ℕ → ℕ) :
    ∑ i : Fin L.length, ∑ t ∈ Finset.Ico L[i].start L[i].stop, f t =
      ∑ t ∈ Finset.Ico lo hi, f t := by
  by_cases hne : L = []
  · subst hne
    rw [hL.2.2.1 rfl]
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, Finset.Ico_self]
  · have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
    have h1 := hL.sum_Ico_slice f hpos (le_refl L.length)
    rw [(hL.2.2.2 hne).1, (hL.2.2.2 hne).2] at h1
    rw [← h1]
    refine Finset.sum_bij (fun (i : Fin L.length) _ ↦ i.val) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, i.isLt⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro x hx
      have hlt : x < L.length := (Finset.mem_Ico.mp hx).2
      exact ⟨⟨x, hlt⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
      rfl

/-- Sum of interval lengths over `[a, b)` equals `L[b].start - L[a].start` (for `a ≤ b < L.length`),
hence `L[a].start + ∑_{i ∈ [a, b)} L[i].length = L[b].start`. -/
theorem IsContiguousPartition.start_add_sum_lengths {L : List TimeInterval} {lo hi : ℕ}
    (hL : IsContiguousPartition L lo hi) {a b : ℕ} (hab : a ≤ b) (hb : b < L.length) :
    (L[a]'(lt_of_le_of_lt hab hb)).start +
      ∑ i ∈ Finset.Ico a b, (L.getD i ⟨0, 0⟩).length = L[b].start := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [Finset.Ico_self, Finset.sum_empty, Nat.add_zero]
  · have hsum := hL.sum_Ico_slice (fun _ ↦ 1) hlt (Nat.le_of_lt hb)
    have hlhs :
        ∑ i ∈ Finset.Ico a b,
            ∑ _t ∈ Finset.Ico (L.getD i ⟨0, 0⟩).start (L.getD i ⟨0, 0⟩).stop, (1 : ℕ) =
          ∑ i ∈ Finset.Ico a b, (L.getD i ⟨0, 0⟩).length := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one, TimeInterval.length]
    rw [hlhs] at hsum
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at hsum
    rw [hsum]
    have hadj : L[b - 1].stop = L[b].start := by
      have h1 : b - 1 + 1 < L.length := by omega
      have h2 := hL.2.1 (b - 1) h1
      have hidx : b - 1 + 1 = b := by omega
      simpa only [hidx] using h2
    have hle : L[a].start ≤ L[b].start := hL.start_le_start_of_le hab hb
    rw [hadj]
    omega

/-- Adjacent intervals in a contiguous partition meet: `L[i].stop = L[i + 1].start`. -/
theorem IsContiguousPartition.adj {L : List TimeInterval} {lo hi : ℕ}
    (hL : IsContiguousPartition L lo hi) {i : ℕ} (hiL : i + 1 < L.length) :
    L[i].stop = L[i + 1].start :=
  hL.2.1 i hiL

/-- Empty contiguous partition implies `lo = hi`. -/
theorem IsContiguousPartition.eq_of_nil {L : List TimeInterval} {lo hi : ℕ}
    (hL : IsContiguousPartition L lo hi) (h : L = []) : lo = hi :=
  hL.2.2.1 h

/-- First and last endpoints of a nonempty contiguous partition equal `lo` and `hi`. -/
theorem IsContiguousPartition.endpoints {L : List TimeInterval} {lo hi : ℕ}
    (hL : IsContiguousPartition L lo hi) (hne : L ≠ []) :
    (L[0]'(List.length_pos_of_ne_nil hne)).start = lo ∧
    (L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)).stop = hi :=
  hL.2.2.2 hne

/-- Any element `t ∈ [L[a].start, L[b - 1].stop)` belongs to some interval `L[i]` with
`i ∈ [a, b)`. -/
theorem IsContiguousPartition.exists_mem_of_mem_slice {L : List TimeInterval} {lo hi : ℕ}
    (hL : IsContiguousPartition L lo hi) {a b t : ℕ} (hab : a < b) (hb : b ≤ L.length)
    (ht_lo : (L[a]'(lt_of_lt_of_le hab hb)).start ≤ t)
    (ht_hi : t < (L[b - 1]'(by omega)).stop) :
    ∃ i ∈ Finset.Ico a b,
      (L.getD i ⟨0, 0⟩).start ≤ t ∧ t < (L.getD i ⟨0, 0⟩).stop := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  have hgo : ∀ m : ℕ, (hm : a + 1 + m ≤ L.length) →
      (L[a]'(by omega)).start ≤ t → t < (L[a + m]'(by omega)).stop →
      ∃ i ∈ Finset.Ico a (a + 1 + m),
        (L.getD i ⟨0, 0⟩).start ≤ t ∧ t < (L.getD i ⟨0, 0⟩).stop := by
    intro m
    induction m with
    | zero =>
      intro hm h1 h2
      have ha : a < L.length := by omega
      refine ⟨a, Finset.mem_Ico.mpr ⟨le_refl a, Nat.lt_succ_self a⟩, ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
      exact ⟨h1, h2⟩
    | succ m ih =>
      intro hm h1 h2
      have hlast : a + (m + 1) < L.length := by omega
      by_cases hlt : t < (L[a + (m + 1)]).start
      · have hadj : L[a + m].stop = L[a + (m + 1)].start :=
          hL.adj (by omega : a + m + 1 < L.length)
        obtain ⟨i, hi, hmem⟩ := ih (by omega) h1 (hadj.symm ▸ hlt)
        have ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
        exact ⟨i, Finset.mem_Ico.mpr ⟨hi1, by omega⟩, hmem⟩
      · refine ⟨a + (m + 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast, Option.getD_some]
        exact ⟨not_lt.mp hlt, h2⟩
  have hsub : a + 1 + d - 1 = a + d := by omega
  have ht_hi' : t < (L[a + d]'(by omega)).stop := by simpa only [hsub] using ht_hi
  exact hgo d hb ht_lo ht_hi'

end ContiguousPartition

/-! ### Section 3.1: Phases -/

/-- Set of distinct pages requested at time steps `t ∈ [a, b)` of request sequence `r`. -/
def phasePagesIn {n T : ℕ} (r : RequestSeq n T) (a b : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun t : Fin T ↦ a ≤ t.val ∧ t.val < b)).image r

theorem mem_phasePagesIn {n T : ℕ} {r : RequestSeq n T} {a b : ℕ} {p : Fin n} :
    p ∈ phasePagesIn r a b ↔ ∃ t : Fin T, a ≤ t.val ∧ t.val < b ∧ r t = p := by
  simp only [phasePagesIn, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    and_assoc]

private theorem phasePagesIn_singleton {n T : ℕ} (r : RequestSeq n T) {t : ℕ} (ht : t < T) :
    phasePagesIn r t (t + 1) = {r ⟨t, ht⟩} := by
  ext p
  simp only [mem_phasePagesIn, Finset.mem_singleton]
  constructor
  · rintro ⟨u, h1, h2, rfl⟩
    have hu : u = ⟨t, ht⟩ := Fin.ext (by change u.val = t; omega)
    rw [hu]
  · rintro rfl
    exact ⟨⟨t, ht⟩, le_refl t, Nat.lt_succ_self t, rfl⟩

private theorem phasePagesIn_succ {n T : ℕ} (r : RequestSeq n T) {a t : ℕ}
    (hat : a ≤ t) (ht : t < T) :
    phasePagesIn r a (t + 1) = insert (r ⟨t, ht⟩) (phasePagesIn r a t) := by
  ext p
  simp only [mem_phasePagesIn, Finset.mem_insert]
  constructor
  · rintro ⟨u, h1, h2, rfl⟩
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ h2) with heq | hlt
    · left; exact congrArg r (Fin.ext heq)
    · right; exact ⟨u, h1, hlt, rfl⟩
  · rintro (rfl | ⟨u, h1, h2, rfl⟩)
    · exact ⟨⟨t, ht⟩, hat, Nat.lt_succ_self t, rfl⟩
    · exact ⟨u, h1, Nat.lt_succ_of_lt h2, rfl⟩

private def phaseStep (k : ℕ) {n T : ℕ} (r : RequestSeq n T) :
    ℕ → List TimeInterval × ℕ × Finset (Fin n)
  | 0 => ([], 0, ∅)
  | t + 1 =>
    let (closed, curStart, seen) := phaseStep k r t
    if ht : t < T then
      let p := r ⟨t, ht⟩
      if t = 0 then (closed, 0, {p})
      else if (insert p seen).card = k + 1 then
        (closed ++ [⟨curStart, t⟩], t, {p})
      else
        (closed, curStart, insert p seen)
    else (closed, curStart, seen)

/-- The partition of `[0, T)` into phases `P^1, ..., P^ℓ` (Section 3.1, `main.tex:379-384`),
depending only on cache size `k` and request sequence `r`. -/
def phases (k : ℕ) {n T : ℕ} (r : RequestSeq n T) : List TimeInterval :=
  if T = 0 then []
  else
    let (closed, curStart, _) := phaseStep k r T
    closed ++ [⟨curStart, T⟩]

private theorem phaseStep_inv {k n T : ℕ} (hk : 1 ≤ k) (r : RequestSeq n T) :
    ∀ t : ℕ, 1 ≤ t → t ≤ T →
      let st := phaseStep k r t
      st.2.1 < t ∧
      IsContiguousPartition st.1 0 st.2.1 ∧
      st.2.2 = phasePagesIn r st.2.1 t ∧
      st.2.2.card ≤ k ∧
      ∀ I ∈ st.1, (phasePagesIn r I.start I.stop).card = k ∧
        ∃ hstop : I.stop < T, r ⟨I.stop, hstop⟩ ∉ phasePagesIn r I.start I.stop := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro h1 htT
    rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | htpos
    · have h0T : 0 < T := htT
      simp only [phaseStep, h0T, ↓reduceDIte, ↓reduceIte]
      refine ⟨Nat.zero_lt_one, isContiguousPartition_nil 0,
        (phasePagesIn_singleton r h0T).symm, ?_, fun _ h ↦ absurd h (List.not_mem_nil)⟩
      simpa only [Finset.card_singleton] using hk
    · have ht : t < T := Nat.lt_of_succ_le htT
      have hne0 : t ≠ 0 := by omega
      obtain ⟨hcur, hpart, hseen, hcard, hclosed⟩ := ih htpos (Nat.le_of_lt ht)
      simp only [phaseStep, ht, ↓reduceDIte, hne0, ↓reduceIte]
      set st := phaseStep k r t
      by_cases hfull : (insert (r ⟨t, ht⟩) st.2.2).card = k + 1
      · simp only [hfull, ↓reduceIte]
        have hnotMem : r ⟨t, ht⟩ ∉ st.2.2 := by
          intro hmem
          rw [Finset.insert_eq_of_mem hmem] at hfull
          omega
        have hcardEq : st.2.2.card = k := by
          rw [Finset.card_insert_of_notMem hnotMem] at hfull
          omega
        refine ⟨Nat.lt_succ_self t, hpart.append_one hcur,
          (phasePagesIn_singleton r ht).symm, ?_, ?_⟩
        · simpa only [Finset.card_singleton] using hk
        · intro I hI
          rcases List.mem_append.mp hI with hIold | hInew
          · exact hclosed I hIold
          · rw [List.mem_singleton] at hInew
            subst hInew
            refine ⟨hseen ▸ hcardEq, ht, ?_⟩
            rwa [← hseen]
      · simp only [hfull, ↓reduceIte]
        have hcardLe : (insert (r ⟨t, ht⟩) st.2.2).card ≤ k := by
          have hle1 : (insert (r ⟨t, ht⟩) st.2.2).card ≤ st.2.2.card + 1 :=
            Finset.card_insert_le _ _
          omega
        refine ⟨Nat.lt_succ_of_lt hcur, hpart, ?_, hcardLe, hclosed⟩
        rw [hseen, phasePagesIn_succ r (Nat.le_of_lt hcur) ht]

/-- Phases form a contiguous partition of `[0, T)`. -/
theorem phases_isContiguousPartition {k n T : ℕ} (hk : 1 ≤ k) (r : RequestSeq n T) :
    IsContiguousPartition (phases k r) 0 T := by
  unfold phases
  by_cases hT : T = 0
  · subst hT
    simp only [↓reduceIte]
    exact isContiguousPartition_nil 0
  · simp only [hT, ↓reduceIte]
    have hTpos : 1 ≤ T := by omega
    obtain ⟨hcur, hpart, _, _, _⟩ := phaseStep_inv hk r T hTpos (le_refl T)
    exact hpart.append_one hcur

/-- Every phase contains at most `k` distinct requested pages (`main.tex:392`). -/
theorem card_phasePages_le {k n T : ℕ} (hk : 1 ≤ k) (r : RequestSeq n T)
    {i : ℕ} (hi : i < (phases k r).length) :
    (phasePagesIn r (phases k r)[i].start (phases k r)[i].stop).card ≤ k := by
  by_cases hT : T = 0
  · exfalso; simp only [phases, hT, ↓reduceIte, List.length_nil] at hi; omega
  · have hTpos : 1 ≤ T := by omega
    obtain ⟨_, _, hseen, hcard, hclosed⟩ := phaseStep_inv hk r T hTpos (le_refl T)
    have hph : phases k r = (phaseStep k r T).1 ++ [⟨(phaseStep k r T).2.1, T⟩] := by
      simp only [phases, hT, ↓reduceIte]
    have hmem : (phases k r)[i] ∈ (phaseStep k r T).1 ++ [⟨(phaseStep k r T).2.1, T⟩] := by
      rw [← hph]; exact List.getElem_mem hi
    rcases List.mem_append.mp hmem with h1 | h2
    · exact le_of_eq (hclosed _ h1).1
    · rw [List.mem_singleton] at h2
      rw [h2, ← hseen]
      exact hcard

/-- Every phase except the last contains **exact** `k` distinct requested pages (`main.tex:392`). -/
theorem card_phasePages_eq_of_lt_last {k n T : ℕ} (hk : 1 ≤ k) (r : RequestSeq n T)
    {i : ℕ} (hi : i + 1 < (phases k r).length) :
    (phasePagesIn r (phases k r)[i].start (phases k r)[i].stop).card = k := by
  by_cases hT : T = 0
  · exfalso; simp only [phases, hT, ↓reduceIte, List.length_nil] at hi; omega
  · have hTpos : 1 ≤ T := by omega
    obtain ⟨_, _, _, _, hclosed⟩ := phaseStep_inv hk r T hTpos (le_refl T)
    have hph : phases k r = (phaseStep k r T).1 ++ [⟨(phaseStep k r T).2.1, T⟩] := by
      simp only [phases, hT, ↓reduceIte]
    have hltClosed : i < (phaseStep k r T).1.length := by
      rw [hph, List.length_append, List.length_singleton] at hi; omega
    have hget : (phases k r)[i] = (phaseStep k r T).1[i] := by
      simp only [hph, List.getElem_append_left hltClosed]
    rw [hget]
    exact (hclosed _ (List.getElem_mem hltClosed)).1

/-- A page `p` is **fresh** for phase `i + 1` (`main.tex:392`) if it is requested in phase `i + 1`
and not requested in phase `i`. -/
def IsFreshInPhase (k : ℕ) {n T : ℕ} (r : RequestSeq n T) (i : ℕ)
    (hi : i + 1 < (phases k r).length) (p : Fin n) : Prop :=
  p ∈ phasePagesIn r (phases k r)[i + 1].start (phases k r)[i + 1].stop ∧
  p ∉ phasePagesIn r (phases k r)[i].start (phases k r)[i].stop

/-- A fresh page for phase `i + 1` is not requested in phase `i`. -/
theorem IsFreshInPhase.not_mem_prev {k n T : ℕ} {r : RequestSeq n T} {i : ℕ}
    {hi : i + 1 < (phases k r).length} {p : Fin n} (h : IsFreshInPhase k r i hi p) :
    p ∉ phasePagesIn r (phases k r)[i].start (phases k r)[i].stop :=
  h.2

/-- The first request in every phase `i + 1` is fresh for phase `i + 1` (`main.tex:392`). -/
theorem first_request_fresh {k n T : ℕ} (hk : 1 ≤ k) (r : RequestSeq n T)
    {i : ℕ} (hi : i + 1 < (phases k r).length) :
    ∃ hstart : (phases k r)[i + 1].start < T,
      IsFreshInPhase k r i hi (r ⟨(phases k r)[i + 1].start, hstart⟩) := by
  by_cases hT : T = 0
  · exfalso; simp only [phases, hT, ↓reduceIte, List.length_nil] at hi; omega
  · have hTpos : 1 ≤ T := by omega
    obtain ⟨_, _, _, _, hclosed⟩ := phaseStep_inv hk r T hTpos (le_refl T)
    have hpart := phases_isContiguousPartition hk r
    have hbd := hpart.bounds hi
    have hstart : (phases k r)[i + 1].start < T := lt_of_lt_of_le hbd.2.1 hbd.2.2
    refine ⟨hstart, ?_, ?_⟩
    · exact mem_phasePagesIn.mpr ⟨⟨(phases k r)[i + 1].start, hstart⟩, le_refl _, hbd.2.1, rfl⟩
    · have hph : phases k r = (phaseStep k r T).1 ++ [⟨(phaseStep k r T).2.1, T⟩] := by
        simp only [phases, hT, ↓reduceIte]
      have hltClosed : i < (phaseStep k r T).1.length := by
        rw [hph, List.length_append, List.length_singleton] at hi; omega
      have hget : (phases k r)[i] = (phaseStep k r T).1[i] := by
        simp only [hph, List.getElem_append_left hltClosed]
      have hadj : (phases k r)[i].stop = (phases k r)[i + 1].start := hpart.2.1 i hi
      obtain ⟨_, hstopT, hnot⟩ := hclosed _ (List.getElem_mem hltClosed)
      have hidx : (⟨(phases k r)[i + 1].start, hstart⟩ : Fin T) =
          ⟨(phaseStep k r T).1[i].stop, hstopT⟩ := by
        ext; dsimp only; rw [← hadj, hget]
      rw [hget, hidx]
      exact hnot

/-! ### Section 3.2: Superphases -/

private def firstReachGo (Z : ℕ) (lens : List ℕ) (idx acc : ℕ) : Option ℕ :=
  if h : idx < lens.length then
    let acc' := acc + lens[idx]
    if Z ≤ acc' then some idx
    else firstReachGo Z lens (idx + 1) acc'
  else none
termination_by lens.length - idx

/-- Smallest phase index `s ≥ start` at which the cumulative length `∑_{i ∈ [start, s]} lens[i]`
reaches at least `Z`, or `none` if the remaining total length is strictly less than `Z`. -/
def firstReachIndex (Z : ℕ) (lens : List ℕ) (start : ℕ) : Option ℕ :=
  firstReachGo Z lens start 0

private theorem firstReachGo_spec (Z : ℕ) (lens : List ℕ) :
    ∀ idx acc : ℕ, acc < Z →
      match firstReachGo Z lens idx acc with
      | some s =>
        idx ≤ s ∧ s < lens.length ∧
        acc + ∑ i ∈ Finset.Ico idx s, lens.getD i 0 < Z ∧
        Z ≤ acc + ∑ i ∈ Finset.Ico idx (s + 1), lens.getD i 0
      | none =>
        acc + ∑ i ∈ Finset.Ico idx lens.length, lens.getD i 0 < Z := by
  intro idx
  induction hrem : lens.length - idx using Nat.strong_induction_on generalizing idx with
  | ind d ih =>
    intro acc hacc
    unfold firstReachGo
    by_cases hlt : idx < lens.length
    · simp only [hlt, ↓reduceDIte]
      have hget : lens.getD idx 0 = lens[idx] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      by_cases hZ : Z ≤ acc + lens[idx]
      · simp only [hZ, ↓reduceIte]
        refine ⟨le_refl idx, hlt, ?_, ?_⟩
        · simpa only [Finset.Ico_self, Finset.sum_empty, Nat.add_zero] using hacc
        · simpa only [Nat.Ico_succ_singleton, Finset.sum_singleton, hget] using hZ
      · simp only [hZ, ↓reduceIte]
        have hrec := ih (lens.length - (idx + 1)) (by omega) (idx + 1) rfl
          (acc + lens[idx]) (by omega)
        cases hgo : firstReachGo Z lens (idx + 1) (acc + lens[idx]) with
        | none =>
          rw [hgo] at hrec
          have hsplit : Finset.Ico idx lens.length =
              insert idx (Finset.Ico (idx + 1) lens.length) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot : idx ∉ Finset.Ico (idx + 1) lens.length := by
            simp only [Finset.mem_Ico]; omega
          rw [hsplit, Finset.sum_insert hnot, hget, ← Nat.add_assoc]
          exact hrec
        | some s =>
          rw [hgo] at hrec
          obtain ⟨h1, h2, h3, h4⟩ := hrec
          have hsplit1 : Finset.Ico idx s = insert idx (Finset.Ico (idx + 1) s) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot1 : idx ∉ Finset.Ico (idx + 1) s := by simp only [Finset.mem_Ico]; omega
          have hsplit2 : Finset.Ico idx (s + 1) = insert idx (Finset.Ico (idx + 1) (s + 1)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot2 : idx ∉ Finset.Ico (idx + 1) (s + 1) := by simp only [Finset.mem_Ico]; omega
          refine ⟨by omega, h2, ?_, ?_⟩
          · rw [hsplit1, Finset.sum_insert hnot1, hget, ← Nat.add_assoc]; exact h3
          · rw [hsplit2, Finset.sum_insert hnot2, hget, ← Nat.add_assoc]; exact h4
    · simp only [hlt, ↓reduceDIte]
      have hempty : Finset.Ico idx lens.length = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      simpa only [hempty, Finset.sum_empty, Nat.add_zero] using hacc

/-- Superphase partition of `[start, lens.length)` (Section 3.2, `main.tex:398-401`). -/
def superphasesFrom (Z : ℕ) (lens : List ℕ) (start : ℕ) : List TimeInterval :=
  if start < lens.length then
    match firstReachIndex Z lens start with
    | some s =>
      let stop := max (start + 1) (min (s + 3) lens.length)
      ⟨start, stop⟩ :: superphasesFrom Z lens stop
    | none => [⟨start, lens.length⟩]
  else []
termination_by lens.length - start

/-- Partition of phase indices `[0, lens.length)` into superphases `Q^1, ..., Q^m` depending only
on the phase lengths `lens` and delay `Z` (Section 3.2, `main.tex:396-412`). -/
def superphases (Z : ℕ) (lens : List ℕ) : List TimeInterval :=
  superphasesFrom Z lens 0

/-- The list of phase lengths `(|P^1|, ..., |P^ℓ|)` for cache size `k` and request sequence `r`. -/
def phaseLengths (k : ℕ) {n T : ℕ} (r : RequestSeq n T) : List ℕ :=
  (phases k r).map TimeInterval.length

/-- Superphases of request sequence `r` with cache size `k` and delay `Z`. -/
def superphasesOf (Z k : ℕ) {n T : ℕ} (r : RequestSeq n T) : List TimeInterval :=
  superphases Z (phaseLengths k r)

private def SuperphasesSpec (Z : ℕ) (lens : List ℕ) (start : ℕ) (qs : List TimeInterval) : Prop :=
  IsContiguousPartition qs start lens.length ∧
  (∀ j (hj : j < qs.length),
    ∑ i ∈ Finset.Ico qs[j].start qs[j].stop, min Z (lens.getD i 0) ≤ 4 * Z) ∧
  (∀ j (hj : j + 1 < qs.length),
    qs[j].start + 3 ≤ qs[j].stop ∧ qs[j].stop < lens.length ∧
    Z ≤ ∑ i ∈ Finset.Ico qs[j].start (qs[j].stop - 2), lens.getD i 0)

private theorem superphasesFrom_spec {Z : ℕ} (hZ : 1 ≤ Z) (lens : List ℕ) :
    ∀ start : ℕ, start ≤ lens.length →
      SuperphasesSpec Z lens start (superphasesFrom Z lens start) := by
  intro start
  induction hrem : lens.length - start using Nat.strong_induction_on generalizing start with
  | ind d ih =>
    intro hle
    by_cases hlt : start < lens.length
    · have hspec := firstReachGo_spec Z lens start 0 (by omega)
      change match firstReachIndex Z lens start with
        | some s => _
        | none => _ at hspec
      rcases Option.eq_none_or_eq_some (firstReachIndex Z lens start) with hfr | ⟨s, hfr⟩
      · have hqs : superphasesFrom Z lens start = [⟨start, lens.length⟩] := by
          rw [superphasesFrom]
          simp only [hlt, hfr, ↓reduceIte]
        rw [hqs]
        unfold SuperphasesSpec
        rw [hfr] at hspec
        simp only [Nat.zero_add] at hspec
        refine ⟨isContiguousPartition_singleton hlt, ?_, ?_⟩
        · intro j hj
          have hj0 : j = 0 := by simp only [List.length_singleton] at hj; omega
          subst hj0
          simp only [List.getElem_cons_zero]
          calc ∑ i ∈ Finset.Ico start lens.length, min Z (lens.getD i 0)
              ≤ ∑ i ∈ Finset.Ico start lens.length, lens.getD i 0 :=
                Finset.sum_le_sum fun i _ ↦ Nat.min_le_right _ _
            _ ≤ 4 * Z := by omega
        · intro j hj
          simp only [List.length_singleton] at hj
          omega
      · rw [hfr] at hspec
        simp only [Nat.zero_add] at hspec
        obtain ⟨hs_ge, hs_lt, hltZ, hgeZ⟩ := hspec
        have hstopEq : max (start + 1) (min (s + 3) lens.length) = min (s + 3) lens.length :=
          max_eq_right (by omega)
        set stop := max (start + 1) (min (s + 3) lens.length)
        have hqs : superphasesFrom Z lens start = ⟨start, stop⟩ :: superphasesFrom Z lens stop := by
          rw [superphasesFrom]
          simp only [hlt, hfr, ↓reduceIte]
          rfl
        rw [hqs]
        unfold SuperphasesSpec
        have hstart_lt_stop : start < stop := by omega
        have hstop_le : stop ≤ lens.length := by omega
        obtain ⟨hpartRec, hubRec, hlbRec⟩ :=
          ih (lens.length - stop) (by omega) stop rfl hstop_le
        refine ⟨hpartRec.cons hstart_lt_stop, ?_, ?_⟩
        · intro j hj
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero]
            have hle1 : start ≤ s := hs_ge
            have hle2 : s ≤ stop := by omega
            rw [← Finset.sum_Ico_consecutive (fun i ↦ min Z (lens.getD i 0)) hle1 hle2]
            have h1 : ∑ i ∈ Finset.Ico start s, min Z (lens.getD i 0) ≤ Z := by
              calc ∑ i ∈ Finset.Ico start s, min Z (lens.getD i 0)
                  ≤ ∑ i ∈ Finset.Ico start s, lens.getD i 0 :=
                    Finset.sum_le_sum fun i _ ↦ Nat.min_le_right _ _
                _ ≤ Z := Nat.le_of_lt hltZ
            have h2 : ∑ i ∈ Finset.Ico s stop, min Z (lens.getD i 0) ≤ 3 * Z := by
              calc ∑ i ∈ Finset.Ico s stop, min Z (lens.getD i 0)
                  ≤ ∑ _i ∈ Finset.Ico s stop, Z :=
                    Finset.sum_le_sum fun i _ ↦ Nat.min_le_left _ _
                _ = (stop - s) * Z := by simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
                _ ≤ 3 * Z := Nat.mul_le_mul_right Z (by omega)
            omega
          | succ j' =>
            simp only [List.getElem_cons_succ]
            exact hubRec j' (Nat.lt_of_succ_lt_succ hj)
        · intro j hj
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero]
            have hrecNe : superphasesFrom Z lens stop ≠ [] := by
              intro hemp
              simp only [hemp, List.length_cons, List.length_nil] at hj
              omega
            have hstop_lt : stop < lens.length := by
              by_contra hge
              have hEq : stop = lens.length := by omega
              rw [hEq] at hrecNe
              unfold superphasesFrom at hrecNe
              simp only [lt_irrefl, ↓reduceIte] at hrecNe
              exact hrecNe rfl
            have hstopVal : stop = s + 3 := by omega
            refine ⟨by omega, hstop_lt, ?_⟩
            have hsub : stop - 2 = s + 1 := by omega
            rw [hsub]
            exact hgeZ
          | succ j' =>
            simp only [List.getElem_cons_succ]
            exact hlbRec j' (Nat.lt_of_succ_lt_succ hj)
    · have hqs : superphasesFrom Z lens start = [] := by
        rw [superphasesFrom]
        simp only [hlt, ↓reduceIte]
      rw [hqs]
      unfold SuperphasesSpec
      have heq : start = lens.length := by omega
      subst heq
      refine ⟨isContiguousPartition_nil _, fun _ h ↦ absurd h (Nat.not_lt_zero _),
        fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- Superphases form a contiguous partition of `[0, lens.length)`. -/
theorem superphases_isContiguousPartition {Z : ℕ} (hZ : 1 ≤ Z) (lens : List ℕ) :
    IsContiguousPartition (superphases Z lens) 0 lens.length :=
  (superphasesFrom_spec hZ lens 0 (Nat.zero_le _)).1

/-- For every superphase `Q^j`, `∑_{i ∈ Q^j} min(Z, |P^i|) ≤ 4 Z` (`main.tex:460-463`). -/
theorem superphase_sum_min_le {Z : ℕ} (hZ : 1 ≤ Z) (lens : List ℕ)
    {j : ℕ} (hj : j < (superphases Z lens).length) :
    ∑ i ∈ Finset.Ico (superphases Z lens)[j].start (superphases Z lens)[j].stop,
        min Z (lens.getD i 0) ≤ 4 * Z :=
  (superphasesFrom_spec hZ lens 0 (Nat.zero_le _)).2.1 j hj

/-- For every non-final superphase `Q^j` (`j + 1 < m`), `Q^j` contains at least `3` phases, ends
strictly before `lens.length`, and its prefix excluding the last two phases has total length
`≥ Z` (`main.tex:514`). -/
theorem superphase_prefix_length_ge {Z : ℕ} (hZ : 1 ≤ Z) (lens : List ℕ)
    {j : ℕ} (hj : j + 1 < (superphases Z lens).length) :
    (superphases Z lens)[j].start + 3 ≤ (superphases Z lens)[j].stop ∧
    (superphases Z lens)[j].stop < lens.length ∧
    Z ≤ ∑ i ∈ Finset.Ico (superphases Z lens)[j].start ((superphases Z lens)[j].stop - 2),
      lens.getD i 0 :=
  (superphasesFrom_spec hZ lens 0 (Nat.zero_le _)).2.2 j hj

/-- Number of entries in `phaseLengths k r` equals the number of phases. -/
theorem phaseLengths_length (k : ℕ) {n T : ℕ} (r : RequestSeq n T) :
    (phaseLengths k r).length = (phases k r).length :=
  List.length_map _

/-- Entry `i` of `phaseLengths k r` equals `(phases k r)[i].length`. -/
theorem phaseLengths_getD_eq {k n T : ℕ} (r : RequestSeq n T) {i : ℕ}
    (hi : i < (phases k r).length) :
    (phaseLengths k r).getD i 0 = (phases k r)[i].length := by
  have hi_map : i < (phaseLengths k r).length := (phaseLengths_length k r).symm ▸ hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_map, Option.getD_some]
  exact List.getElem_map _

/-- Superphases of `r` form a contiguous partition of `[0, (phases k r).length)`. -/
theorem superphasesOf_isContiguousPartition {Z k n T : ℕ} (hZ : 1 ≤ Z) (r : RequestSeq n T) :
    IsContiguousPartition (superphasesOf Z k r) 0 (phases k r).length := by
  unfold superphasesOf
  rw [← phaseLengths_length k r]
  exact superphases_isContiguousPartition hZ (phaseLengths k r)

/-- Upper-bound sum property for `superphasesOf Z k r`. -/
theorem superphasesOf_sum_min_le {Z k n T : ℕ} (hZ : 1 ≤ Z) (r : RequestSeq n T)
    {j : ℕ} (hj : j < (superphasesOf Z k r).length) :
    ∑ i ∈ Finset.Ico (superphasesOf Z k r)[j].start (superphasesOf Z k r)[j].stop,
        min Z ((phases k r).getD i ⟨0, 0⟩).length ≤ 4 * Z := by
  have hQpart := superphasesOf_isContiguousPartition (k := k) hZ r
  have hbd := hQpart.bounds hj
  have h1 := superphase_sum_min_le hZ (phaseLengths k r) hj
  refine le_trans (le_of_eq ?_) h1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < (phases k r).length := lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hbd.2.2
  have hget : (phases k r).getD i ⟨0, 0⟩ = (phases k r)[i] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
  rw [hget, phaseLengths_getD_eq r hi_lt]

/-- Prefix-length lower-bound property for non-final superphases of `superphasesOf Z k r`. -/
theorem superphasesOf_prefix_length_ge {Z k n T : ℕ} (hZ : 1 ≤ Z) (r : RequestSeq n T)
    {j : ℕ} (hj : j + 1 < (superphasesOf Z k r).length) :
    (superphasesOf Z k r)[j].start + 3 ≤ (superphasesOf Z k r)[j].stop ∧
    (superphasesOf Z k r)[j].stop < (phases k r).length ∧
    Z ≤ ∑ i ∈ Finset.Ico (superphasesOf Z k r)[j].start ((superphasesOf Z k r)[j].stop - 2),
      ((phases k r).getD i ⟨0, 0⟩).length := by
  unfold superphasesOf at *
  have ⟨h1, h2, h3⟩ := superphase_prefix_length_ge hZ (phaseLengths k r) hj
  rw [phaseLengths_length] at h2
  refine ⟨h1, h2, le_trans h3 (le_of_eq ?_)⟩
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < (phases k r).length := by
    have hlt := (Finset.mem_Ico.mp hi).2
    omega
  have hget : (phases k r).getD i ⟨0, 0⟩ = (phases k r)[i] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
  rw [hget, phaseLengths_getD_eq r hi_lt]

/-! ### Ground Verification of Paper Examples 3 and 4 -/

/-- Verification of **Example 3** (`main.tex:388-390`): for `k = 2` and request sequence
`(1, 2, 1, 3, 3, 2, 1)` (0-indexed `[0, 1, 0, 2, 2, 1, 0]`), the phases are
`[0, 3)`, `[3, 6)`, `[6, 7)` (1-indexed `{1, 2, 3}`, `{4, 5, 6}`, `{7}`). -/
theorem example3_phases :
    phases 2 (n := 3) (T := 7)
      (fun t : Fin 7 ↦ match t.val with
        | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 2 | 5 => 1 | _ => 0) =
      [⟨0, 3⟩, ⟨3, 6⟩, ⟨6, 7⟩] := by
  decide

/-- Verification of **Example 4** (`main.tex:403-410`): for `Z = 10` and `9` phases of lengths
`[6, 2, 3, 15, 1, 11, 3, 9, 1]`, the superphases are `[0, 5)`, `[5, 8)`, `[8, 9)` (1-indexed
`{1, 2, 3, 4, 5}`, `{6, 7, 8}`, `{9}`). -/
theorem example4_superphases :
    superphases 10 [6, 2, 3, 15, 1, 11, 3, 9, 1] =
      [⟨0, 5⟩, ⟨5, 8⟩, ⟨8, 9⟩] := by
  have h1 : firstReachIndex 10 [6, 2, 3, 15, 1, 11, 3, 9, 1] 0 = some 2 := by
    unfold firstReachIndex
    rw [firstReachGo.eq_def]; simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, Nat.zero_add,
      show ¬(10 ≤ 6) by decide, ↓reduceIte]
    rw [firstReachGo.eq_def]; simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
      show 1 < 9 by decide, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
      show ¬(10 ≤ 6 + 2) by decide, ↓reduceIte]
    rw [firstReachGo.eq_def]; simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
      show 2 < 9 by decide, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
      show 10 ≤ 6 + 2 + 3 by decide, ↓reduceIte]
  have h2 : firstReachIndex 10 [6, 2, 3, 15, 1, 11, 3, 9, 1] 5 = some 5 := by
    unfold firstReachIndex
    rw [firstReachGo.eq_def]; simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
      show 5 < 9 by decide, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
      Nat.zero_add, show 10 ≤ 11 by decide, ↓reduceIte]
  have h3 : firstReachIndex 10 [6, 2, 3, 15, 1, 11, 3, 9, 1] 8 = none := by
    unfold firstReachIndex
    rw [firstReachGo.eq_def]; simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
      show 8 < 9 by decide, ↓reduceDIte, List.getElem_cons_succ, List.getElem_cons_zero,
      Nat.zero_add, show ¬(10 ≤ 1) by decide, ↓reduceIte]
    rw [firstReachGo.eq_def]; simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
      lt_irrefl, ↓reduceDIte]
  unfold superphases
  rw [superphasesFrom.eq_def]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_lt_succ, ↓reduceIte, h1,
    show max (0 + 1) (min (2 + 3) 9) = 5 by decide]
  congr 1
  rw [superphasesFrom.eq_def]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, show 5 < 9 by decide, ↓reduceIte, h2,
    show max (5 + 1) (min (5 + 3) 9) = 8 by decide]
  congr 1
  rw [superphasesFrom.eq_def]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, show 8 < 9 by decide, ↓reduceIte, h3]

end Papers.arxiv_2501_16535
