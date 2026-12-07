module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Joshi, "Global Predecessor Indexing:
   Avoiding Binary Search in Weighted Job Scheduling", arXiv:2506.22922,
   https://arxiv.org/abs/2506.22922. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas
public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Sorting.Counting
public import CslibFrontier.Logics.Propositional.PseudoBoolean.IntervalScheduling
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2506_22922.Defs
public import Papers.arxiv_2506_22922.DynamicProgramming

import Mathlib.Data.List.FinRange

/-!
# Sorting Instantiations (`O(n + K)`, `O(d(n + b))`, `O(n log n)`) and End-to-End GPI Corollaries

This module instantiates `TimedSorter` with three verified sorting algorithms discussed in
Sections 2.2 and 3 of `arXiv:2506.22922` (`main.tex`, lines 95–105 and 109–115) and establishes
the corresponding end-to-end Weighted Job Scheduling theorems, plus a compatibility bridge to
`CslibFrontier.Logics.Propositional.PseudoBoolean.IntervalScheduling`.

## Main definitions

* `Papers.arxiv_2506_22922.countingSortM`, `countingSortSorter`: stable three-phase Counting Sort
  over `Fin K` running in `3 * n + 3 * K` ticks (`O(n + K)`), verified against
  `Cslib.Algorithms.CountingSort.position`.
* `Papers.arxiv_2506_22922.radixSortM`, `radixSortSorter`: LSD Radix Sort over `Fin (b ^ d)`
  using `countingSortM` as a stable per-digit subroutine, running in `d * (3 * n + 3 * b)` ticks
  (`O(d(n + b))`).
* `Papers.arxiv_2506_22922.mergeSortPermM`, `mergeSortSorter`: comparison-based Merge Sort
  over any `[LinearOrder τ]`, reusing `Cslib.Query.mergeSort` with `≤ n * Nat.clog 2 n`
  comparisons (`O(n log n)`).

## Main results

* `Papers.arxiv_2506_22922.countingSortM_monotone`, `countingSortM_stable`,
  `countingSortM_time_le`: correctness, stability, and `O(n + K)` runtime of Counting Sort.
* `Papers.arxiv_2506_22922.radixSortM_monotone`, `radixSortM_time_le`: correctness and
  `O(d(n + b))` runtime of LSD Radix Sort.
* `Papers.arxiv_2506_22922.gpiWJS_countingSort_spec`:
  end-to-end `O(n + K)` (hence `O(n)` when `K = O(n)`) GPI Weighted Job Scheduling.
* `Papers.arxiv_2506_22922.gpiWJS_radixSort_spec`:
  end-to-end `O(d(n + b) + n)` (hence `O(n)` for fixed digit width) GPI Weighted Job Scheduling.
* `Papers.arxiv_2506_22922.gpiWJS_mergeSort_noBS_spec`:
  general comparison-based GPI Weighted Job Scheduling in `O(n log n)` time with zero binary
  searches.
* `Papers.arxiv_2506_22922.isOptimalWeight_iff_intervalScheduling`: exact equivalence with the
  interval-scheduling objective in
  `CslibFrontier.Logics.Propositional.PseudoBoolean.IntervalScheduling`.
-/

public section

namespace Papers.arxiv_2506_22922

open Cslib.Algorithms.Lean (TimeM)
open Cslib.Algorithms.CountingSort (position count_lt_succ position_lt position_lt_same
  position_lt_key position_bijective)
open Cslib.Query (LEQuery)

universe u v

section CountingSort

/-- Extend a finite key function `Fin n → Fin K` to `ℕ → ℕ` (defaulting to `0` out of range)
so it matches `Cslib.Algorithms.CountingSort.position`. -/
private def extKey {n K : ℕ} (key : Fin n → Fin K) (i : ℕ) : ℕ :=
  if h : i < n then (key ⟨i, h⟩).val else 0

/-- Phase A of Counting Sort: count occurrences of each key value `0..K-1` over indices `[0, m)`. -/
private def countFreqLoopM {n K : ℕ} (key : Fin n → Fin K) :
    (m : ℕ) → (m ≤ n) → Vector ℕ K → TimeM ℕ (Vector ℕ K)
  | 0, _, counts => pure counts
  | m + 1, hm, counts => do
    let counts₁ ← countFreqLoopM key m (by omega) counts
    TimeM.tick 1
    let b := (key ⟨m, by omega⟩).val
    pure (counts₁.set b (counts₁[b] + 1))

private lemma countFreqLoopM_time {n K : ℕ} (key : Fin n → Fin K) (m : ℕ) (hm : m ≤ n)
    (counts : Vector ℕ K) :
    (countFreqLoopM key m hm counts).time = m := by
  induction m with
  | zero => simp [countFreqLoopM]
  | succ m ih => simp [countFreqLoopM, ih]

private lemma countFreqLoopM_getElem {n K : ℕ} (key : Fin n → Fin K) (m : ℕ) (hm : m ≤ n)
    {b : ℕ} (hb : b < K) :
    (countFreqLoopM key m hm (Vector.replicate K 0)).ret[b] =
      Nat.count (fun k ↦ extKey key k = b) m := by
  induction m with
  | zero => simp [countFreqLoopM]
  | succ m ih =>
    rw [countFreqLoopM]
    simp only [TimeM.ret_bind, TimeM.ret_pure, Nat.count_succ]
    have hkey : extKey key m = (key ⟨m, by omega⟩).val := dite_eq_left (by omega)
    rw [hkey]
    by_cases hmb : (key ⟨m, by omega⟩).val = b
    · simp only [Vector.getElem_set, hmb, ↓reduceIte, ih (by omega)]
    · simp only [Vector.getElem_set, hmb, ↓reduceIte, ih (by omega), add_zero]

/-- Phase B of Counting Sort: compute exclusive prefix sums of `counts` over buckets `[0, m)`. -/
private def prefixOffsetsLoopM {K : ℕ} (counts : Vector ℕ K) :
    (m : ℕ) → (m ≤ K) → ℕ → Vector ℕ K → TimeM ℕ (ℕ × Vector ℕ K)
  | 0, _, acc, offsets => pure (acc, offsets)
  | m + 1, hm, acc, offsets => do
    let (acc₁, offsets₁) ← prefixOffsetsLoopM counts m (by omega) acc offsets
    TimeM.tick 1
    pure (acc₁ + counts[m], offsets₁.set m acc₁)

private lemma prefixOffsetsLoopM_time {K : ℕ} (counts : Vector ℕ K) (m : ℕ) (hm : m ≤ K)
    (acc : ℕ) (offsets : Vector ℕ K) :
    (prefixOffsetsLoopM counts m hm acc offsets).time = m := by
  induction m with
  | zero => simp [prefixOffsetsLoopM]
  | succ m ih => simp [prefixOffsetsLoopM, ih]

private lemma prefixOffsetsLoopM_spec {n K : ℕ} (key : Fin n → Fin K) (counts : Vector ℕ K)
    (hcounts : ∀ b : ℕ, (hb : b < K) → counts[b] = Nat.count (fun k ↦ extKey key k = b) n)
    (m : ℕ) (hm : m ≤ K) :
    let res := (prefixOffsetsLoopM counts m hm 0 (Vector.replicate K 0)).ret
    res.1 = Nat.count (fun k ↦ extKey key k < m) n ∧
    (∀ b : ℕ, (hb : b < m) → res.2[b]'(by omega) = Nat.count (fun k ↦ extKey key k < b) n) := by
  induction m with
  | zero =>
    simp [prefixOffsetsLoopM]
  | succ m ih =>
    obtain ⟨hacc, hoff⟩ := ih (by omega)
    rw [prefixOffsetsLoopM]
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    constructor
    · rw [hacc, hcounts m (by omega), ← count_lt_succ]
    · intro b hb
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hlt | rfl
      · have hne : m ≠ b := by omega
        simp only [Vector.getElem_set, hne, ↓reduceIte]
        exact hoff b hlt
      · simp only [Vector.getElem_set_self, hacc]

/-- Phase C of Counting Sort: stably scatter indices `0..m-1` into their sorted positions using
the running bucket-offset cursor array `offsets`. -/
private def scatterLoopM {n K : ℕ} (key : Fin n → Fin K) :
    (m : ℕ) → (m ≤ n) → Vector ℕ K → Vector (Fin n) n → TimeM ℕ (Vector ℕ K × Vector (Fin n) n)
  | 0, _, offsets, out => pure (offsets, out)
  | m + 1, hm, offsets, out =>
    let prev := scatterLoopM key m (by omega) offsets out
    let offsets₁ := prev.ret.1
    let out₁ := prev.ret.2
    let b := (key ⟨m, by omega⟩).val
    let pos := offsets₁[b]
    let out₂ := if hpos : pos < n then out₁.set pos ⟨m, by omega⟩ else out₁
    ⟨(offsets₁.set b (pos + 1), out₂), prev.time + 1⟩

private lemma scatterLoopM_time {n K : ℕ} (key : Fin n → Fin K) (m : ℕ) (hm : m ≤ n)
    (offsets : Vector ℕ K) (out : Vector (Fin n) n) :
    (scatterLoopM key m hm offsets out).time = m := by
  induction m with
  | zero => simp [scatterLoopM]
  | succ m ih => simp [scatterLoopM, ih]

private lemma scatterLoopM_spec {n K : ℕ} (key : Fin n → Fin K) (offsets0 : Vector ℕ K)
    (hoff0 : ∀ b : ℕ, (hb : b < K) → offsets0[b] = Nat.count (fun k ↦ extKey key k < b) n)
    (out0 : Vector (Fin n) n) (m : ℕ) (hm : m ≤ n) :
    let res := (scatterLoopM key m hm offsets0 out0).ret
    (∀ b : ℕ, (hb : b < K) →
      res.1[b] = Nat.count (fun k ↦ extKey key k < b) n +
        Nat.count (fun k ↦ extKey key k = b) m) ∧
    (∀ i : ℕ, (hi : i < m) →
      res.2[position (extKey key) n i]'(position_lt (extKey key) (by omega)) =
        ⟨i, by omega⟩) := by
  induction m with
  | zero =>
    refine ⟨fun b hb ↦ by simp [scatterLoopM, hoff0 b hb], fun i hi ↦ by omega⟩
  | succ m ih =>
    obtain ⟨hoff, hout⟩ := ih (by omega)
    dsimp only
    rw [scatterLoopM]
    dsimp only
    have hkey_m : extKey key m = (key ⟨m, by omega⟩).val := dite_eq_left (by omega)
    have hb₀ : (key ⟨m, by omega⟩).val < K := (key ⟨m, by omega⟩).isLt
    have hpos_eq :
        (scatterLoopM key m (by omega) offsets0 out0).ret.1[(key ⟨m, by omega⟩).val] =
          position (extKey key) n m := by
      rw [hoff _ hb₀]
      simp only [position, hkey_m]
    have hpos_lt :
        (scatterLoopM key m (by omega) offsets0 out0).ret.1[(key ⟨m, by omega⟩).val] < n := by
      rw [hpos_eq]
      exact position_lt (extKey key) (by omega)
    constructor
    · intro b hb
      rw [Nat.count_succ, hkey_m]
      by_cases hbb : (key ⟨m, by omega⟩).val = b
      · simp only [Vector.getElem_set, hbb, ↓reduceIte, hoff b hb]
        omega
      · simp only [Vector.getElem_set, hbb, ↓reduceIte, hoff b hb, add_zero]
    · intro i hi
      rw [dite_eq_left hpos_lt]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · have hne_pos : position (extKey key) n m ≠ position (extKey key) n i := by
          intro heq
          have hinj := Cslib.Algorithms.CountingSort.position_injective (extKey key) n
            (a₁ := ⟨m, by omega⟩) (a₂ := ⟨i, by omega⟩) heq
          have := congrArg Fin.val hinj
          dsimp at this
          omega
        have hne' :
            (scatterLoopM key m (by omega) offsets0 out0).ret.1[(key ⟨m, by omega⟩).val] ≠
              position (extKey key) n i := by
          rwa [hpos_eq]
        simp only [Vector.getElem_set, hne', ↓reduceIte]
        exact hout i hlt
      · simp only [Vector.getElem_set, hpos_eq, ↓reduceIte]

/-- Complete three-phase stable Counting Sort on `key : Fin n → Fin K` (`main.tex`, Section 2.2,
line 99: `O(n + K)` time), returning a sorting permutation `Equiv.Perm (Fin n)` backed directly
by the scattered index vector. -/
def countingSortM {n K : ℕ} (key : Fin n → Fin K) : TimeM ℕ (Equiv.Perm (Fin n)) :=
  match n with
  | 0 => pure (Equiv.refl (Fin 0))
  | m + 1 =>
    let countsM := countFreqLoopM key (m + 1) le_rfl (Vector.replicate K 0)
    let offsetsM := prefixOffsetsLoopM countsM.ret K le_rfl 0 (Vector.replicate K 0)
    let outM := scatterLoopM key (m + 1) le_rfl offsetsM.ret.2
      (Vector.replicate (m + 1) ⟨0, by omega⟩)
    let out := outM.ret.2
    let posFn : Fin (m + 1) → Fin (m + 1) :=
      fun i ↦ ⟨position (extKey key) (m + 1) i.val, position_lt (extKey key) i.isLt⟩
    have hbij := position_bijective (extKey key) (m + 1)
    have hout_eq : ∀ j : Fin (m + 1), out[j.val] = (Equiv.ofBijective posFn hbij).symm j := by
      have hcounts : ∀ b : ℕ, (hb : b < K) →
          countsM.ret[b] = Nat.count (fun k ↦ extKey key k = b) (m + 1) :=
        fun b hb ↦ countFreqLoopM_getElem key (m + 1) le_rfl hb
      have hoff : ∀ b : ℕ, (hb : b < K) →
          offsetsM.ret.2[b] = Nat.count (fun k ↦ extKey key k < b) (m + 1) :=
        (prefixOffsetsLoopM_spec key countsM.ret hcounts K le_rfl).2
      have hscat := (scatterLoopM_spec key offsetsM.ret.2 hoff
        (Vector.replicate (m + 1) ⟨0, by omega⟩) (m + 1) le_rfl).2
      intro j
      set i := (Equiv.ofBijective posFn hbij).symm j
      have hpos_i : posFn i = j := (Equiv.ofBijective posFn hbij).apply_symm_apply j
      have hval : position (extKey key) (m + 1) i.val = j.val := congrArg Fin.val hpos_i
      have h := hscat i.val i.isLt
      simpa only [out, outM, hval, Fin.eta] using h
    let perm : Equiv.Perm (Fin (m + 1)) :=
      { toFun := fun j ↦ out[j.val]
        invFun := posFn
        left_inv := fun j ↦ by
          change posFn (out[j.val]) = j
          rw [hout_eq j]
          exact (Equiv.ofBijective posFn hbij).apply_symm_apply j
        right_inv := fun i ↦ by
          change out[(posFn i).val] = i
          rw [hout_eq (posFn i)]
          exact (Equiv.ofBijective posFn hbij).symm_apply_apply i }
    -- Total time: `K` (alloc counts) + `n` (count) + `K` (alloc offsets) + `K` (prefix sums) +
    -- `n` (alloc out) + `n` (scatter) = `3 * n + 3 * K`.
    ⟨perm, K + countsM.time + K + offsetsM.time + (m + 1) + outM.time⟩

/-- Exact runtime of Counting Sort: at most `3 * n + 3 * K` ticks (`O(n + K)` time,
`main.tex`, Section 2.2, line 99). -/
theorem countingSortM_time_le {n K : ℕ} (key : Fin n → Fin K) :
    (countingSortM key).time ≤ 3 * n + 3 * K := by
  cases n with
  | zero =>
    simp [countingSortM]
  | succ m =>
    simp only [countingSortM, countFreqLoopM_time, prefixOffsetsLoopM_time, scatterLoopM_time]
    omega

/-- The inverse of `(countingSortM key).ret` is `Cslib.Algorithms.CountingSort.position`. -/
private lemma countingSortM_symm_val {n K : ℕ} (key : Fin n → Fin K) (i : Fin n) :
    ((countingSortM key).ret.symm i).val = position (extKey key) n i.val := by
  cases n with
  | zero => exact i.elim0
  | succ m => rfl

/-- Correctness of Counting Sort: the returned permutation sorts `key` in nondecreasing order. -/
theorem countingSortM_monotone {n K : ℕ} (key : Fin n → Fin K) :
    Monotone (key ∘ (countingSortM key).ret) := by
  intro j₁ j₂ hle
  by_contra hgt
  have hlt : key ((countingSortM key).ret j₂) < key ((countingSortM key).ret j₁) :=
    lt_of_not_ge hgt
  set i₁ := (countingSortM key).ret j₁
  set i₂ := (countingSortM key).ret j₂
  have hkey_lt : extKey key i₂.val < extKey key i₁.val := by
    simp only [extKey, i₁.isLt, i₂.isLt, ↓reduceDIte]
    exact hlt
  have hpos_lt := position_lt_key (extKey key) i₂.isLt hkey_lt
  have h1 : ((countingSortM key).ret.symm i₁).val = j₁.val := by
    simp [i₁]
  have h2 : ((countingSortM key).ret.symm i₂).val = j₂.val := by
    simp [i₂]
  rw [← countingSortM_symm_val key i₁, h1] at hpos_lt
  rw [← countingSortM_symm_val key i₂, h2] at hpos_lt
  have : j₁.val ≤ j₂.val := hle
  omega

/-- Stability of Counting Sort (`main.tex`, Section 2.2, line 99): equal keys preserve their
original relative index order. -/
theorem countingSortM_stable {n K : ℕ} (key : Fin n → Fin K) {j₁ j₂ : Fin n}
    (hlt : j₁ < j₂) (heq : key ((countingSortM key).ret j₁) = key ((countingSortM key).ret j₂)) :
    (countingSortM key).ret j₁ < (countingSortM key).ret j₂ := by
  set i₁ := (countingSortM key).ret j₁
  set i₂ := (countingSortM key).ret j₂
  have hkey_eq : extKey key i₁.val = extKey key i₂.val := by
    simp only [extKey, i₁.isLt, i₂.isLt, ↓reduceDIte]
    exact congrArg Fin.val heq
  rcases lt_trichotomy i₁ i₂ with h1 | h2 | h3
  · exact h1
  · have := (countingSortM key).ret.injective h2
    exact absurd this (ne_of_lt hlt)
  · have hpos_lt := position_lt_same (extKey key) n h3 hkey_eq.symm
    have hs1 : ((countingSortM key).ret.symm i₁).val = j₁.val := by simp [i₁]
    have hs2 : ((countingSortM key).ret.symm i₂).val = j₂.val := by simp [i₂]
    rw [← countingSortM_symm_val key i₁, hs1] at hpos_lt
    rw [← countingSortM_symm_val key i₂, hs2] at hpos_lt
    have : j₁.val < j₂.val := hlt
    omega

/-- `TimedSorter` instance for Counting Sort over `Fin K`, with `S(n) = 3 * n + 3 * K`
(`O(n + K)` time, `main.tex`, Section 2.2, line 99). -/
def countingSortSorter (K : ℕ) : TimedSorter (Fin K) where
  sortM := countingSortM
  bound := fun n ↦ 3 * n + 3 * K
  monotone_sort := countingSortM_monotone
  time_le := countingSortM_time_le

end CountingSort

section RadixSort

/-- `r` passes of LSD Radix Sort in base `b` (`hb : 0 < b`), using `countingSortM` as a stable
per-digit subroutine (`main.tex`, Section 2.2, line 101). -/
def radixSortPassesM {n : ℕ} (b : ℕ) (hb : 0 < b) (key : Fin n → ℕ) :
    ℕ → TimeM ℕ (Equiv.Perm (Fin n))
  | 0 => pure (Equiv.refl (Fin n))
  | r + 1 => do
    let σ ← radixSortPassesM b hb key r
    let τ ← countingSortM fun i ↦ (⟨(key (σ i) / b ^ r) % b, Nat.mod_lt _ hb⟩ : Fin b)
    pure (τ.trans σ)

/-- Full `d`-digit base-`b` LSD Radix Sort over `Fin (b ^ d)`. -/
def radixSortM {n : ℕ} (b d : ℕ) (hb : 0 < b) (key : Fin n → Fin (b ^ d)) :
    TimeM ℕ (Equiv.Perm (Fin n)) :=
  radixSortPassesM b hb (fun i ↦ (key i).val) d

/-- Exact time bound for `r` passes of LSD Radix Sort: `≤ r * (3 * n + 3 * b)` ticks. -/
theorem radixSortPassesM_time_le {n : ℕ} (b : ℕ) (hb : 0 < b) (key : Fin n → ℕ) (r : ℕ) :
    (radixSortPassesM b hb key r).time ≤ r * (3 * n + 3 * b) := by
  induction r with
  | zero => simp [radixSortPassesM]
  | succ r ih =>
    simp only [radixSortPassesM, TimeM.time_bind, TimeM.time_pure, add_zero]
    have hcs := countingSortM_time_le (n := n) (K := b)
      (fun i ↦ (⟨(key ((radixSortPassesM b hb key r).ret i) / b ^ r) % b, Nat.mod_lt _ hb⟩ : Fin b))
    rw [Nat.succ_mul]
    omega

/-- Time bound for LSD Radix Sort: `≤ d * (3 * n + 3 * b)` (`O(d(n + b))` time, `main.tex`,
Section 2.2, line 101). -/
theorem radixSortM_time_le {n : ℕ} (b d : ℕ) (hb : 0 < b) (key : Fin n → Fin (b ^ d)) :
    (radixSortM b d hb key).time ≤ d * (3 * n + 3 * b) :=
  radixSortPassesM_time_le b hb (fun i ↦ (key i).val) d

/-- Radix decomposition identity: `x % b ^ (r + 1) = x % b ^ r + b ^ r * ((x / b ^ r) % b)`. -/
private lemma mod_pow_succ_eq (x b r : ℕ) :
    x % b ^ (r + 1) = x % b ^ r + b ^ r * ((x / b ^ r) % b) := by
  rw [pow_succ]
  have h1 := Nat.div_add_mod x (b ^ r)
  have h2 := Nat.div_add_mod (x / b ^ r) b
  have h3 := Nat.div_add_mod x (b ^ r * b)
  have h4 : x / (b ^ r * b) = x / b ^ r / b := (Nat.div_div_eq_div_mul x (b ^ r) b).symm
  have hmul : b ^ r * b * (x / (b ^ r * b)) + (x % b ^ r + b ^ r * (x / b ^ r % b)) = x := by
    rw [h4]
    have h5 : b ^ r * b * (x / b ^ r / b) + (x % b ^ r + b ^ r * (x / b ^ r % b)) =
        b ^ r * (b * (x / b ^ r / b) + x / b ^ r % b) + x % b ^ r := by
      rw [Nat.mul_add, Nat.mul_assoc]
      omega
    rw [h5, h2]
    exact h1
  omega

/-- Inductive invariant of LSD Radix Sort: after `r` passes, the permutation sorts `key` by
its lowest `r` base-`b` digits (`key i % b ^ r`). -/
theorem radixSortPassesM_monotone {n : ℕ} (b : ℕ) (hb : 0 < b) (key : Fin n → ℕ) (r : ℕ) :
    Monotone fun j : Fin n ↦ key ((radixSortPassesM b hb key r).ret j) % b ^ r := by
  induction r with
  | zero =>
    intro j₁ j₂ _
    simp [Nat.mod_one]
  | succ r ih =>
    intro j₁ j₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · simp only [radixSortPassesM, TimeM.ret_bind, TimeM.ret_pure, Equiv.trans_apply]
      set σ := (radixSortPassesM b hb key r).ret
      let digitKey : Fin n → Fin b := fun i ↦ ⟨(key (σ i) / b ^ r) % b, Nat.mod_lt _ hb⟩
      set τ := (countingSortM digitKey).ret
      have hd_le : digitKey (τ j₁) ≤ digitKey (τ j₂) := countingSortM_monotone digitKey hle
      have hpow_pos : 0 < b ^ r := pow_pos hb r
      rw [mod_pow_succ_eq, mod_pow_succ_eq]
      rcases eq_or_lt_of_le hd_le with hd_eq | hd_lt
      · -- Equal `r`-th digits: stability of Counting Sort preserves lower-digit ordering.
        have hτ_lt : τ j₁ < τ j₂ := countingSortM_stable digitKey hlt hd_eq
        have hlow : key (σ (τ j₁)) % b ^ r ≤ key (σ (τ j₂)) % b ^ r := ih (le_of_lt hτ_lt)
        have hval_eq : (key (σ (τ j₁)) / b ^ r) % b = (key (σ (τ j₂)) / b ^ r) % b :=
          congrArg Fin.val hd_eq
        rw [hval_eq]
        exact Nat.add_le_add_right hlow _
      · -- Strictly smaller `r`-th digit dominates the lower `r` digits (`< b ^ r`).
        have hval_lt : (key (σ (τ j₁)) / b ^ r) % b < (key (σ (τ j₂)) / b ^ r) % b := hd_lt
        have hrem_lt : key (σ (τ j₁)) % b ^ r < b ^ r := Nat.mod_lt _ hpow_pos
        have hmul_le : b ^ r * ((key (σ (τ j₁)) / b ^ r) % b + 1) ≤
            b ^ r * ((key (σ (τ j₂)) / b ^ r) % b) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hval_lt)
        calc key (σ (τ j₁)) % b ^ r + b ^ r * (key (σ (τ j₁)) / b ^ r % b)
            ≤ b ^ r + b ^ r * (key (σ (τ j₁)) / b ^ r % b) := Nat.add_le_add_right hrem_lt.le _
          _ = b ^ r * (key (σ (τ j₁)) / b ^ r % b + 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          _ ≤ b ^ r * (key (σ (τ j₂)) / b ^ r % b) := hmul_le
          _ ≤ key (σ (τ j₂)) % b ^ r + b ^ r * (key (σ (τ j₂)) / b ^ r % b) := Nat.le_add_left _ _

/-- Correctness of LSD Radix Sort on `Fin (b ^ d)`. -/
theorem radixSortM_monotone {n : ℕ} (b d : ℕ) (hb : 0 < b) (key : Fin n → Fin (b ^ d)) :
    Monotone (key ∘ (radixSortM b d hb key).ret) := by
  intro j₁ j₂ hle
  have h := radixSortPassesM_monotone b hb (fun i ↦ (key i).val) d hle
  dsimp only at h
  change (key ((radixSortM b d hb key).ret j₁)).val ≤ (key ((radixSortM b d hb key).ret j₂)).val
  rw [Nat.mod_eq_of_lt (key _).isLt, Nat.mod_eq_of_lt (key _).isLt] at h
  exact h

/-- `TimedSorter` instance for `d`-digit base-`b` LSD Radix Sort over `Fin (b ^ d)`, with
`S(n) = d * (3 * n + 3 * b)` (`O(d(n + b))` time, `main.tex`, Section 2.2, line 101). -/
def radixSortSorter (b d : ℕ) (hb : 0 < b) : TimedSorter (Fin (b ^ d)) where
  sortM := radixSortM b d hb
  bound := fun n ↦ d * (3 * n + 3 * b)
  monotone_sort := radixSortM_monotone b d hb
  time_le := radixSortM_time_le b d hb

end RadixSort

section MergeSort

/-- Lift `Cslib.Query.mergeSort` on `List.finRange n` into `TimeM ℕ (Equiv.Perm (Fin n))`
for any `[LinearOrder τ]` in any universe `u`, charging 1 tick per key comparison. -/
def mergeSortPermM {τ : Type u} [LinearOrder τ] {n : ℕ} (key : Fin n → τ) :
    TimeM ℕ (Equiv.Perm (Fin n)) :=
  let oracle : {ι : Type} → LEQuery (Fin n) ι → ι :=
    LEQuery.oracleOf fun a b ↦ decide (key a ≤ key b)
  let prog := Cslib.Query.mergeSort (List.finRange n)
  let run : TimeM ℕ (List (Fin n)) := prog.liftM fun op ↦ ⟨oracle op, 1⟩
  have hret : run.ret = prog.eval oracle := Cslib.FreeM.timeMRet_liftM _ _
  have hperm : run.ret.Perm (List.finRange n) := hret ▸ Cslib.Query.mergeSort_perm oracle _
  have hlen : run.ret.length = n := by
    rw [hperm.length_eq, List.length_finRange]
  have hnodup : run.ret.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  have hmem : ∀ i : Fin n, i ∈ run.ret := fun i ↦ hperm.mem_iff.mpr (List.mem_finRange i)
  let perm : Equiv.Perm (Fin n) :=
    { toFun := fun j ↦ run.ret[j.val]'(by omega)
      invFun := fun i ↦ ⟨run.ret.idxOf i, by
        have := List.idxOf_lt_length_of_mem (hmem i)
        omega⟩
      left_inv := fun j ↦ Fin.ext (by
        dsimp only
        have hlt : run.ret.idxOf (run.ret[j.val]'(by omega)) < run.ret.length :=
          List.idxOf_lt_length_of_mem (hmem _)
        have hget : run.ret[run.ret.idxOf (run.ret[j.val]'(by omega))]'hlt =
            run.ret[j.val]'(by omega) := List.getElem_idxOf hlt
        exact congrArg Fin.val
          ((List.nodup_iff_injective_getElem.mp hnodup)
            (a₁ := ⟨run.ret.idxOf (run.ret[j.val]'(by omega)), hlt⟩)
            (a₂ := ⟨j.val, by omega⟩) hget))
      right_inv := fun i ↦ by
        dsimp only
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem i)) }
  ⟨perm, run.time⟩

/-- Correctness of comparison-based Merge Sort permutation over any `[LinearOrder τ]`. -/
theorem mergeSortPermM_monotone {τ : Type u} [LinearOrder τ] {n : ℕ} (key : Fin n → τ) :
    Monotone (key ∘ (mergeSortPermM key).ret) := by
  intro j₁ j₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · let oracle : {ι : Type} → LEQuery (Fin n) ι → ι :=
      LEQuery.oracleOf fun a b ↦ decide (key a ≤ key b)
    let r : Fin n → Fin n → Prop := fun a b ↦ key a ≤ key b
    have _ : Std.Total r := ⟨fun a b ↦ le_total (key a) (key b)⟩
    have _ : IsTrans (Fin n) r := ⟨fun _ _ _ h1 h2 ↦ le_trans h1 h2⟩
    have hpair : ((Cslib.Query.mergeSort (List.finRange n)).eval oracle).Pairwise r :=
      Cslib.Query.mergeSort_sorted r oracle (fun _ _ ↦ rfl) (List.finRange n)
    have hret : ((Cslib.Query.mergeSort (List.finRange n)).liftM
        (fun op ↦ (⟨oracle op, 1⟩ : TimeM ℕ _))).ret =
        (Cslib.Query.mergeSort (List.finRange n)).eval oracle :=
      Cslib.FreeM.timeMRet_liftM _ _
    have hpair' := List.pairwise_iff_getElem.mp (hret ▸ hpair)
    exact hpair' j₁.val j₂.val _ _ hlt

/-- Comparison-count bound for `mergeSortPermM`: at most `n * Nat.clog 2 n` comparisons
(`O(n log n)`), transferred directly from `Cslib.Query.mergeSort_countQueries_le`. -/
theorem mergeSortPermM_time_le {τ : Type u} [LinearOrder τ] {n : ℕ} (key : Fin n → τ) :
    (mergeSortPermM key).time ≤ n * Nat.clog 2 n := by
  let oracle : {ι : Type} → LEQuery (Fin n) ι → ι :=
    LEQuery.oracleOf fun a b ↦ decide (key a ≤ key b)
  have h := Cslib.Query.mergeSort_countQueries_le oracle (List.finRange n)
  rw [List.length_finRange] at h
  exact h

/-- `TimedSorter` instance for comparison-based Merge Sort over any `[LinearOrder τ]`, with
`S(n) = n * Nat.clog 2 n` (`O(n log n)`). -/
def mergeSortSorter (τ : Type u) [LinearOrder τ] : TimedSorter τ where
  sortM := mergeSortPermM
  bound := fun n ↦ n * Nat.clog 2 n
  monotone_sort := mergeSortPermM_monotone
  time_le := mergeSortPermM_time_le

end MergeSort

section EndToEndCorollaries

variable {W : Type v}

/-- **End-to-End `O(n + K)` GPI Weighted Job Scheduling with Counting Sort** (`main.tex`,
Abstract, Sections 1, 2.2, 3, and 5): solves WJS on jobs with start/end times in `Fin K`
optimally in at most `15 * n + 6 * K + 2` ticks (linear `O(n)` whenever `K = O(n)`). -/
theorem gpiWJS_countingSort_spec [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    {n K : ℕ} {jobs : Fin n → Job (Fin K) W} (hval : ∀ j, (jobs j).Valid) :
    let res := (gpiWJSM (countingSortSorter K) jobs).ret
    IsOptimalWeight jobs res.1 ∧
    res.2.Nodup ∧
    IsCompatibleSchedule jobs res.2.toFinset ∧
    scheduleWeight jobs res.2.toFinset = res.1 ∧
    (gpiWJSM (countingSortSorter K) jobs).time ≤ 15 * n + 6 * K + 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := gpiWJSM_spec (countingSortSorter K) hval
  have ht := gpiWJSM_time_le (countingSortSorter K) jobs
  change (gpiWJSM (countingSortSorter K) jobs).time ≤ 2 * (3 * n + 3 * K) + 9 * n + 2 at ht
  exact ⟨h1, h2, h3, h4, by omega⟩

/-- **End-to-End `O(d(n + b) + n)` GPI Weighted Job Scheduling with LSD Radix Sort**
(`main.tex`, Abstract, Sections 1, 2.2, 3, 4 Experiment 1, and 5): solves WJS on jobs with
`d`-digit base-`b` integer start/end times (`Fin (b ^ d)`) optimally in at most
`(6 * d + 9) * n + 6 * d * b + 2` ticks (strictly `O(n)` for fixed `d` and `b`). -/
theorem gpiWJS_radixSort_spec [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]
    {n b d : ℕ} (hb : 0 < b) {jobs : Fin n → Job (Fin (b ^ d)) W} (hval : ∀ j, (jobs j).Valid) :
    let res := (gpiWJSM (radixSortSorter b d hb) jobs).ret
    IsOptimalWeight jobs res.1 ∧
    res.2.Nodup ∧
    IsCompatibleSchedule jobs res.2.toFinset ∧
    scheduleWeight jobs res.2.toFinset = res.1 ∧
    (gpiWJSM (radixSortSorter b d hb) jobs).time ≤ (6 * d + 9) * n + 6 * d * b + 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := gpiWJSM_spec (radixSortSorter b d hb) hval
  have ht := gpiWJSM_time_le (radixSortSorter b d hb) jobs
  change (gpiWJSM (radixSortSorter b d hb) jobs).time ≤
    2 * (d * (3 * n + 3 * b)) + 9 * n + 2 at ht
  have hmul : 2 * (d * (3 * n + 3 * b)) + 9 * n + 2 = (6 * d + 9) * n + 6 * d * b + 2 := by
    have h1 : d * (3 * n + 3 * b) = d * (3 * n) + d * (3 * b) := Nat.mul_add _ _ _
    have h2 : 2 * (d * (3 * n)) = 6 * d * n := by
      calc 2 * (d * (3 * n)) = (2 * 3) * (d * n) := by ac_rfl
        _ = 6 * d * n := by ac_rfl
    have h3 : 2 * (d * (3 * b)) = 6 * d * b := by
      calc 2 * (d * (3 * b)) = (2 * 3) * (d * b) := by ac_rfl
        _ = 6 * d * b := by ac_rfl
    rw [h1, Nat.mul_add, h2, h3, Nat.add_mul]
    omega
  exact ⟨h1, h2, h3, h4, hmul ▸ ht⟩

/-- **End-to-End Comparison-Based GPI Weighted Job Scheduling (`O(n log n)`)**:
solves WJS over any `[LinearOrder τ]` optimally in `≤ 2 * (n * Nat.clog 2 n) + 8 * n + 1` ticks
with zero binary searches (`gpiWJSNoBSM`). -/
theorem gpiWJS_mergeSort_noBS_spec {τ : Type u} [LinearOrder τ] [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] {n : ℕ} {jobs : Fin n → Job τ W} (hval : ∀ j, (jobs j).Valid) :
    let res := (gpiWJSNoBSM (mergeSortSorter τ) jobs).ret
    IsOptimalWeight jobs res.1 ∧
    res.2.Nodup ∧
    IsCompatibleSchedule jobs res.2.toFinset ∧
    scheduleWeight jobs res.2.toFinset = res.1 ∧
    (gpiWJSNoBSM (mergeSortSorter τ) jobs).time ≤ 2 * (n * Nat.clog 2 n) + 8 * n + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := gpiWJSNoBSM_spec (mergeSortSorter τ) hval
  exact ⟨h1, h2, h3, h4, gpiWJSNoBSM_time_le (mergeSortSorter τ) jobs⟩

/-- **Compatibility Bridge to `CslibFrontier` `IntervalScheduling`**:
for `n` positive-duration natural-number intervals `[a i, f i)` with values `v i`, our
`IsCompatibleSchedule` and `IsOptimalWeight` specifications coincide identically with the
compatibility graph `IntervalScheduling.compat a f` and the `IsGreatest` objective certified by
`IntervalScheduling.isGreatest_of_checkRed_certify`. -/
theorem isOptimalWeight_iff_intervalScheduling {n : ℕ} (a f v : Fin n → ℕ)
    (hvalid : ∀ i : Fin n, a i < f i) (opt : ℕ) :
    IsOptimalWeight (fun i ↦ ({ startTime := a i, endTime := f i, weight := v i } : Job ℕ ℕ)) opt ↔
      IsGreatest
        ((fun S : Finset (Fin n) ↦ ∑ i ∈ S, v i) ''
          {S : Finset (Fin n) |
            (S : Set (Fin n)).Pairwise fun i j ↦ min (f i) (f j) ≤ max (a i) (a j)})
        opt := by
  let jobs : Fin n → Job ℕ ℕ := fun i ↦ ⟨a i, f i, v i⟩
  have hval : ∀ i : Fin n, (jobs i).Valid := fun i ↦ (Job.valid_iff (jobs i)).mpr (hvalid i)
  rw [isOptimalWeight_iff]
  have hsched : ∀ S : Finset (Fin n),
      IsCompatibleSchedule jobs S ↔
        (S : Set (Fin n)).Pairwise fun i j ↦ min (f i) (f j) ≤ max (a i) (a j) := by
    intro S
    rw [isCompatibleSchedule_iff]
    constructor
    · intro h i hi j hj hij
      exact (Job.compatible_iff_min_end_le_max_start (hval i) (hval j)).mp (h hi hj hij)
    · intro h i hi j hj hij
      exact (Job.compatible_iff_min_end_le_max_start (hval i) (hval j)).mpr (h hi hj hij)
  have hset :
      (scheduleWeight jobs '' {S : Finset (Fin n) | IsCompatibleSchedule jobs S}) =
      ((fun S : Finset (Fin n) ↦ ∑ i ∈ S, v i) ''
        {S : Finset (Fin n) |
          (S : Set (Fin n)).Pairwise fun i j ↦ min (f i) (f j) ≤ max (a i) (a j)}) := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, scheduleWeight_eq_sum, hsched]
    rfl
  rw [hset]

/-- Direct adjacency equivalence with `Cslib.Logic.PL.VeriPB.IntervalScheduling.compat`. -/
theorem compat_adj_iff_job_compatible {n : ℕ} (a f v : Fin n → ℕ)
    (hvalid : ∀ i : Fin n, a i < f i) (i j : Fin n) :
    (Cslib.Logic.PL.VeriPB.IntervalScheduling.compat a f).Adj i j ↔
      i ≠ j ∧
        ({ startTime := a i, endTime := f i, weight := v i } : Job ℕ ℕ).Compatible
          ⟨a j, f j, v j⟩ := by
  have hi : ({ startTime := a i, endTime := f i, weight := v i } : Job ℕ ℕ).Valid :=
    (Job.valid_iff _).mpr (hvalid i)
  have hj : ({ startTime := a j, endTime := f j, weight := v j } : Job ℕ ℕ).Valid :=
    (Job.valid_iff _).mpr (hvalid j)
  simp only [Cslib.Logic.PL.VeriPB.IntervalScheduling.compat,
    Job.compatible_iff_min_end_le_max_start hi hj]

end EndToEndCorollaries

end Papers.arxiv_2506_22922
