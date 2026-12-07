module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Kosolobov, "Efficiency of ANS Entropy Encoders", arXiv:2201.02514 (v4),
https://arxiv.org/abs/2201.02514. Original paper copyright (c) 2022 Dmitry Kosolobov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2201_02514.TabledANS

/-!
# Duda's Initialization Methods for Tabled ANS (Section 3.3)

This module formalizes Section 3.3 ("Shuffling Methods", `\label{sec:shuffling-methods}`,
Algorithm 1 `\label{alg:init}`, and Duda's original precise initialization) of Dmitry Kosolobov's
paper *"Efficiency of ANS Entropy Encoders"* (`arXiv:2201.02514v4`).

Given an alphabet `[0..σ)` represented by `Fin σ`, precision `r : ℕ` with block size `n = 2^r`,
and symbol frequencies `f : Fin σ → ℕ` summing to `2^r`, we formalize:
* the priority-queue key `pqKey offset r fa count = (count + offset) · (2^r / f_a)` and the
  arbitrary-tie-breaking priority-queue execution predicate `IsDudaPQRange`, proving via the
  paper's priority-queue invariant (`pqKey_lt_two_pow_of_lt` and `two_pow_le_pqKey_of_le`) that
  every valid PQ execution produces a valid range table (`IsDudaPQRange.isValidRangeTable`) and
  satisfies the priority-queue inequality (`IsDudaPQRange.priority_inequality`);
* the simplified Duda initialization predicate `IsSimpleDudaRange` (Equation `(9)`,
  `\label{eq:kb-inequality}`) and Duda's original precise initialization predicate
  `IsPreciseDudaRange`, together with their derivations from `IsDudaPQRange 0` and
  `IsDudaPQRange (1 / 2)` respectively;
* the canonical greedy priority-queue range constructor `dudaGreedyRange` (specializing to
  `simpleDudaRange` at `offset = 0` and `preciseDudaRange` at `offset = 1 / 2`), proving
  `IsDudaPQRange`, `IsSimpleDudaRange`, and `IsPreciseDudaRange`;
* the direct `d_a`-cursor loop formalization of Algorithm 1 (`alg1InitStep`, `alg1InitLoop`,
  `alg1Range`, `alg1Shuffle`), proving that its `range` and `shuffle` outputs coincide on
  `[0..2^r)` with `dudaGreedyRange` and `shuffleFromRange`.

## Main declarations

* `Papers.arxiv_2201_02514.pqKey`,
  `Papers.arxiv_2201_02514.pqKey_lt_two_pow_of_lt`,
  `Papers.arxiv_2201_02514.two_pow_le_pqKey_of_le`,
  `Papers.arxiv_2201_02514.two_pow_le_pqKey_of_eq`
* `Papers.arxiv_2201_02514.IsDudaPQRange`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.isValidRangeTable`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.priority_inequality`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.isSimpleDudaRange`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.isPreciseDudaRange`
* `Papers.arxiv_2201_02514.IsSimpleDudaRange`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.kb_inequality_nthOccurrence`,
  `Papers.arxiv_2201_02514.IsSimpleDudaRange.rangeCountBefore_nthOccurrence_le`
* `Papers.arxiv_2201_02514.IsPreciseDudaRange`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.kb_inequality_nthOccurrence`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange.rangeCountBefore_nthOccurrence_le`
* `Papers.arxiv_2201_02514.dudaKey`, `Papers.arxiv_2201_02514.pickMinKey`,
  `Papers.arxiv_2201_02514.dudaNextSymbol`, `Papers.arxiv_2201_02514.dudaGreedyPrefix`,
  `Papers.arxiv_2201_02514.dudaGreedyRange`,
  `Papers.arxiv_2201_02514.isDudaPQRange_dudaGreedyRange`,
  `Papers.arxiv_2201_02514.simpleDudaRange`,
  `Papers.arxiv_2201_02514.preciseDudaRange`,
  `Papers.arxiv_2201_02514.isSimpleDudaRange_simpleDudaRange`,
  `Papers.arxiv_2201_02514.isPreciseDudaRange_preciseDudaRange`
* `Papers.arxiv_2201_02514.alg1InitStart`, `Papers.arxiv_2201_02514.alg1InitStep`,
  `Papers.arxiv_2201_02514.alg1InitLoop`, `Papers.arxiv_2201_02514.alg1Range`,
  `Papers.arxiv_2201_02514.alg1Shuffle`,
  `Papers.arxiv_2201_02514.alg1Range_eq_dudaGreedyRange`,
  `Papers.arxiv_2201_02514.alg1Shuffle_eq_shuffleFromRange`

## Source correspondence

* Section 3.3 (`\label{sec:shuffling-methods}`), priority queue invariant and arbitrary
  tie-breaking:
  `Papers.arxiv_2201_02514.pqKey`,
  `Papers.arxiv_2201_02514.pqKey_lt_two_pow_of_lt`,
  `Papers.arxiv_2201_02514.two_pow_le_pqKey_of_le`,
  `Papers.arxiv_2201_02514.IsDudaPQRange`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.isValidRangeTable`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.priority_inequality`
* Section 3.3 and Section 4.1, Equation `(9)` (`\label{eq:kb-inequality}`) and Duda's precise
  initialization condition:
  `Papers.arxiv_2201_02514.IsSimpleDudaRange`,
  `Papers.arxiv_2201_02514.IsPreciseDudaRange`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.isSimpleDudaRange`,
  `Papers.arxiv_2201_02514.IsDudaPQRange.isPreciseDudaRange`
* Section 3.3, Algorithm 1 (`\label{alg:init}`) and Duda's original precise initialization:
  `Papers.arxiv_2201_02514.dudaGreedyRange`,
  `Papers.arxiv_2201_02514.simpleDudaRange`,
  `Papers.arxiv_2201_02514.preciseDudaRange`,
  `Papers.arxiv_2201_02514.isDudaPQRange_dudaGreedyRange`,
  `Papers.arxiv_2201_02514.isSimpleDudaRange_simpleDudaRange`,
  `Papers.arxiv_2201_02514.isPreciseDudaRange_preciseDudaRange`,
  `Papers.arxiv_2201_02514.alg1InitLoop`,
  `Papers.arxiv_2201_02514.alg1Range`,
  `Papers.arxiv_2201_02514.alg1Shuffle`,
  `Papers.arxiv_2201_02514.alg1Shuffle_eq_shuffleFromRange`
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2201_02514

/-! ### Section 3.3: Simple and Precise Duda Range Predicates -/

/-- A range array `rangeArr : ℕ → Fin σ` satisfies simplified Duda's initialization condition
(Algorithm 1, `\label{alg:init}`) if it is a valid range table for `r` and `f` and satisfies
Equation `(9)` (`\label{eq:kb-inequality}`): for every `k < 2^r` with `a = rangeArr k` and
`δ = rangeCountBefore rangeArr a k`, and every `b : Fin σ` with `0 < f b` and
`k_b = rangeCountBefore rangeArr b k`,
`(k_b - 1) · (2^r / f_b) ≤ δ · (2^r / f_a)`. -/
def IsSimpleDudaRange {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ) : Prop :=
  IsValidRangeTable r f rangeArr ∧
    ∀ k < 2 ^ r, ∀ b : Fin σ, 0 < f b →
      ((rangeCountBefore rangeArr b k : ℝ) - 1) * ((2 ^ r : ℝ) / (f b : ℝ)) ≤
        (rangeCountBefore rangeArr (rangeArr k) k : ℝ) *
          ((2 ^ r : ℝ) / (f (rangeArr k) : ℝ))

theorem isSimpleDudaRange_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ) :
    IsSimpleDudaRange r f rangeArr ↔
      IsValidRangeTable r f rangeArr ∧
        ∀ k < 2 ^ r, ∀ b : Fin σ, 0 < f b →
          ((rangeCountBefore rangeArr b k : ℝ) - 1) * ((2 ^ r : ℝ) / (f b : ℝ)) ≤
            (rangeCountBefore rangeArr (rangeArr k) k : ℝ) *
              ((2 ^ r : ℝ) / (f (rangeArr k) : ℝ)) :=
  Iff.rfl

/-- Equation `(9)` (`\label{eq:kb-inequality}`) at `k = nthOccurrence rangeArr a δ` for any
`δ < f a` and `0 < f b` (Section 4.1). -/
theorem IsSimpleDudaRange.kb_inequality_nthOccurrence {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsSimpleDudaRange r f rangeArr) {a b : Fin σ} {δ : ℕ}
    (hδ : δ < f a) (hfb : 0 < f b) :
    ((rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) - 1) *
        ((2 ^ r : ℝ) / (f b : ℝ)) ≤
      (δ : ℝ) * ((2 ^ r : ℝ) / (f a : ℝ)) := by
  have hk : nthOccurrence rangeArr a δ < 2 ^ r := h.1.nthOccurrence_lt_two_pow hδ
  have hstep := h.2 (nthOccurrence rangeArr a δ) hk b hfb
  rw [h.1.rangeArr_nthOccurrence hδ, h.1.rangeCountBefore_nthOccurrence hδ] at hstep
  exact hstep

/-- Rearranged form `k_b ≤ δ · (f_b / f_a) + 1` of Equation `(9)` (`\label{eq:kb-inequality}`),
valid for every symbol `b : Fin σ` (including `f b = 0`, where `k_b = 0`) at
`k = nthOccurrence rangeArr a δ` with `δ < f a` (Section 4.1). -/
theorem IsSimpleDudaRange.rangeCountBefore_nthOccurrence_le {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsSimpleDudaRange r f rangeArr) {a : Fin σ} {δ : ℕ}
    (hδ : δ < f a) (b : Fin σ) :
    (rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) ≤
      (δ : ℝ) * (f b : ℝ) / (f a : ℝ) + 1 := by
  have hk : nthOccurrence rangeArr a δ < 2 ^ r := h.1.nthOccurrence_lt_two_pow hδ
  rcases Nat.eq_zero_or_pos (f b) with hfb0 | hfb
  · have hcnt0 : rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) = 0 := by
      have hle := h.1.rangeCountBefore_le_freq b hk.le
      omega
    simp [hcnt0, hfb0]
  · have hstep := h.kb_inequality_nthOccurrence hδ hfb
    have hpow : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
    have hfb_r : (0 : ℝ) < (f b : ℝ) := Nat.cast_pos.mpr hfb
    have h1 :
        ((rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) - 1) / (f b : ℝ) ≤
          (δ : ℝ) / (f a : ℝ) := by
      have hmul :
          ((rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) - 1) / (f b : ℝ) *
            (2 ^ r : ℝ) ≤
            (δ : ℝ) / (f a : ℝ) * (2 ^ r : ℝ) := by
        calc
          ((rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) - 1) / (f b : ℝ) *
              (2 ^ r : ℝ) =
            ((rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) - 1) *
              ((2 ^ r : ℝ) / (f b : ℝ)) := by ring
          _ ≤ (δ : ℝ) * ((2 ^ r : ℝ) / (f a : ℝ)) := hstep
          _ = (δ : ℝ) / (f a : ℝ) * (2 ^ r : ℝ) := by ring
      exact le_of_mul_le_mul_right hmul hpow
    have h2 :
        (rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) - 1 ≤
          (δ : ℝ) / (f a : ℝ) * (f b : ℝ) :=
      (div_le_iff₀ hfb_r).mp h1
    linarith [show (δ : ℝ) / (f a : ℝ) * (f b : ℝ) = (δ : ℝ) * (f b : ℝ) / (f a : ℝ) by ring]

/-- A range array `rangeArr : ℕ → Fin σ` satisfies Duda's original precise initialization
condition (Section 3.3 and Section 4.1) if it is a valid range table for `r` and `f` and for
every `k < 2^r` with `a = rangeArr k` and `δ = rangeCountBefore rangeArr a k`, and every
`b : Fin σ` with `0 < f b` and `k_b = rangeCountBefore rangeArr b k`,
`(k_b - 1 / 2) · (2^r / f_b) ≤ (δ + 1 / 2) · (2^r / f_a)`. -/
def IsPreciseDudaRange {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ) : Prop :=
  IsValidRangeTable r f rangeArr ∧
    ∀ k < 2 ^ r, ∀ b : Fin σ, 0 < f b →
      ((rangeCountBefore rangeArr b k : ℝ) - 1 / 2) * ((2 ^ r : ℝ) / (f b : ℝ)) ≤
        ((rangeCountBefore rangeArr (rangeArr k) k : ℝ) + 1 / 2) *
          ((2 ^ r : ℝ) / (f (rangeArr k) : ℝ))

theorem isPreciseDudaRange_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ) :
    IsPreciseDudaRange r f rangeArr ↔
      IsValidRangeTable r f rangeArr ∧
        ∀ k < 2 ^ r, ∀ b : Fin σ, 0 < f b →
          ((rangeCountBefore rangeArr b k : ℝ) - 1 / 2) * ((2 ^ r : ℝ) / (f b : ℝ)) ≤
            ((rangeCountBefore rangeArr (rangeArr k) k : ℝ) + 1 / 2) *
              ((2 ^ r : ℝ) / (f (rangeArr k) : ℝ)) :=
  Iff.rfl

/-- Duda's original half-step priority inequality at `k = nthOccurrence rangeArr a δ` for any
`δ < f a` and `0 < f b` (Section 4.1). -/
theorem IsPreciseDudaRange.kb_inequality_nthOccurrence {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsPreciseDudaRange r f rangeArr) {a b : Fin σ} {δ : ℕ}
    (hδ : δ < f a) (hfb : 0 < f b) :
    ((rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) - 1 / 2) *
        ((2 ^ r : ℝ) / (f b : ℝ)) ≤
      ((δ : ℝ) + 1 / 2) * ((2 ^ r : ℝ) / (f a : ℝ)) := by
  have hk : nthOccurrence rangeArr a δ < 2 ^ r := h.1.nthOccurrence_lt_two_pow hδ
  have hstep := h.2 (nthOccurrence rangeArr a δ) hk b hfb
  rw [h.1.rangeArr_nthOccurrence hδ, h.1.rangeCountBefore_nthOccurrence hδ] at hstep
  exact hstep

/-- Rearranged form `k_b ≤ (δ + 1 / 2) · (f_b / f_a) + 1 / 2` of Duda's original priority
inequality, valid for every symbol `b : Fin σ` (including `f b = 0`, where `k_b = 0`) at
`k = nthOccurrence rangeArr a δ` with `δ < f a` (Section 4.1). -/
theorem IsPreciseDudaRange.rangeCountBefore_nthOccurrence_le {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsPreciseDudaRange r f rangeArr) {a : Fin σ} {δ : ℕ}
    (hδ : δ < f a) (b : Fin σ) :
    (rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) ≤
      ((δ : ℝ) + 1 / 2) * (f b : ℝ) / (f a : ℝ) + 1 / 2 := by
  have hk : nthOccurrence rangeArr a δ < 2 ^ r := h.1.nthOccurrence_lt_two_pow hδ
  rcases Nat.eq_zero_or_pos (f b) with hfb0 | hfb
  · have hcnt0 : rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) = 0 := by
      have hle := h.1.rangeCountBefore_le_freq b hk.le
      omega
    simp [hcnt0, hfb0]
  · have hstep := h.kb_inequality_nthOccurrence hδ hfb
    have hpow : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
    have hfb_r : (0 : ℝ) < (f b : ℝ) := Nat.cast_pos.mpr hfb
    have h1 :
        ((rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) - 1 / 2) / (f b : ℝ) ≤
          ((δ : ℝ) + 1 / 2) / (f a : ℝ) := by
      have hmul :
          ((rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) - 1 / 2) / (f b : ℝ) *
            (2 ^ r : ℝ) ≤
            ((δ : ℝ) + 1 / 2) / (f a : ℝ) * (2 ^ r : ℝ) := by
        calc
          ((rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) - 1 / 2) / (f b : ℝ) *
              (2 ^ r : ℝ) =
            ((rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) - 1 / 2) *
              ((2 ^ r : ℝ) / (f b : ℝ)) := by ring
          _ ≤ ((δ : ℝ) + 1 / 2) * ((2 ^ r : ℝ) / (f a : ℝ)) := hstep
          _ = ((δ : ℝ) + 1 / 2) / (f a : ℝ) * (2 ^ r : ℝ) := by ring
      exact le_of_mul_le_mul_right hmul hpow
    have h2 :
        (rangeCountBefore rangeArr b (nthOccurrence rangeArr a δ) : ℝ) - 1 / 2 ≤
          ((δ : ℝ) + 1 / 2) / (f a : ℝ) * (f b : ℝ) :=
      (div_le_iff₀ hfb_r).mp h1
    linarith [show ((δ : ℝ) + 1 / 2) / (f a : ℝ) * (f b : ℝ) =
      ((δ : ℝ) + 1 / 2) * (f b : ℝ) / (f a : ℝ) by ring]

/-! ### Section 3.3: Arbitrary-Tie-Breaking Priority Queue Specification and Invariant -/

/-- Priority-queue key `(count + offset) · (2^r / f_a)` associated with a symbol of frequency
`fa` after `count` placements into `range` (Section 3.3). -/
noncomputable def pqKey (offset : ℝ) (r fa count : ℕ) : ℝ :=
  ((count : ℝ) + offset) * ((2 ^ r : ℝ) / (fa : ℝ))

theorem pqKey_def (offset : ℝ) (r fa count : ℕ) :
    pqKey offset r fa count = ((count : ℝ) + offset) * ((2 ^ r : ℝ) / (fa : ℝ)) := by
  unfold pqKey; rfl

/-- PQ invariant lower bound (Section 3.3): whenever `offset < 1` and `count < fa`, the
priority-queue key of a symbol with `count` placements is strictly less than `n = 2^r`. -/
theorem pqKey_lt_two_pow_of_lt {offset : ℝ} (hoff1 : offset < 1) {r fa count : ℕ}
    (hcnt : count < fa) :
    pqKey offset r fa count < (2 ^ r : ℝ) := by
  have hfa_pos : (0 : ℝ) < (fa : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hcnt)
  have hpow_pos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have hcnt_le : (count : ℝ) + 1 ≤ (fa : ℝ) := by exact_mod_cast hcnt
  have hnum_lt : (count : ℝ) + offset < (fa : ℝ) := by linarith
  have hdiv_lt : ((count : ℝ) + offset) / (fa : ℝ) < 1 := (div_lt_one hfa_pos).mpr hnum_lt
  rw [pqKey_def]
  calc
    ((count : ℝ) + offset) * ((2 ^ r : ℝ) / (fa : ℝ)) =
        (((count : ℝ) + offset) / (fa : ℝ)) * (2 ^ r : ℝ) := by ring
    _ < 1 * (2 ^ r : ℝ) := mul_lt_mul_of_pos_right hdiv_lt hpow_pos
    _ = (2 ^ r : ℝ) := one_mul _

/-- PQ invariant upper bound (Section 3.3): whenever `0 ≤ offset`, `0 < fa`, and `fa ≤ count`,
the priority-queue key of a symbol with `count` placements is at least `n = 2^r`. -/
theorem two_pow_le_pqKey_of_le {offset : ℝ} (hoff0 : 0 ≤ offset) {r fa count : ℕ}
    (hfa : 0 < fa) (hcnt : fa ≤ count) :
    (2 ^ r : ℝ) ≤ pqKey offset r fa count := by
  have hfa_pos : (0 : ℝ) < (fa : ℝ) := Nat.cast_pos.mpr hfa
  have hpow_pos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have hfa_le : (fa : ℝ) ≤ (count : ℝ) + offset := by
    have : (fa : ℝ) ≤ (count : ℝ) := Nat.cast_le.mpr hcnt
    linarith
  have hdiv_ge : 1 ≤ ((count : ℝ) + offset) / (fa : ℝ) := (one_le_div hfa_pos).mpr hfa_le
  rw [pqKey_def]
  calc
    (2 ^ r : ℝ) = 1 * (2 ^ r : ℝ) := (one_mul _).symm
    _ ≤ (((count : ℝ) + offset) / (fa : ℝ)) * (2 ^ r : ℝ) :=
      mul_le_mul_of_nonneg_right hdiv_ge hpow_pos.le
    _ = ((count : ℝ) + offset) * ((2 ^ r : ℝ) / (fa : ℝ)) := by ring

/-- When a symbol has been placed `f_a` times (`count = fa`), its priority-queue key is at least
`2^r` (`n` for `offset = 0`, and `n + n / (2 f_a) ≥ n` for `offset = 1 / 2`, Section 3.3). -/
theorem two_pow_le_pqKey_of_eq {offset : ℝ} (hoff0 : 0 ≤ offset) {r fa : ℕ} (hfa : 0 < fa) :
    (2 ^ r : ℝ) ≤ pqKey offset r fa fa :=
  two_pow_le_pqKey_of_le hoff0 hfa le_rfl

/-- At `offset = 0`, after `fa` placements of `a` (`0 < fa`), the priority key equals `(2^r, a)`
exactly (Section 3.3). -/
theorem pqKey_zero_eq_two_pow {r fa : ℕ} (hfa : 0 < fa) :
    pqKey 0 r fa fa = (2 ^ r : ℝ) := by
  have hfa_ne : (fa : ℝ) ≠ 0 := (Nat.cast_pos.mpr hfa).ne'
  rw [pqKey_def, add_zero]
  field_simp [hfa_ne]

/-- Arbitrary-tie-breaking specification of Duda's priority-queue initialization with initial
offset `offset ∈ [0, 1)` (Section 3.3, Algorithm 1 has `offset = 0` and Duda's original precise
initialization has `offset = 1 / 2`): at every step `k < 2^r`, the queue selects a symbol
`a = rangeArr k` with `0 < f a` whose key `pqKey offset r (f a) k_a` is minimal among all active
symbols `b` with `0 < f b` (breaking ties arbitrarily). -/
def IsDudaPQRange {σ : ℕ} (offset : ℝ) (r : ℕ) (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ) : Prop :=
  0 ≤ offset ∧ offset < 1 ∧ ∑ a : Fin σ, f a = 2 ^ r ∧
    (∀ k < 2 ^ r, 0 < f (rangeArr k)) ∧
    ∀ k < 2 ^ r, ∀ b : Fin σ, 0 < f b →
      pqKey offset r (f (rangeArr k)) (rangeCountBefore rangeArr (rangeArr k) k) ≤
        pqKey offset r (f b) (rangeCountBefore rangeArr b k)

theorem isDudaPQRange_def {σ : ℕ} (offset : ℝ) (r : ℕ) (f : Fin σ → ℕ)
    (rangeArr : ℕ → Fin σ) :
    IsDudaPQRange offset r f rangeArr ↔
      0 ≤ offset ∧ offset < 1 ∧ ∑ a : Fin σ, f a = 2 ^ r ∧
        (∀ k < 2 ^ r, 0 < f (rangeArr k)) ∧
        ∀ k < 2 ^ r, ∀ b : Fin σ, 0 < f b →
          pqKey offset r (f (rangeArr k)) (rangeCountBefore rangeArr (rangeArr k) k) ≤
            pqKey offset r (f b) (rangeCountBefore rangeArr b k) :=
  Iff.rfl

/-- At every step `k < 2^r` of an arbitrary-tie-breaking PQ execution `IsDudaPQRange`, the
selected symbol `a = rangeArr k` has occurred strictly fewer than `f a` times so far
(Section 3.3). -/
theorem IsDudaPQRange.rangeCountBefore_lt_freq {σ : ℕ} {offset : ℝ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r f rangeArr) {k : ℕ} (hk : k < 2 ^ r) :
    rangeCountBefore rangeArr (rangeArr k) k < f (rangeArr k) := by
  rcases h with ⟨hoff0, hoff1, hf, hpos, hmin⟩
  have hex : ∃ b : Fin σ, rangeCountBefore rangeArr b k < f b := by
    by_contra hnot
    push Not at hnot
    have hsum : ∑ b : Fin σ, f b ≤ ∑ b : Fin σ, rangeCountBefore rangeArr b k :=
      Finset.sum_le_sum (fun b _ ↦ hnot b)
    rw [sum_rangeCountBefore_eq, hf] at hsum
    omega
  rcases hex with ⟨b, hkb⟩
  have hfb : 0 < f b := Nat.zero_lt_of_lt hkb
  have hfa : 0 < f (rangeArr k) := hpos k hk
  have hb_lt : pqKey offset r (f b) (rangeCountBefore rangeArr b k) < (2 ^ r : ℝ) :=
    pqKey_lt_two_pow_of_lt hoff1 hkb
  have ha_lt :
      pqKey offset r (f (rangeArr k)) (rangeCountBefore rangeArr (rangeArr k) k) <
        (2 ^ r : ℝ) :=
    lt_of_le_of_lt (hmin k hk b hfb) hb_lt
  by_contra hnot
  have hle : f (rangeArr k) ≤ rangeCountBefore rangeArr (rangeArr k) k := Nat.le_of_not_lt hnot
  have hge := two_pow_le_pqKey_of_le (r := r) hoff0 hfa hle
  linarith

/-- For every `k ≤ 2^r` in an arbitrary-tie-breaking PQ execution `IsDudaPQRange`, every symbol
`c` occurs at most `f c` times in `rangeArr[0..k-1]` (Section 3.3). -/
theorem IsDudaPQRange.rangeCountBefore_le_freq {σ : ℕ} {offset : ℝ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r f rangeArr) {k : ℕ} (hk : k ≤ 2 ^ r)
    (c : Fin σ) :
    rangeCountBefore rangeArr c k ≤ f c := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < 2 ^ r := Nat.lt_of_succ_le hk
    rw [rangeCountBefore_succ]
    split_ifs with hkc
    · subst hkc
      have hlt := h.rangeCountBefore_lt_freq hk_lt
      omega
    · exact ih hk_lt.le

/-- Correctness of Duda's priority-queue initialization under arbitrary tie-breaking (Section 3.3):
any range array satisfying `IsDudaPQRange offset r f rangeArr` is a valid range table
(`IsValidRangeTable r f rangeArr`). -/
theorem IsDudaPQRange.isValidRangeTable {σ : ℕ} {offset : ℝ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r f rangeArr) :
    IsValidRangeTable r f rangeArr := by
  have hle : ∀ a : Fin σ, rangeCountBefore rangeArr a (2 ^ r) ≤ f a :=
    fun a ↦ h.rangeCountBefore_le_freq le_rfl a
  have hsum :
      ∑ a : Fin σ, rangeCountBefore rangeArr a (2 ^ r) = ∑ a : Fin σ, f a := by
    rw [sum_rangeCountBefore_eq, h.2.2.1]
  have heq := (Finset.sum_eq_sum_iff_of_le (fun a _ ↦ hle a)).mp hsum
  rw [isValidRangeTable_def]
  intro a
  exact heq a (Finset.mem_univ a)

/-- Priority-queue inequality for any arbitrary-tie-breaking PQ execution `IsDudaPQRange`
(Section 3.3 and Section 4.1): for every `k < 2^r` and symbol `b` with `0 < f b`,
`(k_b - 1 + offset) · (2^r / f_b) ≤ (δ + offset) · (2^r / f_a)`. -/
theorem IsDudaPQRange.priority_inequality {σ : ℕ} {offset : ℝ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsDudaPQRange offset r f rangeArr) {k : ℕ} (hk : k < 2 ^ r)
    {b : Fin σ} (hfb : 0 < f b) :
    ((rangeCountBefore rangeArr b k : ℝ) - 1 + offset) * ((2 ^ r : ℝ) / (f b : ℝ)) ≤
      ((rangeCountBefore rangeArr (rangeArr k) k : ℝ) + offset) *
        ((2 ^ r : ℝ) / (f (rangeArr k) : ℝ)) := by
  rcases h with ⟨hoff0, hoff1, hf, hpos, hmin⟩
  set a := rangeArr k
  have hfa : 0 < f a := hpos k hk
  rcases Nat.eq_zero_or_pos (rangeCountBefore rangeArr b k) with hkb0 | hkb_pos
  · rw [hkb0, Nat.cast_zero]
    have h1 : (0 : ℝ) - 1 + offset ≤ 0 := by linarith
    have hleft : ((0 : ℝ) - 1 + offset) * ((2 ^ r : ℝ) / (f b : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1 (by positivity)
    have hright :
        0 ≤ ((rangeCountBefore rangeArr a k : ℝ) + offset) * ((2 ^ r : ℝ) / (f a : ℝ)) := by
      positivity
    exact hleft.trans hright
  · have hlt : rangeCountBefore rangeArr b k - 1 < rangeCountBefore rangeArr b k :=
      Nat.sub_lt hkb_pos Nat.one_pos
    rcases exists_lt_rangeArr_eq_and_rangeCountBefore_eq rangeArr b k hlt with
      ⟨j, hjk, hjb, hjcnt⟩
    have hstep := hmin j (lt_trans hjk hk) a hfa
    rw [hjb, hjcnt] at hstep
    rw [pqKey_def, pqKey_def] at hstep
    have hmono :
        ((rangeCountBefore rangeArr a j : ℝ) + offset) * ((2 ^ r : ℝ) / (f a : ℝ)) ≤
          ((rangeCountBefore rangeArr a k : ℝ) + offset) * ((2 ^ r : ℝ) / (f a : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hle : rangeCountBefore rangeArr a j ≤ rangeCountBefore rangeArr a k :=
        rangeCountBefore_mono hjk.le
      have hle_r : (rangeCountBefore rangeArr a j : ℝ) ≤ (rangeCountBefore rangeArr a k : ℝ) :=
        Nat.cast_le.mpr hle
      linarith
    have hcomb := hstep.trans hmono
    push_cast [Nat.cast_sub hkb_pos] at hcomb
    exact hcomb

/-- Every range table produced by simplified Duda PQ initialization with arbitrary tie-breaking
(`IsDudaPQRange 0`) satisfies `IsSimpleDudaRange` (Section 3.3 and Section 4.1). -/
theorem IsDudaPQRange.isSimpleDudaRange {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {rangeArr : ℕ → Fin σ}
    (h : IsDudaPQRange 0 r f rangeArr) :
    IsSimpleDudaRange r f rangeArr := by
  refine ⟨h.isValidRangeTable, fun k hk b hfb ↦ ?_⟩
  have hineq := h.priority_inequality hk hfb
  simpa only [add_zero] using hineq

/-- Every range table produced by Duda's original precise PQ initialization with arbitrary
tie-breaking (`IsDudaPQRange (1 / 2)`) satisfies `IsPreciseDudaRange` (Section 3.3 and 4.1). -/
theorem IsDudaPQRange.isPreciseDudaRange {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {rangeArr : ℕ → Fin σ}
    (h : IsDudaPQRange (1 / 2) r f rangeArr) :
    IsPreciseDudaRange r f rangeArr := by
  refine ⟨h.isValidRangeTable, fun k hk b hfb ↦ ?_⟩
  have hineq := h.priority_inequality hk hfb
  rwa [show ((rangeCountBefore rangeArr b k : ℝ) - 1 + 1 / 2) =
    ((rangeCountBefore rangeArr b k : ℝ) - 1 / 2) by ring] at hineq

/-! ### Section 3.3: Executable Greedy Priority-Queue Construction of Duda Range Tables -/

/-- Normalized rational priority-queue key `(c + offset) / f_a` for a symbol `a : Fin σ` with
current placement count `c = cnt a` (Algorithm 1 has `offset = 0`, and Duda's original precise
initialization has `offset = 1 / 2`). -/
@[expose] def dudaKey {σ : ℕ} (offset : ℚ) (f : Fin σ → ℕ) (cnt : Fin σ → ℕ) (a : Fin σ) : ℚ :=
  ((cnt a : ℚ) + offset) / (f a : ℚ)

theorem dudaKey_def {σ : ℕ} (offset : ℚ) (f : Fin σ → ℕ) (cnt : Fin σ → ℕ) (a : Fin σ) :
    dudaKey offset f cnt a = ((cnt a : ℚ) + offset) / (f a : ℚ) :=
  rfl

/-- Picks from a list `l : List α` an element minimizing `key : α → ℚ` relative to a current
candidate `best : α`, breaking ties in favor of earlier elements. -/
@[expose] def pickMinKey {α : Type*} (key : α → ℚ) : α → List α → α
  | best, [] => best
  | best, x :: xs =>
    if key x < key best then pickMinKey key x xs else pickMinKey key best xs

private theorem pickMinKey_eq_or_mem {α : Type*} (key : α → ℚ) (best : α) (l : List α) :
    pickMinKey key best l = best ∨ pickMinKey key best l ∈ l := by
  induction l generalizing best with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    unfold pickMinKey
    split_ifs with h
    · rcases ih x with heq | hmem
      · rw [heq]; exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem x hmem)
    · rcases ih best with heq | hmem
      · exact Or.inl heq
      · exact Or.inr (List.mem_cons_of_mem x hmem)

private theorem key_pickMinKey_le_best {α : Type*} (key : α → ℚ) (best : α) (l : List α) :
    key (pickMinKey key best l) ≤ key best := by
  induction l generalizing best with
  | nil => exact le_rfl
  | cons x xs ih =>
    unfold pickMinKey
    split_ifs with h
    · exact (ih x).trans h.le
    · exact ih best

private theorem key_pickMinKey_le_of_mem {α : Type*} (key : α → ℚ) (best : α) (l : List α)
    {y : α} (hy : y ∈ l) :
    key (pickMinKey key best l) ≤ key y := by
  induction l generalizing best with
  | nil => cases hy
  | cons x xs ih =>
    unfold pickMinKey
    rcases List.mem_cons.mp hy with rfl | hy'
    · split_ifs with h
      · exact key_pickMinKey_le_best key y xs
      · push Not at h
        exact (key_pickMinKey_le_best key best xs).trans h
    · split_ifs with h
      · exact ih x hy'
      · exact ih best hy'

private theorem pickMinKey_congr_scale {α : Type*} (k₁ k₂ : α → ℚ) (c : ℚ) (hc : 0 < c)
    (best : α) (l : List α) (hbest : k₁ best = c * k₂ best)
    (hl : ∀ x ∈ l, k₁ x = c * k₂ x) :
    pickMinKey k₁ best l = pickMinKey k₂ best l := by
  induction l generalizing best with
  | nil => rfl
  | cons x xs ih =>
    have hx : k₁ x = c * k₂ x := hl x List.mem_cons_self
    have hxs : ∀ y ∈ xs, k₁ y = c * k₂ y := fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
    unfold pickMinKey
    have hlt_iff : k₁ x < k₁ best ↔ k₂ x < k₂ best := by
      rw [hx, hbest]
      exact mul_lt_mul_iff_right₀ hc
    by_cases h1 : k₁ x < k₁ best
    · have h2 : k₂ x < k₂ best := hlt_iff.mp h1
      simp only [h1, h2, ite_true]
      exact ih x hx hxs
    · have h2 : ¬ k₂ x < k₂ best := fun h ↦ h1 (hlt_iff.mpr h)
      simp only [h1, h2, ite_false]
      exact ih best hbest hxs

/-- Selects a symbol `a : Fin σ` with `0 < f a` minimizing `dudaKey offset f cnt a`, breaking ties
by smallest symbol index (and defaulting to `0` if all frequencies are zero). -/
@[expose] def dudaNextSymbol {σ : ℕ} [NeZero σ] (offset : ℚ) (f : Fin σ → ℕ)
    (cnt : Fin σ → ℕ) : Fin σ :=
  match (List.finRange σ).filter (fun a ↦ 0 < f a) with
  | [] => 0
  | a₀ :: as => pickMinKey (dudaKey offset f cnt) a₀ as

/-- Whenever at least one symbol has positive frequency, `dudaNextSymbol` returns a symbol with
strictly positive frequency. -/
theorem freq_dudaNextSymbol_pos {σ : ℕ} [NeZero σ] (offset : ℚ) {f : Fin σ → ℕ}
    (cnt : Fin σ → ℕ) {b : Fin σ} (hfb : 0 < f b) :
    0 < f (dudaNextSymbol offset f cnt) := by
  have hb_mem : b ∈ (List.finRange σ).filter (fun a ↦ 0 < f a) := by
    simp [hfb]
  unfold dudaNextSymbol
  generalize hlist : (List.finRange σ).filter (fun a ↦ 0 < f a) = l at hb_mem ⊢
  cases l with
  | nil => cases hb_mem
  | cons a₀ as =>
    have hmem : pickMinKey (dudaKey offset f cnt) a₀ as ∈ a₀ :: as := by
      rcases pickMinKey_eq_or_mem (dudaKey offset f cnt) a₀ as with h1 | h2
      · rw [h1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem a₀ h2
    rw [← hlist, List.mem_filter] at hmem
    exact of_decide_eq_true hmem.2

/-- For every symbol `b : Fin σ` with `0 < f b`, `dudaNextSymbol` has priority key at most that of
`b`. -/
theorem dudaKey_dudaNextSymbol_le {σ : ℕ} [NeZero σ] (offset : ℚ) {f : Fin σ → ℕ}
    (cnt : Fin σ → ℕ) {b : Fin σ} (hfb : 0 < f b) :
    dudaKey offset f cnt (dudaNextSymbol offset f cnt) ≤ dudaKey offset f cnt b := by
  have hb_mem : b ∈ (List.finRange σ).filter (fun a ↦ 0 < f a) := by
    simp [hfb]
  unfold dudaNextSymbol
  generalize hlist : (List.finRange σ).filter (fun a ↦ 0 < f a) = l at hb_mem ⊢
  cases l with
  | nil => cases hb_mem
  | cons a₀ as =>
    rcases List.mem_cons.mp hb_mem with rfl | hb_as
    · exact key_pickMinKey_le_best (dudaKey offset f cnt) b as
    · exact key_pickMinKey_le_of_mem (dudaKey offset f cnt) a₀ as hb_as

/-- The prefix list `[range[0], ..., range[k-1]]` of length `k` constructed greedily by Duda's
priority-queue initialization with key offset `offset` (Section 3.3). -/
@[expose] def dudaGreedyPrefix {σ : ℕ} [NeZero σ] (offset : ℚ) (f : Fin σ → ℕ) :
    ℕ → List (Fin σ)
  | 0 => []
  | k + 1 =>
    let prev := dudaGreedyPrefix offset f k
    prev ++ [dudaNextSymbol offset f (fun a ↦ prev.count a)]

/-- The greedy range array `ℕ → Fin σ` constructed by Duda's priority-queue initialization with
key offset `offset` (Section 3.3). -/
@[expose] def dudaGreedyRange {σ : ℕ} [NeZero σ] (offset : ℚ) (f : Fin σ → ℕ) (k : ℕ) : Fin σ :=
  dudaNextSymbol offset f (fun a ↦ (dudaGreedyPrefix offset f k).count a)

theorem count_dudaGreedyPrefix_eq_rangeCountBefore {σ : ℕ} [NeZero σ] (offset : ℚ)
    (f : Fin σ → ℕ) (a : Fin σ) (k : ℕ) :
    (dudaGreedyPrefix offset f k).count a =
      rangeCountBefore (dudaGreedyRange offset f) a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [dudaGreedyPrefix, List.count_append, List.count_cons, List.count_nil, zero_add,
      beq_iff_eq, ih, rangeCountBefore_succ, dudaGreedyRange]
    rfl

/-- At each step `k`, `dudaGreedyRange offset f k` selects the symbol minimizing
`dudaKey offset f (fun a ↦ rangeCountBefore (dudaGreedyRange offset f) a k)` among symbols with
positive frequency. -/
theorem dudaGreedyRange_eq_dudaNextSymbol {σ : ℕ} [NeZero σ] (offset : ℚ) (f : Fin σ → ℕ)
    (k : ℕ) :
    dudaGreedyRange offset f k =
      dudaNextSymbol offset f (fun a ↦ rangeCountBefore (dudaGreedyRange offset f) a k) := by
  unfold dudaGreedyRange
  congr 1
  ext a
  exact count_dudaGreedyPrefix_eq_rangeCountBefore offset f a k

/-- If `∃ b, 0 < f b`, then every symbol placed by `dudaGreedyRange offset f` has positive
frequency. -/
theorem freq_dudaGreedyRange_pos {σ : ℕ} [NeZero σ] (offset : ℚ) {f : Fin σ → ℕ}
    {b : Fin σ} (hfb : 0 < f b) (k : ℕ) :
    0 < f (dudaGreedyRange offset f k) := by
  rw [dudaGreedyRange_eq_dudaNextSymbol]
  exact freq_dudaNextSymbol_pos offset _ hfb

/-- For any `k : ℕ` and `b : Fin σ` with `0 < f b`, the symbol `a = dudaGreedyRange offset f k`
chosen at step `k` has priority key at most that of `b` at step `k`. -/
theorem dudaKey_dudaGreedyRange_le {σ : ℕ} [NeZero σ] (offset : ℚ) {f : Fin σ → ℕ}
    (k : ℕ) {b : Fin σ} (hfb : 0 < f b) :
    dudaKey offset f (fun c ↦ rangeCountBefore (dudaGreedyRange offset f) c k)
        (dudaGreedyRange offset f k) ≤
      dudaKey offset f (fun c ↦ rangeCountBefore (dudaGreedyRange offset f) c k) b := by
  rw [dudaGreedyRange_eq_dudaNextSymbol]
  exact dudaKey_dudaNextSymbol_le offset _ hfb

/-- The greedy priority-queue constructor `dudaGreedyRange offset f` satisfies `IsDudaPQRange`
whenever `0 ≤ offset < 1` and `∑ a, f a = 2^r` (Section 3.3). -/
theorem isDudaPQRange_dudaGreedyRange {σ : ℕ} [NeZero σ] {offset : ℚ} (hoff0 : 0 ≤ offset)
    (hoff1 : offset < 1) {r : ℕ} {f : Fin σ → ℕ} (hf : ∑ a : Fin σ, f a = 2 ^ r) :
    IsDudaPQRange (offset : ℝ) r f (dudaGreedyRange offset f) := by
  have hpow : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have hex : ∃ b : Fin σ, 0 < f b := by
    by_contra hnot
    push Not at hnot
    have h0 : ∑ a : Fin σ, f a = 0 := Finset.sum_eq_zero (fun a _ ↦ Nat.eq_zero_of_le_zero (hnot a))
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    omega
  rcases hex with ⟨b₀, hfb₀⟩
  refine ⟨by exact_mod_cast hoff0, by exact_mod_cast hoff1, hf, ?_, ?_⟩
  · intro k _
    exact freq_dudaGreedyRange_pos offset hfb₀ k
  · intro k _ b hfb
    have hq := dudaKey_dudaGreedyRange_le offset k hfb
    have hr : (dudaKey offset f (fun c ↦ rangeCountBefore (dudaGreedyRange offset f) c k)
        (dudaGreedyRange offset f k) : ℝ) ≤
        (dudaKey offset f (fun c ↦ rangeCountBefore (dudaGreedyRange offset f) c k) b : ℝ) := by
      exact_mod_cast hq
    unfold dudaKey at hr
    push_cast at hr
    have hmul := mul_le_mul_of_nonneg_right hr hpow.le
    rw [pqKey_def, pqKey_def]
    calc
      ((rangeCountBefore (dudaGreedyRange offset f) (dudaGreedyRange offset f k) k : ℝ) +
            (offset : ℝ)) * ((2 ^ r : ℝ) / (f (dudaGreedyRange offset f k) : ℝ)) =
          ((rangeCountBefore (dudaGreedyRange offset f) (dudaGreedyRange offset f k) k : ℝ) +
            (offset : ℝ)) / (f (dudaGreedyRange offset f k) : ℝ) * (2 ^ r : ℝ) := by ring
      _ ≤ ((rangeCountBefore (dudaGreedyRange offset f) b k : ℝ) + (offset : ℝ)) /
            (f b : ℝ) * (2 ^ r : ℝ) := hmul
      _ = ((rangeCountBefore (dudaGreedyRange offset f) b k : ℝ) + (offset : ℝ)) *
            ((2 ^ r : ℝ) / (f b : ℝ)) := by ring

/-- Priority-queue inequality for `dudaGreedyRange offset f` (Section 3.3 and Section 4.1). -/
theorem dudaGreedyRange_priority_inequality {σ : ℕ} [NeZero σ] {offset : ℚ}
    (hoff0 : 0 ≤ offset) (hoff1 : offset < 1) {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ a : Fin σ, f a = 2 ^ r) {k : ℕ} (hk : k < 2 ^ r) {b : Fin σ} (hfb : 0 < f b) :
    ((rangeCountBefore (dudaGreedyRange offset f) b k : ℝ) - 1 + (offset : ℝ)) / (f b : ℝ) ≤
      ((rangeCountBefore (dudaGreedyRange offset f) (dudaGreedyRange offset f k) k : ℝ) +
        (offset : ℝ)) / (f (dudaGreedyRange offset f k) : ℝ) := by
  have hpq := isDudaPQRange_dudaGreedyRange hoff0 hoff1 hf
  have hpow : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have hineq := hpq.priority_inequality hk hfb
  have hmul :
      (((rangeCountBefore (dudaGreedyRange offset f) b k : ℝ) - 1 + (offset : ℝ)) /
          (f b : ℝ)) * (2 ^ r : ℝ) ≤
        (((rangeCountBefore (dudaGreedyRange offset f) (dudaGreedyRange offset f k) k : ℝ) +
          (offset : ℝ)) / (f (dudaGreedyRange offset f k) : ℝ)) * (2 ^ r : ℝ) := by
    calc
      (((rangeCountBefore (dudaGreedyRange offset f) b k : ℝ) - 1 + (offset : ℝ)) /
            (f b : ℝ)) * (2 ^ r : ℝ) =
          ((rangeCountBefore (dudaGreedyRange offset f) b k : ℝ) - 1 + (offset : ℝ)) *
            ((2 ^ r : ℝ) / (f b : ℝ)) := by ring
      _ ≤ ((rangeCountBefore (dudaGreedyRange offset f) (dudaGreedyRange offset f k) k : ℝ) +
            (offset : ℝ)) * ((2 ^ r : ℝ) / (f (dudaGreedyRange offset f k) : ℝ)) := hineq
      _ = (((rangeCountBefore (dudaGreedyRange offset f) (dudaGreedyRange offset f k) k : ℝ) +
            (offset : ℝ)) / (f (dudaGreedyRange offset f k) : ℝ)) * (2 ^ r : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hpow

/-- For `0 ≤ offset < 1`, at every step `k < ∑ b, f b`, the symbol `a = dudaGreedyRange offset f k`
satisfies `rangeCountBefore (dudaGreedyRange offset f) a k < f a` (Section 3.3). -/
theorem rangeCountBefore_dudaGreedyRange_lt_freq {σ : ℕ} [NeZero σ] {offset : ℚ}
    (hoff0 : 0 ≤ offset) (hoff1 : offset < 1) {f : Fin σ → ℕ} {k : ℕ}
    (hk : k < ∑ b : Fin σ, f b) :
    rangeCountBefore (dudaGreedyRange offset f) (dudaGreedyRange offset f k) k <
      f (dudaGreedyRange offset f k) := by
  set rangeArr := dudaGreedyRange offset f
  set a := rangeArr k
  have hex : ∃ b : Fin σ, rangeCountBefore rangeArr b k < f b := by
    by_contra hnot
    push Not at hnot
    have hsum : ∑ b : Fin σ, f b ≤ ∑ b : Fin σ, rangeCountBefore rangeArr b k :=
      Finset.sum_le_sum (fun b _ ↦ hnot b)
    rw [sum_rangeCountBefore_eq] at hsum
    omega
  rcases hex with ⟨b, hkb⟩
  have hfb : 0 < f b := Nat.zero_lt_of_lt hkb
  have hfa : 0 < f a := freq_dudaGreedyRange_pos offset hfb k
  have hkey_le := dudaKey_dudaGreedyRange_le offset k hfb
  unfold dudaKey at hkey_le
  have hb_lt_one : ((rangeCountBefore rangeArr b k : ℚ) + offset) / (f b : ℚ) < 1 := by
    rw [div_lt_one (Nat.cast_pos.mpr hfb)]
    have h1 : (rangeCountBefore rangeArr b k : ℚ) + 1 ≤ (f b : ℚ) := by exact_mod_cast hkb
    linarith
  have ha_lt_one : ((rangeCountBefore rangeArr a k : ℚ) + offset) / (f a : ℚ) < 1 :=
    lt_of_le_of_lt hkey_le hb_lt_one
  rw [div_lt_one (Nat.cast_pos.mpr hfa)] at ha_lt_one
  have ha_lt_q : (rangeCountBefore rangeArr a k : ℚ) < (f a : ℚ) := by linarith
  exact_mod_cast ha_lt_q

/-- For `0 ≤ offset < 1` and `k ≤ ∑ b, f b`, every symbol `c : Fin σ` has occurred at most `f c`
times in the first `k` steps of `dudaGreedyRange offset f` (Section 3.3). -/
theorem rangeCountBefore_dudaGreedyRange_le_freq {σ : ℕ} [NeZero σ] {offset : ℚ}
    (hoff0 : 0 ≤ offset) (hoff1 : offset < 1) {f : Fin σ → ℕ} {k : ℕ}
    (hk : k ≤ ∑ b : Fin σ, f b) (c : Fin σ) :
    rangeCountBefore (dudaGreedyRange offset f) c k ≤ f c := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < ∑ b : Fin σ, f b := Nat.lt_of_succ_le hk
    rw [rangeCountBefore_succ]
    split_ifs with hkc
    · subst hkc
      have hlt := rangeCountBefore_dudaGreedyRange_lt_freq hoff0 hoff1 hk_lt
      omega
    · exact ih hk_lt.le

/-- When `0 ≤ offset < 1` and `∑ a, f a = 2^r`, `dudaGreedyRange offset f` produces a valid range
table (`IsValidRangeTable r f (dudaGreedyRange offset f)`, Section 3.3). -/
theorem isValidRangeTable_dudaGreedyRange {σ : ℕ} [NeZero σ] {offset : ℚ}
    (hoff0 : 0 ≤ offset) (hoff1 : offset < 1) {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ a : Fin σ, f a = 2 ^ r) :
    IsValidRangeTable r f (dudaGreedyRange offset f) :=
  (isDudaPQRange_dudaGreedyRange hoff0 hoff1 hf).isValidRangeTable

/-- Simplified Duda's initialization algorithm (Algorithm 1, `\label{alg:init}`): constructs
`range : ℕ → Fin σ` by greedily choosing at each step `k` a symbol `a` with `0 < f a` minimizing
`k_a / f_a`. -/
@[expose] def simpleDudaRange {σ : ℕ} [NeZero σ] (f : Fin σ → ℕ) : ℕ → Fin σ :=
  dudaGreedyRange 0 f

theorem simpleDudaRange_def {σ : ℕ} [NeZero σ] (f : Fin σ → ℕ) :
    simpleDudaRange f = dudaGreedyRange 0 f :=
  rfl

/-- Duda's original precise initialization algorithm (Section 3.3): constructs
`range : ℕ → Fin σ` by greedily choosing at each step `k` a symbol `a` with `0 < f a` minimizing
`(k_a + 1 / 2) / f_a`. -/
@[expose] def preciseDudaRange {σ : ℕ} [NeZero σ] (f : Fin σ → ℕ) : ℕ → Fin σ :=
  dudaGreedyRange (1 / 2) f

theorem preciseDudaRange_def {σ : ℕ} [NeZero σ] (f : Fin σ → ℕ) :
    preciseDudaRange f = dudaGreedyRange (1 / 2) f :=
  rfl

/-- `simpleDudaRange f` satisfies `IsDudaPQRange 0 r f (simpleDudaRange f)`. -/
theorem isDudaPQRange_simpleDudaRange {σ : ℕ} [NeZero σ] {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ a : Fin σ, f a = 2 ^ r) :
    IsDudaPQRange 0 r f (simpleDudaRange f) := by
  rw [simpleDudaRange_def]
  have h := isDudaPQRange_dudaGreedyRange (offset := (0 : ℚ)) (by norm_num) (by norm_num) hf
  rw [show ((0 : ℚ) : ℝ) = 0 by norm_num] at h
  exact h

/-- `preciseDudaRange f` satisfies `IsDudaPQRange (1 / 2) r f (preciseDudaRange f)`. -/
theorem isDudaPQRange_preciseDudaRange {σ : ℕ} [NeZero σ] {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ a : Fin σ, f a = 2 ^ r) :
    IsDudaPQRange (1 / 2) r f (preciseDudaRange f) := by
  rw [preciseDudaRange_def]
  have h := isDudaPQRange_dudaGreedyRange (offset := (1 / 2 : ℚ)) (by norm_num) (by norm_num) hf
  rw [show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num] at h
  exact h

/-- Correctness of Algorithm 1 (`\label{alg:init}`): when `∑ a, f a = 2^r`, `simpleDudaRange f`
is a valid range table satisfying Equation `(9)` (`IsSimpleDudaRange r f (simpleDudaRange f)`). -/
theorem isSimpleDudaRange_simpleDudaRange {σ : ℕ} [NeZero σ] {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ a : Fin σ, f a = 2 ^ r) :
    IsSimpleDudaRange r f (simpleDudaRange f) :=
  (isDudaPQRange_simpleDudaRange hf).isSimpleDudaRange

/-- Correctness of Duda's original precise initialization (Section 3.3 and Section 4.1): when
`∑ a, f a = 2^r`, `preciseDudaRange f` is a valid range table satisfying Duda's half-step priority
inequality (`IsPreciseDudaRange r f (preciseDudaRange f)`). -/
theorem isPreciseDudaRange_preciseDudaRange {σ : ℕ} [NeZero σ] {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ a : Fin σ, f a = 2 ^ r) :
    IsPreciseDudaRange r f (preciseDudaRange f) :=
  (isDudaPQRange_preciseDudaRange hf).isPreciseDudaRange

/-! ### Section 3.3, Algorithm 1: Direct `d_a`-Cursor Loop Producing `(range, shuffle)` -/

/-- Selects a symbol `a` with `0 < f a` minimizing queue key `q a`, matching the `getmin()` step
of Algorithm 1 (`\label{alg:init}`). -/
@[expose] def alg1PickSymbol {σ : ℕ} [NeZero σ] (f : Fin σ → ℕ) (q : Fin σ → ℚ) : Fin σ :=
  match (List.finRange σ).filter (fun a ↦ 0 < f a) with
  | [] => 0
  | a₀ :: as => pickMinKey q a₀ as

/-- Initial state `(q, d, range, shuffle)` after the first loop of Algorithm 1 (`\label{alg:init}`):
`put(offset · (2^r / f_a), a)` and `d_a = c_a` for every `a ∈ [0..σ)`. -/
@[expose] def alg1InitStart {σ : ℕ} [NeZero σ] (offset : ℚ) (r : ℕ) (f : Fin σ → ℕ) :
    (Fin σ → ℚ) × (Fin σ → ℕ) × (ℕ → Fin σ) × (ℕ → ℕ) :=
  (fun a ↦ offset * ((2 ^ r : ℚ) / (f a : ℚ)),
   fun a ↦ cumFreq f a,
   fun _ ↦ 0,
   fun _ ↦ 0)

/-- One iteration `i` of the second loop of Algorithm 1 (`\label{alg:init}`):
`(q, a) = getmin()`, `range[i] = a`, `shuffle[d_a] = i`, `put(q + 2^r / f_a, a)`,
`d_a = d_a + 1`. -/
@[expose] def alg1InitStep {σ : ℕ} [NeZero σ] (r : ℕ) (f : Fin σ → ℕ)
    (st : (Fin σ → ℚ) × (Fin σ → ℕ) × (ℕ → Fin σ) × (ℕ → ℕ)) (i : ℕ) :
    (Fin σ → ℚ) × (Fin σ → ℕ) × (ℕ → Fin σ) × (ℕ → ℕ) :=
  let q := st.1
  let d := st.2.1
  let rangeArr := st.2.2.1
  let shuffleArr := st.2.2.2
  let a := alg1PickSymbol f q
  (Function.update q a (q a + (2 ^ r : ℚ) / (f a : ℚ)),
   Function.update d a (d a + 1),
   Function.update rangeArr i a,
   Function.update shuffleArr (d a) i)

/-- Executes the first `k` iterations `i = 0, ..., k - 1` of Algorithm 1 (`\label{alg:init}`). -/
@[expose] def alg1InitLoop {σ : ℕ} [NeZero σ] (offset : ℚ) (r : ℕ) (f : Fin σ → ℕ) :
    ℕ → (Fin σ → ℚ) × (Fin σ → ℕ) × (ℕ → Fin σ) × (ℕ → ℕ)
  | 0 => alg1InitStart offset r f
  | k + 1 => alg1InitStep r f (alg1InitLoop offset r f k) k

/-- The `range` array produced after all `2^r` iterations of Algorithm 1 (`\label{alg:init}`). -/
@[expose] def alg1Range {σ : ℕ} [NeZero σ] (offset : ℚ) (r : ℕ) (f : Fin σ → ℕ) : ℕ → Fin σ :=
  (alg1InitLoop offset r f (2 ^ r)).2.2.1

/-- The `shuffle` array produced directly via the cursor `d_a` after all `2^r` iterations of
Algorithm 1 (`\label{alg:init}`). -/
@[expose] def alg1Shuffle {σ : ℕ} [NeZero σ] (offset : ℚ) (r : ℕ) (f : Fin σ → ℕ) : ℕ → ℕ :=
  (alg1InitLoop offset r f (2 ^ r)).2.2.2

theorem alg1Range_def {σ : ℕ} [NeZero σ] (offset : ℚ) (r : ℕ) (f : Fin σ → ℕ) :
    alg1Range offset r f = (alg1InitLoop offset r f (2 ^ r)).2.2.1 :=
  rfl

theorem alg1Shuffle_def {σ : ℕ} [NeZero σ] (offset : ℚ) (r : ℕ) (f : Fin σ → ℕ) :
    alg1Shuffle offset r f = (alg1InitLoop offset r f (2 ^ r)).2.2.2 :=
  rfl

private theorem alg1PickSymbol_eq_dudaNextSymbol {σ : ℕ} [NeZero σ] (offset : ℚ) (r : ℕ)
    (f : Fin σ → ℕ) (cnt : Fin σ → ℕ) (q : Fin σ → ℚ)
    (hq : ∀ a : Fin σ, 0 < f a → q a = (2 ^ r : ℚ) * dudaKey offset f cnt a) :
    alg1PickSymbol f q = dudaNextSymbol offset f cnt := by
  unfold alg1PickSymbol dudaNextSymbol
  generalize hlist : (List.finRange σ).filter (fun a ↦ 0 < f a) = l
  cases l with
  | nil => rfl
  | cons a₀ as =>
    have ha₀_mem : a₀ ∈ (List.finRange σ).filter (fun a ↦ 0 < f a) := by
      rw [hlist]; exact List.mem_cons_self
    have has_mem : ∀ x ∈ as, x ∈ (List.finRange σ).filter (fun a ↦ 0 < f a) := by
      intro x hx; rw [hlist]; exact List.mem_cons_of_mem a₀ hx
    have hfa₀ : 0 < f a₀ := by
      rw [List.mem_filter] at ha₀_mem
      exact of_decide_eq_true ha₀_mem.2
    have hc : (0 : ℚ) < (2 ^ r : ℚ) := by positivity
    refine pickMinKey_congr_scale q (dudaKey offset f cnt) (2 ^ r : ℚ) hc a₀ as (hq a₀ hfa₀) ?_
    intro x hx
    have hfx : 0 < f x := by
      have hmx := has_mem x hx
      rw [List.mem_filter] at hmx
      exact of_decide_eq_true hmx.2
    exact hq x hfx

private theorem alg1InitLoop_invariant {σ : ℕ} [NeZero σ] {offset : ℚ} (hoff0 : 0 ≤ offset)
    (hoff1 : offset < 1) {r : ℕ} {f : Fin σ → ℕ} (hf : ∑ a : Fin σ, f a = 2 ^ r)
    {k : ℕ} (hk : k ≤ 2 ^ r) :
    let st := alg1InitLoop offset r f k
    let greedy := dudaGreedyRange offset f
    (∀ b : Fin σ, 0 < f b →
      st.1 b = ((rangeCountBefore greedy b k : ℚ) + offset) * ((2 ^ r : ℚ) / (f b : ℚ))) ∧
      (∀ b : Fin σ, st.2.1 b = cumFreq f b + rangeCountBefore greedy b k) ∧
      (∀ j < k, st.2.2.1 j = greedy j) ∧
      (∀ a : Fin σ, ∀ δ < rangeCountBefore greedy a k,
        st.2.2.2 (cumFreq f a + δ) = nthOccurrence greedy a δ) := by
  induction k with
  | zero =>
    dsimp only [alg1InitLoop, alg1InitStart]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b _
      simp [zero_add]
    · intro b
      simp
    · intro j hj
      omega
    · intro a δ hδ
      simp at hδ
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨hq_ih, hd_ih, hrng_ih, hshuf_ih⟩
    have hk_lt : k < 2 ^ r := Nat.lt_of_succ_le hk
    have hk_sum : k < ∑ b : Fin σ, f b := hf.symm ▸ hk_lt
    set greedy := dudaGreedyRange offset f
    set st := alg1InitLoop offset r f k
    have hpick : alg1PickSymbol f st.1 = greedy k := by
      dsimp only [greedy]
      rw [dudaGreedyRange_eq_dudaNextSymbol]
      refine alg1PickSymbol_eq_dudaNextSymbol offset r f _ st.1 (fun b hfb ↦ ?_)
      rw [hq_ih b hfb]
      unfold dudaKey
      ring
    have hex : ∃ b : Fin σ, 0 < f b := by
      by_contra hnot
      push Not at hnot
      have h0 : ∑ a : Fin σ, f a = 0 :=
        Finset.sum_eq_zero (fun a _ ↦ Nat.eq_zero_of_le_zero (hnot a))
      omega
    rcases hex with ⟨b₀, hb₀⟩
    have hfa : 0 < f (greedy k) := freq_dudaGreedyRange_pos offset hb₀ k
    have hcnt_lt : rangeCountBefore greedy (greedy k) k < f (greedy k) :=
      rangeCountBefore_dudaGreedyRange_lt_freq hoff0 hoff1 hk_sum
    dsimp only [alg1InitLoop, alg1InitStep]
    rw [hpick]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b hfb
      by_cases hba : b = greedy k
      · subst hba
        rw [Function.update_self, hq_ih _ hfb, rangeCountBefore_succ_of_eq rfl, Nat.cast_add,
          Nat.cast_one]
        ring
      · rw [Function.update_of_ne hba, hq_ih b hfb, rangeCountBefore_succ_of_ne (Ne.symm hba)]
    · intro b
      by_cases hba : b = greedy k
      · subst hba
        rw [Function.update_self, hd_ih, rangeCountBefore_succ_of_eq rfl]
        omega
      · rw [Function.update_of_ne hba, hd_ih b, rangeCountBefore_succ_of_ne (Ne.symm hba)]
    · intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjk | rfl
      · rw [Function.update_of_ne hjk.ne, hrng_ih j hjk]
      · rw [Function.update_self]
    · intro b δ hδ
      have hle_b : rangeCountBefore greedy b (k + 1) ≤ f b :=
        rangeCountBefore_dudaGreedyRange_le_freq hoff0 hoff1 hk_sum b
      by_cases hba : b = greedy k
      · subst hba
        rw [rangeCountBefore_succ_of_eq rfl] at hδ
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hδ) with hδ_lt | hδ_eq
        · have hne : cumFreq f (greedy k) + δ ≠ st.2.1 (greedy k) := by
            rw [hd_ih]
            omega
          rw [Function.update_of_ne hne]
          exact hshuf_ih (greedy k) δ hδ_lt
        · rw [hδ_eq, ← hd_ih (greedy k), Function.update_self]
          exact (nthOccurrence_rangeArr_rangeCountBefore greedy k).symm
      · rw [rangeCountBefore_succ_of_ne (Ne.symm hba)] at hδ
        have hdisj := disjoint_Ico_cumFreq f hba
        rw [Finset.disjoint_left] at hdisj
        have hδ_fb : δ < f b := lt_of_lt_of_le hδ (by
          rw [← rangeCountBefore_succ_of_ne (Ne.symm hba)]
          exact hle_b)
        have hne : cumFreq f b + δ ≠ st.2.1 (greedy k) := by
          rw [hd_ih]
          intro heq
          have hmem1 :
              cumFreq f b + δ ∈ Finset.Ico (cumFreq f b) (cumFreq f b + f b) :=
            Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hmem2 :
              cumFreq f b + δ ∈
                Finset.Ico (cumFreq f (greedy k)) (cumFreq f (greedy k) + f (greedy k)) := by
            rw [heq]
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          exact hdisj hmem1 hmem2
        rw [Function.update_of_ne hne]
        exact hshuf_ih b δ hδ

/-- On `[0..2^r)`, the `range` array output by Algorithm 1's direct loop coincides with
`dudaGreedyRange offset f` (Section 3.3, `\label{alg:init}`). -/
theorem alg1Range_eq_dudaGreedyRange {σ : ℕ} [NeZero σ] {offset : ℚ} (hoff0 : 0 ≤ offset)
    (hoff1 : offset < 1) {r : ℕ} {f : Fin σ → ℕ} (hf : ∑ a : Fin σ, f a = 2 ^ r)
    {i : ℕ} (hi : i < 2 ^ r) :
    alg1Range offset r f i = dudaGreedyRange offset f i :=
  (alg1InitLoop_invariant hoff0 hoff1 hf le_rfl).2.2.1 i hi

/-- On `[0..2^r)`, the `shuffle` array written directly via `d_a` in Algorithm 1's loop equals
`shuffleFromRange r f hf (dudaGreedyRange offset f)` (Section 3.3, `\label{alg:init}`). -/
theorem alg1Shuffle_eq_shuffleFromRange {σ : ℕ} [NeZero σ] {offset : ℚ} (hoff0 : 0 ≤ offset)
    (hoff1 : offset < 1) {r : ℕ} {f : Fin σ → ℕ} (hf : ∑ a : Fin σ, f a = 2 ^ r)
    {z : ℕ} (hz : z < 2 ^ r) :
    alg1Shuffle offset r f z = shuffleFromRange r f hf (dudaGreedyRange offset f) z := by
  have hinv := (alg1InitLoop_invariant hoff0 hoff1 hf le_rfl).2.2.2
  have hvalid := isValidRangeTable_dudaGreedyRange hoff0 hoff1 hf
  have hz' : z < ∑ b : Fin σ, f b := hf.symm ▸ hz
  set a := findSymbol f z hz'
  have hle : cumFreq f a ≤ z := cumFreq_findSymbol_le f z hz'
  have hlt : z < cumFreq f a + f a := lt_cumFreq_add_freq_findSymbol f z hz'
  have hδ : z - cumFreq f a < f a := by omega
  have hδ_cnt : z - cumFreq f a < rangeCountBefore (dudaGreedyRange offset f) a (2 ^ r) := by
    rw [isValidRangeTable_def] at hvalid
    rw [hvalid a]
    exact hδ
  have heq := hinv a (z - cumFreq f a) hδ_cnt
  rw [Nat.add_sub_of_le hle] at heq
  rw [alg1Shuffle_def, heq, ← shuffleFromRange_cumFreq_add hf (dudaGreedyRange offset f) hδ,
    Nat.add_sub_of_le hle]

/-- At `offset = 0`, Algorithm 1's `range` array coincides on `[0..2^r)` with
`simpleDudaRange f` (`\label{alg:init}`). -/
theorem alg1Range_zero_eq_simpleDudaRange {σ : ℕ} [NeZero σ] {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ a : Fin σ, f a = 2 ^ r) {i : ℕ} (hi : i < 2 ^ r) :
    alg1Range 0 r f i = simpleDudaRange f i :=
  alg1Range_eq_dudaGreedyRange (by norm_num) (by norm_num) hf hi

/-- At `offset = 0`, Algorithm 1's `shuffle` array coincides on `[0..2^r)` with
`shuffleFromRange r f hf (simpleDudaRange f)` (`\label{alg:init}`). -/
theorem alg1Shuffle_zero_eq_shuffleFromRange {σ : ℕ} [NeZero σ] {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ a : Fin σ, f a = 2 ^ r) {z : ℕ} (hz : z < 2 ^ r) :
    alg1Shuffle 0 r f z = shuffleFromRange r f hf (simpleDudaRange f) z :=
  alg1Shuffle_eq_shuffleFromRange (by norm_num) (by norm_num) hf hz

/-- At `offset = 1 / 2`, Algorithm 1's `range` array coincides on `[0..2^r)` with
`preciseDudaRange f` (Section 3.3). -/
theorem alg1Range_half_eq_preciseDudaRange {σ : ℕ} [NeZero σ] {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ a : Fin σ, f a = 2 ^ r) {i : ℕ} (hi : i < 2 ^ r) :
    alg1Range (1 / 2) r f i = preciseDudaRange f i :=
  alg1Range_eq_dudaGreedyRange (by norm_num) (by norm_num) hf hi

/-- At `offset = 1 / 2`, Algorithm 1's `shuffle` array coincides on `[0..2^r)` with
`shuffleFromRange r f hf (preciseDudaRange f)` (Section 3.3). -/
theorem alg1Shuffle_half_eq_shuffleFromRange {σ : ℕ} [NeZero σ] {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ a : Fin σ, f a = 2 ^ r) {z : ℕ} (hz : z < 2 ^ r) :
    alg1Shuffle (1 / 2) r f z = shuffleFromRange r f hf (preciseDudaRange f) z :=
  alg1Shuffle_eq_shuffleFromRange (by norm_num) (by norm_num) hf hz

end Papers.arxiv_2201_02514
