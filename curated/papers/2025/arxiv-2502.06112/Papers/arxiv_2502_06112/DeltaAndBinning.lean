module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Loncaric, Niels Jeppesen, Ben
   Zinberg, "Pcodec: Better Compression for Numerical Sequences", arXiv:2502.06112 (v1),
   https://arxiv.org/abs/2502.06112v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.BitVec
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pcodec Delta Encodings, Tight Exclusive Histograms, and Bin Optimization

Formalization of Pcodec's delta encoding schemes (`None`, `Consecutive`, and `Lookback`),
tight exclusive latent histograms with offset bit-width bounds, and dynamic-programming
bin optimization over contiguous histogram partitions.

## Main declarations

- `DeltaEncoding`, `consecutiveStep`, `consecutiveUnstep`, `consecutiveUnstep_step`,
  `consecutiveStep_unstep`, `consecutiveDeltaEncode`, `consecutiveDeltaDecode`,
  `consecutiveDeltaDecode_encode`, `consecutiveBitVecEncode`, `consecutiveBitVecDecode`,
  `consecutiveBitVecDecode_encode`: order-`o` consecutive delta encoding over `ℤ` and `BitVec w`.
- `IsValidLookback`, `lookbackEncode`, `lookbackDecode`, `lookbackDecode_encode`,
  `lookbackEncode_decode`, `lookbackBitVecEncode`, `lookbackBitVecDecode`,
  `lookbackBitVecDecode_encode`, `lookbackBitVecEncode_decode`: lookback delta encoding over `ℤ`
  and `BitVec w`.
- `HistogramBin`, `TightExclusiveHistogram`, `TightExclusiveHistogram.binIndex`,
  `TightExclusiveHistogram.mem_binIndex`, `TightExclusiveHistogram.binIndex_unique`,
  `TightExclusiveHistogram.sum_count_eq`, `TightExclusiveHistogram.offset`,
  `TightExclusiveHistogram.eq_lower_add_offset`,
  `TightExclusiveHistogram.offset_lt_two_pow_clog`: tight exclusive histograms and offset bounds.
- `offsetBits`, `mergedBinCost`, `mergeRangeBin`, `IsContiguousPartition`, `partitionCost`,
  `dpMinCost`, `dpMinCost_eq_inf_partitionCost`: contiguous bin merging and optimal partitioning
  recurrence.

## Source correspondence

Formalizes Sections 2.2, 2.3, and 2.3.1 of Martin Loncaric, Niels Jeppesen, and Ben Zinberg,
*Pcodec: Better Compression for Numerical Sequences* (`arXiv:2502.06112v1`), under standard
Lean axioms.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2502_06112

@[expose] public section

/-! ### Section 2.2: Delta Encodings -/

/-- Delta encoding mode configured for a Pcodec chunk (Section 2.2). -/
inductive DeltaEncoding where
  | none : DeltaEncoding
  | consecutive (order : ℕ) : DeltaEncoding
  | lookback : DeltaEncoding
  deriving DecidableEq, Repr

/-- Standard Pcodec configuration predicate: `Consecutive` uses an order `1 ≤ o ≤ 7`. -/
def DeltaEncoding.IsStandardConfig : DeltaEncoding → Prop
  | .none => True
  | .consecutive o => 1 ≤ o ∧ o ≤ 7
  | .lookback => True

section ConsecutiveHelpers

private lemma genericUnstep_step {α : Type*} [AddCommGroup α] :
    ∀ {xs : List α} {head : α} {diffs : List α},
      (match xs with
        | [] => none
        | x :: rest => some (x, List.zipWith (fun a b ↦ b - a) (x :: rest) rest)) =
        some (head, diffs) →
      List.scanl (· + ·) head diffs = xs
  | [], _, _, h => by simp at h
  | x :: rest, head, diffs, h => by
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      induction rest generalizing x with
      | nil => simp
      | cons y ys ih =>
          simp only [List.zipWith_cons_cons, List.scanl_cons] at ih ⊢
          rw [add_sub_cancel, ih y]

private lemma genericStep_unstep {α : Type*} [AddCommGroup α] (head : α) (diffs : List α) :
    ∃ x rest, List.scanl (· + ·) head diffs = x :: rest ∧
      x = head ∧ List.zipWith (fun a b ↦ b - a) (x :: rest) rest = diffs := by
  induction diffs generalizing head with
  | nil => exact ⟨head, [], by simp, rfl, rfl⟩
  | cons d ds ih =>
      obtain ⟨y, ys, hscan, rfl, hzip⟩ := ih (head + d)
      refine ⟨head, (head + d) :: ys, ?_, rfl, ?_⟩
      · simp only [List.scanl_cons, hscan]
      · simp only [List.zipWith_cons_cons, add_sub_cancel_left, hzip]

end ConsecutiveHelpers

/-- Single-step consecutive difference over `ℤ`: returns `none` on `[]`, and
`some (x, [y₁ - x, y₂ - y₁, ...])` on `x :: rest`. -/
def consecutiveStep : List ℤ → Option (ℤ × List ℤ)
  | [] => none
  | x :: rest => some (x, List.zipWith (fun a b ↦ b - a) (x :: rest) rest)

/-- Inverse of `consecutiveStep`: reconstructs a sequence from its initial value `head` and
consecutive differences `diffs` via prefix sums. -/
def consecutiveUnstep (head : ℤ) (diffs : List ℤ) : List ℤ :=
  List.scanl (· + ·) head diffs

@[simp]
theorem consecutiveStep_nil : consecutiveStep [] = none := rfl

@[simp]
theorem consecutiveStep_cons (x : ℤ) (rest : List ℤ) :
    consecutiveStep (x :: rest) =
      some (x, List.zipWith (fun a b ↦ b - a) (x :: rest) rest) := rfl

@[simp]
theorem consecutiveUnstep_def (head : ℤ) (diffs : List ℤ) :
    consecutiveUnstep head diffs = List.scanl (· + ·) head diffs := rfl

/-- Prefix sums invert a single consecutive difference step on `ℤ`. -/
theorem consecutiveUnstep_step {xs : List ℤ} {head : ℤ} {diffs : List ℤ}
    (h : consecutiveStep xs = some (head, diffs)) :
    consecutiveUnstep head diffs = xs := by
  cases xs with
  | nil => simp at h
  | cons x rest => exact genericUnstep_step (xs := x :: rest) h

/-- Taking consecutive differences of prefix sums recovers `(head, diffs)`. -/
theorem consecutiveStep_unstep (head : ℤ) (diffs : List ℤ) :
    consecutiveStep (consecutiveUnstep head diffs) = some (head, diffs) := by
  obtain ⟨x, rest, hscan, rfl, hzip⟩ := genericStep_unstep head diffs
  rw [consecutiveUnstep_def, hscan, consecutiveStep_cons, hzip]

/-- Iterated order-`o` consecutive delta encoding on `ℤ`, returning `(initStates, finalDeltas)`
for all `o : ℕ` (including Pcodec's standard range `1 ≤ o ≤ 7`). -/
def consecutiveDeltaEncode : ℕ → List ℤ → List ℤ × List ℤ
  | 0, xs => ([], xs)
  | o + 1, xs =>
      match consecutiveStep xs with
      | none => ([], [])
      | some (h, rest) =>
          let res := consecutiveDeltaEncode o rest
          (h :: res.1, res.2)

/-- Iterated order-`o` consecutive delta decoding on `ℤ`, reconstructing the sequence from
`init` states and `deltas`. -/
def consecutiveDeltaDecode : ℕ → List ℤ → List ℤ → List ℤ
  | 0, _, deltas => deltas
  | _ + 1, [], _ => []
  | o + 1, h :: hs, deltas => consecutiveUnstep h (consecutiveDeltaDecode o hs deltas)

@[simp]
theorem consecutiveDeltaEncode_zero (xs : List ℤ) :
    consecutiveDeltaEncode 0 xs = ([], xs) := rfl

@[simp]
theorem consecutiveDeltaDecode_zero (init deltas : List ℤ) :
    consecutiveDeltaDecode 0 init deltas = deltas := rfl

/-- Exact roundtrip for order-`o` consecutive delta encoding and decoding over `ℤ` for all
`o : ℕ` and all sequences `xs : List ℤ`. -/
theorem consecutiveDeltaDecode_encode :
    ∀ (o : ℕ) (xs : List ℤ),
      consecutiveDeltaDecode o (consecutiveDeltaEncode o xs).1 (consecutiveDeltaEncode o xs).2 =
        xs
  | 0, _ => rfl
  | o + 1, [] => rfl
  | o + 1, x :: rest => by
      simp only [consecutiveDeltaEncode, consecutiveStep_cons, consecutiveDeltaDecode]
      rw [consecutiveDeltaDecode_encode o (List.zipWith (fun a b ↦ b - a) (x :: rest) rest)]
      exact consecutiveUnstep_step rfl

/-- Encoding a decoded `(init, deltas)` pair recovers `(init, deltas)` whenever `init` has
length `o` (or `init.length < o` with empty `deltas`). -/
theorem consecutiveDeltaEncode_decode :
    ∀ (o : ℕ) (init deltas : List ℤ),
      (init.length = o ∨ (init.length < o ∧ deltas = [])) →
      consecutiveDeltaEncode o (consecutiveDeltaDecode o init deltas) = (init, deltas)
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, h => by simp at h
  | _ + 1, [], [], _ => rfl
  | _ + 1, [], _ :: _, h => by simp at h
  | o + 1, h :: hs, deltas, hlen => by
      have hlen' : hs.length = o ∨ (hs.length < o ∧ deltas = []) := by
        rcases hlen with hlen | ⟨hlen, rfl⟩
        · exact Or.inl (Nat.succ.inj hlen)
        · exact Or.inr ⟨Nat.lt_of_succ_lt_succ hlen, rfl⟩
      simp only [consecutiveDeltaDecode, consecutiveDeltaEncode]
      rw [consecutiveStep_unstep]
      dsimp only
      rw [consecutiveDeltaEncode_decode o hs deltas hlen']

/-- Single-step consecutive difference on `w`-bit modular words `BitVec w`. -/
def consecutiveBitVecStep {w : ℕ} : List (BitVec w) → Option (BitVec w × List (BitVec w))
  | [] => none
  | x :: rest => some (x, List.zipWith (fun a b ↦ b - a) (x :: rest) rest)

/-- Inverse of `consecutiveBitVecStep` on `BitVec w`. -/
def consecutiveBitVecUnstep {w : ℕ} (head : BitVec w) (diffs : List (BitVec w)) :
    List (BitVec w) :=
  List.scanl (· + ·) head diffs

@[simp]
theorem consecutiveBitVecStep_nil {w : ℕ} :
    consecutiveBitVecStep (w := w) [] = none := rfl

@[simp]
theorem consecutiveBitVecStep_cons {w : ℕ} (x : BitVec w) (rest : List (BitVec w)) :
    consecutiveBitVecStep (x :: rest) =
      some (x, List.zipWith (fun a b ↦ b - a) (x :: rest) rest) := rfl

@[simp]
theorem consecutiveBitVecUnstep_def {w : ℕ} (head : BitVec w) (diffs : List (BitVec w)) :
    consecutiveBitVecUnstep head diffs = List.scanl (· + ·) head diffs := rfl

/-- Prefix sums invert a single consecutive difference step on `BitVec w`. -/
theorem consecutiveBitVecUnstep_step {w : ℕ} {xs : List (BitVec w)}
    {head : BitVec w} {diffs : List (BitVec w)}
    (h : consecutiveBitVecStep xs = some (head, diffs)) :
    consecutiveBitVecUnstep head diffs = xs := by
  cases xs with
  | nil => simp at h
  | cons x rest => exact genericUnstep_step (xs := x :: rest) h

/-- Taking consecutive differences of prefix sums on `BitVec w` recovers `(head, diffs)`. -/
theorem consecutiveBitVecStep_unstep {w : ℕ} (head : BitVec w) (diffs : List (BitVec w)) :
    consecutiveBitVecStep (consecutiveBitVecUnstep head diffs) = some (head, diffs) := by
  obtain ⟨x, rest, hscan, rfl, hzip⟩ := genericStep_unstep head diffs
  dsimp only [consecutiveBitVecStep, consecutiveBitVecUnstep]
  rw [hscan]
  simp [hzip]

/-- Iterated order-`o` consecutive delta encoding using wrapping `BitVec w` arithmetic. -/
def consecutiveBitVecEncode {w : ℕ} : ℕ → List (BitVec w) → List (BitVec w) × List (BitVec w)
  | 0, xs => ([], xs)
  | o + 1, xs =>
      match consecutiveBitVecStep xs with
      | none => ([], [])
      | some (h, rest) =>
          let res := consecutiveBitVecEncode o rest
          (h :: res.1, res.2)

/-- Iterated order-`o` consecutive delta decoding using wrapping `BitVec w` arithmetic. -/
def consecutiveBitVecDecode {w : ℕ} :
    ℕ → List (BitVec w) → List (BitVec w) → List (BitVec w)
  | 0, _, deltas => deltas
  | _ + 1, [], _ => []
  | o + 1, h :: hs, deltas =>
      consecutiveBitVecUnstep h (consecutiveBitVecDecode o hs deltas)

@[simp]
theorem consecutiveBitVecEncode_zero {w : ℕ} (xs : List (BitVec w)) :
    consecutiveBitVecEncode 0 xs = ([], xs) := rfl

@[simp]
theorem consecutiveBitVecDecode_zero {w : ℕ} (init deltas : List (BitVec w)) :
    consecutiveBitVecDecode 0 init deltas = deltas := rfl

/-- Exact roundtrip for `BitVec w` consecutive delta encoding and decoding for all `o : ℕ`. -/
theorem consecutiveBitVecDecode_encode {w : ℕ} :
    ∀ (o : ℕ) (xs : List (BitVec w)),
      consecutiveBitVecDecode o
        (consecutiveBitVecEncode o xs).1 (consecutiveBitVecEncode o xs).2 = xs
  | 0, _ => rfl
  | o + 1, [] => rfl
  | o + 1, x :: rest => by
      simp only [consecutiveBitVecEncode, consecutiveBitVecStep, consecutiveBitVecDecode]
      rw [consecutiveBitVecDecode_encode o
        (List.zipWith (fun a b ↦ b - a) (x :: rest) rest)]
      exact consecutiveBitVecUnstep_step rfl

/-- Encoding a decoded `(init, deltas)` pair on `BitVec w` recovers `(init, deltas)`. -/
theorem consecutiveBitVecEncode_decode {w : ℕ} :
    ∀ (o : ℕ) (init deltas : List (BitVec w)),
      (init.length = o ∨ (init.length < o ∧ deltas = [])) →
      consecutiveBitVecEncode o (consecutiveBitVecDecode o init deltas) = (init, deltas)
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, h => by simp at h
  | _ + 1, [], [], _ => rfl
  | _ + 1, [], _ :: _, h => by simp at h
  | o + 1, h :: hs, deltas, hlen => by
      have hlen' : hs.length = o ∨ (hs.length < o ∧ deltas = []) := by
        rcases hlen with hlen | ⟨hlen, rfl⟩
        · exact Or.inl (Nat.succ.inj hlen)
        · exact Or.inr ⟨Nat.lt_of_succ_lt_succ hlen, rfl⟩
      simp only [consecutiveBitVecDecode, consecutiveBitVecEncode]
      rw [consecutiveBitVecStep_unstep]
      dsimp only
      rw [consecutiveBitVecEncode_decode o hs deltas hlen']

/-! ### Section 2.2: Lookback Delta Encoding -/

/-- Validity predicate for lookback offsets `l : Fin n → ℕ`: every positive index `i > 0`
must look back by `1 ≤ l i ≤ i`. -/
def IsValidLookback {n : ℕ} (l : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, 0 < i.1 → 1 ≤ l i ∧ l i ≤ i.1

private lemma genericLookbackDecode_encode {α : Type*} [AddCommGroup α] {n : ℕ}
    (xs : Fin n → α) (l : Fin n → ℕ) (hl : IsValidLookback l) (dec : Fin n → α)
    (h0 : ∀ hk : 0 < n,
      dec ⟨0, hk⟩ = if (0 : ℕ) = 0 then xs ⟨0, hk⟩
        else xs ⟨0, hk⟩ - xs ⟨0 - l ⟨0, hk⟩, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩)
    (hsucc : ∀ i : Fin n, 0 < i.1 →
      dec i = (if i.1 = 0 then xs i
        else xs i - xs ⟨i.1 - l i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) +
        dec ⟨i.1 - l i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) :
    dec = xs := by
  funext ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa using h0 hk
      · have hpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hvalid := hl ⟨k, hk⟩ hpos
        rw [hsucc ⟨k, hk⟩ hpos]
        have hlt : k - l ⟨k, hk⟩ < k := by omega
        have hk' : k - l ⟨k, hk⟩ < n := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk
        rw [ih (k - l ⟨k, hk⟩) hlt hk']
        simp [hk0]

private lemma genericLookbackEncode_decode {α : Type*} [AddCommGroup α] {n : ℕ}
    (ys : Fin n → α) (l : Fin n → ℕ) (dec : Fin n → α)
    (h0 : ∀ hk : 0 < n, dec ⟨0, hk⟩ = ys ⟨0, hk⟩)
    (hsucc : ∀ i : Fin n, 0 < i.1 →
      dec i = ys i + dec ⟨i.1 - l i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) :
    (fun i ↦ if i.1 = 0 then dec i
      else dec i - dec ⟨i.1 - l i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) = ys := by
  funext i
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · rcases i with ⟨k, hk⟩
    subst hi0
    simpa using h0 hk
  · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    simp only [hi0, ↓reduceIte]
    rw [hsucc i hpos, add_sub_cancel_right]

/-- Lookback delta encoding on `ℤ`: leaves index `0` unchanged and replaces `xs i` (`i > 0`)
with `xs i - xs (i - l i)`. -/
def lookbackEncode {n : ℕ} (xs : Fin n → ℤ) (l : Fin n → ℕ) : Fin n → ℤ :=
  fun i ↦
    if i.1 = 0 then xs i
    else xs i - xs ⟨i.1 - l i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩

@[simp]
theorem lookbackEncode_apply {n : ℕ} (xs : Fin n → ℤ) (l : Fin n → ℕ) (i : Fin n) :
    lookbackEncode xs l i =
      if i.1 = 0 then xs i
      else xs i - xs ⟨i.1 - l i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := rfl

/-- Lookback delta decoding on `ℤ` by strong recursion on the index `i.1`. -/
def lookbackDecode {n : ℕ} (ys : Fin n → ℤ) (l : Fin n → ℕ) : Fin n → ℤ
  | ⟨0, hk⟩ => ys ⟨0, hk⟩
  | ⟨k + 1, hk⟩ =>
      let j := min k (k + 1 - l ⟨k + 1, hk⟩)
      ys ⟨k + 1, hk⟩ + lookbackDecode ys l ⟨j, by omega⟩
termination_by i => i.1
decreasing_by exact Nat.lt_succ_of_le (Nat.min_le_left _ _)

theorem lookbackDecode_zero {n : ℕ} (ys : Fin n → ℤ) (l : Fin n → ℕ) (h0 : 0 < n) :
    lookbackDecode ys l ⟨0, h0⟩ = ys ⟨0, h0⟩ := by
  rw [lookbackDecode]

theorem lookbackDecode_succ_of_valid {n : ℕ} (ys : Fin n → ℤ) (l : Fin n → ℕ)
    (hl : IsValidLookback l) (i : Fin n) (hi : 0 < i.1) :
    lookbackDecode ys l i =
      ys i + lookbackDecode ys l ⟨i.1 - l i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by
  rcases i with ⟨_ | k, hk⟩
  · exact absurd hi (Nat.lt_irrefl 0)
  · have hvalid := hl ⟨k + 1, hk⟩ hi
    have hmin : min k (k + 1 - l ⟨k + 1, hk⟩) = k + 1 - l ⟨k + 1, hk⟩ :=
      Nat.min_eq_right (by omega)
    rw [lookbackDecode]
    congr 1
    exact congrArg (lookbackDecode ys l) (Fin.ext hmin)

/-- Lookback decoding inverts lookback encoding on `ℤ` for any valid lookback schedule. -/
theorem lookbackDecode_encode {n : ℕ} {xs : Fin n → ℤ} {l : Fin n → ℕ}
    (hl : IsValidLookback l) :
    lookbackDecode (lookbackEncode xs l) l = xs :=
  genericLookbackDecode_encode xs l hl (lookbackDecode (lookbackEncode xs l) l)
    (fun hk ↦ lookbackDecode_zero _ l hk)
    (fun i hi ↦ lookbackDecode_succ_of_valid _ l hl i hi)

/-- Lookback encoding inverts lookback decoding on `ℤ` for any valid lookback schedule. -/
theorem lookbackEncode_decode {n : ℕ} {ys : Fin n → ℤ} {l : Fin n → ℕ}
    (hl : IsValidLookback l) :
    lookbackEncode (lookbackDecode ys l) l = ys :=
  genericLookbackEncode_decode ys l (lookbackDecode ys l)
    (fun hk ↦ lookbackDecode_zero ys l hk)
    (fun i hi ↦ lookbackDecode_succ_of_valid ys l hl i hi)

/-- Lookback delta encoding on `w`-bit modular words `BitVec w`. -/
def lookbackBitVecEncode {w n : ℕ} (xs : Fin n → BitVec w) (l : Fin n → ℕ) :
    Fin n → BitVec w :=
  fun i ↦
    if i.1 = 0 then xs i
    else xs i - xs ⟨i.1 - l i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩

@[simp]
theorem lookbackBitVecEncode_apply {w n : ℕ} (xs : Fin n → BitVec w) (l : Fin n → ℕ)
    (i : Fin n) :
    lookbackBitVecEncode xs l i =
      if i.1 = 0 then xs i
      else xs i - xs ⟨i.1 - l i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := rfl

/-- Lookback delta decoding on `w`-bit modular words `BitVec w`. -/
def lookbackBitVecDecode {w n : ℕ} (ys : Fin n → BitVec w) (l : Fin n → ℕ) :
    Fin n → BitVec w
  | ⟨0, hk⟩ => ys ⟨0, hk⟩
  | ⟨k + 1, hk⟩ =>
      let j := min k (k + 1 - l ⟨k + 1, hk⟩)
      ys ⟨k + 1, hk⟩ + lookbackBitVecDecode ys l ⟨j, by omega⟩
termination_by i => i.1
decreasing_by exact Nat.lt_succ_of_le (Nat.min_le_left _ _)

private lemma lookbackBitVecDecode_zero {w n : ℕ} (ys : Fin n → BitVec w) (l : Fin n → ℕ)
    (h0 : 0 < n) :
    lookbackBitVecDecode ys l ⟨0, h0⟩ = ys ⟨0, h0⟩ := by
  rw [lookbackBitVecDecode]

private lemma lookbackBitVecDecode_succ_of_valid {w n : ℕ} (ys : Fin n → BitVec w)
    (l : Fin n → ℕ) (hl : IsValidLookback l) (i : Fin n) (hi : 0 < i.1) :
    lookbackBitVecDecode ys l i =
      ys i + lookbackBitVecDecode ys l
        ⟨i.1 - l i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by
  rcases i with ⟨_ | k, hk⟩
  · exact absurd hi (Nat.lt_irrefl 0)
  · have hvalid := hl ⟨k + 1, hk⟩ hi
    have hmin : min k (k + 1 - l ⟨k + 1, hk⟩) = k + 1 - l ⟨k + 1, hk⟩ :=
      Nat.min_eq_right (by omega)
    rw [lookbackBitVecDecode]
    congr 1
    exact congrArg (lookbackBitVecDecode ys l) (Fin.ext hmin)

/-- Lookback decoding inverts lookback encoding on `BitVec w` for any valid lookback schedule. -/
theorem lookbackBitVecDecode_encode {w n : ℕ} {xs : Fin n → BitVec w} {l : Fin n → ℕ}
    (hl : IsValidLookback l) :
    lookbackBitVecDecode (lookbackBitVecEncode xs l) l = xs :=
  genericLookbackDecode_encode xs l hl (lookbackBitVecDecode (lookbackBitVecEncode xs l) l)
    (fun hk ↦ lookbackBitVecDecode_zero _ l hk)
    (fun i hi ↦ lookbackBitVecDecode_succ_of_valid _ l hl i hi)

/-- Lookback encoding inverts lookback decoding on `BitVec w` for any valid lookback schedule. -/
theorem lookbackBitVecEncode_decode {w n : ℕ} {ys : Fin n → BitVec w} {l : Fin n → ℕ}
    (hl : IsValidLookback l) :
    lookbackBitVecEncode (lookbackBitVecDecode ys l) l = ys :=
  genericLookbackEncode_decode ys l (lookbackBitVecDecode ys l)
    (fun hk ↦ lookbackBitVecDecode_zero ys l hk)
    (fun i hi ↦ lookbackBitVecDecode_succ_of_valid ys l hl i hi)

/-! ### Section 2.3: Tight, Exclusive Histograms and Offset Bit Packing -/

/-- A histogram bin `[lower, upper]` together with the count of latents falling inside it
(Section 2.3). -/
@[ext] structure HistogramBin where
  /-- Inclusive lower bound of the bin. -/
  lower : ℕ
  /-- Inclusive upper bound of the bin. -/
  upper : ℕ
  /-- Number of latent values in `[lower, upper]`. -/
  count : ℕ
  /-- Every bin is nonempty (`lower ≤ upper`). -/
  lower_le_upper : lower ≤ upper
  deriving DecidableEq, Repr

/-- A tight, exclusive histogram over a latent sequence `y : Fin n → ℕ`: consecutive bins are
strictly separated (`upper i < lower (i + 1)`), every bin's endpoints are attained by values of
`y` (tightness), every bin stores its exact empirical count, and every latent is covered. -/
structure TightExclusiveHistogram {n : ℕ} (y : Fin n → ℕ) where
  /-- Number of bins in the histogram. -/
  numBins : ℕ
  /-- Ordered sequence of histogram bins. -/
  bins : Fin numBins → HistogramBin
  /-- Exclusivity: adjacent bins are strictly separated (`b_i < a_{i+1}`). -/
  exclusive : ∀ i (hi : i + 1 < numBins),
    (bins ⟨i, Nat.lt_of_succ_lt hi⟩).upper < (bins ⟨i + 1, hi⟩).lower
  /-- Lower tightness: every bin's lower bound occurs in `y`. -/
  tight_lower : ∀ i, ∃ j : Fin n, y j = (bins i).lower
  /-- Upper tightness: every bin's upper bound occurs in `y`. -/
  tight_upper : ∀ i, ∃ j : Fin n, y j = (bins i).upper
  /-- Empirical count consistency for each bin. -/
  count_eq : ∀ i, (bins i).count =
    (Finset.univ.filter fun j ↦ (bins i).lower ≤ y j ∧ y j ≤ (bins i).upper).card
  /-- Completeness: every latent `y j` lies in at least one bin. -/
  covered : ∀ j : Fin n, ∃ i, (bins i).lower ≤ y j ∧ y j ≤ (bins i).upper

namespace TightExclusiveHistogram

private lemma upper_lt_lower_add {n : ℕ} {y : Fin n → ℕ} (H : TightExclusiveHistogram y) :
    ∀ (d i : ℕ) (hid : i + d + 1 < H.numBins),
      (H.bins ⟨i, by omega⟩).upper < (H.bins ⟨i + d + 1, hid⟩).lower
  | 0, i, hid => H.exclusive i hid
  | d + 1, i, hid => by
      have hid' : i + d + 1 < H.numBins := by omega
      have h1 := upper_lt_lower_add H d i hid'
      have h2 := (H.bins ⟨i + d + 1, hid'⟩).lower_le_upper
      have h3 := H.exclusive (i + d + 1) hid
      exact lt_of_lt_of_le h1 (le_trans h2 h3.le)

/-- For strictly ordered bin indices `i₁ < i₂`, the upper bound of `i₁` is strictly less than
the lower bound of `i₂`. -/
theorem upper_lt_lower_of_lt {n : ℕ} {y : Fin n → ℕ} (H : TightExclusiveHistogram y)
    {i₁ i₂ : Fin H.numBins} (h : i₁ < i₂) :
    (H.bins i₁).upper < (H.bins i₂).lower := by
  obtain ⟨d, hd⟩ : ∃ d, i₂.1 = i₁.1 + d + 1 := ⟨i₂.1 - i₁.1 - 1, by omega⟩
  have hid : i₁.1 + d + 1 < H.numBins := hd ▸ i₂.2
  have hlt := upper_lt_lower_add H d i₁.1 hid
  have hi₂ : (⟨i₁.1 + d + 1, hid⟩ : Fin H.numBins) = i₂ := Fin.ext hd.symm
  simpa [hi₂] using hlt

/-- For ordered bin indices `i₁ ≤ i₂`, the lower bound of `i₁` is at most the upper bound
of `i₂`. -/
theorem lower_le_upper_of_le {n : ℕ} {y : Fin n → ℕ} (H : TightExclusiveHistogram y)
    {i₁ i₂ : Fin H.numBins} (h : i₁ ≤ i₂) :
    (H.bins i₁).lower ≤ (H.bins i₂).upper := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact (H.bins i₁).lower_le_upper
  · exact le_trans (H.bins i₁).lower_le_upper
      (le_trans (H.upper_lt_lower_of_lt hlt).le (H.bins i₂).lower_le_upper)

/-- Unique bin index containing the latent value `y j`. -/
noncomputable def binIndex {n : ℕ} {y : Fin n → ℕ} (H : TightExclusiveHistogram y)
    (j : Fin n) : Fin H.numBins :=
  Classical.choose (H.covered j)

/-- The latent value `y j` belongs to the bin `H.binIndex j`. -/
theorem mem_binIndex {n : ℕ} {y : Fin n → ℕ} (H : TightExclusiveHistogram y) (j : Fin n) :
    (H.bins (H.binIndex j)).lower ≤ y j ∧ y j ≤ (H.bins (H.binIndex j)).upper :=
  Classical.choose_spec (H.covered j)

/-- Uniqueness of the bin containing `y j`. -/
theorem binIndex_unique {n : ℕ} {y : Fin n → ℕ} (H : TightExclusiveHistogram y)
    (j : Fin n) (i : Fin H.numBins)
    (hi : (H.bins i).lower ≤ y j ∧ y j ≤ (H.bins i).upper) :
    H.binIndex j = i := by
  have hmem := H.mem_binIndex j
  rcases lt_trichotomy (H.binIndex j) i with hlt | rfl | hgt
  · have hsep := H.upper_lt_lower_of_lt hlt
    omega
  · rfl
  · have hsep := H.upper_lt_lower_of_lt hgt
    omega

/-- Total count across all bins in a tight exclusive histogram equals the sequence length `n`. -/
theorem sum_count_eq {n : ℕ} {y : Fin n → ℕ} (H : TightExclusiveHistogram y) :
    ∑ i : Fin H.numBins, (H.bins i).count = n := by
  have hfilter : ∀ i : Fin H.numBins,
      (Finset.univ.filter fun j : Fin n ↦
        (H.bins i).lower ≤ y j ∧ y j ≤ (H.bins i).upper) =
      Finset.univ.filter fun j : Fin n ↦ H.binIndex j = i := by
    intro i
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      exact H.binIndex_unique j i hj
    · rintro rfl
      exact H.mem_binIndex j
  simp_rw [H.count_eq, hfilter]
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin H.numBins)))
    (f := H.binIndex) (fun _ _ ↦ Finset.mem_univ _)
  simpa using hcard.symm

/-- Nonnegative offset `y j - a_i` of latent `y j` within its assigned bin `i = H.binIndex j`. -/
noncomputable def offset {n : ℕ} {y : Fin n → ℕ} (H : TightExclusiveHistogram y)
    (j : Fin n) : ℕ :=
  y j - (H.bins (H.binIndex j)).lower

/-- Reconstruction of latent `y j` from its bin's lower bound and offset. -/
theorem eq_lower_add_offset {n : ℕ} {y : Fin n → ℕ} (H : TightExclusiveHistogram y)
    (j : Fin n) :
    y j = (H.bins (H.binIndex j)).lower + H.offset j :=
  (Nat.add_sub_of_le (H.mem_binIndex j).1).symm

/-- Every offset fits strictly below `2 ^ ⌈log₂(b_i - a_i + 1)⌉`, so it is packable into
`⌈log₂(b_i - a_i + 1)⌉` bits. -/
theorem offset_lt_two_pow_clog {n : ℕ} {y : Fin n → ℕ} (H : TightExclusiveHistogram y)
    (j : Fin n) :
    H.offset j <
      2 ^ Nat.clog 2 ((H.bins (H.binIndex j)).upper - (H.bins (H.binIndex j)).lower + 1) := by
  have hmem := H.mem_binIndex j
  have hlt : H.offset j <
      (H.bins (H.binIndex j)).upper - (H.bins (H.binIndex j)).lower + 1 := by
    simp only [offset]
    omega
  have hclog : (H.bins (H.binIndex j)).upper - (H.bins (H.binIndex j)).lower + 1 ≤
      2 ^ Nat.clog 2 ((H.bins (H.binIndex j)).upper - (H.bins (H.binIndex j)).lower + 1) :=
    Nat.le_pow_clog (by norm_num) _
  exact lt_of_lt_of_le hlt hclog

end TightExclusiveHistogram

/-- Concrete 6-element latent sequence used to instantiate `TightExclusiveHistogram`. -/
def sampleLatents : Fin 6 → ℕ := ![10, 2, 20, 5, 11, 3]

/-- Concrete 3-bin tight exclusive histogram over `sampleLatents` with bins `[2, 5]`,
`[10, 11]`, and `[20, 20]`. -/
def sampleHistogram : TightExclusiveHistogram sampleLatents where
  numBins := 3
  bins := ![
    ⟨2, 5, 3, by decide⟩,
    ⟨10, 11, 2, by decide⟩,
    ⟨20, 20, 1, by decide⟩
  ]
  exclusive := by
    intro i hi
    rcases i with _ | _ | i
    · norm_num
    · norm_num
    · omega
  tight_lower := by decide
  tight_upper := by decide
  count_eq := by decide
  covered := by decide

/-! ### Section 2.3.1: Bin Optimization and Dynamic Programming -/

/-- Number of offset bits `β = ⌈log₂(b - a + 1)⌉` required per latent in `[a, b]`. -/
def offsetBits (a b : ℕ) : ℕ :=
  Nat.clog 2 (b - a + 1)

@[simp]
theorem offsetBits_def (a b : ℕ) : offsetBits a b = Nat.clog 2 (b - a + 1) := rfl

/-- Bit cost `M + count * (log₂(n / count) + offsetBits a b)` of an optimized bin `[a, b]`
with `count` latents out of `n` total latents and bin metadata overhead `M` (Section 2.3.1). -/
noncomputable def mergedBinCost (M : ℝ) (n : ℕ) (a b count : ℕ) : ℝ :=
  M + (count : ℝ) * (Real.logb 2 ((n : ℝ) / (count : ℝ)) + (offsetBits a b : ℝ))

/-- Merges contiguous unoptimized bins `i` through `j` (`i ≤ j`) into a single bin
`(a_i, b_j, ∑ l ∈ [i, j], n_l)`. -/
def mergeRangeBin {k : ℕ} (bins : Fin k → HistogramBin)
    (hmono : ∀ i j, i ≤ j → (bins i).lower ≤ (bins j).upper)
    (i j : Fin k) (hij : i ≤ j) : HistogramBin where
  lower := (bins i).lower
  upper := (bins j).upper
  count := ∑ l ∈ Finset.Icc i j, (bins l).count
  lower_le_upper := hmono i j hij

@[simp]
theorem mergeRangeBin_lower {k : ℕ} (bins : Fin k → HistogramBin)
    (hmono : ∀ i j, i ≤ j → (bins i).lower ≤ (bins j).upper)
    (i j : Fin k) (hij : i ≤ j) :
    (mergeRangeBin bins hmono i j hij).lower = (bins i).lower := rfl

@[simp]
theorem mergeRangeBin_upper {k : ℕ} (bins : Fin k → HistogramBin)
    (hmono : ∀ i j, i ≤ j → (bins i).lower ≤ (bins j).upper)
    (i j : Fin k) (hij : i ≤ j) :
    (mergeRangeBin bins hmono i j hij).upper = (bins j).upper := rfl

@[simp]
theorem mergeRangeBin_count {k : ℕ} (bins : Fin k → HistogramBin)
    (hmono : ∀ i j, i ≤ j → (bins i).lower ≤ (bins j).upper)
    (i j : Fin k) (hij : i ≤ j) :
    (mergeRangeBin bins hmono i j hij).count =
      ∑ l ∈ Finset.Icc i j, (bins l).count := rfl

/-- Range cost `cost i j` for merging unoptimized bins `i` through `j` (`0 ≤ i ≤ j < k`). -/
noncomputable def binMergeRangeCost {k : ℕ} (M : ℝ) (n : ℕ) (bins : Fin k → HistogramBin)
    (i j : ℕ) : ℝ :=
  if hi : i < k then
    if hj : j < k then
      mergedBinCost M n (bins ⟨i, hi⟩).lower (bins ⟨j, hj⟩).upper
        (∑ l ∈ Finset.Icc ⟨i, hi⟩ ⟨j, hj⟩, (bins l).count)
    else 0
  else 0

theorem binMergeRangeCost_eq_mergedBinCost {k : ℕ} (M : ℝ) (n : ℕ)
    (bins : Fin k → HistogramBin)
    (hmono : ∀ i j, i ≤ j → (bins i).lower ≤ (bins j).upper)
    {i j : ℕ} (hi : i < k) (hj : j < k) (hij : i ≤ j) :
    binMergeRangeCost M n bins i j =
      mergedBinCost M n
        (mergeRangeBin bins hmono ⟨i, hi⟩ ⟨j, hj⟩ hij).lower
        (mergeRangeBin bins hmono ⟨i, hi⟩ ⟨j, hj⟩ hij).upper
        (mergeRangeBin bins hmono ⟨i, hi⟩ ⟨j, hj⟩ hij).count := by
  simp [binMergeRangeCost, hi, hj]

/-- A valid contiguous partition of `{0, ..., m - 1}` represented as a strictly increasing
breakpoint list `0 = p_0 < p_1 < ... < p_r = m`. -/
def IsContiguousPartition (m : ℕ) (ps : List ℕ) : Prop :=
  ps.Pairwise (· < ·) ∧ ps.head? = some 0 ∧ ps.getLast? = some m

@[simp]
theorem isContiguousPartition_singleton_zero : IsContiguousPartition 0 [0] :=
  ⟨List.pairwise_singleton _ _, rfl, rfl⟩

/-- Total cost of a breakpoint list `ps`, summing `cost p_t (p_{t+1} - 1)` over adjacent
breakpoints `(p_t, p_{t+1})`. -/
def partitionCost (cost : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => cost a (b - 1) + partitionCost cost (b :: rest)

@[simp]
theorem partitionCost_nil (cost : ℕ → ℕ → ℝ) : partitionCost cost [] = 0 := rfl

@[simp]
theorem partitionCost_singleton (cost : ℕ → ℕ → ℝ) (a : ℕ) :
    partitionCost cost [a] = 0 := rfl

@[simp]
theorem partitionCost_cons_cons (cost : ℕ → ℕ → ℝ) (a b : ℕ) (rest : List ℕ) :
    partitionCost cost (a :: b :: rest) = cost a (b - 1) + partitionCost cost (b :: rest) := rfl

private lemma partitionCost_append_singleton (cost : ℕ → ℕ → ℝ) :
    ∀ (ps : List ℕ) {i : ℕ} (m : ℕ),
      ps.getLast? = some i →
      partitionCost cost (ps ++ [m + 1]) = partitionCost cost ps + cost i m
  | [], _, _, h => by simp at h
  | [a], i, m, h => by
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst h
      simp [partitionCost]
  | a :: b :: rest, i, m, h => by
      have hlast : (b :: rest).getLast? = some i := by
        simpa using h
      have ih := partitionCost_append_singleton cost (b :: rest) m hlast
      change cost a (b - 1) + partitionCost cost ((b :: rest) ++ [m + 1]) =
        (cost a (b - 1) + partitionCost cost (b :: rest)) + cost i m
      rw [ih, add_assoc]

private lemma isContiguousPartition_zero_eq :
    ∀ {ps : List ℕ}, IsContiguousPartition 0 ps → ps = [0]
  | [], ⟨_, hhead, _⟩ => by simp at hhead
  | [a], ⟨_, hhead, _⟩ => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      rfl
  | a :: b :: rest, ⟨hpair, hhead, hlast⟩ => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hrel := List.pairwise_cons.mp hpair
      have hmem : 0 ∈ b :: rest := by
        have hlast' : (b :: rest).getLast (List.cons_ne_nil b rest) = 0 := by
          rw [← Option.some_inj, ← List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil b rest)]
          simpa using hlast
        rw [← hlast']
        exact List.getLast_mem _
      exact absurd (hrel.1 0 hmem) (lt_irrefl 0)

private lemma mem_le_getLast_of_pairwise_lt :
    ∀ {l : List ℕ}, l.Pairwise (· < ·) → ∀ (hne : l ≠ []) {x : ℕ},
      x ∈ l → x ≤ l.getLast hne
  | [], _, hne, _, _ => absurd rfl hne
  | [a], _, _, x, hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      simp
  | a :: b :: rest, hl, _, x, hx => by
      have hcons := List.pairwise_cons.mp hl
      have ih := @mem_le_getLast_of_pairwise_lt (b :: rest) hcons.2 (List.cons_ne_nil b rest)
      simp only [List.getLast_cons (List.cons_ne_nil b rest)]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans (le_of_lt (hcons.1 b List.mem_cons_self))
          (ih List.mem_cons_self)
      · exact ih hx'

private lemma isContiguousPartition_append_singleton {i m : ℕ} {ps : List ℕ}
    (hps : IsContiguousPartition i ps) (him : i ≤ m) :
    IsContiguousPartition (m + 1) (ps ++ [m + 1]) := by
  rcases hps with ⟨hpair, hhead, hlast⟩
  have hne : ps ≠ [] := by
    intro h
    subst h
    simp at hhead
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hpair, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    have hle : x ≤ i := by
      have hlast_eq : ps.getLast hne = i := by
        rw [← Option.some_inj, ← List.getLast?_eq_getLast_of_ne_nil hne]
        exact hlast
      rw [← hlast_eq]
      exact mem_le_getLast_of_pairwise_lt hpair hne hx
    omega
  · rw [List.head?_append_of_ne_nil _ hne]
    exact hhead
  · simp

private lemma exists_prefix_of_isContiguousPartition_succ {m : ℕ} {ps : List ℕ}
    (hps : IsContiguousPartition (m + 1) ps) :
    ∃ i ≤ m, ∃ prefixPs : List ℕ,
      IsContiguousPartition i prefixPs ∧ ps = prefixPs ++ [m + 1] := by
  rcases hps with ⟨hpair, hhead, hlast⟩
  have hne : ps ≠ [] := by
    intro h
    subst h
    simp at hhead
  have hdecomp : ps.dropLast ++ [ps.getLast hne] = ps :=
    List.dropLast_append_getLast hne
  have hlast_val : ps.getLast hne = m + 1 := by
    rw [← Option.some_inj, ← List.getLast?_eq_getLast_of_ne_nil hne]
    exact hlast
  rw [hlast_val] at hdecomp
  have hprefix_ne : ps.dropLast ≠ [] := by
    intro hdrop
    rw [hdrop, List.nil_append] at hdecomp
    rw [← hdecomp] at hhead
    simp at hhead
  obtain ⟨i, hi_last⟩ : ∃ i, ps.dropLast.getLast? = some i :=
    ⟨ps.dropLast.getLast hprefix_ne, List.getLast?_eq_getLast_of_ne_nil hprefix_ne⟩
  have hpair_app : (ps.dropLast ++ [m + 1]).Pairwise (· < ·) := by
    simpa [hdecomp] using hpair
  rw [List.pairwise_append] at hpair_app
  have hi_lt : i < m + 1 :=
    hpair_app.2.2 i (List.mem_of_getLast? hi_last) (m + 1) (List.mem_singleton_self _)
  refine ⟨i, Nat.lt_succ_iff.mp hi_lt, ps.dropLast, ⟨hpair_app.1, ?_, hi_last⟩, hdecomp.symm⟩
  rw [← hdecomp, List.head?_append_of_ne_nil _ hprefix_ne] at hhead
  exact hhead

/-- Dynamic programming recurrence for minimum contiguous partition cost on `{0, ..., m - 1}`:
`dpMinCost cost 0 = 0`, and `dpMinCost cost (m + 1) = infimum_{i ≤ m} (dpMinCost cost i + cost i m)`
(Section 2.3.1). -/
noncomputable def dpMinCost (cost : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => sInf (Set.range fun i : Fin (m + 1) ↦ dpMinCost cost i.1 + cost i.1 m)
termination_by m => m
decreasing_by exact i.2

@[simp]
theorem dpMinCost_zero (cost : ℕ → ℕ → ℝ) : dpMinCost cost 0 = 0 := by
  rw [dpMinCost]

theorem dpMinCost_succ (cost : ℕ → ℕ → ℝ) (m : ℕ) :
    dpMinCost cost (m + 1) =
      sInf ((fun i ↦ dpMinCost cost i + cost i m) '' Set.Iic m) := by
  rw [dpMinCost]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_image, Set.mem_Iic]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.1, Nat.lt_succ_iff.mp i.2, rfl⟩
  · rintro ⟨i, him, rfl⟩
    exact ⟨⟨i, Nat.lt_succ_of_le him⟩, rfl⟩

private lemma dpMinCost_succ_le (cost : ℕ → ℕ → ℝ) {i m : ℕ} (him : i ≤ m) :
    dpMinCost cost (m + 1) ≤ dpMinCost cost i + cost i m := by
  rw [dpMinCost]
  exact csInf_le (Set.finite_range _).bddBelow ⟨⟨i, Nat.lt_succ_of_le him⟩, rfl⟩

private lemma exists_dpMinCost_succ_eq (cost : ℕ → ℕ → ℝ) (m : ℕ) :
    ∃ i ≤ m, dpMinCost cost (m + 1) = dpMinCost cost i + cost i m := by
  let f : Fin (m + 1) → ℝ := fun j ↦ dpMinCost cost j.1 + cost j.1 m
  obtain ⟨i, _, hi_min⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have him : i.1 ≤ m := Nat.lt_succ_iff.mp i.2
  refine ⟨i.1, him, le_antisymm (dpMinCost_succ_le cost him) ?_⟩
  rw [dpMinCost]
  refine le_csInf (Set.range_nonempty f) ?_
  rintro x ⟨j, rfl⟩
  exact hi_min j (Finset.mem_univ j)

/-- Every valid contiguous partition of `{0, ..., m - 1}` has cost at least `dpMinCost cost m`. -/
theorem dpMinCost_le_partitionCost (cost : ℕ → ℕ → ℝ) :
    ∀ (m : ℕ) (ps : List ℕ), IsContiguousPartition m ps → dpMinCost cost m ≤ partitionCost cost ps
  | 0, ps, hps => by
      rw [isContiguousPartition_zero_eq hps]
      simp
  | m + 1, ps, hps => by
      obtain ⟨i, him, prefixPs, hprefix, rfl⟩ := exists_prefix_of_isContiguousPartition_succ hps
      have hlast := hprefix.2.2
      rw [partitionCost_append_singleton cost prefixPs m hlast]
      have ih := dpMinCost_le_partitionCost cost i prefixPs hprefix
      exact le_trans (dpMinCost_succ_le cost him) (add_le_add ih le_rfl)

/-- There exists a valid contiguous partition of `{0, ..., m - 1}` attaining `dpMinCost cost m`. -/
theorem exists_partitionCost_eq_dpMinCost (cost : ℕ → ℕ → ℝ) :
    ∀ m : ℕ, ∃ ps : List ℕ, IsContiguousPartition m ps ∧ partitionCost cost ps = dpMinCost cost m
  | 0 => ⟨[0], isContiguousPartition_singleton_zero, by simp⟩
  | m + 1 => by
      obtain ⟨i, him, hmin⟩ := exists_dpMinCost_succ_eq cost m
      obtain ⟨prefixPs, hprefix, hcost⟩ := exists_partitionCost_eq_dpMinCost cost i
      refine ⟨prefixPs ++ [m + 1], isContiguousPartition_append_singleton hprefix him, ?_⟩
      rw [partitionCost_append_singleton cost prefixPs m hprefix.2.2, hcost, ← hmin]

/-- Correctness of Pcodec's dynamic programming bin optimization: `dpMinCost cost m` equals
the infimum of `partitionCost cost ps` over all valid contiguous partitions `ps` of
`{0, ..., m - 1}` (Section 2.3.1). -/
theorem dpMinCost_eq_inf_partitionCost (cost : ℕ → ℕ → ℝ) (m : ℕ) :
    dpMinCost cost m =
      sInf {c : ℝ | ∃ ps, IsContiguousPartition m ps ∧ partitionCost cost ps = c} := by
  obtain ⟨ps₀, hps₀, hc₀⟩ := exists_partitionCost_eq_dpMinCost cost m
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨dpMinCost cost m, ⟨ps₀, hps₀, hc₀⟩⟩ ?_
    rintro c ⟨ps, hps, rfl⟩
    exact dpMinCost_le_partitionCost cost m ps hps
  · refine csInf_le ⟨dpMinCost cost m, ?_⟩ ⟨ps₀, hps₀, hc₀⟩
    rintro c ⟨ps, hps, rfl⟩
    exact dpMinCost_le_partitionCost cost m ps hps

/-- For any tight exclusive histogram `H` over `n` latents and metadata overhead `M`, the DP
recurrence `dpMinCost (binMergeRangeCost M n H.bins) H.numBins` equals the infimum of total
merged-bin cost over all valid contiguous partitions of `{0, ..., H.numBins - 1}`. -/
theorem TightExclusiveHistogram.dpMinCost_binMergeRangeCost_eq_inf {n : ℕ} {y : Fin n → ℕ}
    (H : TightExclusiveHistogram y) (M : ℝ) :
    dpMinCost (binMergeRangeCost M n H.bins) H.numBins =
      sInf {c : ℝ | ∃ ps, IsContiguousPartition H.numBins ps ∧
        partitionCost (binMergeRangeCost M n H.bins) ps = c} :=
  dpMinCost_eq_inf_partitionCost (binMergeRangeCost M n H.bins) H.numBins

end

end Papers.arxiv_2502_06112
