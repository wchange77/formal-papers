module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Chambi, Daniel Lemire, Owen Kaser,
   Robert Godin, "Better bitmap performance with Roaring bitmaps", arXiv:1402.6407,
   https://arxiv.org/abs/1402.6407, DOI: https://doi.org/10.1002/spe.2325. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.FenwickTree.Lowbit
public import CslibFrontier.Foundations.Data.BitString.Positions
public import Mathlib.Data.Nat.BitIndices
public import Papers.arxiv_1402_6407.Defs

import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Algorithm 2 (`algo:extract`) and Container Conversions (`arXiv:1402.6407`, Sections 3–4)

This module formalizes Algorithm 2 (`algo:extract`, `main.tex:368-387`) for extracting set-bit
positions from a two's-complement machine word using `t := w &&& (-w)`, `bitCount (t - 1)`, and
`w := w &&& (w - 1)`, proves its exact correctness and iteration count for arbitrary word widths
`W` (instantiated at `W = 64`), and verifies both container conversions (`bitmapToArray` and
`arrayToBitmap`, `main.tex:315`).

## Main definitions

* `Papers.arxiv_1402_6407.extractSetBits`: executable formalization of Algorithm 2
  (`algo:extract`, `main.tex:368-387`) for any `W`-bit two's-complement word `w : BitVec W`.
* `Papers.arxiv_1402_6407.extractSetBitsSteps`: loop-iteration counter for Algorithm 2.
* `Papers.arxiv_1402_6407.extractBitmapList`, `bitmapToArray`: lifting Algorithm 2 across all
  1024 64-bit words of a bitmap container (`main.tex:315,409-411`).
* `Papers.arxiv_1402_6407.arrayToBitmap`: array-to-bitmap conversion (`main.tex:315`).

## Main results

* `Papers.arxiv_1402_6407.toNat_and_neg_eq_lowbit`: `(w &&& (-w)).toNat = lowbit w.toNat`
  bridging two's-complement bit isolation to `Cslib.DataStructure.FenwickTree.lowbit`.
* `Papers.arxiv_1402_6407.and_sub_one_eq_xor_lowbit`: `w &&& (w - 1) = w ^^^ (w &&& (-w))`
  (`main.tex:379-380`).
* `Papers.arxiv_1402_6407.extractSetBits_eq_bitIndices`, `extractSetBits_pairwise_lt`,
  `mem_extractSetBits_iff`, `extractSetBitsSteps_eq_bitCount`: full correctness, strict
  monotonicity, and exact `bitCount w` iteration complexity of Algorithm 2.
* `Papers.arxiv_1402_6407.bitmapToArray_toFinset`, `bitmapToArray_wellFormed`,
  `arrayToBitmap_toFinset`, `arrayToBitmap_wellFormed`: semantic preservation and invariant
  preservation of both container conversions.
-/

public section

namespace Papers.arxiv_1402_6407

open Cslib
open Cslib.DataStructure.FenwickTree

/-! ### Two's-Complement Bit-Twiddling Identities (Algorithm 2, `main.tex:377-380`) -/

private theorem testBit_two_pow_sub_one (k j : ℕ) :
    (2 ^ k - 1).testBit j = decide (j < k) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have hpow : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    rw [hpow]
    cases j with
    | zero =>
      simp [Nat.testBit_zero]
    | succ j =>
      rw [Nat.testBit_succ]
      have hdiv : (2 * (2 ^ k - 1) + 1) / 2 = 2 ^ k - 1 := by omega
      rw [hdiv, ih j]
      simp

private theorem testBit_mul_two_pow_add_lt {m a k j : ℕ} (ha : a < 2 ^ k) :
    (m * 2 ^ k + a).testBit j =
      if j < k then a.testBit j else m.testBit (j - k) := by
  induction k generalizing a j with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hmul : m * (2 * 2 ^ k) = 2 * (m * 2 ^ k) := by ring
    have hsplit : m * 2 ^ (k + 1) + a = 2 * (m * 2 ^ k + a / 2) + a % 2 := by
      rw [hpow, hmul]
      have hdm := Nat.div_add_mod a 2
      omega
    cases j with
    | zero =>
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.testBit_zero]
      rw [hsplit]
      have hmod : (2 * (m * 2 ^ k + a / 2) + a % 2) % 2 = a % 2 := by omega
      rw [hmod]
    | succ j =>
      rw [Nat.testBit_succ]
      have hdiv : (m * 2 ^ (k + 1) + a) / 2 = m * 2 ^ k + a / 2 := by
        rw [hsplit]; omega
      have hadiv : a / 2 < 2 ^ k := by
        rw [hpow] at ha; omega
      rw [hdiv, ih hadiv]
      by_cases hjk : j < k
      · have hlt : j + 1 < k + 1 := by omega
        simp [hjk, hlt, Nat.testBit_succ]
      · have hnlt : ¬(j + 1 < k + 1) := by omega
        have hsub : j + 1 - (k + 1) = j - k := by omega
        simp [hjk, hnlt, hsub]

private theorem testBit_sub_complement {n q j : ℕ} (hq : q < 2 ^ n) (hj : j < n) :
    (2 ^ n - 1 - q).testBit j = !(q.testBit j) := by
  induction n generalizing q j with
  | zero => omega
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hq_div : q / 2 < 2 ^ n := by omega
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    cases j with
    | zero =>
      simp only [Nat.testBit_zero]
      have hmod : (2 ^ (n + 1) - 1 - q) % 2 = 1 - q % 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
      · simp [hmod, hq0]
      · simp [hmod, hq1]
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (2 ^ (n + 1) - 1 - q) / 2 = 2 ^ n - 1 - q / 2 := by omega
      rw [hdiv]
      exact ih hq_div (by omega)

private theorem lt_width_of_odd_mul_pow_two {W : ℕ} {w : BitVec W} {q k : ℕ}
    (hdecomp : w.toNat = (2 * q + 1) * 2 ^ k) : k < W := by
  by_contra hge
  push Not at hge
  have h1 : 2 ^ W ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
  have h2 : 2 ^ k ≤ (2 * q + 1) * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : w.toNat < 2 ^ W := w.isLt
  omega

private theorem toNat_pos_of_ne_zero {W : ℕ} {w : BitVec W} (hw : w ≠ 0#W) :
    0 < w.toNat := by
  by_contra h0
  apply hw
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]
  omega

/-- For a nonzero word `w : BitVec W` decomposed as `w.toNat = (2 * q + 1) * 2 ^ k`, the
expression `w &&& (-w)` equals `1#W <<< k` (`main.tex:377`). -/
theorem and_neg_eq_one_shiftLeft {W : ℕ} {w : BitVec W} {q k : ℕ}
    (hdecomp : w.toNat = (2 * q + 1) * 2 ^ k) :
    w &&& (-w) = 1#W <<< k := by
  have hklt : k < W := lt_width_of_odd_mul_pow_two hdecomp
  have hw_pos : 0 < w.toNat := by
    rw [hdecomp]
    exact Nat.mul_pos (by omega) (Nat.two_pow_pos k)
  have hneg_toNat : (-w).toNat = 2 ^ W - w.toNat := by
    rw [BitVec.toNat_neg]
    have hlt : 2 ^ W - w.toNat < 2 ^ W := by omega
    exact Nat.mod_eq_of_lt hlt
  have hW_eq : 2 ^ W = 2 ^ (W - k - 1) * 2 ^ (k + 1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hq_lt : q < 2 ^ (W - k - 1) := by
    have hlt : (2 * q + 1) * 2 ^ k < 2 ^ (W - k - 1) * 2 ^ (k + 1) := by
      rw [← hW_eq, ← hdecomp]; exact w.isLt
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [hpow] at hlt
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    nlinarith
  have hw_form : w.toNat = q * 2 ^ (k + 1) + 2 ^ k := by
    rw [hdecomp]; ring
  have hneg_form : (-w).toNat = (2 ^ (W - k - 1) - 1 - q) * 2 ^ (k + 1) + 2 ^ k := by
    rw [hneg_toNat, hW_eq, hw_form]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hle1 : 1 ≤ 2 ^ (W - k - 1) := Nat.one_le_two_pow
    have hle3 : q ≤ 2 ^ (W - k - 1) - 1 := by omega
    have hle2 : q * 2 ^ (k + 1) + 2 ^ k ≤ 2 ^ (W - k - 1) * 2 ^ (k + 1) := by
      rw [hpow]; nlinarith
    zify [hle1, hle2, hle3]
    have hpowZ : (2 ^ (k + 1) : ℤ) = 2 * (2 ^ k : ℤ) := by
      rw [pow_succ]; ring
    rw [hpowZ]
    ring
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, ← BitVec.testBit_toNat,
    ← BitVec.testBit_toNat, hw_form, hneg_form]
  have h2k_lt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
  rw [testBit_mul_two_pow_add_lt h2k_lt, testBit_mul_two_pow_add_lt h2k_lt]
  by_cases hjk : j < k + 1
  · simp only [hjk, ↓reduceIte, Nat.testBit_two_pow]
    by_cases hjeq : j = k
    · subst hjeq
      have hWpos : 0 < W := by omega
      simp [hj, hWpos]
    · have hlt : j < k := by omega
      simp [hj, hlt, Ne.symm hjeq]
  · simp only [hjk, ↓reduceIte]
    have hj' : j - (k + 1) < W - k - 1 := by omega
    rw [testBit_sub_complement hq_lt hj']
    have hnotlt : ¬(j < k) := by omega
    have hsubne : j - k ≠ 0 := by omega
    simp [hj, hnotlt, BitVec.getLsbD_one, hsubne]

/-- Two's-complement lowest-set-bit isolation `w &&& (-w)` agrees with
`Cslib.DataStructure.FenwickTree.lowbit w.toNat` (`main.tex:377`). -/
theorem toNat_and_neg_eq_lowbit {W : ℕ} (w : BitVec W) :
    (w &&& (-w)).toNat = lowbit w.toNat := by
  by_cases hw : w = 0#W
  · subst hw
    simp [lowbit_zero]
  · have hpos : 0 < w.toNat := toNat_pos_of_ne_zero hw
    obtain ⟨q, k, hlb, hdecomp⟩ := exists_odd_mul_lowbit hpos
    rw [and_neg_eq_one_shiftLeft hdecomp, hlb, BitVec.toNat_shiftLeft]
    have hklt : k < W := lt_width_of_odd_mul_pow_two hdecomp
    have h1 : (1#W).toNat = 1 := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    rw [h1, Nat.shiftLeft_eq, one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hklt)

/-- For a nonzero word `w : BitVec W` with `w.toNat = (2 * q + 1) * 2 ^ k`,
`bitCount ((w &&& (-w)) - 1#W) = k` (`main.tex:378`). -/
theorem bitCount_and_neg_sub_one {W : ℕ} {w : BitVec W} {q k : ℕ}
    (hdecomp : w.toNat = (2 * q + 1) * 2 ^ k) :
    bitCount ((w &&& (-w)) - 1#W) = k := by
  have hklt : k < W := lt_width_of_odd_mul_pow_two hdecomp
  have ht_toNat : (w &&& (-w)).toNat = 2 ^ k := by
    rw [toNat_and_neg_eq_lowbit, hdecomp, lowbit_odd_mul_pow_two]
  have hsub_toNat : ((w &&& (-w)) - 1#W).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_sub, ht_toNat]
    have h1 : (1#W).toNat = 1 := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    rw [h1]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hlt : 2 ^ k - 1 < 2 ^ W :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) hklt)
    have heq : 2 ^ W - 1 + 2 ^ k = 2 ^ W + (2 ^ k - 1) := by omega
    rw [heq, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt hlt
  rw [bitCount_eq_card_filter]
  have hfilter :
      (Finset.univ.filter fun i : Fin W ↦ ((w &&& (-w)) - 1#W).getLsbD i.val = true) =
        Finset.univ.filter fun i : Fin W ↦ i.val < k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← BitVec.testBit_toNat,
      hsub_toNat, testBit_two_pow_sub_one, decide_eq_true_eq]
  rw [hfilter]
  have hcard : (Finset.univ.filter fun i : Fin W ↦ i.val < k).card = (Finset.range k).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨⟨m, lt_trans hm hklt⟩, by simp [hm], rfl⟩
  rw [hcard, Finset.card_range]

/-- For a nonzero word `w : BitVec W` with `w.toNat = (2 * q + 1) * 2 ^ k`, clearing the lowest
set bit via `w &&& (w - 1#W)` yields value `q * 2 ^ (k + 1)` (`main.tex:380`). -/
theorem toNat_and_sub_one {W : ℕ} {w : BitVec W} {q k : ℕ}
    (hdecomp : w.toNat = (2 * q + 1) * 2 ^ k) :
    (w &&& (w - 1#W)).toNat = q * 2 ^ (k + 1) := by
  have hklt : k < W := lt_width_of_odd_mul_pow_two hdecomp
  have hw_pos : 0 < w.toNat := by
    rw [hdecomp]
    exact Nat.mul_pos (by omega) (Nat.two_pow_pos k)
  have hw_form : w.toNat = q * 2 ^ (k + 1) + 2 ^ k := by
    rw [hdecomp]; ring
  have hsub_toNat : (w - 1#W).toNat = q * 2 ^ (k + 1) + (2 ^ k - 1) := by
    rw [BitVec.toNat_sub]
    have h1 : (1#W).toNat = 1 := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    rw [h1]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hlt : w.toNat - 1 < 2 ^ W := by have := w.isLt; omega
    have heq : 2 ^ W - 1 + w.toNat = 2 ^ W + (w.toNat - 1) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt, hw_form]
    omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [BitVec.testBit_toNat, BitVec.getLsbD_and, ← BitVec.testBit_toNat,
    ← BitVec.testBit_toNat, hw_form, hsub_toNat]
  have h2k_lt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
  have h2km1_lt : 2 ^ k - 1 < 2 ^ (k + 1) := lt_of_le_of_lt (Nat.sub_le _ _) h2k_lt
  rw [testBit_mul_two_pow_add_lt h2k_lt, testBit_mul_two_pow_add_lt h2km1_lt]
  have hzero : q * 2 ^ (k + 1) = q * 2 ^ (k + 1) + 0 := (Nat.add_zero _).symm
  rw [hzero, testBit_mul_two_pow_add_lt (Nat.two_pow_pos (k + 1))]
  by_cases hjk : j < k + 1
  · simp only [hjk, ↓reduceIte, Nat.testBit_two_pow, testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases hjeq : j = k
    · subst hjeq; simp
    · simp [Ne.symm hjeq]
  · simp [hjk]

/-- Equivalence of the two lowest-bit-clearing idioms mentioned in `main.tex:379-380`:
`w &&& (w - 1) = w ^^^ (w &&& (-w))`. -/
theorem and_sub_one_eq_xor_lowbit {W : ℕ} (w : BitVec W) :
    w &&& (w - 1#W) = w ^^^ (w &&& (-w)) := by
  by_cases hw : w = 0#W
  · subst hw; simp
  · have hpos : 0 < w.toNat := toNat_pos_of_ne_zero hw
    obtain ⟨q, k, _, hdecomp⟩ := exists_odd_mul_lowbit hpos
    have hklt : k < W := lt_width_of_odd_mul_pow_two hdecomp
    have hlow := and_neg_eq_one_shiftLeft hdecomp
    have hsub := toNat_and_sub_one hdecomp
    have hw_form : w.toNat = q * 2 ^ (k + 1) + 2 ^ k := by rw [hdecomp]; ring
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_xor, hlow, BitVec.getLsbD_shiftLeft, ← BitVec.testBit_toNat,
      ← BitVec.testBit_toNat, hsub, hw_form]
    have h2k_lt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
    rw [testBit_mul_two_pow_add_lt h2k_lt]
    have hzero : q * 2 ^ (k + 1) = q * 2 ^ (k + 1) + 0 := (Nat.add_zero _).symm
    rw [hzero, testBit_mul_two_pow_add_lt (Nat.two_pow_pos (k + 1))]
    by_cases hjk : j < k + 1
    · simp only [hjk, ↓reduceIte, Nat.zero_testBit, Nat.testBit_two_pow]
      by_cases hjeq : j = k
      · subst hjeq
        have hWpos : 0 < W := by omega
        simp [hj, hWpos]
      · have hlt : j < k := by omega
        simp [hj, hlt, Ne.symm hjeq]
    · have hnotlt : ¬(j < k) := by omega
      have hsubne : j - k ≠ 0 := by omega
      simp [hjk, hj, hnotlt, BitVec.getLsbD_one, hsubne]

/-- Clearing the lowest set bit strictly decreases `w.toNat` whenever `w ≠ 0#W`. -/
theorem toNat_and_sub_one_lt {W : ℕ} {w : BitVec W} (hw : w ≠ 0#W) :
    (w &&& (w - 1#W)).toNat < w.toNat := by
  have hpos : 0 < w.toNat := toNat_pos_of_ne_zero hw
  obtain ⟨q, k, _, hdecomp⟩ := exists_odd_mul_lowbit hpos
  rw [toNat_and_sub_one hdecomp, hdecomp]
  have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [hpow]
  nlinarith

/-- Clearing the lowest set bit reduces `bitCount` by exactly 1. -/
theorem bitCount_and_sub_one {W : ℕ} {w : BitVec W} (hw : w ≠ 0#W) :
    bitCount (w &&& (w - 1#W)) + 1 = bitCount w := by
  have hpos : 0 < w.toNat := toNat_pos_of_ne_zero hw
  obtain ⟨q, k, _, hdecomp⟩ := exists_odd_mul_lowbit hpos
  rw [bitCount_eq_length_bitIndices, bitCount_eq_length_bitIndices,
    toNat_and_sub_one hdecomp, hdecomp, mul_comm (2 * q + 1), Nat.bitIndices_two_pow_mul,
    Nat.bitIndices_two_mul_add_one, mul_comm q, Nat.bitIndices_two_pow_mul]
  simp

/-! ### Algorithm 2 (`algo:extract`, `main.tex:368-387`) -/

/-- Algorithm 2 (`algo:extract`, `main.tex:368-387`): extract all set-bit indices of a `W`-bit
two's-complement word `w` in ascending order by repeatedly isolating `t := w &&& (-w)`, emitting
`bitCount (t - 1)`, and clearing the lowest set bit via `w := w &&& (w - 1)`. -/
def extractSetBits {W : ℕ} (w : BitVec W) : List ℕ :=
  if w = 0#W then []
  else
    let t := w &&& (-w)
    bitCount (t - 1#W) :: extractSetBits (w &&& (w - 1#W))
termination_by w.toNat
decreasing_by exact toNat_and_sub_one_lt (by assumption)

/-- Exact number of loop iterations executed by Algorithm 2 (`algo:extract`). -/
def extractSetBitsSteps {W : ℕ} (w : BitVec W) : ℕ :=
  if w = 0#W then 0
  else 1 + extractSetBitsSteps (w &&& (w - 1#W))
termination_by w.toNat
decreasing_by exact toNat_and_sub_one_lt (by assumption)

@[simp]
theorem extractSetBits_zero (W : ℕ) : extractSetBits (0#W) = [] := by
  rw [extractSetBits]
  simp

@[simp]
theorem extractSetBitsSteps_zero (W : ℕ) : extractSetBitsSteps (0#W) = 0 := by
  rw [extractSetBitsSteps]
  simp

/-- Algorithm 2 Exact Characterization (`algo:extract`, `main.tex:368-387`):
`extractSetBits w` produces the exact list `w.toNat.bitIndices`. -/
theorem extractSetBits_eq_bitIndices {W : ℕ} (w : BitVec W) :
    extractSetBits w = w.toNat.bitIndices := by
  induction hn : w.toNat using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hw : w = 0#W
    · subst hw
      simp [← hn]
    · have hpos : 0 < w.toNat := by
        by_contra h0
        apply hw
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, Nat.zero_mod]
        omega
      obtain ⟨q, k, _, hdecomp⟩ := exists_odd_mul_lowbit hpos
      rw [extractSetBits]
      simp only [hw, ↓reduceIte]
      have hhead : bitCount ((w &&& (-w)) - 1#W) = k := bitCount_and_neg_sub_one hdecomp
      have hlt : (w &&& (w - 1#W)).toNat < n := by
        rw [← hn]
        exact toNat_and_sub_one_lt hw
      rw [hhead, ih _ hlt _ rfl, toNat_and_sub_one hdecomp, ← hn, hdecomp,
        mul_comm (2 * q + 1), Nat.bitIndices_two_pow_mul, Nat.bitIndices_two_mul_add_one,
        mul_comm q, Nat.bitIndices_two_pow_mul]
      simp only [List.map_cons, zero_add, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply]
      omega

/-- Algorithm 2 outputs a strictly increasing list of bit indices. -/
theorem extractSetBits_pairwise_lt {W : ℕ} (w : BitVec W) :
    (extractSetBits w).Pairwise (· < ·) := by
  rw [extractSetBits_eq_bitIndices]
  exact Nat.bitIndices_sorted.pairwise

/-- Algorithm 2 bridges cleanly to `Cslib.BitString.positions`: `extractSetBits w` equals the
mapped `Fin.val` positions of `Cslib.BitString.equivBitVec.symm w`. -/
theorem extractSetBits_eq_positions {W : ℕ} (w : BitVec W) :
    extractSetBits w = (BitString.positions (BitString.equivBitVec.symm w)).map Fin.val := by
  have h1 : (extractSetBits w).Pairwise (· < ·) := extractSetBits_pairwise_lt w
  have h2 : ((BitString.positions (BitString.equivBitVec.symm w)).map Fin.val).Pairwise (· < ·) :=
    (BitString.pairwise_positions _).map Fin.val (fun _ _ h ↦ h)
  have hperm :
      (extractSetBits w).Perm
        ((BitString.positions (BitString.equivBitVec.symm w)).map Fin.val) := by
    refine (List.perm_ext_iff_of_nodup (h1.imp fun h ↦ ne_of_lt h)
      (h2.imp fun h ↦ ne_of_lt h)).mpr ?_
    intro i
    rw [extractSetBits_eq_bitIndices, Nat.mem_bitIndices, List.mem_map]
    constructor
    · intro hi
      have hilt : i < W := by
        by_contra hge
        push Not at hge
        have hlt : w.toNat < 2 ^ i :=
          lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) hge)
        rw [Nat.testBit_lt_two_pow hlt] at hi
        exact Bool.noConfusion hi
      refine ⟨⟨i, hilt⟩, ?_, rfl⟩
      rw [BitString.mem_positions, BitString.equivBitVec_symm_apply, ← BitVec.getLsbD_eq_getElem,
        ← BitVec.testBit_toNat]
      exact hi
    · rintro ⟨j, hj, rfl⟩
      rw [BitString.mem_positions, BitString.equivBitVec_symm_apply, ← BitVec.getLsbD_eq_getElem,
        ← BitVec.testBit_toNat] at hj
      exact hj
  exact hperm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ absurd (lt_trans hab hba) (lt_irrefl _)) h1 h2

/-- Algorithm 2 outputs exactly `bitCount w` indices. -/
theorem extractSetBits_length {W : ℕ} (w : BitVec W) :
    (extractSetBits w).length = bitCount w := by
  rw [extractSetBits_eq_bitIndices, bitCount_eq_length_bitIndices]

/-- Algorithm 2 Membership Correctness (`algo:extract`, `main.tex:374`):
`i ∈ extractSetBits w ↔ i < W ∧ w.getLsbD i = true`. -/
theorem mem_extractSetBits_iff {W : ℕ} (w : BitVec W) (i : ℕ) :
    i ∈ extractSetBits w ↔ i < W ∧ w.getLsbD i = true := by
  rw [extractSetBits_eq_bitIndices, Nat.mem_bitIndices, BitVec.testBit_toNat]
  constructor
  · intro h
    exact ⟨BitVec.lt_of_getLsbD h, h⟩
  · exact And.right

/-- Algorithm 2 Iteration Complexity: the `while` loop executes in exact `bitCount w` iterations
(proportional to the number of 1-bits, not the word width `W`). -/
theorem extractSetBitsSteps_eq_bitCount {W : ℕ} (w : BitVec W) :
    extractSetBitsSteps w = bitCount w := by
  induction hn : w.toNat using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hw : w = 0#W
    · subst hw; simp
    · rw [extractSetBitsSteps]
      simp only [hw, ↓reduceIte]
      have hlt : (w &&& (w - 1#W)).toNat < n := by
        rw [← hn]; exact toNat_and_sub_one_lt hw
      rw [ih _ hlt _ rfl]
      have hbc := bitCount_and_sub_one hw
      omega

/-! ### Lifting Algorithm 2 to 1024-Word Bitmaps & Container Conversions (`main.tex:315,409-411`) -/

/-- Extract all set bit offsets from word `i : Fin 1024` as 16-bit chunk offsets `64 * i + b`,
using Algorithm 2 (`extractSetBits`). -/
def extractWordBits (i : Fin 1024) (w : BitVec 64) : List (Fin (2 ^ 16)) :=
  (extractSetBits w).attach.map fun ⟨b, hb⟩ ↦
    ⟨i.val * 64 + b, by
      have hlt : b < 64 := ((mem_extractSetBits_iff w b).mp hb).1
      omega⟩

/-- Extract all set bits from an array of 1024 64-bit words in ascending order using Algorithm 2
(`main.tex:315,409-411`). -/
def extractBitmapList (words : Fin 1024 → BitVec 64) : List (Fin (2 ^ 16)) :=
  (List.finRange 1024).flatMap fun i ↦ extractWordBits i (words i)

/-- Convert a bitmap container to an array container by extracting set bits via Algorithm 2
(`main.tex:315`). -/
def bitmapToArray (b : BitmapContainer) : ArrayContainer :=
  ⟨(extractBitmapList b.words).toArray⟩

/-- Convert an array container to a bitmap container initialized with zeros and setting all
corresponding bits (`main.tex:315`). -/
def arrayToBitmap (a : ArrayContainer) : BitmapContainer :=
  a.elems.toList.foldl BitmapContainer.setBit BitmapContainer.empty

/-- Membership in `extractWordBits i w`. -/
theorem mem_extractWordBits_iff (i : Fin 1024) (w : BitVec 64) (v : Fin (2 ^ 16)) :
    v ∈ extractWordBits i w ↔ wordIdx v = i ∧ w.getLsbD (bitIdx v).val = true := by
  unfold extractWordBits
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨b, hb⟩, _, hveq⟩
    have hbm := (mem_extractSetBits_iff w b).mp hb
    have hval : v.val = i.val * 64 + b := congrArg Fin.val hveq.symm
    have hwi : wordIdx v = i := by
      ext; simp only [val_wordIdx, hval]; omega
    have hbi : (bitIdx v).val = b := by
      simp only [val_bitIdx, hval]; omega
    exact ⟨hwi, hbi ▸ hbm.2⟩
  · rintro ⟨hwi, hbit⟩
    have hmem : (bitIdx v).val ∈ extractSetBits w :=
      (mem_extractSetBits_iff w (bitIdx v).val).mpr ⟨(bitIdx v).isLt, hbit⟩
    refine ⟨⟨(bitIdx v).val, hmem⟩, List.mem_attach _ _, ?_⟩
    ext
    simp only [← hwi, val_wordIdx, val_bitIdx]
    omega

/-- `extractWordBits i w` is strictly increasing. -/
theorem extractWordBits_pairwise_lt (i : Fin 1024) (w : BitVec 64) :
    (extractWordBits i w).Pairwise (· < ·) := by
  unfold extractWordBits
  have hpw := (List.pairwise_iff_getElem.mp (extractSetBits_pairwise_lt w))
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp only [List.length_map, List.length_attach] at ha hb
  simp only [List.getElem_map, List.getElem_attach, Fin.lt_def]
  have hlt := hpw a b ha hb hab
  omega

/-- Length of `extractWordBits i w` equals `bitCount w`. -/
theorem length_extractWordBits (i : Fin 1024) (w : BitVec 64) :
    (extractWordBits i w).length = bitCount w := by
  unfold extractWordBits
  rw [List.length_map, List.length_attach, extractSetBits_length]

/-- Membership in `extractBitmapList words`. -/
theorem mem_extractBitmapList_iff (words : Fin 1024 → BitVec 64) (v : Fin (2 ^ 16)) :
    v ∈ extractBitmapList words ↔ (words (wordIdx v)).getLsbD (bitIdx v).val = true := by
  unfold extractBitmapList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, _, hv⟩
    rw [mem_extractWordBits_iff] at hv
    rw [hv.1]
    exact hv.2
  · intro hv
    exact ⟨wordIdx v, List.mem_finRange _, (mem_extractWordBits_iff _ _ _).mpr ⟨rfl, hv⟩⟩

/-- `extractBitmapList words` is strictly increasing. -/
theorem extractBitmapList_pairwise_lt (words : Fin 1024 → BitVec 64) :
    (extractBitmapList words).Pairwise (· < ·) := by
  unfold extractBitmapList
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ ↦ extractWordBits_pairwise_lt i (words i), ?_⟩
  have hfin : (List.finRange 1024).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp [hab]
  refine hfin.imp ?_
  intro i j hij u hu v hv
  rw [mem_extractWordBits_iff] at hu hv
  have hlt : (wordIdx u).val < (wordIdx v).val := by
    rw [hu.1, hv.1]; exact hij
  simp only [val_wordIdx] at hlt
  simp only [Fin.lt_def]
  omega

/-- Length of `extractBitmapList words` equals `∑ i : Fin 1024, bitCount (words i)`. -/
theorem length_extractBitmapList (words : Fin 1024 → BitVec 64) :
    (extractBitmapList words).length = ∑ i : Fin 1024, bitCount (words i) := by
  unfold extractBitmapList
  rw [List.length_flatMap]
  have hmap : (List.finRange 1024).map (fun i ↦ (extractWordBits i (words i)).length) =
      (List.finRange 1024).map (fun i ↦ bitCount (words i)) := by
    apply List.map_congr_left
    intro i _
    exact length_extractWordBits i (words i)
  rw [hmap, ← Fin.sum_univ_def]

/-- `bitmapToArray` always produces a strictly sorted array container. -/
theorem bitmapToArray_sorted (b : BitmapContainer) : (bitmapToArray b).Sorted := by
  rw [ArrayContainer.sorted_iff]
  simpa [bitmapToArray] using extractBitmapList_pairwise_lt b.words

/-- `bitmapToArray` preserves the exact represented set (`main.tex:315`). -/
theorem bitmapToArray_toFinset (b : BitmapContainer) :
    (bitmapToArray b).toFinset = b.toFinset := by
  ext v
  rw [ArrayContainer.mem_toFinset_iff, BitmapContainer.mem_toFinset_iff,
    BitmapContainer.testBit_eq]
  simpa [bitmapToArray] using mem_extractBitmapList_iff b.words v

/-- Cardinality of `bitmapToArray b` equals `b.trueCard`. -/
theorem bitmapToArray_card (b : BitmapContainer) : (bitmapToArray b).card = b.trueCard := by
  rw [ArrayContainer.card_eq_size, BitmapContainer.trueCard_eq_sum]
  simpa [bitmapToArray] using length_extractBitmapList b.words

/-- If `b.trueCard ≤ 4096`, `bitmapToArray b` is a valid array container. -/
theorem bitmapToArray_valid {b : BitmapContainer} (hle : b.trueCard ≤ roaringThreshold) :
    (bitmapToArray b).Valid := by
  rw [ArrayContainer.valid_iff]
  refine ⟨bitmapToArray_sorted b, ?_⟩
  rw [← ArrayContainer.card_eq_size, bitmapToArray_card]
  exact hle

/-- If `0 < b.trueCard ≤ 4096`, `bitmapToArray b` is a well-formed array container. -/
theorem bitmapToArray_wellFormed {b : BitmapContainer}
    (hpos : 0 < b.trueCard) (hle : b.trueCard ≤ roaringThreshold) :
    (bitmapToArray b).WellFormed := by
  rw [ArrayContainer.wellFormed_iff]
  refine ⟨bitmapToArray_sorted b, ?_, ?_⟩
  · rw [← ArrayContainer.card_eq_size, bitmapToArray_card]; exact hpos
  · rw [← ArrayContainer.card_eq_size, bitmapToArray_card]; exact hle

private theorem foldl_setBit_toFinset (l : List (Fin (2 ^ 16))) (init : BitmapContainer) :
    (l.foldl BitmapContainer.setBit init).toFinset = init.toFinset ∪ l.toFinset := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.toFinset_cons]
    rw [ih, BitmapContainer.toFinset_setBit]
    ext v
    simp

private theorem foldl_setBit_cardConsistent (l : List (Fin (2 ^ 16)))
    {init : BitmapContainer} (hc : init.CardConsistent) :
    (l.foldl BitmapContainer.setBit init).CardConsistent := by
  induction l generalizing init with
  | nil => exact hc
  | cons hd tl ih =>
    exact ih (BitmapContainer.cardConsistent_setBit hc hd)

/-- `arrayToBitmap` preserves the exact represented set (`main.tex:315`). -/
theorem arrayToBitmap_toFinset (a : ArrayContainer) :
    (arrayToBitmap a).toFinset = a.toFinset := by
  ext v
  unfold arrayToBitmap
  rw [foldl_setBit_toFinset, BitmapContainer.toFinset_empty, Finset.empty_union,
    List.mem_toFinset, ArrayContainer.mem_toFinset_iff]

/-- `arrayToBitmap` produces a cardinality-consistent bitmap container. -/
theorem arrayToBitmap_cardConsistent (a : ArrayContainer) :
    (arrayToBitmap a).CardConsistent :=
  foldl_setBit_cardConsistent a.elems.toList BitmapContainer.cardConsistent_empty

/-- `arrayToBitmap` preserves cardinality (`(arrayToBitmap a).card = a.toFinset.card`). -/
theorem arrayToBitmap_card (a : ArrayContainer) :
    (arrayToBitmap a).card = a.toFinset.card := by
  rw [BitmapContainer.card_eq_card_toFinset (arrayToBitmap_cardConsistent a),
    arrayToBitmap_toFinset]

/-- When an array container has strictly more than 4096 distinct elements, `arrayToBitmap a` is a
well-formed bitmap container (`main.tex:315`). -/
theorem arrayToBitmap_wellFormed {a : ArrayContainer}
    (hgt : roaringThreshold < a.toFinset.card) :
    (arrayToBitmap a).WellFormed := by
  rw [BitmapContainer.wellFormed_iff]
  refine ⟨arrayToBitmap_cardConsistent a, ?_⟩
  rw [arrayToBitmap_card]
  exact hgt

end Papers.arxiv_1402_6407
