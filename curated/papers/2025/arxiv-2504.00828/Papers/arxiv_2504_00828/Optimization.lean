module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songpeng Liu, "Linked Array Tree: A
   Constant-Time Search Structure for Big Data", arXiv:2504.00828,
   https://arxiv.org/abs/2504.00828. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00828.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 (Remainders) and Lemma 2.2 (Bitwise Optimization)

Correctness of Algorithm 1's stack-based base-`r` remainder calculation (`main.tex:137-145`)
and formalization of Lemma 2.2 (`main.tex:172-203`) from Songpeng Liu, *"Linked Array Tree:
A Constant-Time Search Structure for Big Data"* (`arXiv:2504.00828`).

## Main definitions

- `bitAt`: the `j`-th most-significant bit (`0` or `1`) of an `n`-bit key (`main.tex:176`).
- `bitSlice`: numeric value of bits `i` through `i + p - 1` (MSB-first) of an `n`-bit key
  (`main.tex:173, 182`).

## Main results

- `remainders_length`, `remainders_getElem`, `ofRemainders_remainders`,
  `remainders_injective`: exact characterization and injectivity of Algorithm 1 remainders.
- `mod_two_pow_eq_bitSlice`, `div_two_pow_eq_shiftRight`, `shiftRight_eq_sum_bitAt`:
  intermediate steps (1)–(7) of Lemma 2.2 (`main.tex:179-196`).
- `lemma_2_2_bitwise_remainder`, `lemma_2_2_remainders_getElem`, `lemma_2_2_bitVec`:
  Lemma 2.2 (`main.tex:172-200`), showing that when `r = 2^p` and `n = p * h`, the `p`-bit
  slice from bit `i` to `i + p - 1` equals `remainder (i / p)`.
- `two_pow_le_maxSize_ceil`: ceiling-height initialization remark (`main.tex:203`).
-/

namespace Papers.arxiv_2504_00828

public section

/-! ### Algorithm 1: Stack-Based Remainder Calculation (`main.tex:137-145`) -/

/-- Length of `remaindersAux r s q acc`. -/
@[simp]
theorem remaindersAux_length (r s q : ℕ) (acc : List ℕ) :
    (remaindersAux r s q acc).length = s + acc.length := by
  induction s generalizing q acc with
  | zero => simp
  | succ s ih =>
    simp only [remaindersAux_succ, ih, List.length_cons]
    omega

/-- Algorithm 1 produces exactly `h` remainders (one per level `0, ..., h - 1`). -/
@[simp]
theorem remainders_length (r h k : ℕ) : (remainders r h k).length = h := by
  rw [remainders_eq_remaindersAux]
  simp

/-- Accumulator append law for `remaindersAux`. -/
theorem remaindersAux_eq_append (r s q : ℕ) (acc : List ℕ) :
    remaindersAux r s q acc = remainders r s q ++ acc := by
  induction s generalizing q acc with
  | zero => simp
  | succ s ih =>
    rw [remainders_eq_remaindersAux, remaindersAux_succ, remaindersAux_succ, ih,
      ih (acc := [q % r])]
    simp

/-- Recursive decomposition of `remainders r (h + 1) k` into the `h` high-level remainders
followed by the data-level remainder `k % r`. -/
theorem remainders_succ (r h k : ℕ) :
    remainders r (h + 1) k = remainders r h (k / r) ++ [k % r] := by
  rw [remainders_eq_remaindersAux, remaindersAux_succ, remaindersAux_eq_append]

/-- Every entry of `remainders r h k` matches the level-`x` remainder formula
`remainder r h k x = (k / r^(h - 1 - x)) % r` (`main.tex:144, 197`). -/
theorem remainders_getElem (r h k x : ℕ) (hx : x < (remainders r h k).length) :
    (remainders r h k)[x] = remainder r h k x := by
  induction h generalizing k x with
  | zero => simp at hx
  | succ h ih =>
    have hxh : x < h + 1 := by simpa using hx
    simp only [remainders_succ]
    by_cases hlt : x < h
    · have hlen : x < (remainders r h (k / r)).length := by simpa using hlt
      rw [List.getElem_append_left hlen, ih (k / r) x hlen, remainder_eq_div_mod,
        remainder_eq_div_mod, Nat.div_div_eq_div_mul]
      have hexp : r * r ^ (h - 1 - x) = r ^ (h + 1 - 1 - x) := by
        have hsub : h + 1 - 1 - x = (h - 1 - x) + 1 := by omega
        rw [hsub, pow_succ, Nat.mul_comm]
      rw [hexp]
    · have heq : x = h := by omega
      subst heq
      have hlen : (remainders r x (k / r)).length = x := remainders_length r x (k / r)
      rw [List.getElem_append_right (by omega), remainder_eq_div_mod]
      simp [hlen]

/-- Every remainder is strictly less than `r` when `0 < r`. -/
theorem remainder_lt {r : ℕ} (hr : 0 < r) (h k x : ℕ) : remainder r h k x < r :=
  Nat.mod_lt _ hr

private theorem foldl_ofRemainders_append (r : ℕ) (l₁ l₂ : List ℕ) (init : ℕ) :
    (l₁ ++ l₂).foldl (fun acc d ↦ acc * r + d) init =
      l₂.foldl (fun acc d ↦ acc * r + d) (l₁.foldl (fun acc d ↦ acc * r + d) init) :=
  List.foldl_append

/-- Appending one least-significant remainder updates `ofRemainders` by `acc * r + d`. -/
theorem ofRemainders_append_singleton (r : ℕ) (ds : List ℕ) (d : ℕ) :
    ofRemainders r (ds ++ [d]) = ofRemainders r ds * r + d := by
  rw [ofRemainders_eq_foldl, ofRemainders_eq_foldl, foldl_ofRemainders_append]
  rfl

/-- Reconstructing a key from its `h` base-`r` remainders yields `k % r^h`. -/
theorem ofRemainders_remainders_eq_mod (r h k : ℕ) :
    ofRemainders r (remainders r h k) = k % r ^ h := by
  induction h generalizing k with
  | zero => simp [Nat.mod_one]
  | succ h ih =>
    rw [remainders_succ, ofRemainders_append_singleton, ih (k / r)]
    have hdiv := Nat.div_add_mod k r
    have hmod_pow : k % (r * r ^ h) = (k / r % r ^ h) * r + k % r := by
      have hdiv2 := Nat.div_add_mod (k / r) (r ^ h)
      have hmul : k = (k / r / r ^ h) * (r * r ^ h) + ((k / r % r ^ h) * r + k % r) := by
        calc k = r * (k / r) + k % r := hdiv.symm
          _ = r * (r ^ h * (k / r / r ^ h) + k / r % r ^ h) + k % r := by rw [hdiv2]
          _ = (k / r / r ^ h) * (r * r ^ h) + ((k / r % r ^ h) * r + k % r) := by ring
      by_cases hr : r = 0
      · subst hr
        simp
      · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
        have hpow_pos : 0 < r ^ h := Nat.pow_pos hr_pos
        have hlt : (k / r % r ^ h) * r + k % r < r * r ^ h := by
          have h1' : k / r % r ^ h + 1 ≤ r ^ h := Nat.mod_lt _ hpow_pos
          have h2' : k % r < r := Nat.mod_lt _ hr_pos
          calc (k / r % r ^ h) * r + k % r
              < (k / r % r ^ h) * r + r := Nat.add_lt_add_left h2' _
            _ = (k / r % r ^ h + 1) * r := by ring
            _ ≤ r ^ h * r := Nat.mul_le_mul_right r h1'
            _ = r * r ^ h := Nat.mul_comm _ _
        calc k % (r * r ^ h)
            = ((k / r / r ^ h) * (r * r ^ h) + ((k / r % r ^ h) * r + k % r)) % (r * r ^ h) :=
              congrArg (· % (r * r ^ h)) hmul
          _ = ((k / r % r ^ h) * r + k % r) % (r * r ^ h) := by
              rw [Nat.mul_comm _ (r * r ^ h), Nat.mul_add_mod]
          _ = (k / r % r ^ h) * r + k % r := Nat.mod_eq_of_lt hlt
    rw [pow_succ, Nat.mul_comm (r ^ h) r, hmod_pow]

/-- Exact key reconstruction from Algorithm 1 remainders for any valid key `k < maxSize r h`. -/
theorem ofRemainders_remainders {r h k : ℕ} (hk : k < maxSize r h) :
    ofRemainders r (remainders r h k) = k := by
  rw [maxSize_eq_pow] at hk
  rw [ofRemainders_remainders_eq_mod, Nat.mod_eq_of_lt hk]

/-- Each key `k < maxSize r h` maps to a unique remainder search path (`main.tex:332`). -/
theorem remainders_injective {r h k₁ k₂ : ℕ}
    (hk₁ : k₁ < maxSize r h) (hk₂ : k₂ < maxSize r h)
    (heq : remainders r h k₁ = remainders r h k₂) : k₁ = k₂ := by
  calc k₁ = ofRemainders r (remainders r h k₁) := (ofRemainders_remainders hk₁).symm
    _ = ofRemainders r (remainders r h k₂) := congrArg (ofRemainders r) heq
    _ = k₂ := ofRemainders_remainders hk₂

/-- Worked example from `main.tex:144`: for `radix = 4` and `height = 4`, the remainders of
key `254` are `3, 3, 3, 2`. -/
theorem remainders_example_254 : remainders 4 4 254 = [3, 3, 3, 2] := by
  decide

/-! ### Lemma 2.2: Bitwise Remainder Optimization (`main.tex:172-203`) -/

/-- The `j`-th most-significant bit (`0` or `1`, indexed `0 ≤ j < n` from left to right,
high bits at left) of an `n`-bit key `k` (`main.tex:176`). -/
def bitAt (n k j : ℕ) : ℕ :=
  if k.testBit (n - 1 - j) then 1 else 0

/-- Numeric value of the `p`-bit slice from bit `i` to bit `i + p - 1` (MSB-first) of an
`n`-bit key `k`: `∑ t ∈ range p, k_{i+t} * 2^(p - 1 - t)` (`main.tex:173, 182`). -/
def bitSlice (n p k i : ℕ) : ℕ :=
  ∑ t ∈ Finset.range p, bitAt n k (i + t) * 2 ^ (p - 1 - t)

private theorem sum_testBit_pow (m k : ℕ) :
    (∑ j ∈ Finset.range m, (if k.testBit j then 1 else 0) * 2 ^ j) = k % 2 ^ m := by
  induction m generalizing k with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have h0 : (if k.testBit 0 then 1 else 0) * 2 ^ 0 = k % 2 := by
      rw [Nat.testBit_zero]
      cases hmod : k % 2 with
      | zero => simp
      | succ r =>
        have hlt : k % 2 < 2 := Nat.mod_lt k (by omega)
        have hr : r = 0 := by omega
        subst hr
        simp
    have hshift :
        (∑ j ∈ Finset.range m, (if k.testBit (j + 1) then 1 else 0) * 2 ^ (j + 1)) =
          2 * (∑ j ∈ Finset.range m, (if (k / 2).testBit j then 1 else 0) * 2 ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.testBit_succ, pow_succ]
      ring
    rw [hshift, h0, ih (k / 2)]
    have hdiv := Nat.div_add_mod k 2
    have hdiv2 := Nat.div_add_mod (k / 2) (2 ^ m)
    have hmul : k = (k / 2 / 2 ^ m) * (2 ^ (m + 1)) + (2 * (k / 2 % 2 ^ m) + k % 2) := by
      calc k = 2 * (k / 2) + k % 2 := hdiv.symm
        _ = 2 * (2 ^ m * (k / 2 / 2 ^ m) + k / 2 % 2 ^ m) + k % 2 := by rw [hdiv2]
        _ = (k / 2 / 2 ^ m) * (2 ^ (m + 1)) + (2 * (k / 2 % 2 ^ m) + k % 2) := by
            rw [pow_succ]; ring
    have hlt : 2 * (k / 2 % 2 ^ m) + k % 2 < 2 ^ (m + 1) := by
      have h1 : k / 2 % 2 ^ m + 1 ≤ 2 ^ m := Nat.mod_lt _ (Nat.pow_pos (by omega))
      have h2 : k % 2 < 2 := Nat.mod_lt _ (by omega)
      calc 2 * (k / 2 % 2 ^ m) + k % 2 < 2 * (k / 2 % 2 ^ m) + 2 := Nat.add_lt_add_left h2 _
        _ = 2 * (k / 2 % 2 ^ m + 1) := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 h1
        _ = 2 ^ (m + 1) := by rw [pow_succ, Nat.mul_comm]
    calc 2 * (k / 2 % 2 ^ m) + k % 2
        = (2 * (k / 2 % 2 ^ m) + k % 2) % 2 ^ (m + 1) := (Nat.mod_eq_of_lt hlt).symm
      _ = ((k / 2 / 2 ^ m) * 2 ^ (m + 1) + (2 * (k / 2 % 2 ^ m) + k % 2)) % 2 ^ (m + 1) := by
          rw [Nat.mul_comm _ (2 ^ (m + 1)), Nat.mul_add_mod]
      _ = k % 2 ^ (m + 1) := congrArg (· % 2 ^ (m + 1)) hmul.symm

private theorem sum_range_reflect (p : ℕ) (f : ℕ → ℕ) :
    (∑ t ∈ Finset.range p, f (p - 1 - t)) = ∑ s ∈ Finset.range p, f s := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : p + 1 - 1 - 0 = p := by omega
    rw [h0]
    congr 1
    rw [← ih]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hsub : p + 1 - 1 - (t + 1) = p - 1 - t := by omega
    rw [hsub]

/-- General shift-and-mask identity for `bitSlice`: for `i + p ≤ n`, the `p`-bit slice from
bit `i` to `i + p - 1` equals `(k / 2^(n - i - p)) % 2^p`. -/
theorem bitSlice_eq_div_mod {n p k i : ℕ} (hi : i + p ≤ n) :
    bitSlice n p k i = (k / 2 ^ (n - i - p)) % 2 ^ p := by
  unfold bitSlice bitAt
  have hrew :
      (∑ t ∈ Finset.range p, (if k.testBit (n - 1 - (i + t)) then 1 else 0) * 2 ^ (p - 1 - t)) =
      ∑ t ∈ Finset.range p,
        (if (k / 2 ^ (n - i - p)).testBit (p - 1 - t) then 1 else 0) * 2 ^ (p - 1 - t) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_range] at ht
    have hidx : n - 1 - (i + t) = (n - i - p) + (p - 1 - t) := by omega
    rw [hidx, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  rw [hrew,
    sum_range_reflect p (fun s ↦ (if (k / 2 ^ (n - i - p)).testBit s then 1 else 0) * 2 ^ s)]
  exact sum_testBit_pow p (k / 2 ^ (n - i - p))

/-- MSB-first bit expansion (`main.tex:176`): every `n`-bit key `k < 2^n` satisfies
`k = ∑_{j=0}^{n-1} k_j * 2^(n - 1 - j)`. -/
theorem key_eq_sum_bitAt {n k : ℕ} (hk : k < 2 ^ n) :
    k = ∑ j ∈ Finset.range n, bitAt n k j * 2 ^ (n - 1 - j) := by
  have h := bitSlice_eq_div_mod (n := n) (p := n) (k := k) (i := 0) (by omega)
  simp only [bitSlice, zero_add, Nat.sub_zero, Nat.sub_self, pow_zero, Nat.div_one] at h
  rw [h, Nat.mod_eq_of_lt hk]

/-- Intermediate step (1)–(3) of Lemma 2.2 (`main.tex:179-185`): the rightmost `p` bits of an
`n`-bit key `k` equal `k mod 2^p`. -/
theorem mod_two_pow_eq_bitSlice {n p k : ℕ} (hp : p ≤ n) :
    k % 2 ^ p = bitSlice n p k (n - p) := by
  have h := bitSlice_eq_div_mod (n := n) (p := p) (k := k) (i := n - p) (by omega)
  have h0 : n - (n - p) - p = 0 := by omega
  simpa [h0] using h.symm

/-- Intermediate step (4)–(7) of Lemma 2.2 (`main.tex:187-196`): `⌊k / 2^p⌋` equals `k`
right-shifted by `p` bits. -/
theorem div_two_pow_eq_shiftRight (k p : ℕ) : k / 2 ^ p = k >>> p :=
  (Nat.shiftRight_eq_div_pow k p).symm

/-- Bit-sum form of equations (4)–(7) (`main.tex:193`): for `p ≤ n` and `k < 2^n`,
`⌊k / 2^p⌋ = k >>> p = ∑_{j=0}^{n-p-1} k_j * 2^(n - p - 1 - j)`. -/
theorem shiftRight_eq_sum_bitAt {n p k : ℕ} (hp : p ≤ n) (hk : k < 2 ^ n) :
    k >>> p = ∑ j ∈ Finset.range (n - p), bitAt n k j * 2 ^ (n - p - 1 - j) := by
  rw [← div_two_pow_eq_shiftRight]
  have h := bitSlice_eq_div_mod (n := n) (p := n - p) (k := k) (i := 0) (by omega)
  have hsub : n - 0 - (n - p) = p := by omega
  have hdiv_lt : k / 2 ^ p < 2 ^ (n - p) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), ← pow_add]
    have hadd : n - p + p = n := by omega
    simpa [hadd] using hk
  simp only [bitSlice, zero_add, hsub] at h
  rw [h, Nat.mod_eq_of_lt hdiv_lt]

/-- **Lemma 2.2** (`main.tex:172-200`): let `n` be the key's bit length, radix `r = 2^p`
(`0 < p`), and `h` be the height with `n = p * h`. For every bit offset `i < n` divisible by
`p` (so `i / p ∈ ℤ_{≥ 0}` is a valid level `< h`), the `p`-bit slice from bit `i` to bit
`i + p - 1` of key `k` equals `remainder r h k (i / p)`. -/
theorem lemma_2_2_bitwise_remainder {n p h k i : ℕ}
    (hp : 0 < p) (hn : n = p * h) (hdvd : p ∣ i) (hi : i < n) :
    bitSlice n p k i = remainder (2 ^ p) h k (i / p) := by
  rcases hdvd with ⟨q, rfl⟩
  have hq_lt : q < h := by
    rw [hn] at hi
    exact Nat.lt_of_mul_lt_mul_left hi
  have hip : p * q + p ≤ n := by
    rw [hn]
    calc p * q + p = p * (q + 1) := by ring
      _ ≤ p * h := Nat.mul_le_mul_left p hq_lt
  rw [bitSlice_eq_div_mod hip, remainder_eq_div_mod]
  have hdiv_q : p * q / p = q := Nat.mul_div_right q hp
  rw [hdiv_q, ← pow_mul]
  have hexp : n - p * q - p = p * (h - 1 - q) := by
    rw [hn, Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.sub_right_comm]
  rw [hexp]

/-- Restated directly in terms of Algorithm 1's `remainders` list (`main.tex:172-200`). -/
theorem lemma_2_2_remainders_getElem {n p h k i : ℕ}
    (hp : 0 < p) (hn : n = p * h) (hdvd : p ∣ i) (hi : i < n) :
    ∃ hlt : i / p < (remainders (2 ^ p) h k).length,
      bitSlice n p k i = (remainders (2 ^ p) h k)[i / p]'hlt := by
  have hlt : i / p < (remainders (2 ^ p) h k).length := by
    rw [remainders_length, Nat.div_lt_iff_lt_mul hp]
    simpa [hn, Nat.mul_comm] using hi
  refine ⟨hlt, ?_⟩
  rw [remainders_getElem]
  exact lemma_2_2_bitwise_remainder hp hn hdvd hi

/-- `BitVec n` form of Lemma 2.2: for any `n`-bit vector `k : BitVec n`, with `r = 2^p`
(`0 < p`), `n = p * h`, `p ∣ i`, and `i < n`, the `p`-bit slice from bit `i` to `i + p - 1`
equals `remainder (2^p) h k.toNat (i / p)`. -/
theorem lemma_2_2_bitVec {n p h i : ℕ} (k : BitVec n)
    (hp : 0 < p) (hn : n = p * h) (hdvd : p ∣ i) (hi : i < n) :
    bitSlice n p k.toNat i = remainder (2 ^ p) h k.toNat (i / p) :=
  lemma_2_2_bitwise_remainder hp hn hdvd hi

/-- Ceiling-height initialization remark (`main.tex:203`): for any key bit-length `n` and
radix `2^p` (`0 < p`), setting `height = ⌈n / p⌉ = (n + p - 1) / p` ensures every `n`-bit key
fits within `maxSize (2^p) height`. -/
theorem two_pow_le_maxSize_ceil {n p : ℕ} (hp : 0 < p) :
    2 ^ n ≤ maxSize (2 ^ p) ((n + p - 1) / p) := by
  rw [maxSize_eq_pow, ← pow_mul]
  refine Nat.pow_le_pow_right (by omega) ?_
  have hmod : (n + p - 1) % p < p := Nat.mod_lt _ hp
  have hdiv := Nat.div_add_mod (n + p - 1) p
  omega

/-- Worked example from `main.tex:203` (Figure 4): for 8-bit key `254`, `radix = 4 = 2^2`,
`height = 4`, the 2-bit slices at offsets `0, 2, 4, 6` equal `3, 3, 3, 2`. -/
theorem bitSlice_example_254 :
    [bitSlice 8 2 254 0, bitSlice 8 2 254 2, bitSlice 8 2 254 4, bitSlice 8 2 254 6] =
      [3, 3, 3, 2] := by
  have h0 : bitSlice 8 2 254 0 = remainder 4 4 254 0 :=
    lemma_2_2_bitwise_remainder (p := 2) (h := 4) (by omega) rfl (by decide) (by omega)
  have h1 : bitSlice 8 2 254 2 = remainder 4 4 254 1 :=
    lemma_2_2_bitwise_remainder (p := 2) (h := 4) (by omega) rfl (by decide) (by omega)
  have h2 : bitSlice 8 2 254 4 = remainder 4 4 254 2 :=
    lemma_2_2_bitwise_remainder (p := 2) (h := 4) (by omega) rfl (by decide) (by omega)
  have h3 : bitSlice 8 2 254 6 = remainder 4 4 254 3 :=
    lemma_2_2_bitwise_remainder (p := 2) (h := 4) (by omega) rfl (by decide) (by omega)
  rw [h0, h1, h2, h3]
  decide

end

end Papers.arxiv_2504_00828
