module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishfaq Hussain, Janibul Bashir,
   "Mathematical Analysis of Path MTU Discovery With New Generation Networks", arXiv:2011.06935
   (v2), https://arxiv.org/abs/2011.06935. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06935.Combinatorics

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernoulli-Trial Drop and Subset-Sum Probabilities (`arXiv:2011.06935v2`, Section VI-D)

This module formalizes the Bernoulli-trial drop-frequency distribution `P(a)` and the induced
probabilities `P(max S_i)`, `P(min S_i)`, and `P(avg S_i)` from Section VI-D of Ishfaq Hussain and
Janibul Bashir, *"Mathematical Analysis of Path MTU Discovery With New Generation Networks"*
(`arXiv:2011.06935v2`, `math.tex:814--905`), inside `namespace Papers.arxiv_2011_06935`.

## Main declarations

- **Bernoulli-trial drop distribution (Equations (53)--(54), `math.tex:841--848`)**:
  - `bernoulliDropProb n a`: `C(n, a) (1 / n)^a (1 - 1 / n)^(n - a)`.
  - `bernoulliDropProb_nonneg`, `sum_bernoulliDropProb_eq_one`: nonnegativity and exact
    normalization `∑ a ∈ range (n + 1), P(a) = 1`.
  - `bernoulliDropProb_zero_lt_one`, `bernoulliDropProb_succ_le_half`,
    `bernoulliDropProb_le_one`: `P(a)` rises from `a = 0` to its unique mode at `a = 1`, then
    decays by at least a factor of `2` at each step `a ≥ 1`.
- **Expanded drop-frequency formulas (Equations (55)--(66), `math.tex:851--867`)**:
  - `bernoulliDropProb_eq_zero` through `bernoulliDropProb_eq_five` (`P(0)` through `P(5)`).
  - `bernoulliDropProb_eq_sub_five` through `bernoulliDropProb_eq_self` (`P(n - 5)` through
    `P(n)`).
- **Subset-sum occurrence probabilities (Equations (67)--(71), `math.tex:882--896`)**:
  - `probOfSubsetSum n a S`: `P(a) * ν(S) / ∑_{i=1}^t ν(S_i)`.
  - `probOfSubsetSum_eq`: exact simplification `(1 / n)^a ((n - 1) / n)^(n - a) ν(S)`.
  - `probOfMaxSum_eq`, `probOfMinSum_eq`, `probOfMaxSum_eq_probOfMinSum`:
    `P(max S_i) = P(min S_i) = (1 / n)^a ((n - 1) / n)^(n - a)`.
  - `probOfAvgSum_eq`: exact formula for `P(avg S_i)` in terms of `sumFreq n a (a * (n + 1) / 2)`.
  - `sum_probOfSubsetSum_eq`: marginalization `∑ S ∈ distinctSubsetSums n a, P(a, S) = P(a)`.

## Source correspondence

- `math.tex` (`arXiv:2011.06935v2`, Section VI-D):
  - Equations (53)--(54) (lines 842--848): `bernoulliDropProb`, `bernoulliDropProb_nonneg`,
    `sum_bernoulliDropProb_eq_one`.
  - Equations (55)--(66) (lines 851--867): `bernoulliDropProb_eq_zero`,
    `bernoulliDropProb_eq_one`, `bernoulliDropProb_eq_two`, `bernoulliDropProb_eq_three`,
    `bernoulliDropProb_eq_four`, `bernoulliDropProb_eq_five`, `bernoulliDropProb_eq_sub_five`,
    `bernoulliDropProb_eq_sub_four`, `bernoulliDropProb_eq_sub_three`,
    `bernoulliDropProb_eq_sub_two`, `bernoulliDropProb_eq_sub_one`, `bernoulliDropProb_eq_self`.
  - Mode / decay discussion (lines 876--880): `bernoulliDropProb_zero_lt_one`,
    `bernoulliDropProb_succ_le_half`, `bernoulliDropProb_le_one`.
  - Equations (67)--(71) (lines 883--896): `probOfSubsetSum`, `probOfSubsetSum_eq`,
    `probOfMaxSum_eq`, `probOfMinSum_eq`, `probOfMaxSum_eq_probOfMinSum`, `probOfAvgSum_eq`,
    `sum_probOfSubsetSum_eq`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Errata.lean` for the compiling refutation of the
closed-form claim `max(ν(S_i)) = a(n - a) + 1 - n` and Equation (72) (`math.tex:889--901`), which
disagree with the true maximum frequency `sumFreq n a (a * (n + 1) / 2)` already at `n = 4, a = 2`
and `n = 7, a = 3`.
-/

public section

namespace Papers.arxiv_2011_06935

/-! ### 1. Bernoulli-Trial Drop-Frequency Distribution (Equations (53)--(54)) -/

/-- Bernoulli-trial success probability `P(a) = C(n, a) (1 / n)^a (1 - 1 / n)^(n - a)` for
experiencing `a` packet drops along an `n`-node path (Equations (53)--(54)). -/
@[expose] noncomputable def bernoulliDropProb (n a : ℕ) : ℝ :=
  (Nat.choose n a : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ a * (1 - (1 : ℝ) / (n : ℝ)) ^ (n - a)

/-- Nonnegativity of `bernoulliDropProb n a` for `n ≥ 1`. -/
theorem bernoulliDropProb_nonneg {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    0 ≤ bernoulliDropProb n a := by
  unfold bernoulliDropProb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub : 0 ≤ 1 - (1 : ℝ) / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]
    exact h1
  positivity

/-- Normalization of the Bernoulli-trial drop distribution:
`∑ a ∈ range (n + 1), bernoulliDropProb n a = 1`. -/
theorem sum_bernoulliDropProb_eq_one (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1), bernoulliDropProb n a = 1 := by
  have hbin := add_pow ((1 : ℝ) / (n : ℝ)) (1 - (1 : ℝ) / (n : ℝ)) n
  have hadd : (1 : ℝ) / (n : ℝ) + (1 - (1 : ℝ) / (n : ℝ)) = 1 := by ring
  rw [hadd, one_pow] at hbin
  rw [hbin]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  unfold bernoulliDropProb
  ring

private theorem one_sub_inv_eq {n : ℕ} (hn : 1 ≤ n) :
    1 - (1 : ℝ) / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hn0]

/-- Factored form of `bernoulliDropProb n a` for `1 ≤ n` and `a ≤ n`:
`P(a) = C(n, a) (n - 1)^(n - a) (1 / n)^n`. -/
theorem bernoulliDropProb_factored {n a : ℕ} (hn : 1 ≤ n) (ha : a ≤ n) :
    bernoulliDropProb n a =
      (Nat.choose n a : ℝ) * ((n : ℝ) - 1) ^ (n - a) * ((1 : ℝ) / (n : ℝ)) ^ n := by
  unfold bernoulliDropProb
  rw [one_sub_inv_eq hn]
  have hdiv :
      (((n : ℝ) - 1) / (n : ℝ)) ^ (n - a) =
        ((n : ℝ) - 1) ^ (n - a) * ((1 : ℝ) / (n : ℝ)) ^ (n - a) := by
    rw [div_eq_mul_inv, mul_pow, one_div]
  have hpow :
      ((1 : ℝ) / (n : ℝ)) ^ a * ((1 : ℝ) / (n : ℝ)) ^ (n - a) = ((1 : ℝ) / (n : ℝ)) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le ha]
  rw [hdiv]
  calc
    (Nat.choose n a : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ a *
        (((n : ℝ) - 1) ^ (n - a) * ((1 : ℝ) / (n : ℝ)) ^ (n - a))
        = (Nat.choose n a : ℝ) * ((n : ℝ) - 1) ^ (n - a) *
            (((1 : ℝ) / (n : ℝ)) ^ a * ((1 : ℝ) / (n : ℝ)) ^ (n - a)) := by ring
    _ = (Nat.choose n a : ℝ) * ((n : ℝ) - 1) ^ (n - a) * ((1 : ℝ) / (n : ℝ)) ^ n := by
          rw [hpow]

/-! ### 2. Expanded Formulas for `P(0), ..., P(5)` and `P(n - 5), ..., P(n)` (Eqs. (55)--(66)) -/

private theorem choose_real_eq_descFactorial (n k : ℕ) :
    (Nat.choose n k : ℝ) = (Nat.descFactorial n k : ℝ) / (Nat.factorial k : ℝ) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n k
  have hcast : (Nat.descFactorial n k : ℝ) = (Nat.factorial k : ℝ) * (Nat.choose n k : ℝ) := by
    exact_mod_cast h
  have hf : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hf]
  linarith

private theorem inv_pow_split {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ n = ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hpow : ((1 : ℝ) / (n : ℝ)) ^ n = ((1 : ℝ) / (n : ℝ)) ^ (n - 1) * ((1 : ℝ) / (n : ℝ)) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow]
  field_simp [hn0]

/-- Equation (55) (`math.tex:852`): `P(0) = ((n - 1)^n / 0!) (1 / n)^n`. -/
theorem bernoulliDropProb_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    bernoulliDropProb n 0 =
      (((n : ℝ) - 1) ^ n / (Nat.factorial 0 : ℝ)) * ((1 : ℝ) / (n : ℝ)) ^ n := by
  rw [bernoulliDropProb_factored hn (Nat.zero_le n)]
  simp

/-- Equation (56) (`math.tex:853`): `P(1) = ((n - 1)^(n - 1) / 1!) (1 / n)^(n - 1)`. -/
theorem bernoulliDropProb_eq_one {n : ℕ} (hn : 1 ≤ n) :
    bernoulliDropProb n 1 =
      (((n : ℝ) - 1) ^ (n - 1) / (Nat.factorial 1 : ℝ)) * ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by
  rw [bernoulliDropProb_factored hn hn]
  simp only [Nat.choose_one_right, Nat.factorial_one, Nat.cast_one, div_one]
  calc
    (n : ℝ) * ((n : ℝ) - 1) ^ (n - 1) * ((1 : ℝ) / (n : ℝ)) ^ n
        = ((n : ℝ) - 1) ^ (n - 1) * ((n : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ n) := by ring
    _ = ((n : ℝ) - 1) ^ (n - 1) * ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by rw [inv_pow_split hn]

/-- Equation (57) (`math.tex:854`): `P(2) = ((n - 1)^(n - 1) / 2!) (1 / n)^(n - 1)`. -/
theorem bernoulliDropProb_eq_two {n : ℕ} (hn : 2 ≤ n) :
    bernoulliDropProb n 2 =
      (((n : ℝ) - 1) ^ (n - 1) / (Nat.factorial 2 : ℝ)) * ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  rw [bernoulliDropProb_factored hn1 hn, choose_real_eq_descFactorial]
  have hdesc : (Nat.descFactorial n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.cast_mul]
    rw [Nat.cast_sub hn1]
    simp only [Nat.cast_one]
    ring
  have hexp : n - 1 = (n - 2) + 1 := by omega
  have hpow : ((n : ℝ) - 1) ^ (n - 1) = ((n : ℝ) - 1) ^ (n - 2) * ((n : ℝ) - 1) := by
    rw [hexp, pow_succ]
  rw [hdesc, hpow]
  calc
    (n : ℝ) * ((n : ℝ) - 1) / (Nat.factorial 2 : ℝ) * ((n : ℝ) - 1) ^ (n - 2) *
        ((1 : ℝ) / (n : ℝ)) ^ n
        = ((n : ℝ) - 1) ^ (n - 2) * ((n : ℝ) - 1) / (Nat.factorial 2 : ℝ) *
            ((n : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ n) := by ring
    _ = ((n : ℝ) - 1) ^ (n - 2) * ((n : ℝ) - 1) / (Nat.factorial 2 : ℝ) *
            ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by rw [inv_pow_split hn1]

/-- Equation (58) (`math.tex:855`): `P(3) = ((n - 2)(n - 1)^(n - 2) / 3!) (1 / n)^(n - 1)`. -/
theorem bernoulliDropProb_eq_three {n : ℕ} (hn : 3 ≤ n) :
    bernoulliDropProb n 3 =
      (((n : ℝ) - 2) * ((n : ℝ) - 1) ^ (n - 2) / (Nat.factorial 3 : ℝ)) *
        ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  rw [bernoulliDropProb_factored hn1 hn, choose_real_eq_descFactorial]
  have hdesc : (Nat.descFactorial n 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.cast_mul]
    rw [Nat.cast_sub hn1, Nat.cast_sub hn2]
    norm_num
    ring
  have hexp : n - 2 = (n - 3) + 1 := by omega
  rw [hdesc, hexp, pow_succ]
  calc
    (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / (Nat.factorial 3 : ℝ) * ((n : ℝ) - 1) ^ (n - 3) *
        ((1 : ℝ) / (n : ℝ)) ^ n
        = ((n : ℝ) - 2) * (((n : ℝ) - 1) ^ (n - 3) * ((n : ℝ) - 1)) / (Nat.factorial 3 : ℝ) *
            ((n : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ n) := by ring
    _ = ((n : ℝ) - 2) * (((n : ℝ) - 1) ^ (n - 3) * ((n : ℝ) - 1)) / (Nat.factorial 3 : ℝ) *
            ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by rw [inv_pow_split hn1]

/-- Equation (59) (`math.tex:856`):
`P(4) = ((n - 3)(n - 2)(n - 1)^(n - 3) / 4!) (1 / n)^(n - 1)`. -/
theorem bernoulliDropProb_eq_four {n : ℕ} (hn : 4 ≤ n) :
    bernoulliDropProb n 4 =
      (((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ (n - 3) / (Nat.factorial 4 : ℝ)) *
        ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  rw [bernoulliDropProb_factored hn1 hn, choose_real_eq_descFactorial]
  have hdesc :
      (Nat.descFactorial n 4 : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.cast_mul]
    rw [Nat.cast_sub hn1, Nat.cast_sub hn2, Nat.cast_sub hn3]
    norm_num
    ring
  have hexp : n - 3 = (n - 4) + 1 := by omega
  rw [hdesc, hexp, pow_succ]
  calc
    (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / (Nat.factorial 4 : ℝ) *
        ((n : ℝ) - 1) ^ (n - 4) * ((1 : ℝ) / (n : ℝ)) ^ n
        = ((n : ℝ) - 3) * ((n : ℝ) - 2) * (((n : ℝ) - 1) ^ (n - 4) * ((n : ℝ) - 1)) /
            (Nat.factorial 4 : ℝ) * ((n : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ n) := by ring
    _ = ((n : ℝ) - 3) * ((n : ℝ) - 2) * (((n : ℝ) - 1) ^ (n - 4) * ((n : ℝ) - 1)) /
            (Nat.factorial 4 : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by rw [inv_pow_split hn1]

/-- Equation (60) (`math.tex:857`):
`P(5) = ((n - 4)(n - 3)(n - 2)(n - 1)^(n - 4) / 5!) (1 / n)^(n - 1)`. -/
theorem bernoulliDropProb_eq_five {n : ℕ} (hn : 5 ≤ n) :
    bernoulliDropProb n 5 =
      (((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ (n - 4) /
        (Nat.factorial 5 : ℝ)) * ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  rw [bernoulliDropProb_factored hn1 hn, choose_real_eq_descFactorial]
  have hdesc :
      (Nat.descFactorial n 5 : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.cast_mul]
    rw [Nat.cast_sub hn1, Nat.cast_sub hn2, Nat.cast_sub hn3, Nat.cast_sub hn4]
    norm_num
    ring
  have hexp : n - 4 = (n - 5) + 1 := by omega
  rw [hdesc, hexp, pow_succ]
  calc
    (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) /
        (Nat.factorial 5 : ℝ) * ((n : ℝ) - 1) ^ (n - 5) * ((1 : ℝ) / (n : ℝ)) ^ n
        = ((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2) *
            (((n : ℝ) - 1) ^ (n - 5) * ((n : ℝ) - 1)) / (Nat.factorial 5 : ℝ) *
            ((n : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ n) := by ring
    _ = ((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2) *
            (((n : ℝ) - 1) ^ (n - 5) * ((n : ℝ) - 1)) / (Nat.factorial 5 : ℝ) *
            ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by rw [inv_pow_split hn1]

/-- Equation (61) (`math.tex:861`):
`P(n - 5) = ((n - 4)(n - 3)(n - 2)(n - 1)^6 / 5!) (1 / n)^(n - 1)`. -/
theorem bernoulliDropProb_eq_sub_five {n : ℕ} (hn : 5 ≤ n) :
    bernoulliDropProb n (n - 5) =
      (((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 6 /
        (Nat.factorial 5 : ℝ)) * ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  rw [bernoulliDropProb_factored hn1 (Nat.sub_le n 5), Nat.choose_symm hn,
    choose_real_eq_descFactorial]
  have hsub : n - (n - 5) = 5 := by omega
  have hdesc :
      (Nat.descFactorial n 5 : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.cast_mul]
    rw [Nat.cast_sub hn1, Nat.cast_sub hn2, Nat.cast_sub hn3, Nat.cast_sub hn4]
    norm_num
    ring
  rw [hsub, hdesc]
  calc
    (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) /
        (Nat.factorial 5 : ℝ) * ((n : ℝ) - 1) ^ 5 * ((1 : ℝ) / (n : ℝ)) ^ n
        = ((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 6 /
            (Nat.factorial 5 : ℝ) * ((n : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ n) := by ring
    _ = ((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 6 /
            (Nat.factorial 5 : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by rw [inv_pow_split hn1]

/-- Equation (62) (`math.tex:862`):
`P(n - 4) = ((n - 3)(n - 2)(n - 1)^5 / 4!) (1 / n)^(n - 1)`. -/
theorem bernoulliDropProb_eq_sub_four {n : ℕ} (hn : 4 ≤ n) :
    bernoulliDropProb n (n - 4) =
      (((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 5 / (Nat.factorial 4 : ℝ)) *
        ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  rw [bernoulliDropProb_factored hn1 (Nat.sub_le n 4), Nat.choose_symm hn,
    choose_real_eq_descFactorial]
  have hsub : n - (n - 4) = 4 := by omega
  have hdesc :
      (Nat.descFactorial n 4 : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.cast_mul]
    rw [Nat.cast_sub hn1, Nat.cast_sub hn2, Nat.cast_sub hn3]
    norm_num
    ring
  rw [hsub, hdesc]
  calc
    (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / (Nat.factorial 4 : ℝ) *
        ((n : ℝ) - 1) ^ 4 * ((1 : ℝ) / (n : ℝ)) ^ n
        = ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 5 / (Nat.factorial 4 : ℝ) *
            ((n : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ n) := by ring
    _ = ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 5 / (Nat.factorial 4 : ℝ) *
            ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by rw [inv_pow_split hn1]

/-- Equation (63) (`math.tex:863`):
`P(n - 3) = ((n - 2)(n - 1)^4 / 3!) (1 / n)^(n - 1)`. -/
theorem bernoulliDropProb_eq_sub_three {n : ℕ} (hn : 3 ≤ n) :
    bernoulliDropProb n (n - 3) =
      (((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 4 / (Nat.factorial 3 : ℝ)) *
        ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  rw [bernoulliDropProb_factored hn1 (Nat.sub_le n 3), Nat.choose_symm hn,
    choose_real_eq_descFactorial]
  have hsub : n - (n - 3) = 3 := by omega
  have hdesc : (Nat.descFactorial n 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.cast_mul]
    rw [Nat.cast_sub hn1, Nat.cast_sub hn2]
    norm_num
    ring
  rw [hsub, hdesc]
  calc
    (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / (Nat.factorial 3 : ℝ) * ((n : ℝ) - 1) ^ 3 *
        ((1 : ℝ) / (n : ℝ)) ^ n
        = ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 4 / (Nat.factorial 3 : ℝ) *
            ((n : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ n) := by ring
    _ = ((n : ℝ) - 2) * ((n : ℝ) - 1) ^ 4 / (Nat.factorial 3 : ℝ) *
            ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by rw [inv_pow_split hn1]

/-- Equation (64) (`math.tex:864`): `P(n - 2) = ((n - 1)^3 / 2!) (1 / n)^(n - 1)`. -/
theorem bernoulliDropProb_eq_sub_two {n : ℕ} (hn : 2 ≤ n) :
    bernoulliDropProb n (n - 2) =
      (((n : ℝ) - 1) ^ 3 / (Nat.factorial 2 : ℝ)) * ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  rw [bernoulliDropProb_factored hn1 (Nat.sub_le n 2), Nat.choose_symm hn,
    choose_real_eq_descFactorial]
  have hsub : n - (n - 2) = 2 := by omega
  have hdesc : (Nat.descFactorial n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.cast_mul]
    rw [Nat.cast_sub hn1]
    simp only [Nat.cast_one]
    ring
  rw [hsub, hdesc]
  calc
    (n : ℝ) * ((n : ℝ) - 1) / (Nat.factorial 2 : ℝ) * ((n : ℝ) - 1) ^ 2 *
        ((1 : ℝ) / (n : ℝ)) ^ n
        = ((n : ℝ) - 1) ^ 3 / (Nat.factorial 2 : ℝ) * ((n : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ n) := by
          ring
    _ = ((n : ℝ) - 1) ^ 3 / (Nat.factorial 2 : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by
          rw [inv_pow_split hn1]

/-- Equation (65) (`math.tex:865`): `P(n - 1) = ((n - 1) / 1!) (1 / n)^(n - 1)`. -/
theorem bernoulliDropProb_eq_sub_one {n : ℕ} (hn : 1 ≤ n) :
    bernoulliDropProb n (n - 1) =
      (((n : ℝ) - 1) / (Nat.factorial 1 : ℝ)) * ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by
  rw [bernoulliDropProb_factored hn (Nat.sub_le n 1), Nat.choose_symm hn]
  have hsub : n - (n - 1) = 1 := by omega
  rw [hsub]
  simp only [Nat.choose_one_right, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  calc
    (n : ℝ) * ((n : ℝ) - 1) * ((1 : ℝ) / (n : ℝ)) ^ n
        = ((n : ℝ) - 1) * ((n : ℝ) * ((1 : ℝ) / (n : ℝ)) ^ n) := by ring
    _ = ((n : ℝ) - 1) * ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by rw [inv_pow_split hn]

/-- Equation (66) (`math.tex:866`): `P(n) = (1 / 0!) (1 / n)^n`. -/
theorem bernoulliDropProb_eq_self {n : ℕ} (hn : 1 ≤ n) :
    bernoulliDropProb n n = (1 / (Nat.factorial 0 : ℝ)) * ((1 : ℝ) / (n : ℝ)) ^ n := by
  rw [bernoulliDropProb_factored hn le_rfl]
  simp

/-! ### 3. Mode at `a = 1` and Exponential Tail Decay (`math.tex:876--880`) -/

/-- For every `n ≥ 1`, `P(0) < P(1)` (`math.tex:876`). -/
theorem bernoulliDropProb_zero_lt_one {n : ℕ} (hn : 1 ≤ n) :
    bernoulliDropProb n 0 < bernoulliDropProb n 1 := by
  rw [bernoulliDropProb_eq_zero hn, bernoulliDropProb_eq_one hn]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hfrac_lt : ((n : ℝ) - 1) / (n : ℝ) < 1 := by
      rw [div_lt_one hn_pos]
      linarith
    have hpow_pos : 0 < ((n : ℝ) - 1) ^ (n - 1) * ((1 : ℝ) / (n : ℝ)) ^ (n - 1) := by positivity
    have hpow1 : ((n : ℝ) - 1) ^ n = ((n : ℝ) - 1) ^ (n - 1) * ((n : ℝ) - 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    have hpow2 :
        ((1 : ℝ) / (n : ℝ)) ^ n = ((1 : ℝ) / (n : ℝ)) ^ (n - 1) * ((1 : ℝ) / (n : ℝ)) := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    have hlhs :
        ((n : ℝ) - 1) ^ n * ((1 : ℝ) / (n : ℝ)) ^ n =
          (((n : ℝ) - 1) / (n : ℝ)) *
            (((n : ℝ) - 1) ^ (n - 1) * ((1 : ℝ) / (n : ℝ)) ^ (n - 1)) := by
      rw [hpow1, hpow2]
      ring
    rw [hlhs]
    nlinarith

/-- For `n ≥ 2` and `1 ≤ a < n`, `P(a + 1) ≤ P(a) / 2` (and hence `P(a + 1) < P(a)`),
capturing the rapid tail decay past `a = 1` (`math.tex:876--880`). -/
theorem bernoulliDropProb_succ_le_half {n a : ℕ} (hn : 2 ≤ n) (ha1 : 1 ≤ a) (han : a < n) :
    bernoulliDropProb n (a + 1) ≤ bernoulliDropProb n a / 2 := by
  have hn1 : 1 ≤ n := by omega
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
  rw [bernoulliDropProb_factored hn1 (Nat.succ_le_of_lt han),
    bernoulliDropProb_factored hn1 (Nat.le_of_lt han)]
  have hch_nat : (a + 1) * Nat.choose n (a + 1) = (n - a) * Nat.choose n a := by
    have h := Nat.add_one_mul_choose_eq n a
    have hsub : n - a + 1 - 1 = n - a := by omega
    have hrec : Nat.choose n (a + 1) * (a + 1) = Nat.choose n a * (n - a) := by
      have h1 := Nat.choose_succ_right_eq n a
      omega
    linarith
  have hch_real :
      ((a + 1 : ℕ) : ℝ) * (Nat.choose n (a + 1) : ℝ) =
        ((n : ℝ) - (a : ℝ)) * (Nat.choose n a : ℝ) := by
    have hcast :
        ((a + 1 : ℕ) : ℝ) * (Nat.choose n (a + 1) : ℝ) =
          ((n - a : ℕ) : ℝ) * (Nat.choose n a : ℝ) := by
      exact_mod_cast hch_nat
    rw [Nat.cast_sub (Nat.le_of_lt han)] at hcast
    exact hcast
  have hexp : n - a = (n - (a + 1)) + 1 := by omega
  have hrel :
      (Nat.choose n (a + 1) : ℝ) * ((n : ℝ) - 1) ^ (n - (a + 1)) =
        (((n : ℝ) - (a : ℝ)) / (((a + 1 : ℕ) : ℝ) * ((n : ℝ) - 1))) *
          ((Nat.choose n a : ℝ) * ((n : ℝ) - 1) ^ (n - a)) := by
    rw [hexp, pow_succ]
    field_simp [ha1_pos.ne', hnm1_pos.ne']
    nlinarith [hch_real]
  have hratio : ((n : ℝ) - (a : ℝ)) / (((a + 1 : ℕ) : ℝ) * ((n : ℝ) - 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (mul_pos ha1_pos hnm1_pos) (by norm_num)]
    have ha_real : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have han_real : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt han
    push_cast
    nlinarith
  have hfac_nonneg :
      0 ≤ (Nat.choose n a : ℝ) * ((n : ℝ) - 1) ^ (n - a) * ((1 : ℝ) / (n : ℝ)) ^ n := by
    positivity
  calc
    (Nat.choose n (a + 1) : ℝ) * ((n : ℝ) - 1) ^ (n - (a + 1)) * ((1 : ℝ) / (n : ℝ)) ^ n
        = (((n : ℝ) - (a : ℝ)) / (((a + 1 : ℕ) : ℝ) * ((n : ℝ) - 1))) *
            ((Nat.choose n a : ℝ) * ((n : ℝ) - 1) ^ (n - a) * ((1 : ℝ) / (n : ℝ)) ^ n) := by
          rw [hrel]
          ring
    _ ≤ (1 / 2) *
          ((Nat.choose n a : ℝ) * ((n : ℝ) - 1) ^ (n - a) * ((1 : ℝ) / (n : ℝ)) ^ n) :=
        mul_le_mul_of_nonneg_right hratio hfac_nonneg
    _ = (Nat.choose n a : ℝ) * ((n : ℝ) - 1) ^ (n - a) * ((1 : ℝ) / (n : ℝ)) ^ n / 2 := by
        ring

/-- For every `n ≥ 1` and every `a ≤ n`, `P(a) ≤ P(1)`: the Bernoulli-trial drop distribution
attains its maximum at `a = 1`. -/
theorem bernoulliDropProb_le_one {n a : ℕ} (hn : 1 ≤ n) (ha : a ≤ n) :
    bernoulliDropProb n a ≤ bernoulliDropProb n 1 := by
  cases a with
  | zero => exact (bernoulliDropProb_zero_lt_one hn).le
  | succ k =>
    induction k with
    | zero => exact le_rfl
    | succ m ih =>
      have hn2 : 2 ≤ n := by omega
      have hstep := bernoulliDropProb_succ_le_half hn2 (by omega : 1 ≤ m + 1) (by omega : m + 1 < n)
      have hnonneg := bernoulliDropProb_nonneg hn (m + 1)
      have hle : bernoulliDropProb n (m + 2) ≤ bernoulliDropProb n (m + 1) := by linarith
      exact hle.trans (ih (by omega))

/-! ### 4. Subset-Sum Occurrence Probabilities (Equations (67)--(71)) -/

/-- Joint probability `P(a) * ν(S) / ∑_{i=1}^t ν(S_i)` that `a` nodes drop the packet and their
position sum equals `S` (Equations (67)--(69), `math.tex:883--888`). -/
@[expose] noncomputable def probOfSubsetSum (n a S : ℕ) : ℝ :=
  bernoulliDropProb n a *
    ((sumFreq n a S : ℝ) / (∑ x ∈ distinctSubsetSums n a, (sumFreq n a x : ℝ)))

/-- Exact closed form for `probOfSubsetSum` (`1 ≤ n`, `a ≤ n`):
`P(a, S) = (1 / n)^a ((n - 1) / n)^(n - a) ν(S)`. -/
theorem probOfSubsetSum_eq {n a : ℕ} (hn : 1 ≤ n) (ha : a ≤ n) (S : ℕ) :
    probOfSubsetSum n a S =
      ((1 : ℝ) / (n : ℝ)) ^ a * (((n : ℝ) - 1) / (n : ℝ)) ^ (n - a) * (sumFreq n a S : ℝ) := by
  have hsum : (∑ x ∈ distinctSubsetSums n a, (sumFreq n a x : ℝ)) = (Nat.choose n a : ℝ) := by
    have hnat := sum_sumFreq_eq_choose n a
    exact_mod_cast hnat
  have hch_pos : (0 : ℝ) < (Nat.choose n a : ℝ) := by exact_mod_cast Nat.choose_pos ha
  unfold probOfSubsetSum bernoulliDropProb
  rw [hsum, one_sub_inv_eq hn]
  field_simp [hch_pos.ne']

/-- Equation (70) (`math.tex:893`): for `1 ≤ n` and `a ≤ n`,
`P(max S_i) = (1 / n)^a ((n - 1) / n)^(n - a)`. -/
theorem probOfMaxSum_eq {n a : ℕ} (hn : 1 ≤ n) (ha : a ≤ n) :
    probOfSubsetSum n a (maxSubsetSum n a) =
      ((1 : ℝ) / (n : ℝ)) ^ a * (((n : ℝ) - 1) / (n : ℝ)) ^ (n - a) := by
  rw [probOfSubsetSum_eq hn ha, sumFreq_maxSubsetSum ha, Nat.cast_one, mul_one]

/-- Equation (71) (`math.tex:894--895`): for `1 ≤ n` and `a ≤ n`,
`P(min S_i) = (1 / n)^a ((n - 1) / n)^(n - a)`. -/
theorem probOfMinSum_eq {n a : ℕ} (hn : 1 ≤ n) (ha : a ≤ n) :
    probOfSubsetSum n a (minSubsetSum a) =
      ((1 : ℝ) / (n : ℝ)) ^ a * (((n : ℝ) - 1) / (n : ℝ)) ^ (n - a) := by
  rw [probOfSubsetSum_eq hn ha, sumFreq_minSubsetSum ha, Nat.cast_one, mul_one]

/-- Equality of extremal subset-sum probabilities (`math.tex:893--896`):
`P(max S_i) = P(min S_i)`. -/
theorem probOfMaxSum_eq_probOfMinSum {n a : ℕ} (hn : 1 ≤ n) (ha : a ≤ n) :
    probOfSubsetSum n a (maxSubsetSum n a) = probOfSubsetSum n a (minSubsetSum a) := by
  rw [probOfMaxSum_eq hn ha, probOfMinSum_eq hn ha]

/-- Exact probability of the average subset sum `S_avg = a(n + 1) / 2` (for `1 ≤ n`, `a ≤ n`):
`P(avg S_i) = (1 / n)^a ((n - 1) / n)^(n - a) * ν(a(n + 1) / 2)`. -/
theorem probOfAvgSum_eq {n a : ℕ} (hn : 1 ≤ n) (ha : a ≤ n) :
    probOfSubsetSum n a (a * (n + 1) / 2) =
      ((1 : ℝ) / (n : ℝ)) ^ a * (((n : ℝ) - 1) / (n : ℝ)) ^ (n - a) *
        (sumFreq n a (a * (n + 1) / 2) : ℝ) :=
  probOfSubsetSum_eq hn ha (a * (n + 1) / 2)

/-- Marginalizing `probOfSubsetSum` over all distinct subset sums recovers `bernoulliDropProb n a`.
-/
theorem sum_probOfSubsetSum_eq {n a : ℕ} (ha : a ≤ n) :
    ∑ S ∈ distinctSubsetSums n a, probOfSubsetSum n a S = bernoulliDropProb n a := by
  have hsum : (∑ x ∈ distinctSubsetSums n a, (sumFreq n a x : ℝ)) = (Nat.choose n a : ℝ) := by
    exact_mod_cast sum_sumFreq_eq_choose n a
  have hch_pos : (0 : ℝ) < (Nat.choose n a : ℝ) := by exact_mod_cast Nat.choose_pos ha
  unfold probOfSubsetSum
  rw [← Finset.mul_sum]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hsum, mul_inv_cancel₀ hch_pos.ne', mul_one]

end Papers.arxiv_2011_06935
