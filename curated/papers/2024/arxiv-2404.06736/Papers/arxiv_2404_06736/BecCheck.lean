module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liuquan Yao, Zhichao Liu, Yuan Li, Huazi
   Zhang, Jun Wang, Guiying Yan, Zhiming Ma, "New Partial Orders of Polar Codes for BMSC",
   arXiv:2404.06736 (v1), https://arxiv.org/abs/2404.06736. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06736.Defs

/-!
# Computable BEC Polynomial and Bisection Checkers

This module provides computable decision procedures for verifying BEC reliability polynomial
inequalities `PolarBecLE α γ` (`polarBecPoly γ x ≤ polarBecPoly α x` on $[0, 1]$) under
standard Lean axioms:

1. An unnormalized Bernstein-basis evaluator and checker on `List ℤ` (`bernBecPoly`,
   `bernBecLeCheck`) for concrete polarization paths of small length.
2. A monotone natural-number fixed-point interval bisection checker (`becBisectCheck`) for
   high-degree polarization paths, together with analytic endpoint bounds for the degree-2048
   comparison behind the length-10 counterexample.

## Main declarations

* `Papers.«arxiv-2404.06736».bernEval`, `Papers.«arxiv-2404.06736».bernAdd`,
  `Papers.«arxiv-2404.06736».bernSub`, `Papers.«arxiv-2404.06736».bernElevate`,
  `Papers.«arxiv-2404.06736».bernElevatePow`, `Papers.«arxiv-2404.06736».bernMul`,
  `Papers.«arxiv-2404.06736».bernBecStep`, `Papers.«arxiv-2404.06736».bernBecPoly`,
  `Papers.«arxiv-2404.06736».bernBecLeCheck`,
  `Papers.«arxiv-2404.06736».polarBecLE_of_bernBecLeCheck`:
  unnormalized integer Bernstein arithmetic, exact polynomial evaluation, and sound decision
  procedure for `PolarBecLE`.
* `Papers.«arxiv-2404.06736».becStepLoNat`, `Papers.«arxiv-2404.06736».becStepHiNat`,
  `Papers.«arxiv-2404.06736».becPolyLoNat`, `Papers.«arxiv-2404.06736».becPolyHiNat`,
  `Papers.«arxiv-2404.06736».becBisectCheck`,
  `Papers.«arxiv-2404.06736».polarBecPoly_le_of_becBisectCheck`:
  monotone fixed-point interval arithmetic on $\mathbb{N}$ and sound recursive bisection on
  subintervals of $[0, 1]$.
* `Papers.«arxiv-2404.06736».polarBecLE_example_6d_aux`:
  verified BEC ordering for the length-11 paths `10101111100` and `11100001111`.

## Source correspondence

* `paper-PO-ieee-letters.tex` (`arXiv:2404.06736v1`,
  Section 3.2): verification utilities for the concrete BEC orderings used in the Section 3.2
  examples, including the length-11 BEC comparison behind the length-10 $\beta$-expansion
  counterexample.
-/

public section

open scoped BigOperators
open InformationTheory

namespace Papers.arxiv_2404_06736

/-! ### 1. Unnormalized Bernstein `List ℤ` arithmetic and checker -/

/-- Unnormalized Bernstein evaluation of `c : List ℤ` of length `d + 1` at `x : ℝ`:
$\sum_{i=0}^{d} c_i x^i (1 - x)^{d - i}$. -/
noncomputable def bernEval (c : List ℤ) (x : ℝ) : ℝ :=
  ∑ i : Fin c.length, (c[i] : ℝ) * x ^ i.1 * (1 - x) ^ (c.length - 1 - i.1)

/-- Definitional expansion of `bernEval`. -/
theorem bernEval_def (c : List ℤ) (x : ℝ) :
    bernEval c x =
      ∑ i : Fin c.length, (c[i] : ℝ) * x ^ i.1 * (1 - x) ^ (c.length - 1 - i.1) :=
  (rfl)

private lemma bernEval_eq_sum_range (c : List ℤ) (x : ℝ) :
    bernEval c x =
      ∑ i ∈ Finset.range c.length,
        (c.getD i 0 : ℝ) * x ^ i * (1 - x) ^ (c.length - 1 - i) := by
  rw [bernEval_def, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < c.length := Finset.mem_range.mp hi
  simp [hi', List.getD_eq_getElem?_getD]

/-- `bernEval` of the empty list is `0`. -/
@[simp]
theorem bernEval_nil (x : ℝ) : bernEval [] x = 0 := by
  simp [bernEval_def]

/-- `bernEval` of a singleton list `[a]` equals `(a : ℝ)`. -/
@[simp]
theorem bernEval_singleton (a : ℤ) (x : ℝ) : bernEval [a] x = (a : ℝ) := by
  simp [bernEval_def]

/-- `bernEval [0, 1] x = x`. -/
@[simp]
theorem bernEval_zero_one (x : ℝ) : bernEval [0, 1] x = x := by
  rw [bernEval_eq_sum_range, List.length_cons, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp

private lemma bernEval_cons {a : ℤ} {c : List ℤ} (hc : c ≠ []) (x : ℝ) :
    bernEval (a :: c) x = (a : ℝ) * (1 - x) ^ c.length + x * bernEval c x := by
  have hc_pos : 0 < c.length := List.length_pos_of_ne_nil hc
  rw [bernEval_eq_sum_range, bernEval_eq_sum_range, List.length_cons,
    Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_one_sub_one, Nat.sub_zero, pow_zero, mul_one, List.getD_cons_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < c.length := Finset.mem_range.mp hi
  simp only [List.getD_cons_succ]
  rw [show c.length - (i + 1) = c.length - 1 - i by omega, pow_succ']
  ring

private lemma bernEval_zero_cons (c : List ℤ) (x : ℝ) :
    bernEval (0 :: c) x = x * bernEval c x := by
  by_cases hc : c = []
  · subst hc; simp
  · rw [bernEval_cons hc, Int.cast_zero, zero_mul, zero_add]

private lemma bernEval_append_replicate_zero (c : List ℤ) (k : ℕ) (x : ℝ) :
    bernEval (c ++ List.replicate k 0) x = (1 - x) ^ k * bernEval c x := by
  rw [bernEval_eq_sum_range, bernEval_eq_sum_range, List.length_append, List.length_replicate,
    Finset.sum_range_add, Finset.mul_sum]
  have hzero :
      (∑ i ∈ Finset.range k,
        ((c ++ List.replicate k 0).getD (c.length + i) 0 : ℝ) * x ^ (c.length + i) *
          (1 - x) ^ (c.length + k - 1 - (c.length + i))) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hget : (c ++ List.replicate k 0).getD (c.length + i) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]
      simp [hik]
    rw [hget]; simp
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < c.length := Finset.mem_range.mp hi
  have hget : (c ++ List.replicate k 0).getD i 0 = c.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
  rw [hget, show c.length + k - 1 - i = (c.length - 1 - i) + k by omega, pow_add]
  ring

/-- Coefficientwise sum of two Bernstein coefficient lists. -/
@[expose] def bernAdd (a b : List ℤ) : List ℤ :=
  List.zipWith (· + ·) a b

/-- Coefficientwise difference of two Bernstein coefficient lists. -/
@[expose] def bernSub (a b : List ℤ) : List ℤ :=
  List.zipWith (· - ·) a b

private lemma bernEval_zipWith_add {a b : List ℤ} (h : a.length = b.length) (x : ℝ) :
    bernEval (List.zipWith (· + ·) a b) x = bernEval a x + bernEval b x := by
  have hlen : (List.zipWith (· + ·) a b).length = a.length := by simp [h]
  rw [bernEval_eq_sum_range, bernEval_eq_sum_range, bernEval_eq_sum_range, hlen, h,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < b.length := Finset.mem_range.mp hi
  have hi_a : i < a.length := h ▸ hi'
  have hget : (List.zipWith (· + ·) a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
      List.getElem?_eq_getElem hi_a, List.getElem?_eq_getElem hi']
  rw [hget, Int.cast_add]; ring

private lemma bernEval_zipWith_sub {a b : List ℤ} (h : a.length = b.length) (x : ℝ) :
    bernEval (List.zipWith (· - ·) a b) x = bernEval a x - bernEval b x := by
  have hlen : (List.zipWith (· - ·) a b).length = a.length := by simp [h]
  rw [bernEval_eq_sum_range, bernEval_eq_sum_range, bernEval_eq_sum_range, hlen, h,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < b.length := Finset.mem_range.mp hi
  have hi_a : i < a.length := h ▸ hi'
  have hget : (List.zipWith (· - ·) a b).getD i 0 = a.getD i 0 - b.getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
      List.getElem?_eq_getElem hi_a, List.getElem?_eq_getElem hi']
  rw [hget, Int.cast_sub]; ring

/-- Degree elevation on unnormalized Bernstein lists, multiplying implicitly by `(1 - x) + x`. -/
@[expose] def bernElevate (c : List ℤ) : List ℤ :=
  List.zipWith (· + ·) (0 :: c) (c ++ [0])

private lemma bernElevate_length (c : List ℤ) : (bernElevate c).length = c.length + 1 := by
  simp [bernElevate]

private lemma bernEval_bernElevate (c : List ℤ) (x : ℝ) :
    bernEval (bernElevate c) x = bernEval c x := by
  rw [bernElevate, bernEval_zipWith_add (by simp), bernEval_zero_cons]
  have h1 := bernEval_append_replicate_zero c 1 x
  simp only [List.replicate_one, pow_one] at h1
  rw [h1]; ring

/-- Iterated degree elevation by `k` steps on an unnormalized Bernstein coefficient list. -/
@[expose] def bernElevatePow : ℕ → List ℤ → List ℤ
  | 0, c => c
  | k + 1, c => bernElevatePow k (bernElevate c)

private lemma bernElevatePow_length (k : ℕ) (c : List ℤ) :
    (bernElevatePow k c).length = c.length + k := by
  induction k generalizing c with
  | zero => simp [bernElevatePow]
  | succ k ih => simp [bernElevatePow, ih, bernElevate_length]; omega

private lemma bernEval_bernElevatePow (k : ℕ) (c : List ℤ) (x : ℝ) :
    bernEval (bernElevatePow k c) x = bernEval c x := by
  induction k generalizing c with
  | zero => simp [bernElevatePow]
  | succ k ih => rw [bernElevatePow, ih, bernEval_bernElevate]

/-- Multiplication of two unnormalized Bernstein coefficient lists. -/
@[expose] def bernMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | _ :: _, [] => []
  | [a], b :: bs => (b :: bs).map (a * ·)
  | a :: a' :: as, b :: bs =>
      let t := bernMul (a' :: as) (b :: bs)
      List.zipWith (· + ·)
        ((b :: bs).map (a * ·) ++ List.replicate (a' :: as).length 0) (0 :: t)

private lemma bernMul_length :
    ∀ {a b : List ℤ}, a ≠ [] → b ≠ [] → (bernMul a b).length = a.length + b.length - 1
  | [], _, ha, _ => (ha rfl).elim
  | _ :: _, [], _, hb => (hb rfl).elim
  | [a], b :: bs, _, _ => by simp [bernMul]
  | a :: a' :: as, b :: bs, _, hb => by
    have ih := bernMul_length (a := a' :: as) (b := b :: bs) (List.cons_ne_nil _ _) hb
    simp [bernMul, ih]; omega

private lemma bernEval_map_mul (a : ℤ) (b : List ℤ) (x : ℝ) :
    bernEval (b.map (a * ·)) x = (a : ℝ) * bernEval b x := by
  rw [bernEval_eq_sum_range, bernEval_eq_sum_range, List.length_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < b.length := Finset.mem_range.mp hi
  have hget : (b.map (a * ·)).getD i 0 = a * b.getD i 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']
  rw [hget, Int.cast_mul]; ring

private lemma bernEval_bernMul :
    ∀ (a b : List ℤ) (x : ℝ), bernEval (bernMul a b) x = bernEval a x * bernEval b x
  | [], b, x => by simp [bernMul]
  | a :: as, [], x => by simp [bernMul]
  | [a], b :: bs, x => by rw [bernMul, bernEval_map_mul, bernEval_singleton]
  | a :: a' :: as, b :: bs, x => by
    have ha' : (a' :: as) ≠ [] := List.cons_ne_nil _ _
    have hb : (b :: bs) ≠ [] := List.cons_ne_nil _ _
    have hlen_t := bernMul_length ha' hb
    have hlen :
        ((b :: bs).map (a * ·) ++ List.replicate (a' :: as).length 0).length =
          (0 :: bernMul (a' :: as) (b :: bs)).length := by
      simp [hlen_t]; omega
    rw [bernMul, bernEval_zipWith_add hlen, bernEval_append_replicate_zero,
      bernEval_map_mul, bernEval_zero_cons, bernEval_bernMul (a' :: as) (b :: bs) x,
      bernEval_cons ha' x]
    ring

/-- Single-step polarization update on unnormalized Bernstein coefficient lists. -/
@[expose] def bernBecStep (b : Bool) (p : List ℤ) : List ℤ :=
  if b then bernMul p p
  else bernMul p (bernSub (bernElevatePow (p.length - 1) [2]) p)

private lemma bernBecStep_ne_nil (b : Bool) {p : List ℤ} (hp : p ≠ []) :
    bernBecStep b p ≠ [] := by
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp
  cases b with
  | true =>
    simp only [bernBecStep, ↓reduceIte]
    rw [← List.length_pos_iff_ne_nil, bernMul_length hp hp]; omega
  | false =>
    simp only [bernBecStep, Bool.false_eq_true, ↓reduceIte]
    have hsub_len : (bernSub (bernElevatePow (p.length - 1) [2]) p).length = p.length := by
      simp [bernSub, bernElevatePow_length]; omega
    have hsub_ne : bernSub (bernElevatePow (p.length - 1) [2]) p ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, hsub_len]; exact hp_pos
    rw [← List.length_pos_iff_ne_nil, bernMul_length hp hsub_ne, hsub_len]; omega

private lemma bernEval_bernBecStep (b : Bool) {p : List ℤ} (hp : p ≠ []) (x : ℝ) :
    bernEval (bernBecStep b p) x = polarBecStep b (bernEval p x) := by
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp
  cases b with
  | true => simp only [bernBecStep, ↓reduceIte, polarBecStep_true]; rw [bernEval_bernMul]; ring
  | false =>
    simp only [bernBecStep, Bool.false_eq_true, ↓reduceIte, polarBecStep_false]
    have hlen : (bernElevatePow (p.length - 1) [2]).length = p.length := by
      rw [bernElevatePow_length]; simp; omega
    rw [bernEval_bernMul, bernSub, bernEval_zipWith_sub hlen, bernEval_bernElevatePow,
      bernEval_singleton]
    norm_num; ring

/-- Unnormalized Bernstein coefficient list for `polarBecPoly α`. -/
@[expose] def bernBecPoly (α : List Bool) : List ℤ :=
  α.foldl (fun p b ↦ bernBecStep b p) [0, 1]

private lemma bernEval_foldl_bernBecStep (α : List Bool) :
    ∀ {acc : List ℤ}, acc ≠ [] → ∀ x : ℝ,
      bernEval (α.foldl (fun p b ↦ bernBecStep b p) acc) x = polarBecPoly α (bernEval acc x) := by
  induction α with
  | nil => intro acc _ x; simp [polarBecPoly_nil]
  | cons b α ih =>
    intro acc hacc x
    rw [List.foldl_cons, ih (bernBecStep_ne_nil b hacc) x, bernEval_bernBecStep b hacc x,
      polarBecPoly_cons]

/-- Evaluation of `bernBecPoly α` equals `polarBecPoly α x` for every `x : ℝ`. -/
theorem bernEval_bernBecPoly (α : List Bool) (x : ℝ) :
    bernEval (bernBecPoly α) x = polarBecPoly α x := by
  simpa [bernBecPoly] using
    bernEval_foldl_bernBecStep α (acc := [0, 1]) (List.cons_ne_nil _ _) x

/-- Sound `Bool` checker for `PolarBecLE α γ` via coefficientwise nonnegativity of
`bernBecPoly α - bernBecPoly γ` in the unnormalized Bernstein basis. -/
@[expose] def bernBecLeCheck (α γ : List Bool) : Bool :=
  let p := bernBecPoly α
  let q := bernBecPoly γ
  p.length == q.length && (bernSub p q).all (0 ≤ ·)

/-- Soundness of `bernBecLeCheck`: if `bernBecLeCheck α γ = true`, then `PolarBecLE α γ`. -/
theorem polarBecLE_of_bernBecLeCheck {α γ : List Bool} (h : bernBecLeCheck α γ = true) :
    PolarBecLE α γ := by
  simp only [bernBecLeCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨hlen, hnonneg⟩
  rw [polarBecLE_def]
  intro x hx0 hx1
  have hdiff :
      polarBecPoly α x - polarBecPoly γ x =
        bernEval (bernSub (bernBecPoly α) (bernBecPoly γ)) x := by
    rw [← bernEval_bernBecPoly α x, ← bernEval_bernBecPoly γ x, bernSub,
      bernEval_zipWith_sub hlen]
  have hge0 : 0 ≤ bernEval (bernSub (bernBecPoly α) (bernBecPoly γ)) x := by
    rw [bernEval_def]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hcoeff : (0 : ℝ) ≤ ((bernSub (bernBecPoly α) (bernBecPoly γ))[i] : ℝ) := by
      exact_mod_cast hnonneg _ (List.getElem_mem i.isLt)
    exact mul_nonneg (mul_nonneg hcoeff (pow_nonneg hx0 _))
      (pow_nonneg (sub_nonneg.mpr hx1) _)
  linarith

/-! ### 2. Fixed-point `ℕ` interval bisection prover -/

/-- Lower fixed-point step on `[0, S]` for `polarBecStep`. -/
@[expose] def becStepLoNat (S : ℕ) (b : Bool) (m : ℕ) : ℕ :=
  if b then (m * m) / S else (2 * S * m - m * m) / S

/-- Upper fixed-point step on `[0, S]` for `polarBecStep`. -/
@[expose] def becStepHiNat (S : ℕ) (b : Bool) (n : ℕ) : ℕ :=
  if b then (n * n + S - 1) / S else (2 * S * n - n * n + S - 1) / S

/-- Iterated lower fixed-point bound for `polarBecPoly`. -/
@[expose] def becPolyLoNat (S : ℕ) : List Bool → ℕ → ℕ
  | [], m => m
  | b :: α, m => becPolyLoNat S α (becStepLoNat S b m)

/-- Iterated upper fixed-point bound for `polarBecPoly`. -/
@[expose] def becPolyHiNat (S : ℕ) : List Bool → ℕ → ℕ
  | [], n => n
  | b :: α, n => becPolyHiNat S α (becStepHiNat S b n)

private lemma two_mul_sub_sq_le_sq {S m : ℕ} (hm : m ≤ S) :
    2 * S * m - m * m ≤ S * S := by
  zify [show m * m ≤ 2 * S * m by nlinarith only [hm]]
  nlinarith only [hm]

private lemma becStepLoNat_le (S : ℕ) (b : Bool) {m : ℕ} (hm : m ≤ S) :
    becStepLoNat S b m ≤ S := by
  cases b with
  | true =>
    simp only [becStepLoNat, ↓reduceIte]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul hm hm)
  | false =>
    simp only [becStepLoNat, Bool.false_eq_true, ↓reduceIte]
    exact Nat.div_le_of_le_mul (two_mul_sub_sq_le_sq hm)

private lemma becStepHiNat_le {S : ℕ} (hS : 0 < S) (b : Bool) {n : ℕ} (hn : n ≤ S) :
    becStepHiNat S b n ≤ S := by
  cases b with
  | true =>
    simp only [becStepHiNat, ↓reduceIte]
    have hnn : n * n ≤ S * S := Nat.mul_le_mul hn hn
    have hlt : n * n + S - 1 < S * (S + 1) := by rw [mul_add, mul_one]; omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)
  | false =>
    simp only [becStepHiNat, Bool.false_eq_true, ↓reduceIte]
    have hsq := two_mul_sub_sq_le_sq hn
    have hlt : 2 * S * n - n * n + S - 1 < S * (S + 1) := by rw [mul_add, mul_one]; omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)

private lemma nat_le_ceil_div_mul {A S : ℕ} (hS : 0 < S) :
    A ≤ (A + S - 1) / S * S := by
  have hlt := Nat.lt_div_mul_add (a := A + S - 1) hS
  omega

private lemma becStepLoNat_le_polarBecStep {S : ℕ} (hS : 0 < S) (b : Bool) {m : ℕ}
    (hm : m ≤ S) :
    (becStepLoNat S b m : ℝ) / S ≤ polarBecStep b ((m : ℝ) / S) := by
  have hS0 : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := pow_pos hS0 2
  cases b with
  | true =>
    simp only [becStepLoNat, ↓reduceIte, polarBecStep_true]
    have hnat : (m * m) / S * S ≤ m * m := Nat.div_mul_le_self _ _
    have hreal : (((m * m) / S : ℕ) : ℝ) * S ≤ (m : ℝ) ^ 2 := by
      have : ((m * m : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; ring
      exact this ▸ (by exact_mod_cast hnat)
    rw [div_pow, div_le_div_iff₀ hS0 hS2]
    have hm1 := mul_le_mul_of_nonneg_right hreal hS0.le
    linarith only [hm1]
  | false =>
    simp only [becStepLoNat, Bool.false_eq_true, ↓reduceIte, polarBecStep_false]
    have hnat : (2 * S * m - m * m) / S * S ≤ 2 * S * m - m * m := Nat.div_mul_le_self _ _
    have hsub : m * m ≤ 2 * S * m := by nlinarith only [hm]
    have hcast : ((2 * S * m - m * m : ℕ) : ℝ) = 2 * (S : ℝ) * m - (m : ℝ) ^ 2 := by
      zify [hsub]; ring
    have hreal : (((2 * S * m - m * m) / S : ℕ) : ℝ) * S ≤ 2 * (S : ℝ) * m - (m : ℝ) ^ 2 :=
      hcast ▸ (by exact_mod_cast hnat)
    have hid : 1 - (1 - (m : ℝ) / S) ^ 2 = (2 * (S : ℝ) * m - (m : ℝ) ^ 2) / (S : ℝ) ^ 2 := by
      field_simp [hS0.ne']; ring
    rw [hid, div_le_div_iff₀ hS0 hS2]
    have hm1 := mul_le_mul_of_nonneg_right hreal hS0.le
    linarith only [hm1]

private lemma polarBecStep_le_becStepHiNat {S : ℕ} (hS : 0 < S) (b : Bool) {n : ℕ}
    (hn : n ≤ S) :
    polarBecStep b ((n : ℝ) / S) ≤ (becStepHiNat S b n : ℝ) / S := by
  have hS0 : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := pow_pos hS0 2
  cases b with
  | true =>
    simp only [becStepHiNat, ↓reduceIte, polarBecStep_true]
    have hnat := nat_le_ceil_div_mul (A := n * n) hS
    have hcast : ((n * n : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; ring
    have hreal : (n : ℝ) ^ 2 ≤ (((n * n + S - 1) / S : ℕ) : ℝ) * S :=
      hcast ▸ (by exact_mod_cast hnat)
    rw [div_pow, div_le_div_iff₀ hS2 hS0]
    have hn1 := mul_le_mul_of_nonneg_right hreal hS0.le
    linarith only [hn1]
  | false =>
    simp only [becStepHiNat, Bool.false_eq_true, ↓reduceIte, polarBecStep_false]
    have hnat := nat_le_ceil_div_mul (A := 2 * S * n - n * n) hS
    have hsub : n * n ≤ 2 * S * n := by nlinarith only [hn]
    have hcast : ((2 * S * n - n * n : ℕ) : ℝ) = 2 * (S : ℝ) * n - (n : ℝ) ^ 2 := by
      zify [hsub]; ring
    have hreal :
        2 * (S : ℝ) * n - (n : ℝ) ^ 2 ≤ (((2 * S * n - n * n + S - 1) / S : ℕ) : ℝ) * S :=
      hcast ▸ (by exact_mod_cast hnat)
    have hid : 1 - (1 - (n : ℝ) / S) ^ 2 = (2 * (S : ℝ) * n - (n : ℝ) ^ 2) / (S : ℝ) ^ 2 := by
      field_simp [hS0.ne']; ring
    rw [hid, div_le_div_iff₀ hS2 hS0]
    have hn1 := mul_le_mul_of_nonneg_right hreal hS0.le
    linarith only [hn1]

private lemma becPolyLoNat_le_polarBecPoly {S : ℕ} (hS : 0 < S) (α : List Bool) :
    ∀ {m : ℕ} {x : ℝ}, m ≤ S → (m : ℝ) / S ≤ x → x ≤ 1 →
      (becPolyLoNat S α m : ℝ) / S ≤ polarBecPoly α x := by
  induction α with
  | nil => intro m x _ hmx _; simpa [becPolyLoNat, polarBecPoly_nil] using hmx
  | cons b α ih =>
    intro m x hm hmx hx1
    have hm0 : (0 : ℝ) ≤ (m : ℝ) / S := by positivity
    have hstep := (becStepLoNat_le_polarBecStep hS b hm).trans
      (polarBecStep_mono b hm0 hmx hx1)
    rw [becPolyLoNat, polarBecPoly_cons]
    exact ih (becStepLoNat_le S b hm) hstep (polarBecStep_le_one b (hm0.trans hmx) hx1)

private lemma polarBecPoly_le_becPolyHiNat {S : ℕ} (hS : 0 < S) (α : List Bool) :
    ∀ {n : ℕ} {x : ℝ}, n ≤ S → 0 ≤ x → x ≤ (n : ℝ) / S →
      polarBecPoly α x ≤ (becPolyHiNat S α n : ℝ) / S := by
  induction α with
  | nil => intro n x _ _ hxn; simpa [becPolyHiNat, polarBecPoly_nil] using hxn
  | cons b α ih =>
    intro n x hn hx0 hxn
    have hn1 : (n : ℝ) / S ≤ 1 := (div_le_one (Nat.cast_pos.mpr hS)).mpr (by exact_mod_cast hn)
    have hstep := (polarBecStep_mono b hx0 hxn hn1).trans
      (polarBecStep_le_becStepHiNat hS b hn)
    rw [becPolyHiNat, polarBecPoly_cons]
    exact ih (becStepHiNat_le hS b hn) (polarBecStep_nonneg b hx0 (hxn.trans hn1)) hstep

/-- Recursive interval bisection checker on `[a / S, b / S]` using `becPolyLoNat` and
`becPolyHiNat`. -/
@[expose] def becBisectCheck (α γ : List Bool) (S : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (becPolyHiNat S γ b ≤ becPolyLoNat S α a)
  | fuel + 1, a, b =>
      if becPolyHiNat S γ b ≤ becPolyLoNat S α a then true
      else
        let mid := (a + b) / 2
        becBisectCheck α γ S fuel a mid && becBisectCheck α γ S fuel mid b

private lemma bec_interval_base {α γ : List Bool} {S a b : ℕ} (hS : 0 < S)
    (hab : a ≤ b) (hbS : b ≤ S) (hbound : becPolyHiNat S γ b ≤ becPolyLoNat S α a)
    {x : ℝ} (hax : (a : ℝ) / S ≤ x) (hxb : x ≤ (b : ℝ) / S) :
    polarBecPoly γ x ≤ polarBecPoly α x := by
  have hS0 : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hx0 : 0 ≤ x := le_trans (by positivity) hax
  have hx1 : x ≤ 1 := hxb.trans ((div_le_one hS0).mpr (by exact_mod_cast hbS))
  have hγ := polarBecPoly_le_becPolyHiNat hS γ hbS hx0 hxb
  have hα := becPolyLoNat_le_polarBecPoly hS α (hab.trans hbS) hax hx1
  have hmid : (becPolyHiNat S γ b : ℝ) / S ≤ (becPolyLoNat S α a : ℝ) / S :=
    div_le_div_of_nonneg_right (by exact_mod_cast hbound) hS0.le
  exact hγ.trans (hmid.trans hα)

/-- Soundness of `becBisectCheck`: if `becBisectCheck α γ S fuel a b = true`, then
`polarBecPoly γ x ≤ polarBecPoly α x` for all `x ∈ [a / S, b / S]`. -/
theorem polarBecPoly_le_of_becBisectCheck {α γ : List Bool} {S fuel a b : ℕ}
    (hS : 0 < S) (hab : a ≤ b) (hbS : b ≤ S) (hchk : becBisectCheck α γ S fuel a b = true)
    (x : ℝ) (hax : (a : ℝ) / S ≤ x) (hxb : x ≤ (b : ℝ) / S) :
    polarBecPoly γ x ≤ polarBecPoly α x := by
  induction fuel generalizing a b with
  | zero =>
    simp only [becBisectCheck, decide_eq_true_eq] at hchk
    exact bec_interval_base hS hab hbS hchk hax hxb
  | succ fuel ih =>
    simp only [becBisectCheck] at hchk
    split_ifs at hchk with hbase
    · exact bec_interval_base hS hab hbS hbase hax hxb
    · rw [Bool.and_eq_true] at hchk
      set mid := (a + b) / 2
      have ham : a ≤ mid := by omega
      have hmb : mid ≤ b := by omega
      rcases le_total x ((mid : ℝ) / S) with hxm | hmx
      · exact ih ham (hmb.trans hbS) hchk.1 hax hxm
      · exact ih hmb hbS hchk.2 hmx hxb

private lemma one_sub_pow_le_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (m : ℕ) :
    1 - (1 - u) ^ m ≤ (m : ℝ) * u := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : (1 - u) ^ m ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hu1) (by linarith)
    have hstep : 1 - (1 - u) ^ (m + 1) = (1 - (1 - u) ^ m) + u * (1 - u) ^ m := by
      rw [pow_succ]; ring
    have hu_mul : u * (1 - u) ^ m ≤ u := mul_le_of_le_one_right hu0 hpow
    rw [hstep, Nat.cast_succ]
    linarith

private lemma mul_pow_le_one_sub_pow {t c : ℝ} (ht0 : 0 ≤ t) (hc0 : 0 ≤ c) (hc : c ≤ 1 - t)
    (m : ℕ) : (m : ℝ) * c ^ m * t ≤ 1 - (1 - t) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hc1 : c ≤ 1 := by linarith
    have hcm : c ^ (m + 1) ≤ c ^ m := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hc0 m) hc1
    have hcmt : c ^ (m + 1) ≤ (1 - t) ^ m := hcm.trans (pow_le_pow_left₀ hc0 hc m)
    have hstep : 1 - (1 - t) ^ (m + 1) = (1 - (1 - t) ^ m) + t * (1 - t) ^ m := by
      rw [pow_succ]; ring
    rw [hstep, Nat.cast_succ]
    have h1 : (m : ℝ) * c ^ (m + 1) * t ≤ (m : ℝ) * c ^ m * t := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcm ht0) (Nat.cast_nonneg m)
    have h2 : c ^ (m + 1) * t ≤ t * (1 - t) ^ m := by
      rw [mul_comm t]; exact mul_le_mul_of_nonneg_right hcmt ht0
    linarith

private lemma example_6d_lo_interval {x : ℝ} (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) :
    polarBecPoly [true, true, true, false, false, false, false, true, true, true, true] x ≤
      polarBecPoly [true, false, true, false, true, true, true, true, true, false, false] x := by
  set α₁ : List Bool := [true, false, true, false]
  have hα_split :
      [true, false, true, false, true, true, true, true, true, false, false] =
        α₁ ++ List.replicate 5 true ++ List.replicate 2 false := by decide
  have hγ_split :
      [true, true, true, false, false, false, false, true, true, true, true] =
        (List.replicate 3 true ++ List.replicate 4 false) ++ List.replicate 4 true := by decide
  rw [hα_split, polarBecPoly_append, polarBecPoly_append,
    polarBecPoly_replicate_true, polarBecPoly_replicate_false]
  rw [hγ_split, polarBecPoly_append, polarBecPoly_append,
    polarBecPoly_replicate_true, polarBecPoly_replicate_false, polarBecPoly_replicate_true]
  set A := polarBecPoly α₁ x
  set B := 1 - (1 - x ^ (2 ^ 3)) ^ (2 ^ 4)
  have hx1 : x ≤ 1 := hx_half.trans (by norm_num)
  have hA0 : 0 ≤ A := polarBecPoly_nonneg α₁ hx0 hx1
  have hA1 : A ≤ 1 := polarBecPoly_le_one α₁ hx0 hx1
  have h4x4_le_A : 4 * x ^ 4 ≤ A := by
    have hA_eq : A = 1 - (1 - (1 - (1 - x ^ 2) ^ 2) ^ 2) ^ 2 := by
      simp [A, α₁, polarBecPoly_cons, polarBecPoly_nil]
    rw [hA_eq]
    set y := 1 - (1 - x ^ 2) ^ 2
    set z := y ^ 2
    have hx2 : x ^ 2 ≤ 1 / 4 := by
      have : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hx_half 2
      linarith only [this]
    have hy_lo : (7 / 4 : ℝ) * x ^ 2 ≤ y := by
      have hdiff : y - 7 / 4 * x ^ 2 = x ^ 2 * (1 / 4 - x ^ 2) := by simp [y]; ring
      have hpos : 0 ≤ x ^ 2 * (1 / 4 - x ^ 2) := mul_nonneg (sq_nonneg x) (by linarith only [hx2])
      linarith only [hdiff, hpos]
    have hy_hi : y ≤ 1 / 2 := by
      have h1x : (3 / 4 : ℝ) ≤ 1 - x ^ 2 := by linarith only [hx2]
      have hsq : (3 / 4 : ℝ) ^ 2 ≤ (1 - x ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) h1x 2
      linarith only [hsq]
    have hy0 : 0 ≤ y := by
      have h := polarBecStep_nonneg false (sq_nonneg x) (hx2.trans (by norm_num))
      rwa [polarBecStep_false] at h
    have hz_lo : (49 / 16 : ℝ) * x ^ 4 ≤ z := by
      have hsq : ((7 / 4 : ℝ) * x ^ 2) ^ 2 ≤ y ^ 2 :=
        pow_le_pow_left₀ (by positivity) hy_lo 2
      have hring : ((7 / 4 : ℝ) * x ^ 2) ^ 2 = (49 / 16 : ℝ) * x ^ 4 := by ring
      exact hring ▸ hsq
    have hz_hi : z ≤ 1 / 4 := by
      have hsq : y ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hy0 hy_hi 2
      linarith only [hsq]
    have hAz : 1 - (1 - z) ^ 2 = z * (2 - z) := by ring
    have hprod : (49 / 16 : ℝ) * x ^ 4 * (7 / 4) ≤ z * (2 - z) :=
      mul_le_mul hz_lo (by linarith only [hz_hi]) (by positivity) (by positivity)
    have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx0 4
    linarith only [hAz, hprod, hx4]
  have hB_le_A2 : B ≤ A ^ 2 := by
    have hB_bern : B ≤ 16 * x ^ 8 := by
      have h1 := one_sub_pow_le_mul (pow_nonneg hx0 8) (pow_le_one₀ hx0 hx1) 16
      simpa [B, show (2 ^ 3 : ℕ) = 8 by norm_num, show (2 ^ 4 : ℕ) = 16 by norm_num] using h1
    have hsq : (4 * x ^ 4) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) h4x4_le_A 2
    have hring : 16 * x ^ 8 = (4 * x ^ 4) ^ 2 := by ring
    exact hB_bern.trans (hring ▸ hsq)
  have hB0 : 0 ≤ B := by
    have hle1 : (1 - x ^ (2 ^ 3)) ^ (2 ^ 4) ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ hx0 hx1)) (sub_le_self 1 (pow_nonneg hx0 _))
    linarith only [hle1]
  have hB16 : B ^ (2 ^ 4) ≤ A ^ (2 ^ 5) := by
    have h1 := pow_le_pow_left₀ hB0 hB_le_A2 (2 ^ 4)
    rw [← pow_mul, show 2 * 2 ^ 4 = 2 ^ 5 by norm_num] at h1
    exact h1
  have hA32_0 : 0 ≤ A ^ (2 ^ 5) := pow_nonneg hA0 _
  have hA32_1 : A ^ (2 ^ 5) ≤ 1 := pow_le_one₀ hA0 hA1
  set u := A ^ (2 ^ 5)
  have hpow3 : (1 - u) ^ 3 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hA32_1) (by linarith only [hA32_0])
  have hdiff : 1 - (1 - u) ^ (2 ^ 2) - u = (1 - u) * (1 - (1 - u) ^ 3) := by ring
  have hprod : 0 ≤ (1 - u) * (1 - (1 - u) ^ 3) :=
    mul_nonneg (by linarith only [hA32_1]) (by linarith only [hpow3])
  linarith only [hB16, hdiff, hprod]

private lemma example_6d_hi_interval {x : ℝ} (hx_lo : 97 / 100 ≤ x) (hx1 : x ≤ 1) :
    polarBecPoly [true, true, true, false, false, false, false, true, true, true, true] x ≤
      polarBecPoly [true, false, true, false, true, true, true, true, true, false, false] x := by
  set α := [true, false, true, false, true, true, true, true, true, false, false]
  set γ := [true, true, true, false, false, false, false, true, true, true, true]
  set t := 1 - x
  have ht0 : 0 ≤ t := sub_nonneg.mpr hx1
  have ht_hi : t ≤ 3 / 100 := by linarith only [hx_lo]
  have ht1 : t ≤ 1 := ht_hi.trans (by norm_num)
  have hα_eq : polarBecPoly α x = 1 - polarBecPoly (α.map (!·)) t := by
    linarith only [one_sub_polarBecPoly_eq α x]
  have hγ_eq : polarBecPoly γ x = 1 - polarBecPoly (γ.map (!·)) t := by
    linarith only [one_sub_polarBecPoly_eq γ x]
  rw [hα_eq, hγ_eq]
  have hα_inv :
      α.map (!·) =
        [false, true, false, true] ++ List.replicate 5 false ++ List.replicate 2 true := by
    decide
  have hγ_inv :
      γ.map (!·) =
        List.replicate 3 false ++ List.replicate 4 true ++ List.replicate 4 false := by
    decide
  have hα_ub : polarBecPoly (α.map (!·)) t ≤ 2 ^ 44 * t ^ 16 := by
    rw [hα_inv, polarBecPoly_append, polarBecPoly_append,
      polarBecPoly_replicate_false, polarBecPoly_replicate_true]
    set a₁ := polarBecPoly [false, true, false, true] t
    have ha₁_0 : 0 ≤ a₁ := polarBecPoly_nonneg _ ht0 ht1
    have ha₁_1 : a₁ ≤ 1 := polarBecPoly_le_one _ ht0 ht1
    have ha₁_ub : a₁ ≤ 64 * t ^ 4 := by
      simp only [a₁, polarBecPoly_cons, polarBecPoly_nil, polarBecStep_false, polarBecStep_true]
      set t₁ := 1 - (1 - t) ^ 2
      have ht₁_0 : 0 ≤ t₁ := by
        have h := polarBecStep_nonneg false ht0 ht1; rwa [polarBecStep_false] at h
      have ht₁_1 : t₁ ≤ 1 := by
        have h := polarBecStep_le_one false ht0 ht1; rwa [polarBecStep_false] at h
      have ht₁_ub : t₁ ≤ 2 * t := by
        have ht1eq : t₁ = 2 * t - t ^ 2 := by simp [t₁]; ring
        linarith only [ht1eq, sq_nonneg t]
      have ht₂_ub : t₁ ^ 2 ≤ 4 * t ^ 2 := by
        have hring : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
        exact hring ▸ pow_le_pow_left₀ ht₁_0 ht₁_ub 2
      set t₃ := 1 - (1 - t₁ ^ 2) ^ 2
      have ht₃_0 : 0 ≤ t₃ := by
        have h := polarBecStep_nonneg false (sq_nonneg t₁) (pow_le_one₀ ht₁_0 ht₁_1)
        rwa [polarBecStep_false] at h
      have ht₃_ub : t₃ ≤ 8 * t ^ 2 := by
        have ht3eq : t₃ = 2 * t₁ ^ 2 - (t₁ ^ 2) ^ 2 := by simp [t₃]; ring
        linarith only [ht3eq, ht₂_ub, sq_nonneg (t₁ ^ 2)]
      have hring : (8 * t ^ 2) ^ 2 = 64 * t ^ 4 := by ring
      exact hring ▸ pow_le_pow_left₀ ht₃_0 ht₃_ub 2
    set a₂ := 1 - (1 - a₁) ^ (2 ^ 5)
    have ha₂_0 : 0 ≤ a₂ := by
      have hle : (1 - a₁) ^ (2 ^ 5) ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr ha₁_1) (by linarith only [ha₁_0])
      linarith only [hle]
    have ha₂_ub : a₂ ≤ 2048 * t ^ 4 := by
      have h1 := one_sub_pow_le_mul ha₁_0 ha₁_1 (2 ^ 5)
      have h2 : ((2 ^ 5 : ℕ) : ℝ) * a₁ ≤ 32 * (64 * t ^ 4) := by
        have h32 : ((2 ^ 5 : ℕ) : ℝ) = 32 := by norm_num
        rw [h32]; linarith only [ha₁_ub]
      linarith only [h1, h2]
    have hid : (2048 * t ^ 4) ^ (2 ^ 2) = (2 : ℝ) ^ 44 * t ^ 16 := by ring
    exact (pow_le_pow_left₀ ha₂_0 ha₂_ub _).trans_eq hid
  have hγ_lb : 15 * (6 * t) ^ 16 ≤ polarBecPoly (γ.map (!·)) t := by
    rw [hγ_inv, polarBecPoly_append, polarBecPoly_append,
      polarBecPoly_replicate_false, polarBecPoly_replicate_true, polarBecPoly_replicate_false]
    set u := 1 - (1 - t) ^ (2 ^ 3)
    have hu_lb : 6 * t ≤ u := by
      have hc : (97 / 100 : ℝ) ≤ 1 - t := by linarith only [ht_hi]
      have h1 := mul_pow_le_one_sub_pow ht0 (by norm_num) hc (2 ^ 3)
      have hnum : (6 : ℝ) ≤ ((2 ^ 3 : ℕ) : ℝ) * (97 / 100 : ℝ) ^ (2 ^ 3) := by norm_num
      exact (mul_le_mul_of_nonneg_right hnum ht0).trans h1
    have hu_ub : u ≤ 8 * t := by
      simpa [u, show (2 ^ 3 : ℕ) = 8 by norm_num] using one_sub_pow_le_mul ht0 ht1 8
    set w := u ^ (2 ^ 4)
    have hw_lb : (6 * t) ^ 16 ≤ w := pow_le_pow_left₀ (by positivity) hu_lb 16
    have hw_ub : w ≤ 1 / 1000 := by
      have hu0 : 0 ≤ u := le_trans (by positivity) hu_lb
      have h1 : w ≤ (6 / 25 : ℝ) ^ 16 :=
        pow_le_pow_left₀ hu0 (by linarith only [hu_ub, ht_hi]) 16
      have h2 : (6 / 25 : ℝ) ^ 16 ≤ 1 / 1000 := by norm_num
      exact h1.trans h2
    have hw0 : 0 ≤ w := pow_nonneg (le_trans (by positivity) hu_lb) _
    have h1 := mul_pow_le_one_sub_pow hw0 (by norm_num)
      (show (999 / 1000 : ℝ) ≤ 1 - w by linarith only [hw_ub]) (2 ^ 4)
    have hnum : (15 : ℝ) ≤ ((2 ^ 4 : ℕ) : ℝ) * (999 / 1000 : ℝ) ^ (2 ^ 4) := by norm_num
    have h2 : 15 * w ≤ ((2 ^ 4 : ℕ) : ℝ) * (999 / 1000 : ℝ) ^ (2 ^ 4) * w :=
      mul_le_mul_of_nonneg_right hnum hw0
    exact (by linarith only [hw_lb] : 15 * (6 * t) ^ 16 ≤ 15 * w).trans (h2.trans h1)
  have hcoeff : (2 : ℝ) ^ 44 * t ^ 16 ≤ 15 * (6 * t) ^ 16 := by
    have hid : 15 * (6 * t) ^ 16 = 15 * (6 : ℝ) ^ 16 * t ^ 16 := by ring
    rw [hid]
    have hnum : (2 : ℝ) ^ 44 ≤ 15 * (6 : ℝ) ^ 16 := by norm_num
    exact mul_le_mul_of_nonneg_right hnum (pow_nonneg ht0 16)
  linarith only [hα_ub, hcoeff, hγ_lb]

/-- Concrete degree-2048 BEC ordering for the length-11 paths `10101111100` and `11100001111`. -/
theorem polarBecLE_example_6d_aux :
    PolarBecLE [true, false, true, false, true, true, true, true, true, false, false]
      [true, true, true, false, false, false, false, true, true, true, true] := by
  rw [polarBecLE_def]
  intro x hx0 hx1
  rcases le_or_gt x (1 / 2) with hx_lo | hx_mid1
  · exact example_6d_lo_interval hx0 hx_lo
  · rcases le_or_gt x (97 / 100) with hx_mid2 | hx_hi
    · refine polarBecPoly_le_of_becBisectCheck (S := 1000000000000000) (fuel := 10)
        (a := 500000000000000) (b := 970000000000000)
        (by decide) (by decide) (by decide) (by decide) x ?_ ?_
      · norm_num; linarith only [hx_mid1]
      · norm_num; exact hx_mid2
    · exact example_6d_hi_interval hx_hi.le hx1

end Papers.arxiv_2404_06736
