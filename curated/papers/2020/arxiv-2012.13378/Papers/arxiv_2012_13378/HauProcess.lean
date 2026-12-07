module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Seyyed Ali Hashemi, Marco Mondelli, Arman
Fazeli, Alexander Vardy, John Cioffi, and Andrea Goldsmith, "Parallelism versus Latency in
Simplified Successive-Cancellation Decoding of Polar Codes", arXiv:2012.13378 (v1),
https://arxiv.org/abs/2012.13378v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2012_13378.EntropyProcess
import PaperLib.InformationTheory.Coding.EntropyTail
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hassani–Alishahi–Urbanke Moment Bound and Binomial Entropy Tail Inequalities

This module formalizes the $1/2$-moment bound for the Hassani–Alishahi–Urbanke (HAU) weight, the
resulting $1/4$-power Markov bound and sharp recursive logarithmic tail bound for `hauProcess`,
half-scaling comparison inequalities for `hauProcess`, linear and double-exponential binomial
entropy tail bounds for `onesCount` and `zerosCount`, and the combined conditional polarization
tail estimates (both non-strict and strict) used in Appendix A of Hashemi, Mondelli, Fazeli,
Vardy, Cioffi, and Goldsmith, *Parallelism versus Latency in Simplified Successive-Cancellation
Decoding of Polar Codes* (`arXiv:2012.13378v1`).

All results in this module hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_13378.sum_two_rpow_hauWeight_div_two_le`,
  `Papers.arxiv_2012_13378.sum_two_rpow_hauWeight_div_two_div_le`: fundamental $1/2$-moment
  bound $\sum_{b \in \{0,1\}^n} 2^{w(b)/2} \le \frac{1}{2(\sqrt{2}-1)^2}\,2^n$ and its normalized
  form.
- `Papers.arxiv_2012_13378.card_hauProcess_gt_div_le_quarter_pow`: $1/4$-power Markov tail
  bound on the fraction of bit paths exceeding $2^{-2^{\mathrm{onesCount}(b)}}$.
- `Papers.arxiv_2012_13378.hauConst`, `Papers.arxiv_2012_13378.hauConst_def`,
  `Papers.arxiv_2012_13378.hauConst_pos`, `Papers.arxiv_2012_13378.hau_lemma22_bound`:
  the universal constant $c_2 = 2 / (\sqrt{2} - 1)^2$ and the Hassani–Alishahi–Urbanke lower tail
  bound $1 - c_2 x (1 - \log_2 x)$.
- `Papers.arxiv_2012_13378.hauProcess_le_half_mul_of_le_half_mul`,
  `Papers.arxiv_2012_13378.hauProcess_lt_two_rpow_neg_of_le_half_mul`: half-scaling comparison
  $\mathrm{hauProcess}(x, b) \le \frac{1}{2}\mathrm{hauProcess}(y, b)$ when $0 \le x \le y / 2$
  and strict double-exponential threshold consequence.
- `Papers.arxiv_2012_13378.card_onesCount_le_floor_div_le`,
  `Papers.arxiv_2012_13378.card_zerosCount_le_floor_div_le`,
  `Papers.arxiv_2012_13378.card_onesCount_exp_tail_div_le`,
  `Papers.arxiv_2012_13378.card_zerosCount_exp_tail_div_le`: linear-count and
  double-exponential binomial entropy tail bounds bounded by $2^{-n_1(1 - h_2(\epsilon))}$.
- `Papers.arxiv_2012_13378.hau_combined_tail_bound`,
  `Papers.arxiv_2012_13378.hau_combined_strict_tail_bound`: non-strict ($x \le 2^{-n_0}$) and
  strict ($x \le 2^{-(n_0 + 1)}$) combined conditional polarization tail bounds.

## Source correspondence

- `Papers.arxiv_2012_13378.hauConst`, `Papers.arxiv_2012_13378.hau_lemma22_bound` ↔
  `\eqref{eq:lemma22}` (Equation (27), Appendix A).
- `Papers.arxiv_2012_13378.hauProcess_le_half_mul_of_le_half_mul`,
  `Papers.arxiv_2012_13378.hauProcess_lt_two_rpow_neg_of_le_half_mul` ↔ `\eqref{eq:tildeYY}`
  (Equation (36), Appendix A).
- `Papers.arxiv_2012_13378.card_onesCount_le_floor_div_le`,
  `Papers.arxiv_2012_13378.card_zerosCount_le_floor_div_le`,
  `Papers.arxiv_2012_13378.card_onesCount_exp_tail_div_le`,
  `Papers.arxiv_2012_13378.card_zerosCount_exp_tail_div_le` ↔ `\eqref{eq:Zn0n12}` (Equation
  (29), Appendix A).
- `Papers.arxiv_2012_13378.hau_combined_tail_bound`,
  `Papers.arxiv_2012_13378.hau_combined_strict_tail_bound` ↔ `\eqref{eq:Zn0n1fin}`,
  `\eqref{eq:tildeYbd}`, `\eqref{eq:Yn0n1fin}` (Equations (30), (38), (39), Appendix A).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13378

/-! ### Part 1: Fundamental $1/2$-Moment Bound and Hassani–Alishahi–Urbanke Tail Inequality -/

private lemma sum_fin_succ_bool {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    (∑ b : Fin (n + 1) → Bool, f b) =
      (∑ b' : Fin n → Bool, f (Fin.cons true b')) +
        (∑ b' : Fin n → Bool, f (Fin.cons false b')) := by
  have heq := (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)) f).symm
  rw [heq, Fintype.sum_prod_type, Fintype.sum_bool]; rfl

private lemma one_lt_sqrt_two : 1 < Real.sqrt 2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  have h4 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma two_mul_sq_sqrt_two_sub_one_lt_one : 2 * (Real.sqrt 2 - 1) ^ 2 < 1 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h25_lt : (5 : ℝ) < 4 * Real.sqrt 2 := by
    have : (5 : ℝ) ^ 2 < (4 * Real.sqrt 2) ^ 2 := by rw [mul_pow, hsq2]; norm_num
    nlinarith [one_lt_sqrt_two]
  nlinarith

/-- Fundamental $1/2$-moment bound for the HAU weight:
$$\sum_{b \in \{0, 1\}^n} 2^{\mathrm{hauWeight}(b) / 2}
  \le \frac{1}{2(\sqrt{2} - 1)^2} \cdot 2^n.$$ -/
theorem sum_two_rpow_hauWeight_div_two_le (n : ℕ) :
    (∑ b : Fin n → Bool, (2 : ℝ) ^ (hauWeight b / 2)) ≤
      (1 / (2 * (Real.sqrt 2 - 1) ^ 2)) * (2 : ℝ) ^ n := by
  set C₀ : ℝ := 1 / (2 * (Real.sqrt 2 - 1) ^ 2)
  have hsub_pos : 0 < Real.sqrt 2 - 1 := by linarith [one_lt_sqrt_two]
  have hdenom_pos : 0 < 2 * (Real.sqrt 2 - 1) ^ 2 := by positivity
  have hC₀_pos : 0 < C₀ := div_pos zero_lt_one hdenom_pos
  induction n with
  | zero =>
    simp only [hauWeight_zero, zero_div, Real.rpow_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_zero, one_smul, mul_one]
    rw [le_div_iff₀ hdenom_pos, one_mul]
    exact two_mul_sq_sqrt_two_sub_one_lt_one.le
  | succ n ih =>
    rw [sum_fin_succ_bool]
    set s : ℝ := (2 - Real.sqrt 2) * C₀
    have hs_pos : 0 < s := mul_pos (by linarith [sqrt_two_lt_two]) hC₀_pos
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs_sq : s ^ 2 = C₀ := by
      dsimp [s, C₀]
      have hfactor : (2 - Real.sqrt 2) ^ 2 = 2 * (Real.sqrt 2 - 1) ^ 2 := by nlinarith [hsq2]
      rw [mul_pow, hfactor]; field_simp [hdenom_pos.ne']
    have htrue_term : ∀ b' : Fin n → Bool,
        (2 : ℝ) ^ (hauWeight (Fin.cons true b') / 2) * (2 * s) ≤
          (2 : ℝ) ^ (hauWeight b' / 2) + C₀ := fun b' ↦ by
      have hcons : hauWeight (Fin.cons true b') = hauWeight b' / 2 := by simp [hauWeight_succ]
      rw [hcons]
      set v : ℝ := (2 : ℝ) ^ (hauWeight b' / 2 / 2)
      have hv_sq : v ^ 2 = (2 : ℝ) ^ (hauWeight b' / 2) := by
        dsimp [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      nlinarith [hv_sq, hs_sq, sq_nonneg (v - s)]
    have htrue_sum :
        (∑ b' : Fin n → Bool, (2 : ℝ) ^ (hauWeight (Fin.cons true b') / 2)) ≤
          s * (2 : ℝ) ^ n := by
      have h1 : (∑ b' : Fin n → Bool, (2 : ℝ) ^ (hauWeight (Fin.cons true b') / 2)) * (2 * s) ≤
          (∑ b' : Fin n → Bool, (2 : ℝ) ^ (hauWeight b' / 2)) + (2 : ℝ) ^ n * C₀ := by
        rw [Finset.sum_mul]
        refine (Finset.sum_le_sum fun b' _ ↦ htrue_term b').trans_eq ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h2 : (∑ b' : Fin n → Bool, (2 : ℝ) ^ (hauWeight (Fin.cons true b') / 2)) * (2 * s) ≤
          2 * s ^ 2 * (2 : ℝ) ^ n := by
        calc (∑ b' : Fin n → Bool, (2 : ℝ) ^ (hauWeight (Fin.cons true b') / 2)) * (2 * s)
          _ ≤ C₀ * (2 : ℝ) ^ n + (2 : ℝ) ^ n * C₀ := by linarith [h1, ih]
          _ = 2 * s ^ 2 * (2 : ℝ) ^ n := by rw [hs_sq]; ring
      nlinarith [h2, hs_pos]
    have hfalse_sum : (∑ b' : Fin n → Bool, (2 : ℝ) ^ (hauWeight (Fin.cons false b') / 2)) ≤
        Real.sqrt 2 * C₀ * (2 : ℝ) ^ n := by
      have hcongr : (∑ b' : Fin n → Bool, (2 : ℝ) ^ (hauWeight (Fin.cons false b') / 2)) =
          Real.sqrt 2 * ∑ b' : Fin n → Bool, (2 : ℝ) ^ (hauWeight b' / 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
        have hcons : hauWeight (Fin.cons false b') = 1 + hauWeight b' := by simp [hauWeight_succ]
        rw [hcons, add_div, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.sqrt_eq_rpow]
      rw [hcongr]; nlinarith [ih, one_lt_sqrt_two]
    calc (∑ b' : Fin n → Bool, (2 : ℝ) ^ (hauWeight (Fin.cons true b') / 2)) +
          (∑ b' : Fin n → Bool, (2 : ℝ) ^ (hauWeight (Fin.cons false b') / 2))
      _ ≤ s * (2 : ℝ) ^ n + Real.sqrt 2 * C₀ * (2 : ℝ) ^ n := add_le_add htrue_sum hfalse_sum
      _ = C₀ * (2 : ℝ) ^ (n + 1) := by dsimp [s]; ring

/-- Normalized $1/2$-moment bound for the HAU weight:
$$\frac{1}{2^n} \sum_{b \in \{0, 1\}^n} 2^{\mathrm{hauWeight}(b) / 2}
  \le \frac{1}{2(\sqrt{2} - 1)^2}.$$ -/
theorem sum_two_rpow_hauWeight_div_two_div_le (n : ℕ) :
    (∑ b : Fin n → Bool, (2 : ℝ) ^ (hauWeight b / 2)) / (2 : ℝ) ^ n ≤
      1 / (2 * (Real.sqrt 2 - 1) ^ 2) :=
  (div_le_iff₀ (by positivity)).mpr (sum_two_rpow_hauWeight_div_two_le n)

/-- The $1/4$-power Markov upper bound on the tail fraction of the HAU bounding process: for all
$x \ge 0$ and $n_1 \in \mathbb{N}$, the fraction of $b \in \{0, 1\}^{n_1}$ with
$2^{-2^{\mathrm{onesCount}(b)}} < \mathrm{hauProcess}(x, b)$ is at most
$\frac{2^{1/4}}{2(\sqrt{2} - 1)^2}\,x^{1/4}$. -/
theorem card_hauProcess_gt_div_le_quarter_pow {n₁ : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
        (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ)) < hauProcess x b).card : ℝ) / (2 : ℝ) ^ n₁ ≤
      ((2 : ℝ) ^ (1 / 4 : ℝ) / (2 * (Real.sqrt 2 - 1) ^ 2)) * x ^ (1 / 4 : ℝ) := by
  set S := Finset.univ.filter fun b : Fin n₁ → Bool ↦
    (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ)) < hauProcess x b
  have hpoint : ∀ b ∈ S, (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) *
      (2 : ℝ) ^ (hauWeight b / 2) := fun b hb ↦ by
    rw [Finset.mem_filter] at hb
    have h1 : (1 : ℝ) < 2 * x * (2 : ℝ) ^ hauWeight b := by
      linarith [(two_rpow_neg_lt_hauProcess_iff hx b).mp hb.2]
    have h2 : (1 : ℝ) ≤ (2 * x * (2 : ℝ) ^ hauWeight b) ^ (1 / 4 : ℝ) := by
      simpa using Real.rpow_le_rpow zero_le_one h1.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h3 : (2 * x * (2 : ℝ) ^ hauWeight b) ^ (1 / 4 : ℝ) =
        (2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (hauWeight b / 4) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hx,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
    have h4 : (2 : ℝ) ^ (hauWeight b / 4) ≤ (2 : ℝ) ^ (hauWeight b / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hauWeight_nonneg b])
    exact (by linarith : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) *
      (2 : ℝ) ^ (hauWeight b / 4)).trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have hsum_S : (S.card : ℝ) ≤ ((2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) *
      ∑ b : Fin n₁ → Bool, (2 : ℝ) ^ (hauWeight b / 2) := by
    calc (S.card : ℝ) = ∑ _b ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ b ∈ S, ((2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (hauWeight b / 2)) :=
        Finset.sum_le_sum hpoint
      _ ≤ ∑ b : Fin n₁ → Bool,
            ((2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (hauWeight b / 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
      _ = ((2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) *
            ∑ b : Fin n₁ → Bool, (2 : ℝ) ^ (hauWeight b / 2) := by rw [← Finset.mul_sum]
  rw [div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left (sum_two_rpow_hauWeight_div_two_le n₁)
    (by positivity : 0 ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ))
  exact (hsum_S.trans hmul).trans_eq (by ring)

/-- The universal constant $c_2 = \frac{2}{(\sqrt{2} - 1)^2}$ in the Hassani–Alishahi–Urbanke tail
bound. -/
noncomputable def hauConst : ℝ :=
  2 / (Real.sqrt 2 - 1) ^ 2

/-- Definitional expansion of `hauConst` as $2 / (\sqrt{2} - 1)^2$. -/
theorem hauConst_def : hauConst = 2 / (Real.sqrt 2 - 1) ^ 2 := by rfl

/-- Strict positivity of `hauConst`. -/
theorem hauConst_pos : 0 < hauConst := by
  rw [hauConst_def]
  have hsub : 0 < Real.sqrt 2 - 1 := by linarith [one_lt_sqrt_two]
  positivity

private lemma one_lt_quarter_hauConst : 1 < hauConst / 4 := by
  rw [hauConst_def]
  have hsub : 0 < Real.sqrt 2 - 1 := by linarith [one_lt_sqrt_two]
  rw [div_div, lt_div_iff₀ (by positivity), one_mul]
  linarith [two_mul_sq_sqrt_two_sub_one_lt_one]

private lemma card_filter_hauWeight_gt_le (n₁ : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
        1 / 2 < x * (2 : ℝ) ^ hauWeight b).card : ℝ) ≤
      hauConst * x * (1 - Real.logb 2 x) * (2 : ℝ) ^ n₁ := by
  have hC₀ : 1 / (2 * (Real.sqrt 2 - 1) ^ 2) = hauConst / 4 := by
    have h0 : 0 < Real.sqrt 2 - 1 := by linarith [one_lt_sqrt_two]
    have hsub : (Real.sqrt 2 - 1) ^ 2 ≠ 0 := by positivity
    rw [hauConst_def]; field_simp [hsub]; ring
  have h4 : 4 < hauConst := by linarith [one_lt_quarter_hauConst]
  induction n₁ generalizing x with
  | zero =>
    have hlog_neg : Real.logb 2 x < 0 := Real.logb_neg (by norm_num : (1 : ℝ) < 2) hx0 hx1
    by_cases hx_half : x ≤ 1 / 2
    · have hemp : (Finset.univ.filter fun b : Fin 0 → Bool ↦
          1 / 2 < x * (2 : ℝ) ^ hauWeight b) = ∅ := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt, hauWeight_zero, Real.rpow_zero, mul_one]
        exact hx_half
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      have hpos1 : 0 < hauConst := hauConst_pos
      have hpos2 : 0 < 1 - Real.logb 2 x := by linarith
      positivity
    · push Not at hx_half
      have hcard_le : ((Finset.univ.filter fun b : Fin 0 → Bool ↦
          1 / 2 < x * (2 : ℝ) ^ hauWeight b).card : ℝ) ≤ 1 := by
        have h := Finset.card_filter_le (Finset.univ : Finset (Fin 0 → Bool))
          (fun b ↦ 1 / 2 < x * (2 : ℝ) ^ hauWeight b)
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, pow_zero] at h
        exact_mod_cast h
      have hcx : 1 ≤ hauConst * x := by nlinarith [h4, hx_half]
      have hlog1 : 1 ≤ 1 - Real.logb 2 x := by linarith
      exact hcard_le.trans (by rw [pow_zero, mul_one]; nlinarith)
  | succ n ih =>
    have hlog_neg : Real.logb 2 x < 0 := Real.logb_neg (by norm_num : (1 : ℝ) < 2) hx0 hx1
    by_cases hx_quarter : 1 / 4 ≤ x
    · have hcard_le : ((Finset.univ.filter fun b : Fin (n + 1) → Bool ↦
          1 / 2 < x * (2 : ℝ) ^ hauWeight b).card : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        have h := Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1) → Bool))
          (fun b ↦ 1 / 2 < x * (2 : ℝ) ^ hauWeight b)
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h
        exact_mod_cast h
      have hcx : 1 ≤ hauConst * x := by nlinarith [h4, hx_quarter]
      have hge1 : 1 ≤ hauConst * x * (1 - Real.logb 2 x) := by nlinarith
      exact hcard_le.trans
        (by simpa using mul_le_mul_of_nonneg_right hge1 (by positivity : 0 ≤ (2 : ℝ) ^ (n + 1)))
    · push Not at hx_quarter
      have hsplit : ((Finset.univ.filter fun b : Fin (n + 1) → Bool ↦
            1 / 2 < x * (2 : ℝ) ^ hauWeight b).card : ℝ) =
          ((Finset.univ.filter fun b' : Fin n → Bool ↦
              1 / 2 < x * (2 : ℝ) ^ (hauWeight b' / 2)).card : ℝ) +
            ((Finset.univ.filter fun b' : Fin n → Bool ↦
              1 / 2 < (2 * x) * (2 : ℝ) ^ hauWeight b').card : ℝ) := by
        classical
        have hsum : ((Finset.univ.filter fun b : Fin (n + 1) → Bool ↦
              1 / 2 < x * (2 : ℝ) ^ hauWeight b).card : ℝ) =
            ∑ b : Fin (n + 1) → Bool,
              if 1 / 2 < x * (2 : ℝ) ^ hauWeight b then (1 : ℝ) else 0 := by
          simp
        rw [hsum, sum_fin_succ_bool]
        have htrue : (∑ b' : Fin n → Bool,
            if 1 / 2 < x * (2 : ℝ) ^ hauWeight (Fin.cons true b') then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun b' : Fin n → Bool ↦
              1 / 2 < x * (2 : ℝ) ^ (hauWeight b' / 2)).card : ℝ) := by simp [hauWeight_succ]
        have hfalse : (∑ b' : Fin n → Bool,
            if 1 / 2 < x * (2 : ℝ) ^ hauWeight (Fin.cons false b') then (1 : ℝ) else 0) =
            ((Finset.univ.filter fun b' : Fin n → Bool ↦
              1 / 2 < (2 * x) * (2 : ℝ) ^ hauWeight b').card : ℝ) := by
          have hcongr : ∀ b' : Fin n → Bool,
              x * (2 : ℝ) ^ hauWeight (Fin.cons false b') =
                (2 * x) * (2 : ℝ) ^ hauWeight b' := fun b' ↦ by
            have hcons : hauWeight (Fin.cons false b') = 1 + hauWeight b' := by
              simp [hauWeight_succ]
            rw [hcons, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
          simp [hcongr]
        rw [htrue, hfalse]
      have hmarkov : ((Finset.univ.filter fun b' : Fin n → Bool ↦
            1 / 2 < x * (2 : ℝ) ^ (hauWeight b' / 2)).card : ℝ) ≤
          2 * x * ((hauConst / 4) * (2 : ℝ) ^ n) := by
        set S₁ := Finset.univ.filter fun b' : Fin n → Bool ↦
          1 / 2 < x * (2 : ℝ) ^ (hauWeight b' / 2)
        have hpt : ∀ b' ∈ S₁, (1 : ℝ) ≤ 2 * x * (2 : ℝ) ^ (hauWeight b' / 2) := fun b' hb' ↦ by
          rw [Finset.mem_filter] at hb'; linarith [hb'.2]
        have hmom := sum_two_rpow_hauWeight_div_two_le n; rw [hC₀] at hmom
        calc (S₁.card : ℝ) = ∑ _b' ∈ S₁, (1 : ℝ) := by simp
          _ ≤ ∑ b' ∈ S₁, (2 * x * (2 : ℝ) ^ (hauWeight b' / 2)) := Finset.sum_le_sum hpt
          _ ≤ ∑ b' : Fin n → Bool, (2 * x * (2 : ℝ) ^ (hauWeight b' / 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ by positivity)
          _ = 2 * x * ∑ b' : Fin n → Bool, (2 : ℝ) ^ (hauWeight b' / 2) := by
            rw [← Finset.mul_sum]
          _ ≤ 2 * x * ((hauConst / 4) * (2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hmom (by positivity)
      have hih := ih (by linarith : 0 < 2 * x) (by linarith : 2 * x < 1)
      have hlog2x : Real.logb 2 (2 * x) = 1 + Real.logb 2 x := by
        have hlog2 : Real.logb 2 2 = 1 := div_self (Real.log_pos (by norm_num)).ne'
        rw [Real.logb_mul (by norm_num) hx0.ne', hlog2]
      rw [hsplit]; rw [hlog2x] at hih
      rw [show (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n by ring]
      have hpos_pow : 0 < (2 : ℝ) ^ n := by positivity
      nlinarith

/-- **Hassani–Alishahi–Urbanke tail bound**: for any $x \in (0, 1)$ and $n_1 \in \mathbb{N}$, the
fraction of bit paths $b \in \{0, 1\}^{n_1}$ for which
$\mathrm{hauProcess}(x, b) \le 2^{-2^{\mathrm{onesCount}(b)}}$ is at least
$1 - c_2 x (1 - \log_2 x)$, where $c_2 = \mathrm{hauConst} = \frac{2}{(\sqrt{2} - 1)^2}$. -/
theorem hau_lemma22_bound {n₁ : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 - hauConst * x * (1 - Real.logb 2 x) ≤
      ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
        hauProcess x b ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ))).card : ℝ) /
        (2 : ℝ) ^ n₁ := by
  have hcompl_card :
      ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
          hauProcess x b ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ))).card : ℝ) +
        ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
          1 / 2 < x * (2 : ℝ) ^ hauWeight b).card : ℝ) = (2 : ℝ) ^ n₁ := by
    have hfilter_eq :
        (Finset.univ.filter fun b : Fin n₁ → Bool ↦ 1 / 2 < x * (2 : ℝ) ^ hauWeight b) =
          (Finset.univ.filter fun b : Fin n₁ → Bool ↦
            ¬(hauProcess x b ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ)))) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hauProcess_le_two_rpow_neg_iff hx0.le b, not_le]
    rw [hfilter_eq]
    have hnat := Finset.card_filter_add_card_filter_not
      (fun b : Fin n₁ → Bool ↦ hauProcess x b ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ)))
      (s := Finset.univ)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hnat
    exact_mod_cast hnat
  rw [le_div_iff₀ (by positivity)]
  linarith [card_filter_hauWeight_gt_le n₁ hx0 hx1, hcompl_card]

/-- Half-scaling comparison for `hauProcess`: whenever $0 \le x \le y / 2$, every bit path
$b \in \{0, 1\}^{n_1}$ satisfies
$\mathrm{hauProcess}(x, b) \le \frac{1}{2}\,\mathrm{hauProcess}(y, b)$. -/
theorem hauProcess_le_half_mul_of_le_half_mul {n₁ : ℕ} {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y / 2) (b : Fin n₁ → Bool) :
    hauProcess x b ≤ (1 / 2) * hauProcess y b := by
  have hy0 : 0 ≤ y := by linarith
  rw [hauProcess_eq_mul_two_rpow_hauWeight_pow x b, hauProcess_eq_mul_two_rpow_hauWeight_pow y b]
  have hw_pos : 0 < (2 : ℝ) ^ hauWeight b := by positivity
  have hmul : x * (2 : ℝ) ^ hauWeight b ≤ (1 / 2) * (y * (2 : ℝ) ^ hauWeight b) := by
    calc x * (2 : ℝ) ^ hauWeight b
      _ ≤ (y / 2) * (2 : ℝ) ^ hauWeight b := mul_le_mul_of_nonneg_right hxy hw_pos.le
      _ = (1 / 2) * (y * (2 : ℝ) ^ hauWeight b) := by ring
  have hhalf_pow : (1 / 2 : ℝ) ^ (2 ^ onesCount b) ≤ 1 / 2 := by
    have h1 : 1 ≤ 2 ^ onesCount b := Nat.one_le_two_pow
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h1
  have hy_pow_nn : 0 ≤ (y * (2 : ℝ) ^ hauWeight b) ^ (2 ^ onesCount b) := by positivity
  calc (x * (2 : ℝ) ^ hauWeight b) ^ (2 ^ onesCount b)
    _ ≤ ((1 / 2) * (y * (2 : ℝ) ^ hauWeight b)) ^ (2 ^ onesCount b) :=
      pow_le_pow_left₀ (by positivity) hmul (2 ^ onesCount b)
    _ = (1 / 2 : ℝ) ^ (2 ^ onesCount b) * (y * (2 : ℝ) ^ hauWeight b) ^ (2 ^ onesCount b) :=
      mul_pow _ _ _
    _ ≤ (1 / 2) * (y * (2 : ℝ) ^ hauWeight b) ^ (2 ^ onesCount b) :=
      mul_le_mul_of_nonneg_right hhalf_pow hy_pow_nn

/-- Strict double-exponential threshold under half-scaling: if $0 \le x \le y / 2$ and
$\mathrm{hauProcess}(y, b) \le 2^{-2^{\mathrm{onesCount}(b)}}$, then
$\mathrm{hauProcess}(x, b) < 2^{-2^{\mathrm{onesCount}(b)}}$. -/
theorem hauProcess_lt_two_rpow_neg_of_le_half_mul {n₁ : ℕ} {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y / 2) {b : Fin n₁ → Bool}
    (hb : hauProcess y b ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ))) :
    hauProcess x b < (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ)) := by
  have hpos : 0 < (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ)) := by positivity
  linarith [hauProcess_le_half_mul_of_le_half_mul hx0 hxy b]

/-! ### Part 2: Binomial Entropy Tail Bounds for `onesCount` and `zerosCount` -/

private def supportEquivFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun b := Finset.univ.filter fun i : Fin n ↦ b i = true
  invFun s i := decide (i ∈ s)
  left_inv b := by funext i; simp
  right_inv s := by ext i; simp

private lemma card_onesCount_eq_choose (n j : ℕ) :
    (Finset.univ.filter fun b : Fin n → Bool ↦ onesCount b = j).card = n.choose j := by
  have hmap : Finset.map (supportEquivFinset n).toEmbedding
      (Finset.univ.filter fun b : Fin n → Bool ↦ onesCount b = j) =
      Finset.powersetCard j (Finset.univ : Finset (Fin n)) := by
    ext s
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_powersetCard, Finset.subset_univ, onesCount_def]
    refine ⟨by rintro ⟨b, rfl, rfl⟩; rfl, fun hs ↦ ⟨(supportEquivFinset n).symm s, ?_,
      (supportEquivFinset n).apply_symm_apply s⟩⟩
    change ((supportEquivFinset n) ((supportEquivFinset n).symm s)).card = j
    rw [(supportEquivFinset n).apply_symm_apply, hs]
  rw [← Finset.card_map (supportEquivFinset n).toEmbedding, hmap,
    Finset.card_powersetCard, Finset.card_fin]

private lemma card_onesCount_le_eq_hammingBallVolume (n r : ℕ) :
    (Finset.univ.filter fun b : Fin n → Bool ↦ onesCount b ≤ r).card =
      TauCeti.hammingBallVolume 2 n r := by
  rw [TauCeti.hammingBallVolume_def]
  have hbiUnion : (Finset.univ.filter fun b : Fin n → Bool ↦ onesCount b ≤ r) =
      (Finset.range (r + 1)).biUnion
        (fun j ↦ Finset.univ.filter fun b : Fin n → Bool ↦ onesCount b = j) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun h ↦ ⟨onesCount b, h, rfl⟩, fun ⟨j, hj, hEq⟩ ↦ hEq ▸ hj⟩
  rw [hbiUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [card_onesCount_eq_choose]; simp
  · intro j₁ _ j₂ _ hne
    exact Finset.disjoint_filter.mpr fun b _ h1 h2 ↦ hne (h1.symm.trans h2)

/-- Linear-count binomial entropy tail bound for `onesCount`: for any $\epsilon \in [0, 1/2]$ and
$n_1 \in \mathbb{N}$, the fraction of $b \in \{0, 1\}^{n_1}$ with
$\mathrm{onesCount}(b) \le \epsilon n_1$ is at most $2^{-n_1(1 - h_2(\epsilon))}$. -/
theorem card_onesCount_le_floor_div_le {n₁ : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
        (onesCount b : ℝ) ≤ ε * (n₁ : ℝ)).card : ℝ) / (2 : ℝ) ^ n₁ ≤
      (2 : ℝ) ^ (-(n₁ : ℝ) * (1 - binEntropyBaseTwo ε)) := by
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · simp
  · have hfilt : (Finset.univ.filter fun b : Fin n₁ → Bool ↦
          (onesCount b : ℝ) ≤ ε * (n₁ : ℝ)) =
        (Finset.univ.filter fun b : Fin n₁ → Bool ↦ onesCount b ≤ ⌊ε * (n₁ : ℝ)⌋₊) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Nat.le_floor_iff (mul_nonneg hε0 (Nat.cast_nonneg n₁))).symm
    have hprob : ((TauCeti.hammingBallVolume 2 n₁ ⌊ε * (n₁ : ℝ)⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ n₁ =
        TauCeti.binomLeTailProb n₁ (1 - 1 / ((2 : ℕ) : ℝ)) ε := by
      simpa using (TauCeti.binomLeTailProb_eq_hammingBallVolume_div
        (s := 2) (N := n₁) (δ := ε) (by decide) hε0 (by linarith)).symm
    have hbd := TauCeti.binomLeTailProb_le_rpow_qaryEntropyBase
      (s := 2) (N := n₁) (δ := ε) (by decide) hn₁ hε0 (by norm_num; exact hε1)
    rw [hfilt, card_onesCount_le_eq_hammingBallVolume, hprob, binEntropyBaseTwo_def]
    simpa using hbd

/-- Linear-count binomial entropy tail bound for `zerosCount`: for any $\epsilon \in [0, 1/2]$ and
$n_1 \in \mathbb{N}$, the fraction of $b \in \{0, 1\}^{n_1}$ with
$\mathrm{zerosCount}(b) \le \epsilon n_1$ is at most $2^{-n_1(1 - h_2(\epsilon))}$. -/
theorem card_zerosCount_le_floor_div_le {n₁ : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
        (zerosCount b : ℝ) ≤ ε * (n₁ : ℝ)).card : ℝ) / (2 : ℝ) ^ n₁ ≤
      (2 : ℝ) ^ (-(n₁ : ℝ) * (1 - binEntropyBaseTwo ε)) := by
  let negEquiv : (Fin n₁ → Bool) ≃ (Fin n₁ → Bool) :=
    { toFun := fun b i ↦ !b i, invFun := fun b i ↦ !b i,
      left_inv := fun b ↦ by funext i; simp, right_inv := fun b ↦ by funext i; simp }
  have hmap : Finset.map negEquiv.toEmbedding
      (Finset.univ.filter fun b : Fin n₁ → Bool ↦ (zerosCount b : ℝ) ≤ ε * (n₁ : ℝ)) =
      (Finset.univ.filter fun b : Fin n₁ → Bool ↦ (onesCount b : ℝ) ≤ ε * (n₁ : ℝ)) := by
    ext b; simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨by rintro ⟨b', hle, rfl⟩; simpa [negEquiv, onesCount_not] using hle,
      fun hle ↦ ⟨negEquiv b, ?_, negEquiv.apply_symm_apply b⟩⟩
    have hzeros : zerosCount (negEquiv b) = onesCount b := zerosCount_not b
    rwa [hzeros]
  rw [← Finset.card_map negEquiv.toEmbedding, hmap]
  exact card_onesCount_le_floor_div_le hε0 hε1

/-- Double-exponential binomial entropy tail bound for `onesCount`: for any
$\epsilon \in (0, 1/2)$ and $n_1 \in \mathbb{N}$, the fraction of $b \in \{0, 1\}^{n_1}$ with
$2^{-2^{n_1\epsilon}} < 2^{-2^{\mathrm{onesCount}(b)}}$ is at most
$2^{-n_1(1 - h_2(\epsilon))}$. -/
theorem card_onesCount_exp_tail_div_le {n₁ : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
        (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε)) <
          (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ))).card : ℝ) / (2 : ℝ) ^ n₁ ≤
      (2 : ℝ) ^ (-(n₁ : ℝ) * (1 - binEntropyBaseTwo ε)) := by
  have hsub : (Finset.univ.filter fun b : Fin n₁ → Bool ↦
        (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε)) <
          (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ))) ⊆
      (Finset.univ.filter fun b : Fin n₁ → Bool ↦ (onesCount b : ℝ) ≤ ε * (n₁ : ℝ)) := by
    intro b hb; rw [Finset.mem_filter] at hb ⊢; refine ⟨hb.1, ?_⟩
    have h1 := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hb.2
    have h2 := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp (neg_lt_neg_iff.mp h1)
    linarith
  have hcard : ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
        (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε)) <
          (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ))).card : ℝ) ≤
      ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
        (onesCount b : ℝ) ≤ ε * (n₁ : ℝ)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact (div_le_div_of_nonneg_right hcard (by positivity)).trans
    (card_onesCount_le_floor_div_le hε0.le hε1.le)

/-- Double-exponential binomial entropy tail bound for `zerosCount`: for any
$\epsilon \in (0, 1/2)$ and $n_1 \in \mathbb{N}$, the fraction of $b \in \{0, 1\}^{n_1}$ with
$2^{-2^{n_1\epsilon}} < 2^{-2^{\mathrm{zerosCount}(b)}}$ is at most
$2^{-n_1(1 - h_2(\epsilon))}$. -/
theorem card_zerosCount_exp_tail_div_le {n₁ : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
        (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε)) <
          (2 : ℝ) ^ (-(2 : ℝ) ^ (zerosCount b : ℝ))).card : ℝ) / (2 : ℝ) ^ n₁ ≤
      (2 : ℝ) ^ (-(n₁ : ℝ) * (1 - binEntropyBaseTwo ε)) := by
  have hsub : (Finset.univ.filter fun b : Fin n₁ → Bool ↦
        (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε)) <
          (2 : ℝ) ^ (-(2 : ℝ) ^ (zerosCount b : ℝ))) ⊆
      (Finset.univ.filter fun b : Fin n₁ → Bool ↦ (zerosCount b : ℝ) ≤ ε * (n₁ : ℝ)) := by
    intro b hb; rw [Finset.mem_filter] at hb ⊢; refine ⟨hb.1, ?_⟩
    have h1 := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hb.2
    have h2 := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp (neg_lt_neg_iff.mp h1)
    linarith
  have hcard : ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
        (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε)) <
          (2 : ℝ) ^ (-(2 : ℝ) ^ (zerosCount b : ℝ))).card : ℝ) ≤
      ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
        (zerosCount b : ℝ) ≤ ε * (n₁ : ℝ)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact (div_le_div_of_nonneg_right hcard (by positivity)).trans
    (card_zerosCount_le_floor_div_le hε0.le hε1.le)

/-! ### Part 3: Combined Conditional Polarization Tail Bounds -/

/-- Combined two-term conditional polarization tail bound: for any $n_0, n_1 \in \mathbb{N}$,
$\mu \ge 2$, $\epsilon \in (0, 1/2)$, and $x \in [0, 2^{-n_0}]$, the fraction of bit paths
$b \in \{0, 1\}^{n_1}$ satisfying $\mathrm{hauProcess}(x, b) \le 2^{-2^{n_1\epsilon}}$ is at least
$1 - c_2 \frac{\sqrt{2}}{\ln 2} 2^{-n_0 / \mu} - 2^{-n_1(1 - h_2(\epsilon))}$. -/
theorem hau_combined_tail_bound {n₀ n₁ : ℕ} {μ ε x : ℝ}
    (hμ : 2 ≤ μ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hx0 : 0 ≤ x) (hxn₀ : x ≤ (2 : ℝ) ^ (-(n₀ : ℝ))) :
    1 - hauConst * (Real.sqrt 2 / Real.log 2) * (2 : ℝ) ^ (-(n₀ : ℝ) / μ) -
        (2 : ℝ) ^ (-(n₁ : ℝ) * (1 - binEntropyBaseTwo ε)) ≤
      ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
        hauProcess x b ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε))).card : ℝ) /
        (2 : ℝ) ^ n₁ := by
  have hnonneg : 0 ≤ ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
      hauProcess x b ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε))).card : ℝ) / (2 : ℝ) ^ n₁ := by
    positivity
  have hstep_n₀ : ((1 : ℝ) + (n₀ : ℝ)) * (2 : ℝ) ^ (-(n₀ : ℝ)) ≤
      (Real.sqrt 2 / Real.log 2) * (2 : ℝ) ^ (-(n₀ : ℝ) / μ) := by
    have h2 : (2 : ℝ) ^ (-(n₀ : ℝ) / 2) ≤ (2 : ℝ) ^ (-(n₀ : ℝ) / μ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg n₀) (by norm_num) hμ
      rw [neg_div, neg_div]; linarith
    exact (one_add_mul_two_pow_neg_le n₀).trans (mul_le_mul_of_nonneg_left h2
      (div_nonneg (Real.sqrt_nonneg 2) (Real.log_pos (by norm_num)).le))
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀
  · have h1 : (1 : ℝ) ≤ ((1 : ℝ) + ((0 : ℕ) : ℝ)) * (2 : ℝ) ^ (-((0 : ℕ) : ℝ)) := by norm_num
    have h2 := h1.trans hstep_n₀
    have h3 : (1 : ℝ) < hauConst := by linarith [one_lt_quarter_hauConst]
    have h4 : (1 : ℝ) ≤
        hauConst * (Real.sqrt 2 / Real.log 2) * (2 : ℝ) ^ (-((0 : ℕ) : ℝ) / μ) := by nlinarith
    have h5 : 0 ≤ (2 : ℝ) ^ (-(n₁ : ℝ) * (1 - binEntropyBaseTwo ε)) := by positivity
    linarith
  · set y : ℝ := (2 : ℝ) ^ (-(n₀ : ℝ))
    have hy0 : 0 < y := by positivity
    have hy1 : y < 1 := by
      have : (2 : ℝ) ^ (-(n₀ : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_neg_of_pos (Nat.cast_pos.mpr hn₀))
      rwa [Real.rpow_zero] at this
    have hlogy : y * (1 - Real.logb 2 y) = ((1 : ℝ) + (n₀ : ℝ)) * (2 : ℝ) ^ (-(n₀ : ℝ)) := by
      dsimp [y]; rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]; ring
    have hlemma22 := hau_lemma22_bound (n₁ := n₁) hy0 hy1
    have htail := card_onesCount_exp_tail_div_le (n₁ := n₁) hε0 hε1
    have hunion : (Finset.univ.filter fun b : Fin n₁ → Bool ↦
          hauProcess y b ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ))) ⊆
        (Finset.univ.filter fun b : Fin n₁ → Bool ↦
            hauProcess x b ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε))) ∪
          (Finset.univ.filter fun b : Fin n₁ → Bool ↦
            (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε)) <
              (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ))) := by
      intro b hb; rw [Finset.mem_filter] at hb
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hcmp : (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ)) ≤
          (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε))
      · exact Or.inl ⟨hb.1, (hauProcess_mono hx0 hxn₀ b).trans (hb.2.trans hcmp)⟩
      · exact Or.inr ⟨hb.1, lt_of_not_ge hcmp⟩
    have hcard_union : ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
          hauProcess y b ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ))).card : ℝ) ≤
        ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
            hauProcess x b ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε))).card : ℝ) +
          ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
            (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε)) <
              (2 : ℝ) ^ (-(2 : ℝ) ^ (onesCount b : ℝ))).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
    have hdiv_union := (div_le_div_of_nonneg_right hcard_union
      (by positivity : 0 ≤ (2 : ℝ) ^ n₁)).trans_eq (add_div _ _ _)
    have hmul_step : hauConst * (y * (1 - Real.logb 2 y)) ≤
        hauConst * ((Real.sqrt 2 / Real.log 2) * (2 : ℝ) ^ (-(n₀ : ℝ) / μ)) := by
      rw [hlogy]; exact mul_le_mul_of_nonneg_left hstep_n₀ hauConst_pos.le
    linarith

/-- Strict combined two-term conditional polarization tail bound: for any $n_0, n_1 \in \mathbb{N}$,
$\mu \ge 2$, $\epsilon \in (0, 1/2)$, and $x \in [0, 2^{-(n_0 + 1)}]$, the fraction of bit paths
$b \in \{0, 1\}^{n_1}$ satisfying $\mathrm{hauProcess}(x, b) < 2^{-2^{n_1\epsilon}}$ is at least
$1 - c_2 \frac{\sqrt{2}}{\ln 2} 2^{-n_0 / \mu} - 2^{-n_1(1 - h_2(\epsilon))}$. -/
theorem hau_combined_strict_tail_bound {n₀ n₁ : ℕ} {μ ε x : ℝ}
    (hμ : 2 ≤ μ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hx0 : 0 ≤ x) (hxn₀ : x ≤ (2 : ℝ) ^ (-((n₀ : ℝ) + 1))) :
    1 - hauConst * (Real.sqrt 2 / Real.log 2) * (2 : ℝ) ^ (-(n₀ : ℝ) / μ) -
        (2 : ℝ) ^ (-(n₁ : ℝ) * (1 - binEntropyBaseTwo ε)) ≤
      ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
        hauProcess x b < (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε))).card : ℝ) /
        (2 : ℝ) ^ n₁ := by
  set y : ℝ := (2 : ℝ) ^ (-(n₀ : ℝ))
  have hxy : x ≤ y / 2 := by
    refine hxn₀.trans_eq ?_
    dsimp [y]
    rw [show -((n₀ : ℝ) + 1) = -(n₀ : ℝ) + (-1 : ℝ) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num; ring
  have hsub : (Finset.univ.filter fun b : Fin n₁ → Bool ↦
        hauProcess y b ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε))) ⊆
      (Finset.univ.filter fun b : Fin n₁ → Bool ↦
        hauProcess x b < (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε))) := by
    intro b hb
    rw [Finset.mem_filter] at hb ⊢
    have ht_pos : 0 < (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε)) := by positivity
    exact ⟨hb.1, by linarith [hauProcess_le_half_mul_of_le_half_mul hx0 hxy b, hb.2]⟩
  have hcard : ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
        hauProcess y b ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε))).card : ℝ) ≤
      ((Finset.univ.filter fun b : Fin n₁ → Bool ↦
        hauProcess x b < (2 : ℝ) ^ (-(2 : ℝ) ^ ((n₁ : ℝ) * ε))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact (hau_combined_tail_bound hμ hε0 hε1 (by positivity) le_rfl).trans
    (div_le_div_of_nonneg_right hcard (by positivity))

end Papers.arxiv_2012_13378
