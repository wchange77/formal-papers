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
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Split-Depth Arithmetic and Two-Stage Log-Log Pruning Asymptotics

This module formalizes the tree-splitting depth $\lceil \log_2(2^n / P) \rceil$ separating the top
segment $\mathcal{F}_1$ from the bottom segment $\mathcal{F}_2$ of the decoding tree, together with
all real-analytic and iterated-logarithmic asymptotic threshold inequalities across the moderate,
large, and small parallelism regimes for Hashemi, Mondelli, Fazeli, Vardy, Cioffi, and Goldsmith,
*Parallelism versus Latency in Simplified Successive-Cancellation Decoding of Polar Codes*
(`arXiv:2012.13378v1`).

## Main declarations

- `Papers.arxiv_2012_13378.splitDepth`: the split depth $d = \lceil \log_2(2^n / P) \rceil$
  dividing the decoding tree into $\mathcal{F}_1$ and $\mathcal{F}_2$, with bounds
  `splitDepth_le`, `two_pow_sub_splitDepth_le`, `two_pow_splitDepth_le`, `logb_two_div_ge_one`,
  and `logb_two_logb_two_div_nonneg`.
- `Papers.arxiv_2012_13378.exists_nat_caseAC_top_pruning`: uniform two-stage iterated-logarithmic
  pruning parameter selection and $\mathcal{F}_1$ latency bound
  $(2 + \varepsilon / 2)(2^n / P)\log_2\log_2(2^n / P)$ for $1 \le P \le (2^n)^{99/100}$.
- `Papers.arxiv_2012_13378.exists_nat_caseA_bottom_dims`: split-depth and subtree-height bounds
  for $\mathcal{F}_2$ in the moderate parallelism regime
  $(2^n)^{1/(2\mu)} \le P \le (2^n)^{99/100}$.
- `Papers.arxiv_2012_13378.exists_nat_caseB_top_bound`: unpruned $\mathcal{F}_1$ latency bound
  $2^{d+1} + d(2^n / P) \le (2^n)^{1 - 1/\mu}$ in the high parallelism regime
  $(2^n)^{99/100} \le P$ with $2 P \le 2^n$.
- `Papers.arxiv_2012_13378.exists_nat_caseC_bottom_bound`: pruned $\mathcal{F}_2$ latency bound
  $c_3 (2^d)^{1 - 1/\mu}(2 P) \le (\varepsilon / 2)(2^n / P)\log_2\log_2(2^n / P)$ in the low
  parallelism regime $1 \le P \le (2^n)^{1/(2\mu)}$.

## Source correspondence

- `Papers.arxiv_2012_13378.splitDepth` ↔ Section III (`\mathcal{F}_1` / `\mathcal{F}_2` split at
  depth $\lceil \log_2(N / P) \rceil$).
- `Papers.arxiv_2012_13378.exists_nat_caseAC_top_pruning` ↔ `\eqref{eq:k1k2new}`,
  `\eqref{eq:pruning_conditions_k1k2}`, `\eqref{eq:term1}`–`\eqref{eq:upper_bound_F_1_case_A}`, and
  `\eqref{eq:upper_bound_F_1_case_C}` (Equations (14a), (17), (19)–(25), and (26b), Section III).
- `Papers.arxiv_2012_13378.exists_nat_caseA_bottom_dims` ↔ `\eqref{eq:battaoldbd}`–
  `\eqref{eq:caseA_F2_upperbound}` (Case A bottom segment $\mathcal{F}_2$, Section III).
- `Papers.arxiv_2012_13378.exists_nat_caseB_top_bound` ↔ `\eqref{eq:smallpart}` (Case B top
  segment $\mathcal{F}_1$, Section III).
- `Papers.arxiv_2012_13378.exists_nat_caseC_bottom_bound` ↔
  `\eqref{eq:upper_bound_F_2_case_C}` (Case C bottom segment $\mathcal{F}_2$, Section III).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2012_13378

/-! ### Part 1: Split-Depth Definition and Elementary Base-2 Logarithm Bounds -/

/-- The split depth $\lceil \log_2(2^n / P) \rceil$ dividing the polar decoding tree of block
length $N = 2^n$ with $P$ processing elements into the top segment $\mathcal{F}_1$ and the bottom
segment $\mathcal{F}_2$. -/
noncomputable def splitDepth (n P : ℕ) : ℕ :=
  ⌈Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))⌉₊

lemma splitDepth_def (n P : ℕ) :
    splitDepth n P = ⌈Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))⌉₊ := by rfl

private lemma logb_two_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
  rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]

private lemma two_rpow_logb_two {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ Real.logb 2 x = x :=
  Real.rpow_logb (by norm_num) (by norm_num) hx

private lemma two_rpow_mul_logb_two {x a : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ (a * Real.logb 2 x) = x ^ a := by
  rw [mul_comm, Real.rpow_mul (by norm_num), two_rpow_logb_two hx]

private lemma two_pow_rpow_eq (n : ℕ) (α : ℝ) : ((2 : ℝ) ^ n) ^ α = (2 : ℝ) ^ (α * (n : ℝ)) := by
  rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num), mul_comm]

private lemma two_rpow_neg_three_mul_eq (n : ℕ) :
    (2 : ℝ) ^ (-3 * (n : ℝ)) = 1 / ((2 : ℝ) ^ n) ^ 3 := by
  have hexp : -3 * (n : ℝ) = -(((n * 3 : ℕ) : ℝ)) := by push_cast; ring
  rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_mul, one_div]

private lemma two_rpow_neg_le_inv_two_pow_cube {x : ℝ} {n : ℕ} (hx : 3 * (n : ℝ) ≤ x) :
    (2 : ℝ) ^ (-x) ≤ 1 / ((2 : ℝ) ^ n) ^ 3 := by
  rw [← two_rpow_neg_three_mul_eq n]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private lemma logb_two_div_ge_of_rpow_le {n P : ℕ} {α : ℝ} (hP : 1 ≤ P)
    (hPn : (P : ℝ) ≤ ((2 : ℝ) ^ n) ^ α) :
    (1 - α) * (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hdiv_ge : (2 : ℝ) ^ ((1 - α) * (n : ℝ)) ≤ (2 : ℝ) ^ n / (P : ℝ) := by
    rw [le_div_iff₀ hP_pos]
    calc (2 : ℝ) ^ ((1 - α) * (n : ℝ)) * (P : ℝ)
      _ ≤ (2 : ℝ) ^ ((1 - α) * (n : ℝ)) * (2 : ℝ) ^ (α * (n : ℝ)) := by
          gcongr; exact hPn.trans_eq (two_pow_rpow_eq n α)
      _ = (2 : ℝ) ^ n := by
          rw [← Real.rpow_add (by norm_num),
            show (1 - α) * (n : ℝ) + α * (n : ℝ) = (n : ℝ) by ring, Real.rpow_natCast]
  calc (1 - α) * (n : ℝ) = Real.logb 2 ((2 : ℝ) ^ ((1 - α) * (n : ℝ))) :=
        (Real.logb_rpow (by norm_num) (by norm_num)).symm
    _ ≤ Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv_ge

private lemma logb_two_div_le_of_rpow_le {n P : ℕ} {α : ℝ}
    (hPn : ((2 : ℝ) ^ n) ^ α ≤ (P : ℝ)) :
    Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) ≤ (1 - α) * (n : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (by positivity) hPn
  have hdiv_le : (2 : ℝ) ^ n / (P : ℝ) ≤ (2 : ℝ) ^ ((1 - α) * (n : ℝ)) := by
    rw [div_le_iff₀ hP_pos]
    calc (2 : ℝ) ^ n = (2 : ℝ) ^ ((1 - α) * (n : ℝ)) * (2 : ℝ) ^ (α * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num),
            show (1 - α) * (n : ℝ) + α * (n : ℝ) = (n : ℝ) by ring, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ ((1 - α) * (n : ℝ)) * (P : ℝ) := by
          gcongr; exact (two_pow_rpow_eq n α).symm.trans_le hPn
  calc Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))
      ≤ Real.logb 2 ((2 : ℝ) ^ ((1 - α) * (n : ℝ))) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv_le
    _ = (1 - α) * (n : ℝ) := Real.logb_rpow (by norm_num) (by norm_num)

/-- For $P \ge 1$, the split depth $\lceil \log_2(2^n / P) \rceil$ never exceeds $n$. -/
theorem splitDepth_le {n P : ℕ} (hP : 1 ≤ P) : splitDepth n P ≤ n := by
  rw [splitDepth_def, Nat.ceil_le, ← logb_two_two_pow n]
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
    (div_le_self (by positivity) (by exact_mod_cast hP))

/-- For $P \ge 1$, the subtree size below `splitDepth n P` satisfies
$2^{n - \mathrm{splitDepth}(n, P)} \le 2 P$. -/
theorem two_pow_sub_splitDepth_le {n P : ℕ} (hP : 1 ≤ P) :
    2 ^ (n - splitDepth n P) ≤ 2 * P := by
  have hd_le : splitDepth n P ≤ n := splitDepth_le hP
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hceil : Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) ≤ (splitDepth n P : ℝ) := by
    rw [splitDepth_def]; exact Nat.le_ceil _
  have hrpow : (2 : ℝ) ^ n / (P : ℝ) ≤ (2 : ℝ) ^ splitDepth n P := by
    calc (2 : ℝ) ^ n / (P : ℝ) = (2 : ℝ) ^ Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) :=
          (two_rpow_logb_two (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (splitDepth n P : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
      _ = (2 : ℝ) ^ splitDepth n P := Real.rpow_natCast 2 _
  have hmul : (2 : ℝ) ^ (n - splitDepth n P) * (2 : ℝ) ^ splitDepth n P ≤
      (P : ℝ) * (2 : ℝ) ^ splitDepth n P := by
    rw [← pow_add, Nat.sub_add_cancel hd_le, mul_comm (P : ℝ)]
    exact (div_le_iff₀ hP_pos).mp hrpow
  have hle_P : 2 ^ (n - splitDepth n P) ≤ P := by
    exact_mod_cast le_of_mul_le_mul_right hmul (by positivity)
  omega

/-- For $1 \le P \le 2^n$, $2^{\mathrm{splitDepth}(n, P)} \le 2 \cdot (2^n / P)$. -/
theorem two_pow_splitDepth_le {n P : ℕ} (hP : 1 ≤ P) (h2P : P ≤ 2 ^ n) :
    (2 : ℝ) ^ splitDepth n P ≤ 2 * ((2 : ℝ) ^ n / (P : ℝ)) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hlog_nn : 0 ≤ Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hP_pos).mpr (by exact_mod_cast h2P))
  have hceil_lt : (splitDepth n P : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) + 1 := by
    rw [splitDepth_def]; exact (Nat.ceil_lt_add_one hlog_nn).le
  calc (2 : ℝ) ^ splitDepth n P = (2 : ℝ) ^ (splitDepth n P : ℝ) := (Real.rpow_natCast 2 _).symm
    _ ≤ (2 : ℝ) ^ (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil_lt
    _ = 2 * ((2 : ℝ) ^ n / (P : ℝ)) := by
      rw [Real.rpow_add (by norm_num), two_rpow_logb_two (by positivity), Real.rpow_one]; ring

/-- For $1 \le P$ and $2 P \le 2^n$, $\log_2(2^n / P) \ge 1$. -/
theorem logb_two_div_ge_one {n P : ℕ} (hP : 1 ≤ P) (h2P : 2 * P ≤ 2 ^ n) :
    1 ≤ Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  calc (1 : ℝ) = Real.logb 2 (2 : ℝ) := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num)
        ((le_div_iff₀ hP_pos).mpr (by exact_mod_cast h2P))

/-- For $1 \le P$ and $2 P \le 2^n$, $\log_2(\log_2(2^n / P)) \ge 0$. -/
theorem logb_two_logb_two_div_nonneg {n P : ℕ} (hP : 1 ≤ P) (h2P : 2 * P ≤ 2 ^ n) :
    0 ≤ Real.logb 2 (Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))) :=
  Real.logb_nonneg (by norm_num) (logb_two_div_ge_one hP h2P)

/-! ### Part 2: Single-Variable Asymptotic Helpers as $L \to +\infty$ -/

private lemma tendsto_logb_two_atTop : Tendsto (Real.logb 2) atTop atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (Real.tendsto_log_atTop.const_mul_atTop (inv_pos.mpr hlog2)).congr
    fun x ↦ by rw [Real.logb, div_eq_inv_mul]

private lemma tendsto_const_div_rpow_atTop (c : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ c / x ^ r) atTop (nhds 0) := by
  have hlim := tendsto_const_nhds (x := c).mul (tendsto_rpow_neg_atTop hr)
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_neg hx.le, div_eq_mul_inv]

private lemma tendsto_const_mul_rpow_div_two_rpow_atTop (c s : ℝ) :
    Tendsto (fun x : ℝ ↦ c * x ^ s / (2 : ℝ) ^ x) atTop (nhds 0) := by
  have hlim := tendsto_const_nhds (x := c).mul
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (Real.log 2) (Real.log_pos (by norm_num)))
  rw [mul_zero] at hlim
  exact hlim.congr fun x ↦ by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) x, neg_mul, Real.exp_neg,
      div_eq_mul_inv, mul_assoc]

private lemma tendsto_linear_mul_two_rpow_neg_atTop (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ (a * x + b) * (2 : ℝ) ^ (-(c * x))) atTop (nhds 0) := by
  have hb_exp : 0 < c * Real.log 2 := mul_pos hc (Real.log_pos (by norm_num))
  have hsum : Tendsto (fun x : ℝ ↦
      a * (x ^ (1 : ℝ) * Real.exp (-(c * Real.log 2) * x)) +
      b * (x ^ (0 : ℝ) * Real.exp (-(c * Real.log 2) * x))) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (c * Real.log 2) hb_exp)).add
      (tendsto_const_nhds.mul
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (c * Real.log 2) hb_exp))
  refine hsum.congr fun x ↦ ?_
  rw [Real.rpow_one, Real.rpow_zero, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    show -(c * Real.log 2) * x = Real.log 2 * -(c * x) by ring]
  ring

private lemma tendsto_logb_two_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.logb 2 x / x) atTop (nhds 0) := by
  have hlim := tendsto_const_nhds (x := (Real.log 2)⁻¹).mul
    (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  rw [mul_zero] at hlim
  exact hlim.congr fun x ↦ by simp only [Real.rpow_one, Real.logb, div_eq_mul_inv]; ring

/-! ### Part 3: Case A & C Top-of-Tree ($\mathcal{F}_1$) Two-Stage Pruning Asymptotics -/

private lemma ceil_mul_logb_two_pow_le {L c : ℝ} (hL : 1 ≤ L) (hc : 0 ≤ c) :
    (2 : ℝ) ^ ⌈c * Real.logb 2 L⌉₊ ≤ 2 * L ^ c := by
  have hLL_nn : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL
  have hk_le : (⌈c * Real.logb 2 L⌉₊ : ℝ) ≤ c * Real.logb 2 L + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  calc (2 : ℝ) ^ ⌈c * Real.logb 2 L⌉₊ = (2 : ℝ) ^ (⌈c * Real.logb 2 L⌉₊ : ℝ) :=
        (Real.rpow_natCast 2 _).symm
    _ ≤ (2 : ℝ) ^ (c * Real.logb 2 L + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
    _ = 2 * L ^ c := by
        rw [Real.rpow_add (by norm_num), two_rpow_mul_logb_two (by linarith), Real.rpow_one]; ring

private lemma rpow_one_sub_div_two_pow_le {L c θ : ℝ} (hL : 0 < L) (hθ : 0 ≤ θ) :
    (2 : ℝ) ^ ((⌈c * Real.logb 2 L⌉₊ : ℝ) * (1 - θ)) / (2 : ℝ) ^ ⌈c * Real.logb 2 L⌉₊ ≤
      1 / L ^ (c * θ) := by
  let k := ⌈c * Real.logb 2 L⌉₊
  have hexp : (2 : ℝ) ^ ((k : ℝ) * (1 - θ)) / (2 : ℝ) ^ k = ((2 : ℝ) ^ ((k : ℝ) * θ))⁻¹ := by
    rw [← Real.rpow_natCast 2 k, ← Real.rpow_sub (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1; ring
  have hlow : L ^ (c * θ) ≤ (2 : ℝ) ^ ((k : ℝ) * θ) := by
    rw [← two_rpow_mul_logb_two hL]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil (c * Real.logb 2 L)) hθ
    simpa [k, mul_assoc, mul_left_comm, mul_comm] using this
  rw [hexp, one_div]; exact inv_anti₀ (by positivity) hlow

private lemma two_rpow_neg_two_rpow_ceil_le {L c u : ℝ} {n : ℕ}
    (hL : 0 < L) (hu : 0 ≤ u) (hnL : (n : ℝ) ≤ 100 * L) (h300 : 300 / L ^ (c * u - 1) < 1) :
    (2 : ℝ) ^ (-(2 : ℝ) ^ ((⌈c * Real.logb 2 L⌉₊ : ℝ) * u)) ≤ 1 / ((2 : ℝ) ^ n) ^ 3 := by
  refine two_rpow_neg_le_inv_two_pow_cube ?_
  have hmul := (mul_lt_mul_of_pos_right h300 (Real.rpow_pos_of_pos hL (c * u - 1))).le
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hL _).ne', one_mul] at hmul
  have h300L : 300 * L ≤ L ^ (c * u) := by
    calc 300 * L ≤ L ^ (c * u - 1) * L := mul_le_mul_of_nonneg_right hmul hL.le
      _ = L ^ (c * u - 1) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = L ^ (c * u) := by rw [← Real.rpow_add hL]; congr 1; ring
  have hpow_ge : L ^ (c * u) ≤ (2 : ℝ) ^ ((⌈c * Real.logb 2 L⌉₊ : ℝ) * u) := by
    rw [← two_rpow_mul_logb_two hL]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil (c * Real.logb 2 L)) hu
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  linarith

private lemma caseAC_stage3_bound {μ γ₁ γ₂ c₁ c₂ c_unp L : ℝ} {n P M₂ : ℕ}
    (hμ : 0 < μ) (hγ₁ : γ₁ < 1) (hγ₂ : γ₂ < 1) (hP : 1 ≤ P) (h2P : P ≤ 2 ^ n)
    (hL2 : 2 ≤ L) (hLL1 : 1 ≤ Real.logb 2 L)
    (hL_le : splitDepth n P ≤ ⌈L⌉₊)
    (hkd : ⌈c₁ * Real.logb 2 L⌉₊ + ⌈c₂ * Real.logb 2 L⌉₊ < splitDepth n P)
    (hM₂ : (M₂ : ℝ) ≤ c_unp ^ 2 *
      (2 : ℝ) ^ ((⌈c₁ * Real.logb 2 L⌉₊ : ℝ) * (1 - (1 - γ₁) / μ)) *
      (2 : ℝ) ^ ((⌈c₂ * Real.logb 2 L⌉₊ : ℝ) * (1 - (1 - γ₂) / μ))) :
    let k₁ := ⌈c₁ * Real.logb 2 L⌉₊
    let k₂ := ⌈c₂ * Real.logb 2 L⌉₊
    let d := splitDepth n P
    (M₂ : ℝ) * ((2 : ℝ) ^ (d - (k₁ + k₂) + 1) +
        ((d - (k₁ + k₂) : ℕ) : ℝ) * ((2 : ℝ) ^ n / ((2 : ℝ) ^ (k₁ + k₂) * (P : ℝ)))) ≤
      ((4 * c_unp ^ 2 / L ^ (c₁ * ((1 - γ₁) / μ) + c₂ * ((1 - γ₂) / μ))) +
        (2 * c_unp ^ 2 / L ^ (c₁ * ((1 - γ₁) / μ) + c₂ * ((1 - γ₂) / μ) - 1))) *
        (((2 : ℝ) ^ n / (P : ℝ)) * Real.logb 2 L) := by
  intro k₁ k₂ d
  have hL_pos : 0 < L := by linarith only [hL2]
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  let Q : ℝ := (2 : ℝ) ^ n / (P : ℝ)
  have hQ_pos : 0 < Q := by positivity
  let α₁ : ℝ := c₁ * ((1 - γ₁) / μ)
  let α₂ : ℝ := c₂ * ((1 - γ₂) / μ)
  have hrat₁ := rpow_one_sub_div_two_pow_le (c := c₁) hL_pos (div_pos (sub_pos.mpr hγ₁) hμ).le
  have hrat₂ := rpow_one_sub_div_two_pow_le (c := c₂) hL_pos (div_pos (sub_pos.mpr hγ₂) hμ).le
  have hdiv_eq : (2 : ℝ) ^ n / ((2 : ℝ) ^ (k₁ + k₂) * (P : ℝ)) = Q / (2 : ℝ) ^ (k₁ + k₂) := by
    dsimp [Q]; rw [div_div, mul_comm]
  have hpow_split :
      (2 : ℝ) ^ (d - (k₁ + k₂) + 1) = 2 * (2 : ℝ) ^ d / (2 : ℝ) ^ (k₁ + k₂) := by
    have hsum : (2 : ℝ) ^ (d - (k₁ + k₂)) * (2 : ℝ) ^ (k₁ + k₂) = (2 : ℝ) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hkd.le]
    rw [pow_succ', eq_div_iff (by positivity)]; linear_combination 2 * hsum
  have hM₂_div : (M₂ : ℝ) / (2 : ℝ) ^ (k₁ + k₂) ≤ c_unp ^ 2 / L ^ (α₁ + α₂) := by
    calc (M₂ : ℝ) / (2 : ℝ) ^ (k₁ + k₂)
      _ ≤ (c_unp ^ 2 * (2 : ℝ) ^ ((k₁ : ℝ) * (1 - (1 - γ₁) / μ)) *
            (2 : ℝ) ^ ((k₂ : ℝ) * (1 - (1 - γ₂) / μ))) / ((2 : ℝ) ^ k₁ * (2 : ℝ) ^ k₂) := by
          rw [pow_add]; exact div_le_div_of_nonneg_right hM₂ (by positivity)
      _ = c_unp ^ 2 * ((2 : ℝ) ^ ((k₁ : ℝ) * (1 - (1 - γ₁) / μ)) / (2 : ℝ) ^ k₁) *
            ((2 : ℝ) ^ ((k₂ : ℝ) * (1 - (1 - γ₂) / μ)) / (2 : ℝ) ^ k₂) := by ring
      _ ≤ c_unp ^ 2 * (1 / L ^ α₁) * (1 / L ^ α₂) := by gcongr
      _ = c_unp ^ 2 / L ^ (α₁ + α₂) := by rw [Real.rpow_add hL_pos]; field_simp
  have hd_le : (d : ℝ) ≤ L + 1 :=
    (show (d : ℝ) ≤ (⌈L⌉₊ : ℝ) by exact_mod_cast hL_le).trans (Nat.ceil_lt_add_one hL_pos.le).le
  have hsub_le : ((d - (k₁ + k₂) : ℕ) : ℝ) ≤ 2 * L := by
    have h1 : ((d - (k₁ + k₂) : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d (k₁ + k₂)
    linarith only [h1, hd_le, hL2]
  have hd_pow : (2 : ℝ) ^ d ≤ 2 * Q := two_pow_splitDepth_le (n := n) hP h2P
  have hinner : 2 * (2 : ℝ) ^ d + ((d - (k₁ + k₂) : ℕ) : ℝ) * Q ≤ (4 + 2 * L) * Q :=
    (add_le_add (by linarith only [hd_pow] : 2 * (2 : ℝ) ^ d ≤ 4 * Q)
      (mul_le_mul_of_nonneg_right hsub_le hQ_pos.le)).trans_eq (by ring)
  have hL_cancel : L / L ^ (α₁ + α₂) = 1 / L ^ (α₁ + α₂ - 1) := by
    have hsplit : L ^ (α₁ + α₂ - 1) * L = L ^ (α₁ + α₂) := by
      calc L ^ (α₁ + α₂ - 1) * L = L ^ (α₁ + α₂ - 1) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L ^ (α₁ + α₂) := by rw [← Real.rpow_add hL_pos]; congr 1; ring
    rw [← hsplit]; field_simp [hL_pos.ne']
  rw [hdiv_eq]
  calc (M₂ : ℝ) * ((2 : ℝ) ^ (d - (k₁ + k₂) + 1) +
          ((d - (k₁ + k₂) : ℕ) : ℝ) * (Q / (2 : ℝ) ^ (k₁ + k₂)))
      = ((M₂ : ℝ) / (2 : ℝ) ^ (k₁ + k₂)) *
          (2 * (2 : ℝ) ^ d + ((d - (k₁ + k₂) : ℕ) : ℝ) * Q) := by rw [hpow_split]; ring
    _ ≤ (c_unp ^ 2 / L ^ (α₁ + α₂)) * ((4 + 2 * L) * Q) :=
        mul_le_mul hM₂_div hinner (by positivity) (by positivity)
    _ = ((4 * c_unp ^ 2 / L ^ (α₁ + α₂)) + (2 * c_unp ^ 2 * (L / L ^ (α₁ + α₂)))) * Q := by ring
    _ = ((4 * c_unp ^ 2 / L ^ (α₁ + α₂)) + (2 * c_unp ^ 2 / L ^ (α₁ + α₂ - 1))) * Q := by
        rw [hL_cancel]; ring
    _ ≤ ((4 * c_unp ^ 2 / L ^ (α₁ + α₂)) +
          (2 * c_unp ^ 2 / L ^ (α₁ + α₂ - 1))) * (Q * Real.logb 2 L) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hQ_pos.le hLL1) (by positivity)

/-- Uniform existence of the two-stage pruning parameters $(\gamma_1, \gamma_2, c_1, c_2)$ and
block-length threshold $n_{\mathrm{AC}}$ for the top segment $\mathcal{F}_1$ whenever $\mu > 2$,
$c_{\mathrm{unp}} > 0$, $\varepsilon > 0$, and $1 \le P \le (2^n)^{99/100}$. -/
theorem exists_nat_caseAC_top_pruning {μ c_unp ε : ℝ}
    (hμ : 2 < μ) (hc : 0 < c_unp) (hε : 0 < ε) :
    ∃ (γ₁ γ₂ c₁ c₂ : ℝ) (n_AC : ℕ),
      γ₁ ∈ Set.Ioo (1 / (1 + μ)) 1 ∧
      γ₂ ∈ Set.Ioo (1 / (1 + μ)) 1 ∧
      0 < c₁ ∧ 0 < c₂ ∧
      ∀ ⦃n P : ℕ⦄, n_AC ≤ n → 1 ≤ P → (P : ℝ) ≤ ((2 : ℝ) ^ n) ^ (99 / 100 : ℝ) →
        let L := Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))
        let LL := Real.logb 2 L
        let k₁ := ⌈c₁ * LL⌉₊
        let k₂ := ⌈c₂ * LL⌉₊
        let d := splitDepth n P
        1 ≤ k₁ ∧ 1 ≤ k₂ ∧ k₁ + k₂ < d ∧ 2 * P ≤ 2 ^ n ∧
        (2 : ℝ) ^ (-(2 : ℝ) ^ ((k₁ : ℝ) * unpolarizedExpFactor μ γ₁)) ≤
          1 / ((2 : ℝ) ^ n) ^ 3 ∧
        (2 : ℝ) ^ (-(2 : ℝ) ^ ((k₂ : ℝ) * unpolarizedExpFactor μ γ₂)) ≤
          1 / ((2 : ℝ) ^ n) ^ 3 ∧
        ∀ ⦃M₁ M₂ : ℕ⦄,
          (M₁ : ℝ) ≤ c_unp * (2 : ℝ) ^ ((k₁ : ℝ) * (1 - (1 - γ₁) / μ)) →
          (M₂ : ℝ) ≤ c_unp ^ 2 * (2 : ℝ) ^ ((k₁ : ℝ) * (1 - (1 - γ₁) / μ)) *
              (2 : ℝ) ^ ((k₂ : ℝ) * (1 - (1 - γ₂) / μ)) →
          ((2 : ℝ) ^ (k₁ + 1) + (k₁ : ℝ) * ((2 : ℝ) ^ n / (P : ℝ))) +
            (M₁ : ℝ) * ((2 : ℝ) ^ (k₂ + 1) +
              (k₂ : ℝ) * ((2 : ℝ) ^ n / ((2 : ℝ) ^ k₁ * (P : ℝ)))) +
            (M₂ : ℝ) * ((2 : ℝ) ^ (d - (k₁ + k₂) + 1) +
              ((d - (k₁ + k₂) : ℕ) : ℝ) *
                ((2 : ℝ) ^ n / ((2 : ℝ) ^ (k₁ + k₂) * (P : ℝ)))) ≤
            (2 + ε / 2) * ((2 : ℝ) ^ n / (P : ℝ)) * LL := by
  have hμ0 : 0 < μ := by linarith
  let c₁ : ℝ := 2 + ε / 4
  have hc₁ : 0 < c₁ := by positivity
  obtain ⟨γ₁, hγ₁, hβ₁⟩ := exists_unpolarizedExpFactor_gt_one hμ0 (by positivity : 0 < ε / 4)
  obtain ⟨γ₂, hγ₂, c₂, hc₂, hβ₂, hα₂⟩ := exists_second_pruning_params hμ0
  have hu₁ : 0 < unpolarizedExpFactor μ γ₁ := unpolarizedExpFactor_pos hμ0 hγ₁
  have hu₂ : 0 < unpolarizedExpFactor μ γ₂ := unpolarizedExpFactor_pos hμ0 hγ₂
  let α₁ : ℝ := c₁ * ((1 - γ₁) / μ)
  let α₂ : ℝ := c₂ * ((1 - γ₂) / μ)
  have h1γ₁ : 0 < (1 - γ₁) / μ := div_pos (sub_pos.mpr hγ₁.2) hμ0
  have hα₁_pos : 0 < α₁ := mul_pos hc₁ h1γ₁
  have hα₂_gt : 1 < α₂ := by simpa [α₂, mul_div_assoc] using hα₂
  have hα_sum : 0 < α₁ + α₂ := by linarith
  have hα_sub : 0 < α₁ + α₂ - 1 := by linarith
  have hdepth_lim :
      Tendsto (fun L : ℝ ↦ (c₁ + c₂) * (Real.logb 2 L / L) + 2 / L ^ (1 : ℝ)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul tendsto_logb_two_div_self_atTop).add
      (tendsto_const_div_rpow_atTop 2 zero_lt_one)
  have hR_lim : Tendsto (fun L : ℝ ↦
      (4 * L ^ c₁ / (2 : ℝ) ^ L) + (1 / Real.logb 2 L) +
      (8 * c_unp * L ^ (c₁ + c₂) / (2 : ℝ) ^ L) + (c_unp * (c₂ + 1) / L ^ α₁) +
      (4 * c_unp ^ 2 / L ^ (α₁ + α₂)) + (2 * c_unp ^ 2 / L ^ (α₁ + α₂ - 1))) atTop (nhds 0) := by
    have h2 : Tendsto (fun L : ℝ ↦ 1 / Real.logb 2 L) atTop (nhds 0) :=
      tendsto_logb_two_atTop.inv_tendsto_atTop.congr fun _ ↦ inv_eq_one_div _
    simpa using (((((tendsto_const_mul_rpow_div_two_rpow_atTop 4 c₁).add h2).add
      (tendsto_const_mul_rpow_div_two_rpow_atTop (8 * c_unp) (c₁ + c₂))).add
      (tendsto_const_div_rpow_atTop (c_unp * (c₂ + 1)) hα₁_pos)).add
      (tendsto_const_div_rpow_atTop (4 * c_unp ^ 2) hα_sum)).add
      (tendsto_const_div_rpow_atTop (2 * c_unp ^ 2) hα_sub)
  have hev : ∀ᶠ L : ℝ in atTop,
      4 ≤ L ∧ (c₁ + c₂) * (Real.logb 2 L / L) + 2 / L ^ (1 : ℝ) < 1 ∧
      300 / L ^ (c₁ * unpolarizedExpFactor μ γ₁ - 1) < 1 ∧
      300 / L ^ (c₂ * unpolarizedExpFactor μ γ₂ - 1) < 1 ∧
      (4 * L ^ c₁ / (2 : ℝ) ^ L) + (1 / Real.logb 2 L) +
        (8 * c_unp * L ^ (c₁ + c₂) / (2 : ℝ) ^ L) + (c_unp * (c₂ + 1) / L ^ α₁) +
        (4 * c_unp ^ 2 / L ^ (α₁ + α₂)) + (2 * c_unp ^ 2 / L ^ (α₁ + α₂ - 1)) < ε / 4 :=
    (eventually_ge_atTop 4).and <| (hdepth_lim.eventually (gt_mem_nhds zero_lt_one)).and <|
      ((tendsto_const_div_rpow_atTop 300 (sub_pos.mpr hβ₁)).eventually
        (gt_mem_nhds zero_lt_one)).and <|
      ((tendsto_const_div_rpow_atTop 300 (sub_pos.mpr hβ₂)).eventually
        (gt_mem_nhds zero_lt_one)).and <|
      hR_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hev
  refine ⟨γ₁, γ₂, c₁, c₂, ⌈100 * max L₀ 4⌉₊, hγ₁, hγ₂, hc₁, hc₂, ?_⟩
  intro n P hn hP hPn L LL k₁ k₂ d
  have hL_ge_n : (1 / 100 : ℝ) * (n : ℝ) ≤ L := by
    have h := logb_two_div_ge_of_rpow_le hP hPn; linarith
  have hn_ge : 100 * max L₀ 4 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  obtain ⟨hL4, hdepth_lt, h300_1, h300_2, hR_lt⟩ :=
    hL₀ L ((le_max_left L₀ 4).trans (by linarith))
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLL2 : 2 ≤ LL := by
    have h4 : (2 : ℝ) = Real.logb 2 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        Real.logb_rpow (by norm_num) (by norm_num)]
    rw [h4]; exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hL4
  have hLL1 : 1 ≤ LL := by linarith
  have hLL_pos : 0 < LL := by linarith
  have hk₁_pos : 1 ≤ k₁ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hk₂_pos : 1 ≤ k₂ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  let Q : ℝ := (2 : ℝ) ^ n / (P : ℝ)
  have hQ_pos : 0 < Q := by positivity
  have hQ_eq : (2 : ℝ) ^ L = Q := two_rpow_logb_two hQ_pos
  have h2P : 2 * P ≤ 2 ^ n := by
    have hQ2 : (2 : ℝ) ≤ Q := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ L := Real.rpow_le_rpow_of_exponent_le (by norm_num) hL1
        _ = Q := hQ_eq
    exact_mod_cast (le_div_iff₀ hP_pos).mp hQ2
  have hkd : k₁ + k₂ < d := by
    have hk₁_lt : (k₁ : ℝ) < c₁ * LL + 1 := Nat.ceil_lt_add_one (by positivity)
    have hk₂_lt : (k₂ : ℝ) < c₂ * LL + 1 := Nat.ceil_lt_add_one (by positivity)
    have hmul := mul_lt_mul_of_pos_right hdepth_lt hL_pos
    rw [Real.rpow_one] at hmul
    have hsimp : ((c₁ + c₂) * (LL / L) + 2 / L) * L = (c₁ + c₂) * LL + 2 := by
      field_simp [hL_pos.ne']
    have hd_ge_L : L ≤ (d : ℝ) := by
      rw [show d = splitDepth n P from rfl, splitDepth_def]; exact Nat.le_ceil _
    have hcast_lt : ((k₁ + k₂ : ℕ) : ℝ) < (d : ℝ) := by push_cast; linarith
    exact_mod_cast hcast_lt
  refine ⟨hk₁_pos, hk₂_pos, hkd, h2P,
    two_rpow_neg_two_rpow_ceil_le hL_pos hu₁.le (by linarith) h300_1,
    two_rpow_neg_two_rpow_ceil_le hL_pos hu₂.le (by linarith) h300_2, ?_⟩
  intro M₁ M₂ hM₁ hM₂
  have hk₁_le : (k₁ : ℝ) ≤ c₁ * LL + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hk₂_le : (k₂ : ℝ) ≤ c₂ * LL + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hpow_k₁ : (2 : ℝ) ^ k₁ ≤ 2 * L ^ c₁ := ceil_mul_logb_two_pow_le hL1 hc₁.le
  have hpow_k₂ : (2 : ℝ) ^ k₂ ≤ 2 * L ^ c₂ := ceil_mul_logb_two_pow_le hL1 hc₂.le
  have hrat₁ : (2 : ℝ) ^ ((k₁ : ℝ) * (1 - (1 - γ₁) / μ)) / (2 : ℝ) ^ k₁ ≤ 1 / L ^ α₁ :=
    rpow_one_sub_div_two_pow_le hL_pos h1γ₁.le
  have hpart1 :
      (2 : ℝ) ^ (k₁ + 1) + (k₁ : ℝ) * ((2 : ℝ) ^ n / (P : ℝ)) ≤
        (2 + ε / 4) * ((2 : ℝ) ^ n / (P : ℝ)) * LL +
          ((4 * L ^ c₁ / (2 : ℝ) ^ L) + (1 / LL)) * (Q * LL) := by
    change (2 : ℝ) ^ (k₁ + 1) + (k₁ : ℝ) * Q ≤
      (2 + ε / 4) * Q * LL + ((4 * L ^ c₁ / (2 : ℝ) ^ L) + (1 / LL)) * (Q * LL)
    have ht1 : (2 : ℝ) ^ (k₁ + 1) ≤ (4 * L ^ c₁ / (2 : ℝ) ^ L) * (Q * LL) := by
      have h1 : (2 : ℝ) ^ (k₁ + 1) ≤ 4 * L ^ c₁ := by rw [pow_succ]; linarith
      have h2 : 4 * L ^ c₁ = (4 * L ^ c₁ / (2 : ℝ) ^ L) * Q := by
        rw [hQ_eq, div_mul_cancel₀ _ hQ_pos.ne']
      exact (h1.trans_eq h2).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hQ_pos.le hLL1) (by positivity))
    have ht2 : (k₁ : ℝ) * Q ≤ (2 + ε / 4) * Q * LL + (1 / LL) * (Q * LL) := by
      have hQ1 : (1 / LL) * (Q * LL) = Q := by field_simp [hLL_pos.ne']
      have hkQ : (k₁ : ℝ) * Q ≤ ((2 + ε / 4) * LL + 1) * Q :=
        mul_le_mul_of_nonneg_right hk₁_le hQ_pos.le
      rw [hQ1]; linarith
    linarith only [ht1, ht2]
  have hpart2 :
      (M₁ : ℝ) * ((2 : ℝ) ^ (k₂ + 1) + (k₂ : ℝ) * ((2 : ℝ) ^ n / ((2 : ℝ) ^ k₁ * (P : ℝ)))) ≤
        ((8 * c_unp * L ^ (c₁ + c₂) / (2 : ℝ) ^ L) +
          (c_unp * (c₂ + 1) / L ^ α₁)) * (Q * LL) := by
    have hM₁_top : (M₁ : ℝ) ≤ c_unp * (2 : ℝ) ^ k₁ := by
      refine hM₁.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
      rw [← Real.rpow_natCast 2 k₁]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_of_le_one_right (Nat.cast_nonneg k₁) (by linarith))
    have ht2a : (M₁ : ℝ) * (2 : ℝ) ^ (k₂ + 1) ≤
        (8 * c_unp * L ^ (c₁ + c₂) / (2 : ℝ) ^ L) * (Q * LL) := by
      have h2k₂ : (2 : ℝ) ^ (k₂ + 1) ≤ 4 * L ^ c₂ := by rw [pow_succ]; linarith
      have hprod : (M₁ : ℝ) * (2 : ℝ) ^ (k₂ + 1) ≤ 8 * c_unp * L ^ (c₁ + c₂) := by
        calc (M₁ : ℝ) * (2 : ℝ) ^ (k₂ + 1)
          _ ≤ (c_unp * (2 * L ^ c₁)) * (4 * L ^ c₂) :=
              mul_le_mul (hM₁_top.trans (mul_le_mul_of_nonneg_left hpow_k₁ hc.le))
                h2k₂ (by positivity) (by positivity)
          _ = 8 * c_unp * L ^ (c₁ + c₂) := by rw [Real.rpow_add hL_pos c₁ c₂]; ring
      have heq : 8 * c_unp * L ^ (c₁ + c₂) = (8 * c_unp * L ^ (c₁ + c₂) / (2 : ℝ) ^ L) * Q := by
        rw [hQ_eq, div_mul_cancel₀ _ hQ_pos.ne']
      exact (hprod.trans_eq heq).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hQ_pos.le hLL1) (by positivity))
    have ht2b : (M₁ : ℝ) * ((k₂ : ℝ) * ((2 : ℝ) ^ n / ((2 : ℝ) ^ k₁ * (P : ℝ)))) ≤
        (c_unp * (c₂ + 1) / L ^ α₁) * (Q * LL) := by
      have hdiv_eq : (2 : ℝ) ^ n / ((2 : ℝ) ^ k₁ * (P : ℝ)) = Q / (2 : ℝ) ^ k₁ := by
        dsimp [Q]; rw [div_div, mul_comm]
      have hk₂_LL : (k₂ : ℝ) ≤ (c₂ + 1) * LL := by linarith
      rw [hdiv_eq]
      calc (M₁ : ℝ) * ((k₂ : ℝ) * (Q / (2 : ℝ) ^ k₁))
        _ ≤ c_unp * (2 : ℝ) ^ ((k₁ : ℝ) * (1 - (1 - γ₁) / μ)) *
              ((k₂ : ℝ) * (Q / (2 : ℝ) ^ k₁)) :=
            mul_le_mul_of_nonneg_right hM₁ (by positivity)
        _ = c_unp * ((2 : ℝ) ^ ((k₁ : ℝ) * (1 - (1 - γ₁) / μ)) / (2 : ℝ) ^ k₁) *
              ((k₂ : ℝ) * Q) := by ring
        _ ≤ c_unp * (1 / L ^ α₁) * (((c₂ + 1) * LL) * Q) := by gcongr
        _ = (c_unp * (c₂ + 1) / L ^ α₁) * (Q * LL) := by ring
    linarith only [ht2a, ht2b]
  have hpart3 := caseAC_stage3_bound hμ0 hγ₁.2 hγ₂.2 hP (by omega)
    (by linarith only [hL4]) hLL1 (by rw [splitDepth_def]) hkd hM₂
  have hR_mul :
      ((4 * L ^ c₁ / (2 : ℝ) ^ L) + (1 / LL) +
        (8 * c_unp * L ^ (c₁ + c₂) / (2 : ℝ) ^ L) + (c_unp * (c₂ + 1) / L ^ α₁) +
        (4 * c_unp ^ 2 / L ^ (α₁ + α₂)) + (2 * c_unp ^ 2 / L ^ (α₁ + α₂ - 1))) * (Q * LL) ≤
      (ε / 4) * (((2 : ℝ) ^ n / (P : ℝ)) * LL) :=
    mul_le_mul_of_nonneg_right hR_lt.le (by positivity)
  linarith only [hpart1, hpart2, hpart3, hR_mul]

/-! ### Part 4: Case A Bottom-of-Tree ($\mathcal{F}_2$) Dimension Bounds -/

/-- Threshold $n_{\mathrm{A2}}$ ensuring the bottom-segment split-depth, reliability-exponent,
subtree-height, and power-factorization relations in the moderate parallelism regime
$(2^n)^{1/(2\mu)} \le P \le (2^n)^{99/100}$. -/
theorem exists_nat_caseA_bottom_dims {μ : ℝ} (hμ : 2 < μ) :
    ∃ n_A2 : ℕ, ∀ ⦃n P : ℕ⦄, n_A2 ≤ n →
      ((2 : ℝ) ^ n) ^ (1 / (2 * μ)) ≤ (P : ℝ) →
      (P : ℝ) ≤ ((2 : ℝ) ^ n) ^ (99 / 100 : ℝ) →
      let d := splitDepth n P
      1 ≤ P ∧ d < n ∧
      (2 : ℝ) ^ (-300 * (d : ℝ)) ≤ 1 / ((2 : ℝ) ^ n) ^ 3 ∧
      (1 / (4 * μ)) * (n : ℝ) ≤ ((n - d : ℕ) : ℝ) ∧
      ((2 : ℝ) ^ d) ^ (1 - 1 / μ) * ((2 : ℝ) ^ (n - d)) ^ (1 - 1 / μ) =
        ((2 : ℝ) ^ n) ^ (1 - 1 / μ) := by
  refine ⟨⌈4 * μ⌉₊ + 1, ?_⟩
  intro n P hn hP_low hP_high d
  have hμ0 : 0 < μ := by linarith
  have hP1_real : (1 : ℝ) ≤ (P : ℝ) :=
    (Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)).trans hP_low
  have hP : 1 ≤ P := by exact_mod_cast hP1_real
  have hL_low : (1 / 100 : ℝ) * (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) := by
    have h := logb_two_div_ge_of_rpow_le hP hP_high; linarith
  have hL_high : Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) ≤ (1 - 1 / (2 * μ)) * (n : ℝ) :=
    logb_two_div_le_of_rpow_le hP_low
  have hd_ge : (1 / 100 : ℝ) * (n : ℝ) ≤ (d : ℝ) :=
    hL_low.trans (by rw [show d = splitDepth n P from rfl, splitDepth_def]; exact Nat.le_ceil _)
  have hd_lt_add : (d : ℝ) < (1 - 1 / (2 * μ)) * (n : ℝ) + 1 := by
    have hc : (d : ℝ) < Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ)) + 1 := by
      rw [show d = splitDepth n P from rfl, splitDepth_def]
      exact Nat.ceil_lt_add_one (le_trans (by positivity) hL_low)
    linarith
  have hn_gt_4μ : 4 * μ < (n : ℝ) := by
    have hn_cast : (⌈4 * μ⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Nat.le_ceil (4 * μ)]
  have hquarter : 1 < (1 / (4 * μ)) * (n : ℝ) := by
    rw [one_div, inv_mul_eq_div, one_lt_div (by positivity)]; exact hn_gt_4μ
  have hsub_real : (1 / (4 * μ)) * (n : ℝ) < (n : ℝ) - (d : ℝ) := by
    have hsplit : (n : ℝ) - ((1 - 1 / (2 * μ)) * (n : ℝ) + 1) =
        2 * ((1 / (4 * μ)) * (n : ℝ)) - 1 := by field_simp [hμ0.ne']; ring
    linarith
  have hd_lt_n : d < n := by
    have : 0 < (1 / (4 * μ)) * (n : ℝ) := by positivity
    exact_mod_cast (by linarith : (d : ℝ) < (n : ℝ))
  have hheight : (1 / (4 * μ)) * (n : ℝ) ≤ ((n - d : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd_lt_n.le]; exact hsub_real.le
  have hrel : (2 : ℝ) ^ (-300 * (d : ℝ)) ≤ 1 / ((2 : ℝ) ^ n) ^ 3 := by
    rw [show -300 * (d : ℝ) = -(300 * (d : ℝ)) by ring]
    exact two_rpow_neg_le_inv_two_pow_cube (by linarith)
  have hpow_eq :
      ((2 : ℝ) ^ d) ^ (1 - 1 / μ) * ((2 : ℝ) ^ (n - d)) ^ (1 - 1 / μ) =
        ((2 : ℝ) ^ n) ^ (1 - 1 / μ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), ← pow_add, Nat.add_sub_of_le hd_lt_n.le]
  exact ⟨hP, hd_lt_n, hrel, hheight, hpow_eq⟩

/-! ### Part 5: Case B Top-of-Tree ($\mathcal{F}_1$) Unpruned Latency Bound -/

/-- Threshold $n_{\mathrm{B}}$ ensuring that the unpruned top-segment latency bound
$2^{d + 1} + d\,(2^n / P)$ is at most $(2^n)^{1 - 1/\mu}$ in the high parallelism regime
$(2^n)^{99/100} \le P$ with $2 P \le 2^n$. -/
theorem exists_nat_caseB_top_bound {μ : ℝ} (hμ : 2 < μ) :
    ∃ n_B : ℕ, ∀ ⦃n P : ℕ⦄, n_B ≤ n →
      ((2 : ℝ) ^ n) ^ (99 / 100 : ℝ) ≤ (P : ℝ) → 2 * P ≤ 2 ^ n →
      let d := splitDepth n P
      1 ≤ P ∧
      (2 : ℝ) ^ (d + 1) + (d : ℝ) * ((2 : ℝ) ^ n / (P : ℝ)) ≤
        ((2 : ℝ) ^ n) ^ (1 - 1 / μ) := by
  have hlim := tendsto_linear_mul_two_rpow_neg_atTop 1 5 (c := 49 / 100) (by norm_num)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨⌈max x₀ 1⌉₊, ?_⟩
  intro n P hn hP_low h2P d
  have hP1_real : (1 : ℝ) ≤ (P : ℝ) :=
    (Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num)).trans hP_low
  have hP : 1 ≤ P := by exact_mod_cast hP1_real
  refine ⟨hP, ?_⟩
  have hn_x₀ : x₀ ≤ (n : ℝ) :=
    (le_max_left x₀ 1).trans ((Nat.le_ceil _).trans (by exact_mod_cast hn))
  have hsmall : ((n : ℝ) + 5) * (2 : ℝ) ^ (-((49 / 100 : ℝ) * (n : ℝ))) ≤ 1 := by
    simpa only [one_mul] using (hx₀ (n : ℝ) hn_x₀).le
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hQ_le : (2 : ℝ) ^ n / (P : ℝ) ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) := by
    have hlog := logb_two_div_le_of_rpow_le hP_low
    rw [← two_rpow_logb_two (x := (2 : ℝ) ^ n / (P : ℝ)) (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hlog])
  have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast splitDepth_le hP
  have hd_pow : (2 : ℝ) ^ (d + 1) ≤ 4 * ((2 : ℝ) ^ n / (P : ℝ)) := by
    have h := two_pow_splitDepth_le (n := n) hP (by omega)
    rw [pow_succ]; linarith only [h]
  have hexp_half : (1 / 2 : ℝ) * (n : ℝ) ≤ (1 - 1 / μ) * (n : ℝ) := by
    have hμ_inv : 1 / μ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hμ.le
    exact mul_le_mul_of_nonneg_right (by linarith only [hμ_inv]) (Nat.cast_nonneg n)
  calc (2 : ℝ) ^ (d + 1) + (d : ℝ) * ((2 : ℝ) ^ n / (P : ℝ))
      ≤ (4 + (n : ℝ)) * ((2 : ℝ) ^ n / (P : ℝ)) := by
        have h := mul_le_mul_of_nonneg_right hd_le_n (by positivity : 0 ≤ (2 : ℝ) ^ n / (P : ℝ))
        linarith only [hd_pow, h]
    _ ≤ ((n : ℝ) + 5) * (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) :=
        mul_le_mul (by linarith) hQ_le (by positivity) (by positivity)
    _ = (((n : ℝ) + 5) * (2 : ℝ) ^ (-((49 / 100 : ℝ) * (n : ℝ)))) *
          (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
    _ ≤ 1 * (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ ≤ (2 : ℝ) ^ ((1 - 1 / μ) * (n : ℝ)) := by
        rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_half
    _ = ((2 : ℝ) ^ n) ^ (1 - 1 / μ) := (two_pow_rpow_eq n (1 - 1 / μ)).symm

/-! ### Part 6: Case C Bottom-of-Tree ($\mathcal{F}_2$) Pruned Latency Bound -/

/-- Threshold $n_{\mathrm{C}}$ ensuring the split-depth reliability inequality and the pruned
bottom-segment latency bound
$c_3 (2^d)^{1 - 1/\mu}(2 P) \le (\varepsilon / 2)(2^n / P)\log_2\log_2(2^n / P)$ in the low
parallelism regime $1 \le P \le (2^n)^{1/(2\mu)}$. -/
theorem exists_nat_caseC_bottom_bound {μ c₃ ε : ℝ}
    (hμ : 2 < μ) (hc₃ : 0 < c₃) (hε : 0 < ε) :
    ∃ n_C : ℕ, ∀ ⦃n P : ℕ⦄, n_C ≤ n → 1 ≤ P →
      (P : ℝ) ≤ ((2 : ℝ) ^ n) ^ (1 / (2 * μ)) →
      let d := splitDepth n P
      let L := Real.logb 2 ((2 : ℝ) ^ n / (P : ℝ))
      (P : ℝ) ≤ ((2 : ℝ) ^ n) ^ (99 / 100 : ℝ) ∧
      (2 : ℝ) ^ (-4 * (d : ℝ)) ≤ 1 / ((2 : ℝ) ^ n) ^ 3 ∧
      c₃ * ((2 : ℝ) ^ d) ^ (1 - 1 / μ) * (2 * (P : ℝ)) ≤
        (ε / 2) * ((2 : ℝ) ^ n / (P : ℝ)) * Real.logb 2 L := by
  have hμ0 : 0 < μ := by linarith
  let δ : ℝ := (μ - 1) / (2 * μ ^ 2)
  have hlim := tendsto_linear_mul_two_rpow_neg_atTop 0 (4 * c₃)
    (c := δ) (div_pos (by linarith) (by positivity))
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 2)))
  refine ⟨⌈max x₀ 3⌉₊, ?_⟩
  intro n P hn hP hP_high d L
  have h4μ : (1 : ℝ) / (2 * μ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hP99 : (P : ℝ) ≤ ((2 : ℝ) ^ n) ^ (99 / 100 : ℝ) :=
    hP_high.trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith only [h4μ]))
  have hL_ge : (1 - 1 / (2 * μ)) * (n : ℝ) ≤ L := logb_two_div_ge_of_rpow_le hP hP_high
  have hL_ge34 : (3 / 4 : ℝ) * (n : ℝ) ≤ L :=
    (mul_le_mul_of_nonneg_right (by linarith only [h4μ] : (3 / 4 : ℝ) ≤ 1 - 1 / (2 * μ))
      (Nat.cast_nonneg n)).trans hL_ge
  have hd_ge_L : L ≤ (d : ℝ) := by
    rw [show d = splitDepth n P from rfl, splitDepth_def]; exact Nat.le_ceil _
  have hrel : (2 : ℝ) ^ (-4 * (d : ℝ)) ≤ 1 / ((2 : ℝ) ^ n) ^ 3 := by
    rw [show -4 * (d : ℝ) = -(4 * (d : ℝ)) by ring]
    exact two_rpow_neg_le_inv_two_pow_cube (by linarith only [hL_ge34, hd_ge_L])
  refine ⟨hP99, hrel, ?_⟩
  have hn3 : (3 : ℝ) ≤ (n : ℝ) :=
    (le_max_right x₀ 3).trans ((Nat.le_ceil _).trans (by exact_mod_cast hn))
  have hn_x₀ : x₀ ≤ (n : ℝ) :=
    (le_max_left x₀ 3).trans ((Nat.le_ceil _).trans (by exact_mod_cast hn))
  have hsmall : 4 * c₃ * (2 : ℝ) ^ (-(δ * (n : ℝ))) ≤ ε / 2 := by
    simpa only [zero_mul, zero_add] using (hx₀ (n : ℝ) hn_x₀).le
  have hL2 : 2 ≤ L := by linarith only [hn3, hL_ge34]
  have hLL1 : 1 ≤ Real.logb 2 L := by
    calc (1 : ℝ) = Real.logb 2 (2 : ℝ) := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 L := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hL2
  let Q : ℝ := (2 : ℝ) ^ n / (P : ℝ)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hQ_pos : 0 < Q := by positivity
  have hP_le_2n : P ≤ 2 ^ n := by
    have hQ1 : (1 : ℝ) ≤ Q := by
      calc (1 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ L := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hL2])
        _ = Q := two_rpow_logb_two hQ_pos
    have hreal : (P : ℝ) ≤ (2 : ℝ) ^ n := by simpa using (le_div_iff₀ hP_pos).mp hQ1
    exact_mod_cast hreal
  have hd_rpow : ((2 : ℝ) ^ d) ^ (1 - 1 / μ) ≤ 2 * Q ^ (1 - 1 / μ) := by
    have h1μ_nn : 0 ≤ 1 - 1 / μ := by
      have hm : 1 / μ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hμ.le
      linarith only [hm]
    have h1μ_le : 1 - 1 / μ ≤ 1 := sub_le_self 1 (by positivity)
    calc ((2 : ℝ) ^ d) ^ (1 - 1 / μ) ≤ (2 * Q) ^ (1 - 1 / μ) :=
          Real.rpow_le_rpow (by positivity) (two_pow_splitDepth_le (n := n) hP hP_le_2n) h1μ_nn
      _ = (2 : ℝ) ^ (1 - 1 / μ) * Q ^ (1 - 1 / μ) := Real.mul_rpow (by norm_num) hQ_pos.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * Q ^ (1 - 1 / μ) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1μ_le) (by positivity)
      _ = 2 * Q ^ (1 - 1 / μ) := by rw [Real.rpow_one]
  have hQ_rpow_low : (2 : ℝ) ^ (((1 - 1 / (2 * μ)) / μ) * (n : ℝ)) ≤ Q ^ (1 / μ) := by
    have hQ_low : (2 : ℝ) ^ ((1 - 1 / (2 * μ)) * (n : ℝ)) ≤ Q :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hL_ge).trans_eq (two_rpow_logb_two hQ_pos)
    calc (2 : ℝ) ^ (((1 - 1 / (2 * μ)) / μ) * (n : ℝ))
      _ = ((2 : ℝ) ^ ((1 - 1 / (2 * μ)) * (n : ℝ))) ^ (1 / μ) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ Q ^ (1 / μ) := Real.rpow_le_rpow (by positivity) hQ_low (by positivity)
  have hP_div_Q : (P : ℝ) / Q ^ (1 / μ) ≤ (2 : ℝ) ^ (-(δ * (n : ℝ))) := by
    calc (P : ℝ) / Q ^ (1 / μ)
      _ ≤ (2 : ℝ) ^ ((1 / (2 * μ)) * (n : ℝ)) /
            (2 : ℝ) ^ (((1 - 1 / (2 * μ)) / μ) * (n : ℝ)) :=
          div_le_div₀ (by positivity) (hP_high.trans_eq (two_pow_rpow_eq n _))
            (by positivity) hQ_rpow_low
      _ = (2 : ℝ) ^ ((1 / (2 * μ)) * (n : ℝ) - ((1 - 1 / (2 * μ)) / μ) * (n : ℝ)) :=
          (Real.rpow_sub (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ (-(δ * (n : ℝ))) := by
          congr 1; dsimp [δ]; field_simp [hμ0.ne']; ring
  calc c₃ * ((2 : ℝ) ^ d) ^ (1 - 1 / μ) * (2 * (P : ℝ))
      ≤ c₃ * (2 * Q ^ (1 - 1 / μ)) * (2 * (P : ℝ)) := by gcongr
    _ = 4 * c₃ * Q * ((P : ℝ) / Q ^ (1 / μ)) := by
        rw [Real.rpow_sub hQ_pos, Real.rpow_one]; ring
    _ ≤ 4 * c₃ * Q * (2 : ℝ) ^ (-(δ * (n : ℝ))) := by gcongr
    _ = (4 * c₃ * (2 : ℝ) ^ (-(δ * (n : ℝ)))) * Q := by ring
    _ ≤ (ε / 2) * Q := mul_le_mul_of_nonneg_right hsmall hQ_pos.le
    _ ≤ (ε / 2) * Q * Real.logb 2 L := le_mul_of_one_le_right (by positivity) hLL1

end Papers.arxiv_2012_13378
