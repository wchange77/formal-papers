module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernadette Charron-Bost, Louis Penet de
   Monterno, "Clock Synchronization Is Almost Impossible with Bounded Memory", arXiv:2411.10289,
   https://arxiv.org/abs/2411.10289. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10289.Defs
public import Papers.arxiv_2411_10289.DynamicImpossibility
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Chebyshev Bound and State-Complexity Lower Bound (Section 5)

This module formalizes Section 5 (Theorem 7, `thm:lb`, and Equation (6), `eq:1.11`) of Bernadette
Charron-Bost and Louis Penet de Monterno, *Clock Synchronization Is Almost Impossible with Bounded
Memory* (`arXiv:2411.10289`), together with an unconditional proof of $\log k^! = \psi(k) \le
1.11 \, k$ under standard Lean axioms.

## Main results

* `log_lcmUpto_le`, `psi_le_111_mul`: unconditional proof of Equation (6) (`eq:1.11`),
  $\log k^! = \psi(k) \le 1.11 \, k$ for every $k \in \mathbb{N}$, proved via Hanson's
  Sylvester-sequence factorial divisibility and Stirling's formula for $k \ge 1000$ combined with
  direct kernel verification of $k^! \le 3^k$ for $k \le 1000$.
* `primeCounting_113_gt_chebyshev_111`: compiling witness that the intermediate inequality
  $\pi(k) \le 1.11 \, k / \log k$ cited in the proof of Theorem 7 (`main.tex:1174`) fails at
  $k = 113$ (where $\pi(113) = 30 > 1.11 \cdot 113 / \log 113 \approx 26.53$).
* `dynamic_diffusive_sync_card_lower_bound`, `dynamic_diffusive_sync_card_lower_bound_int`,
  `dynamic_diffusive_sync_enatCard_lower_bound`, `dynamic_sync_card_lower_bound`,
  `dynamic_sync_enatCard_lower_bound`: **Theorem 7** (`thm:lb`), proving that every algorithm
  solving mod-$P$ synchronization ($P > 1$) in the class of dynamic networks with finite dynamic
  diameter and at most $n$ nodes requires at least $1 + \lfloor \frac{1}{1.11} \log(n / 2) \rfloor$
  states.
* `fourStateDynSyncAlg`, `fourStateDynSyncAlg_solvesDynamicSyncLe_two`: non-degenerate finite-state
  (4-state, self-stabilizing) witness showing that `SolvesDynamicSyncLe` and
  `SolvesDynamicDiffusiveSyncLe` are genuinely inhabited on $n = 2, P = 2$.
-/

public section

namespace Papers.arxiv_2411_10289

open scoped Nat

/-! ### Part 1: Sylvester's sequence and Hanson's factorial divisibility -/

private def syl : ℕ → ℕ
  | 0 => 2
  | i + 1 => syl i * (syl i - 1) + 1

private theorem syl_zero : syl 0 = 2 := rfl
private theorem syl_one : syl 1 = 3 := rfl
private theorem syl_two : syl 2 = 7 := rfl
private theorem syl_three : syl 3 = 43 := rfl
private theorem syl_four : syl 4 = 1807 := rfl
private theorem syl_five : syl 5 = 3263443 := rfl

private theorem syl_ge_two (i : ℕ) : 2 ≤ syl i := by
  induction i with
  | zero => decide
  | succ i ih =>
    simp only [syl]
    have h1 : 1 ≤ syl i - 1 := by omega
    have h2 : 2 * 1 ≤ syl i * (syl i - 1) := Nat.mul_le_mul ih h1
    omega

private theorem syl_pos (i : ℕ) : 0 < syl i := by
  have := syl_ge_two i
  omega

private theorem syl_strictMono : StrictMono syl := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  simp only [syl]
  have h2 := syl_ge_two i
  have h1 : 1 ≤ syl i - 1 := by omega
  have hmul : syl i * 1 ≤ syl i * (syl i - 1) := Nat.mul_le_mul_left _ h1
  omega

private theorem syl_succ_sub_one (i : ℕ) : syl (i + 1) - 1 = (syl i - 1) * syl i := by
  simp only [syl, Nat.add_sub_cancel, Nat.mul_comm]

private theorem syl_succ_le_sq (i : ℕ) : syl (i + 1) ≤ syl i ^ 2 := by
  simp only [syl, sq]
  have h2 := syl_ge_two i
  have h1 : syl i * (syl i - 1) + syl i = syl i * syl i := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
  omega

private theorem syl_ge_four_mul_of_ge_two {i : ℕ} (hi : 2 ≤ i) : 4 * syl i ≤ syl (i + 1) := by
  have hge : syl 2 ≤ syl i := syl_strictMono.monotone hi
  rw [syl_two] at hge
  simp only [syl]
  have hmul : 4 * syl i ≤ (syl i - 1) * syl i := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_comm (syl i - 1)] at hmul
  omega

private theorem syl_ge_1807_mul_pow (k : ℕ) : 1807 * 1000 ^ k ≤ syl (4 + k) := by
  induction k with
  | zero => simp [syl_four]
  | succ k ih =>
    have hge : 1807 ≤ syl (4 + k) := by
      calc 1807 = 1807 * 1000 ^ 0 := by norm_num
        _ ≤ 1807 * 1000 ^ k := Nat.mul_le_mul_left _ (Nat.one_le_pow k 1000 (by omega))
        _ ≤ syl (4 + k) := ih
    rw [show 4 + (k + 1) = (4 + k) + 1 by omega, syl]
    have hmul : 1000 * syl (4 + k) ≤ (syl (4 + k) - 1) * syl (4 + k) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_comm (syl (4 + k) - 1)] at hmul
    calc 1807 * 1000 ^ (k + 1) = 1000 * (1807 * 1000 ^ k) := by ring
      _ ≤ 1000 * syl (4 + k) := Nat.mul_le_mul_left _ ih
      _ ≤ syl (4 + k) * (syl (4 + k) - 1) := hmul
      _ ≤ syl (4 + k) * (syl (4 + k) - 1) + 1 := Nat.le_succ _

private theorem sum_inv_syl_rat (m : ℕ) :
    ∑ i ∈ Finset.range m, (1 : ℚ) / (syl i : ℚ) = 1 - 1 / ((syl m - 1 : ℕ) : ℚ) := by
  induction m with
  | zero => norm_num [syl_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hm := syl_ge_two m
    have hm1 := syl_ge_two (m + 1)
    have hne1 : ((syl m - 1 : ℕ) : ℚ) ≠ 0 := by
      have : 0 < syl m - 1 := by omega
      positivity
    have hne2 : (syl m : ℚ) ≠ 0 := by positivity
    have hne3 : ((syl (m + 1) - 1 : ℕ) : ℚ) ≠ 0 := by
      have : 0 < syl (m + 1) - 1 := by omega
      positivity
    have hprod : ((syl (m + 1) - 1 : ℕ) : ℚ) = ((syl m - 1 : ℕ) : ℚ) * (syl m : ℚ) := by
      exact_mod_cast syl_succ_sub_one m
    have hsub : (syl m : ℚ) - ((syl m - 1 : ℕ) : ℚ) = 1 := by
      have : (syl m - 1) + 1 = syl m := by omega
      have hq : ((syl m - 1 : ℕ) : ℚ) + 1 = (syl m : ℚ) := by exact_mod_cast this
      linarith
    rw [hprod]
    field_simp
    linarith

private theorem sum_inv_syl_real (m : ℕ) :
    ∑ i ∈ Finset.range m, (1 : ℝ) / (syl i : ℝ) = 1 - 1 / ((syl m - 1 : ℕ) : ℝ) := by
  have h := congrArg ((↑) : ℚ → ℝ) (sum_inv_syl_rat m)
  push_cast at h
  exact h

private theorem sum_div_syl_lt (m M : ℕ) (hM : 0 < M) :
    ∑ i ∈ Finset.range m, M / syl i < M := by
  suffices hq : ((∑ i ∈ Finset.range m, M / syl i : ℕ) : ℚ) < (M : ℚ) by
    exact_mod_cast hq
  calc ((∑ i ∈ Finset.range m, M / syl i : ℕ) : ℚ)
      = ∑ i ∈ Finset.range m, ((M / syl i : ℕ) : ℚ) := by push_cast; rfl
    _ ≤ ∑ i ∈ Finset.range m, (M : ℚ) * ((1 : ℚ) / (syl i : ℚ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hpos : (0 : ℚ) < (syl i : ℚ) := by exact_mod_cast syl_pos i
        rw [mul_one_div, le_div_iff₀ hpos]
        exact_mod_cast Nat.div_mul_le_self M (syl i)
    _ = (M : ℚ) * ∑ i ∈ Finset.range m, (1 : ℚ) / (syl i : ℚ) := by rw [← Finset.mul_sum]
    _ = (M : ℚ) * (1 - 1 / ((syl m - 1 : ℕ) : ℚ)) := by rw [sum_inv_syl_rat]
    _ < (M : ℚ) := by
        have hM_pos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
        have hs_pos : (0 : ℚ) < ((syl m - 1 : ℕ) : ℚ) := by
          have := syl_ge_two m; exact_mod_cast (show 0 < syl m - 1 by omega)
        have hinv : (0 : ℚ) < 1 / ((syl m - 1 : ℕ) : ℚ) := one_div_pos.mpr hs_pos
        nlinarith

/-- Hanson's factorial divisibility lemma: for every $n, m \in \mathbb{N}$,
$n^! \cdot \prod_{i=0}^{m-1} \lfloor n / a_i \rfloor!$ divides $n!$, where $(a_i)$ is
Sylvester's sequence $2, 3, 7, 43, 1807, \dots$. -/
private theorem lcmUpto_mul_prod_factorial_dvd (n m : ℕ) :
    Nat.lcmUpto n * (∏ i ∈ Finset.range m, (n / syl i)!) ∣ n ! := by
  have hlcm_ne : Nat.lcmUpto n ≠ 0 := Nat.lcmUpto_ne_zero n
  have hprod_ne : (∏ i ∈ Finset.range m, (n / syl i)!) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _
  have hfact_ne : n ! ≠ 0 := Nat.factorial_ne_zero n
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hlcm_ne hprod_ne) hfact_ne]
  intro p
  by_cases hp : p.Prime
  · have hpFact : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_mul hlcm_ne hprod_ne, Finsupp.add_apply,
      Nat.factorization_lcmUpto n hp,
      Nat.factorization_prod_apply (fun i _ => Nat.factorial_ne_zero _),
      Nat.factorization_def (n !) hp]
    simp_rw [Nat.factorization_def _ hp]
    let b := Nat.log p n + 1
    rw [multiplicity_factorial (b := b) (by omega)]
    have hlog_le : ∀ i, Nat.log p (n / syl i) < b := fun i =>
      Nat.lt_succ_of_le (Nat.log_mono_right (Nat.div_le_self n (syl i)))
    have hsum_mult : ∑ i ∈ Finset.range m, multiplicity p ((n / syl i)!) =
        ∑ j ∈ Finset.Ico 1 b, ∑ i ∈ Finset.range m, (n / p ^ j) / syl i := by
      calc ∑ i ∈ Finset.range m, multiplicity p ((n / syl i)!)
          = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico 1 b, (n / syl i) / p ^ j := by
              refine Finset.sum_congr rfl fun i _ => multiplicity_factorial (hlog_le i)
        _ = ∑ j ∈ Finset.Ico 1 b, ∑ i ∈ Finset.range m, (n / syl i) / p ^ j := Finset.sum_comm
        _ = ∑ j ∈ Finset.Ico 1 b, ∑ i ∈ Finset.range m, (n / p ^ j) / syl i := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
    rw [hsum_mult]
    have hcard : Nat.log p n = ∑ _j ∈ Finset.Ico 1 b, 1 := by
      simp [b]
    rw [hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    simp only [Finset.mem_Ico] at hj
    have hM_pos : 0 < n / p ^ j := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [b] at hj
        omega
      · refine Nat.div_pos ?_ (pow_pos hp.pos j)
        have hj_le : j ≤ Nat.log p n := by omega
        exact (Nat.pow_le_pow_right hp.pos hj_le).trans (Nat.pow_log_le_self p (by omega))
    have hlt := sum_div_syl_lt m (n / p ^ j) hM_pos
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ### Part 2: Stirling and Sylvester log-sum upper bounds -/

private theorem log_factorial_le_stirling {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n ! : ℝ) ≤ (n : ℝ) * Real.log n - n + Real.log n / 2 + 1 := by
  have hanti : Real.log (Stirling.stirlingSeq n) ≤ Real.log (Stirling.stirlingSeq 1) := by
    have h := Stirling.log_stirlingSeq'_antitone (show 0 ≤ n - 1 by omega)
    simpa [Function.comp_apply, Nat.sub_add_cancel hn] using h
  have hform := Stirling.log_stirlingSeq_formula n
  have h1 : Real.log (Stirling.stirlingSeq 1) = 1 - Real.log 2 / 2 := by
    rw [Stirling.stirlingSeq_one, Real.log_div (Real.exp_ne_zero 1)
      (Real.sqrt_ne_zero'.mpr (by norm_num)), Real.log_exp, Real.log_sqrt (by norm_num)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h2n : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log n :=
    Real.log_mul (by norm_num) hn_pos.ne'
  have hdiv : Real.log ((n : ℝ) / Real.exp 1) = Real.log n - 1 := by
    rw [Real.log_div hn_pos.ne' (Real.exp_ne_zero 1), Real.log_exp]
  rw [hform, h1, h2n, hdiv] at hanti
  linarith

private theorem log_syl_0_le : Real.log (syl 0 : ℝ) ≤ 6932 / 10000 := by
  rw [syl_zero]; norm_num; linarith [Real.log_two_lt_d9]

private theorem log_syl_1_le : Real.log (syl 1 : ℝ) ≤ 10987 / 10000 := by
  rw [syl_one]; norm_num; linarith [Real.log_three_lt_d9]

private theorem log_syl_2_le : Real.log (syl 2 : ℝ) ≤ 19546 / 10000 := by
  rw [syl_two]
  have h7 : (7 : ℝ) = 2 ^ 3 * (7 / 8 : ℝ) := by norm_num
  have hsub : Real.log (7 / 8 : ℝ) ≤ -1 / 8 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 8 by norm_num)]
  calc Real.log ((7 : ℕ) : ℝ) = Real.log (2 ^ 3 * (7 / 8 : ℝ)) := by norm_num
    _ = 3 * Real.log 2 + Real.log (7 / 8 : ℝ) := by
        rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    _ ≤ 3 * (6932 / 10000 : ℝ) + (-1 / 8) := by linarith [Real.log_two_lt_d9]
    _ ≤ 19546 / 10000 := by norm_num

private theorem log_syl_3_le : Real.log (syl 3 : ℝ) ≤ 37675 / 10000 := by
  rw [syl_three]
  have hsub : Real.log (43 / 48 : ℝ) ≤ -5 / 48 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 43 / 48 by norm_num)]
  calc Real.log ((43 : ℕ) : ℝ) = Real.log (2 ^ 4 * 3 * (43 / 48 : ℝ)) := by norm_num
    _ = 4 * Real.log 2 + Real.log 3 + Real.log (43 / 48 : ℝ) := by
        rw [Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        norm_num
    _ ≤ 4 * (6932 / 10000 : ℝ) + 10987 / 10000 + (-5 / 48) := by
        linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
    _ ≤ 37675 / 10000 := by norm_num

private theorem log_syl_4_le : Real.log (syl 4 : ℝ) ≤ 7626 / 1000 := by
  rw [syl_four]
  calc Real.log ((1807 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ 11) := by
        apply Real.log_le_log (by norm_num)
        norm_num
    _ = 11 * Real.log 2 := by rw [Real.log_pow]; norm_num
    _ ≤ 7626 / 1000 := by linarith [Real.log_two_lt_d9]

private theorem log_syl_5_div_le :
    Real.log (syl 5 : ℝ) / (syl 5 : ℝ) ≤ 1 / 100000 := by
  rw [syl_five]
  have hlog : Real.log ((3263443 : ℕ) : ℝ) ≤ 22 * Real.log 2 := by
    calc Real.log ((3263443 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ 22) := by
          apply Real.log_le_log (by norm_num)
          norm_num
      _ = 22 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hnum : Real.log ((3263443 : ℕ) : ℝ) ≤ 16 := by linarith [Real.log_two_lt_d9]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (3263443 : ℕ))]
  norm_num at hnum ⊢
  linarith

private theorem log_syl_tail_le (k : ℕ) :
    Real.log (syl (5 + k) : ℝ) / (syl (5 + k) : ℝ) ≤ (1 / 100000 : ℝ) * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simpa using log_syl_5_div_le
  | succ k ih =>
    have hpos : (0 : ℝ) < (syl (5 + k) : ℝ) := by exact_mod_cast syl_pos (5 + k)
    have hpos1 : (0 : ℝ) < (syl (5 + k + 1) : ℝ) := by exact_mod_cast syl_pos (5 + k + 1)
    have hsq : Real.log (syl (5 + k + 1) : ℝ) ≤ 2 * Real.log (syl (5 + k) : ℝ) := by
      have hle : (syl (5 + k + 1) : ℝ) ≤ (syl (5 + k) : ℝ) ^ 2 := by
        exact_mod_cast syl_succ_le_sq (5 + k)
      calc Real.log (syl (5 + k + 1) : ℝ) ≤ Real.log ((syl (5 + k) : ℝ) ^ 2) :=
            Real.log_le_log hpos1 hle
        _ = 2 * Real.log (syl (5 + k) : ℝ) := by rw [Real.log_pow]; norm_num
    have h4 : 4 * (syl (5 + k) : ℝ) ≤ (syl (5 + k + 1) : ℝ) := by
      exact_mod_cast syl_ge_four_mul_of_ge_two (show 2 ≤ 5 + k by omega)
    have hlog_nn : 0 ≤ Real.log (syl (5 + k) : ℝ) := by
      have hge1 : (1 : ℝ) ≤ (syl (5 + k) : ℝ) := by
        exact_mod_cast (show 1 ≤ syl (5 + k) by have := syl_ge_two (5 + k); omega)
      exact Real.log_nonneg hge1
    have hstep : Real.log (syl (5 + k + 1) : ℝ) / (syl (5 + k + 1) : ℝ) ≤
        (1 / 2 : ℝ) * (Real.log (syl (5 + k) : ℝ) / (syl (5 + k) : ℝ)) := by
      rw [div_le_iff₀ hpos1]
      calc Real.log (syl (5 + k + 1) : ℝ)
          ≤ 2 * Real.log (syl (5 + k) : ℝ) := hsq
        _ = (1 / 2 : ℝ) * (Real.log (syl (5 + k) : ℝ) / (syl (5 + k) : ℝ)) *
              (4 * (syl (5 + k) : ℝ)) := by field_simp; ring
        _ ≤ (1 / 2 : ℝ) * (Real.log (syl (5 + k) : ℝ) / (syl (5 + k) : ℝ)) *
              (syl (5 + k + 1) : ℝ) := by
            refine mul_le_mul_of_nonneg_left h4 (by positivity)
    rw [show 5 + (k + 1) = 5 + k + 1 by omega, pow_succ]
    calc Real.log (syl (5 + k + 1) : ℝ) / (syl (5 + k + 1) : ℝ)
        ≤ (1 / 2 : ℝ) * (Real.log (syl (5 + k) : ℝ) / (syl (5 + k) : ℝ)) := hstep
      _ ≤ (1 / 2 : ℝ) * ((1 / 100000 : ℝ) * (1 / 2 : ℝ) ^ k) := by linarith
      _ = (1 / 100000 : ℝ) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)) := by ring

private theorem sum_half_pow_le_two (r : ℕ) :
    ∑ k ∈ Finset.range r, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h : ∑ k ∈ Finset.range r, (1 / 2 : ℝ) ^ k = 2 * (1 - (1 / 2 : ℝ) ^ r) := by
    induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
  linarith

private theorem sum_log_syl_div_le (m : ℕ) :
    ∑ i ∈ Finset.range m, Real.log (syl i : ℝ) / (syl i : ℝ) ≤ 1084 / 1000 := by
  have hterm_nn : ∀ i, 0 ≤ Real.log (syl i : ℝ) / (syl i : ℝ) := fun i =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ syl i by have := syl_ge_two i; omega)))
      (by positivity)
  have h5 : ∑ i ∈ Finset.range 5, Real.log (syl i : ℝ) / (syl i : ℝ) ≤ 10839 / 10000 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h0 := log_syl_0_le
    have h1 := log_syl_1_le
    have h2 := log_syl_2_le
    have h3 := log_syl_3_le
    have h4 := log_syl_4_le
    have hs0 : (syl 0 : ℝ) = 2 := by norm_num [syl_zero]
    have hs1 : (syl 1 : ℝ) = 3 := by norm_num [syl_one]
    have hs2 : (syl 2 : ℝ) = 7 := by norm_num [syl_two]
    have hs3 : (syl 3 : ℝ) = 43 := by norm_num [syl_three]
    have hs4 : (syl 4 : ℝ) = 1807 := by norm_num [syl_four]
    rw [hs0] at h0; rw [hs1] at h1; rw [hs2] at h2; rw [hs3] at h3; rw [hs4] at h4
    rw [hs0, hs1, hs2, hs3, hs4]
    linarith
  by_cases hm : m ≤ 5
  · calc ∑ i ∈ Finset.range m, Real.log (syl i : ℝ) / (syl i : ℝ)
        ≤ ∑ i ∈ Finset.range 5, Real.log (syl i : ℝ) / (syl i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun i _ _ => hterm_nn i)
      _ ≤ 10839 / 10000 := h5
      _ ≤ 1084 / 1000 := by norm_num
  · have hm5 : m = 5 + (m - 5) := by omega
    rw [hm5, Finset.sum_range_add]
    have htail : ∑ k ∈ Finset.range (m - 5), Real.log (syl (5 + k) : ℝ) / (syl (5 + k) : ℝ) ≤
        2 / 100000 := by
      calc ∑ k ∈ Finset.range (m - 5), Real.log (syl (5 + k) : ℝ) / (syl (5 + k) : ℝ)
          ≤ ∑ k ∈ Finset.range (m - 5), (1 / 100000 : ℝ) * (1 / 2 : ℝ) ^ k :=
            Finset.sum_le_sum fun k _ => log_syl_tail_le k
        _ = (1 / 100000 : ℝ) * ∑ k ∈ Finset.range (m - 5), (1 / 2 : ℝ) ^ k := by
            rw [← Finset.mul_sum]
        _ ≤ (1 / 100000 : ℝ) * 2 := by linarith [sum_half_pow_le_two (m - 5)]
        _ = 2 / 100000 := by ring
    linarith

/-- Per-term Stirling comparison for $x = n / a_i \ge 1$ and $k = \lfloor x \rfloor \ge 1$. -/
private theorem stirling_term_gap {x : ℝ} {k : ℕ} (hk : 1 ≤ k) (hle : (k : ℝ) ≤ x)
    (hlt : x < (k : ℝ) + 1) :
    x * Real.log x - x - Real.log (k ! : ℝ) ≤ Real.log x / 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le hk_pos hle
  have hx_ge_one : 1 ≤ x := le_trans (by exact_mod_cast hk) hle
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx_ge_one
  have hst := Stirling.le_log_factorial_stirling (n := k) (by omega)
  -- Tangent bound: k * (log x - log k) ≤ x - k
  have htan : (k : ℝ) * (Real.log x - Real.log k) ≤ x - k := by
    have hdiv := Real.log_le_sub_one_of_pos (div_pos hx_pos hk_pos)
    rw [Real.log_div hx_pos.ne' hk_pos.ne'] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hdiv hk_pos.le
    have hcancel : (k : ℝ) * (x / k - 1) = x - k := by field_simp
    linarith
  -- Remainder bound: (x - k) * log x ≤ log x
  have hrem : (x - k) * Real.log x ≤ Real.log x := by
    have : x - k ≤ 1 := by linarith
    nlinarith
  -- Half-log bound: log x - log 2 ≤ log k (since x ≤ 2 * k)
  have hhalf : Real.log x - Real.log 2 ≤ Real.log k := by
    have h2k : x / 2 ≤ (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hlog := Real.log_le_log (by positivity) h2k
    rw [Real.log_div hx_pos.ne' (by norm_num)] at hlog
    exact hlog
  -- Constant bound: log (2 * π) = log 2 + log π ≥ log 2 (since π > 3 > 1)
  have hpi : Real.log 2 ≤ Real.log (2 * Real.pi) := by
    apply Real.log_le_log (by norm_num)
    linarith [Real.pi_gt_three]
  linarith

private theorem lt_syl (n : ℕ) : n < syl n := by
  induction n with
  | zero => simp [syl_zero]
  | succ k ih =>
    have hlt := syl_strictMono (show k < k + 1 by omega)
    omega

private theorem exists_syl_bracket {n : ℕ} (hn : 2 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ syl (m - 1) ≤ n ∧ n < syl m := by
  have hex : ∃ m : ℕ, n < syl m := ⟨n, lt_syl n⟩
  let m := Nat.find hex
  have hm_lt : n < syl m := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, syl_zero] at hm_lt
    omega
  have hm_prev : syl (m - 1) ≤ n := by
    have hnot := Nat.find_min hex (show m - 1 < m by omega)
    omega
  exact ⟨m, hm_pos, hm_prev, hm_lt⟩

/-- Main Hanson-Stirling estimate: for all $n \ge 1000$,
$\log(n^!) \le 1.11 \, n$. -/
private theorem hanson_log_lcmUpto_le {n : ℕ} (hn : 1000 ≤ n) :
    Real.log (Nat.lcmUpto n : ℝ) ≤ (111 / 100 : ℝ) * (n : ℝ) := by
  obtain ⟨m, hm_pos, hprev, hnext⟩ := exists_syl_bracket (show 2 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg hn_ge_one
  -- From Hanson divisibility: log(lcmUpto n) + ∑ log((n / syl i)!) ≤ log(n!)
  have hdvd := lcmUpto_mul_prod_factorial_dvd n m
  have hle_nat : Nat.lcmUpto n * (∏ i ∈ Finset.range m, (n / syl i)!) ≤ n ! :=
    Nat.le_of_dvd (Nat.factorial_pos n) hdvd
  have hle_real : ((Nat.lcmUpto n : ℝ) * ∏ i ∈ Finset.range m, ((n / syl i)! : ℝ)) ≤ (n ! : ℝ) := by
    exact_mod_cast hle_nat
  have hprod_pos : (0 : ℝ) < ∏ i ∈ Finset.range m, ((n / syl i)! : ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _
  have hlcm_pos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  have hlog_ineq : Real.log (Nat.lcmUpto n : ℝ) +
      ∑ i ∈ Finset.range m, Real.log ((n / syl i)! : ℝ) ≤ Real.log (n ! : ℝ) := by
    have hlog := Real.log_le_log (mul_pos hlcm_pos hprod_pos) hle_real
    rw [Real.log_mul hlcm_pos.ne' hprod_pos.ne',
      Real.log_prod (fun i _ => by exact_mod_cast Nat.factorial_ne_zero _)] at hlog
    exact hlog
  -- Apply Stirling upper bound to n! and per-term gap bound to each i < m
  have hst_n := log_factorial_le_stirling (show 1 ≤ n by omega)
  have hgap_sum : ∑ i ∈ Finset.range m,
      (((n : ℝ) / (syl i : ℝ)) * Real.log ((n : ℝ) / (syl i : ℝ)) - (n : ℝ) / (syl i : ℝ) -
        Real.log ((n / syl i)! : ℝ)) ≤
      ∑ i ∈ Finset.range m, Real.log (n : ℝ) / 2 := by
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have hsi_le : syl i ≤ n := (syl_strictMono.monotone (by omega : i ≤ m - 1)).trans hprev
    have hk_ge : 1 ≤ n / syl i := Nat.div_pos hsi_le (syl_pos i)
    have hsi_pos : (0 : ℝ) < (syl i : ℝ) := by exact_mod_cast syl_pos i
    have hle_x : ((n / syl i : ℕ) : ℝ) ≤ (n : ℝ) / (syl i : ℝ) := by
      rw [le_div_iff₀ hsi_pos]
      exact_mod_cast Nat.div_mul_le_self n (syl i)
    have hlt_x : (n : ℝ) / (syl i : ℝ) < ((n / syl i : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hsi_pos]
      have hlt_nat : n < (n / syl i + 1) * syl i := by
        have := Nat.div_add_mod n (syl i)
        have := Nat.mod_lt n (syl_pos i)
        nlinarith
      exact_mod_cast hlt_nat
    have hterm := stirling_term_gap hk_ge hle_x hlt_x
    have hlog_div_le : Real.log ((n : ℝ) / (syl i : ℝ)) ≤ Real.log (n : ℝ) := by
      apply Real.log_le_log (div_pos hn_pos hsi_pos)
      have hge1 : (1 : ℝ) ≤ (syl i : ℝ) := by
        exact_mod_cast (show 1 ≤ syl i by have := syl_ge_two i; omega)
      exact div_le_self hn_pos.le hge1
    linarith
  -- Algebraic simplification of ∑ ((n/a_i) log(n/a_i) - n/a_i)
  have hsum_main : ∑ i ∈ Finset.range m,
      (((n : ℝ) / (syl i : ℝ)) * Real.log ((n : ℝ) / (syl i : ℝ)) - (n : ℝ) / (syl i : ℝ)) =
      (n : ℝ) * (1 - 1 / ((syl m - 1 : ℕ) : ℝ)) * (Real.log n - 1) -
      (n : ℝ) * ∑ i ∈ Finset.range m, Real.log (syl i : ℝ) / (syl i : ℝ) := by
    have h1 : ∀ i ∈ Finset.range m,
        ((n : ℝ) / (syl i : ℝ)) * Real.log ((n : ℝ) / (syl i : ℝ)) - (n : ℝ) / (syl i : ℝ) =
        (n : ℝ) * (Real.log n - 1) * ((1 : ℝ) / (syl i : ℝ)) -
        (n : ℝ) * (Real.log (syl i : ℝ) / (syl i : ℝ)) := by
      intro i _
      have hsi_pos : (0 : ℝ) < (syl i : ℝ) := by exact_mod_cast syl_pos i
      rw [Real.log_div hn_pos.ne' hsi_pos.ne']
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_inv_syl_real]
    ring
  -- Combine into: log(lcmUpto n) ≤ n * ∑ log(a_i)/a_i + ((m + 3)/2) * log n
  have hcomb : Real.log (Nat.lcmUpto n : ℝ) ≤
      (n : ℝ) * ∑ i ∈ Finset.range m, Real.log (syl i : ℝ) / (syl i : ℝ) +
      (((m : ℝ) + 3) / 2) * Real.log n := by
    rw [Finset.sum_sub_distrib, hsum_main] at hgap_sum
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgap_sum
    have hfrac_le : (n : ℝ) / ((syl m - 1 : ℕ) : ℝ) ≤ 1 := by
      have hden_pos : (0 : ℝ) < ((syl m - 1 : ℕ) : ℝ) := by
        have := syl_ge_two m; exact_mod_cast (show 0 < syl m - 1 by omega)
      rw [div_le_one hden_pos]
      exact_mod_cast (show n ≤ syl m - 1 by omega)
    have hlogn_ge_one : 1 ≤ Real.log n := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
      have := Real.log_le_log (by norm_num) h3
      linarith [Real.log_three_gt_d9]
    have hrem_bound : (n : ℝ) / ((syl m - 1 : ℕ) : ℝ) * (Real.log n - 1) ≤ Real.log n - 1 := by
      nlinarith
    have hident : (n : ℝ) * Real.log n - n -
        (n : ℝ) * (1 - 1 / ((syl m - 1 : ℕ) : ℝ)) * (Real.log n - 1) =
        (n : ℝ) / ((syl m - 1 : ℕ) : ℝ) * (Real.log n - 1) := by ring
    linarith
  have hsum_syl : (n : ℝ) * ∑ i ∈ Finset.range m, Real.log (syl i : ℝ) / (syl i : ℝ) ≤
      (1084 / 1000 : ℝ) * (n : ℝ) := by
    exact mul_le_mul_of_nonneg_left (sum_log_syl_div_le m) hn_pos.le |>.trans_eq (mul_comm _ _)
  -- Remaining error term: ((m + 3) / 2) * log n ≤ (26 / 1000) * n
  suffices herr : (((m : ℝ) + 3) / 2) * Real.log n ≤ (26 / 1000 : ℝ) * (n : ℝ) by linarith
  by_cases hn1807 : n < 1807
  · -- Case 1: 1000 ≤ n < 1807, so m = 4
    have hm4 : m = 4 := by
      have hle4 : m ≤ 4 := by
        by_contra hgt
        have h4le : 4 ≤ m - 1 := by omega
        have := (syl_strictMono.monotone h4le).trans hprev
        rw [syl_four] at this
        omega
      have hge4 : 4 ≤ m := by
        by_contra hlt
        have := hnext.trans_le (syl_strictMono.monotone (show m ≤ 3 by omega))
        rw [syl_three] at this
        omega
      omega
    rw [hm4]
    have hlog1000 : Real.log (1000 : ℝ) ≤ 6932 / 1000 := by
      calc Real.log (1000 : ℝ) ≤ Real.log ((2 : ℝ) ^ 10) :=
            Real.log_le_log (by norm_num) (by norm_num)
        _ = 10 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 6932 / 1000 := by linarith [Real.log_two_lt_d9]
    have hlogn_ub : Real.log n ≤ (n : ℝ) / 1000 + 5932 / 1000 := by
      have hdiv := Real.log_le_sub_one_of_pos (div_pos hn_pos (by norm_num : (0 : ℝ) < 1000))
      rw [Real.log_div hn_pos.ne' (by norm_num)] at hdiv
      linarith
    have hn_r : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    norm_num
    linarith
  · -- Case 2: n ≥ 1807, so m ≥ 5 and 1807 * 1000^(m - 5) ≤ syl(m - 1) ≤ n
    have hn_ge : 1807 ≤ n := by omega
    have hm5 : 5 ≤ m := by
      by_contra hlt
      have := hnext.trans_le (syl_strictMono.monotone (show m ≤ 4 by omega))
      rw [syl_four] at this
      omega
    have hpow_le : 1807 * 1000 ^ (m - 5) ≤ n := by
      have h := syl_ge_1807_mul_pow (m - 5)
      rw [show 4 + (m - 5) = m - 1 by omega] at h
      exact h.trans hprev
    have h1000_pow : (1000 : ℝ) ^ (m - 5) ≤ (n : ℝ) := by
      have h1 : 1000 ^ (m - 5) ≤ n :=
        (Nat.le_mul_of_pos_left _ (by omega : 0 < 1807)).trans hpow_le
      exact_mod_cast h1
    have hlog1000_ge : (6 : ℝ) ≤ Real.log (1000 : ℝ) := by
      have h36 : (3 : ℝ) ^ 6 ≤ 1000 := by norm_num
      have h := Real.log_le_log (by norm_num) h36
      rw [Real.log_pow] at h
      norm_num at h
      linarith [Real.log_three_gt_d9]
    have hm_bound : (m : ℝ) ≤ 5 + Real.log n / 6 := by
      have hlogp := Real.log_le_log (by positivity : (0 : ℝ) < (1000 : ℝ) ^ (m - 5)) h1000_pow
      rw [Real.log_pow] at hlogp
      have hm_cast : ((m - 5 : ℕ) : ℝ) = (m : ℝ) - 5 := Nat.cast_sub hm5
      rw [hm_cast] at hlogp
      have hnn : (0 : ℝ) ≤ (m : ℝ) - 5 := by
        have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
        linarith
      have : ((m : ℝ) - 5) * 6 ≤ ((m : ℝ) - 5) * Real.log (1000 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog1000_ge hnn
      linarith
    -- Use u = sqrt(n / 1807) ≥ 1 so log n ≤ 2 * u + 5.626
    let u : ℝ := Real.sqrt ((n : ℝ) / 1807)
    have hn_r : (1807 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have hu_ge : 1 ≤ u := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      rw [one_pow, le_div_iff₀ (by norm_num)]
      linarith
    have hu_sq : u ^ 2 = (n : ℝ) / 1807 := Real.sq_sqrt (by positivity)
    have hlogn_u : Real.log n ≤ 2 * u + 5626 / 1000 := by
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge
      have hlog_u := Real.log_le_sub_one_of_pos hu_pos
      have hlog_div : Real.log ((n : ℝ) / 1807) = 2 * Real.log u := by
        rw [← hu_sq, Real.log_pow]; norm_num
      rw [Real.log_div hn_pos.ne' (by norm_num)] at hlog_div
      have h1807 := log_syl_4_le
      rw [syl_four] at h1807
      norm_num at h1807
      linarith
    have hcoeff : ((m : ℝ) + 3) / 2 ≤ 4 + (2 * u + 5626 / 1000) / 12 := by linarith
    have hmul : (((m : ℝ) + 3) / 2) * Real.log n ≤
        (4 + (2 * u + 5626 / 1000) / 12) * (2 * u + 5626 / 1000) := by
      exact mul_le_mul hcoeff hlogn_u hlogn_nn (by linarith)
    have hu_le_sq : u ≤ u ^ 2 := by nlinarith
    have hone_le_sq : 1 ≤ u ^ 2 := by nlinarith
    have hpoly : (4 + (2 * u + 5626 / 1000) / 12) * (2 * u + 5626 / 1000) ≤ 36 * u ^ 2 := by
      nlinarith
    rw [hu_sq] at hpoly
    linarith

/-! ### Part 3: Small-$n$ kernel verification ($n \le 1000$) and Equation (6) -/

private def lcmRec : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (lcmRec n) (n + 1)

private theorem lcmRec_eq_lcmUpto (n : ℕ) : lcmRec n = Nat.lcmUpto n := by
  induction n with
  | zero => simp [lcmRec, Nat.lcmUpto]
  | succ n ih =>
    rw [lcmRec, ih, Nat.lcmUpto, Nat.lcmUpto]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.lcm_insert]
    exact Nat.lcm_comm _ _

private def stepLcm (cur pow3 k : ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => some (cur, pow3)
  | fuel + 1 =>
    let cur' := Nat.lcm cur k
    let pow3' := pow3 * 3
    if cur' ≤ pow3' then stepLcm cur' pow3' (k + 1) fuel else none

private theorem stepLcm_sound :
    ∀ (fuel k cur pow3 resCur resPow : ℕ),
      cur = lcmRec (k - 1) →
      pow3 = 3 ^ (k - 1) →
      1 ≤ k →
      stepLcm cur pow3 k fuel = some (resCur, resPow) →
      resCur = lcmRec (k + fuel - 1) ∧ resPow = 3 ^ (k + fuel - 1) ∧
        ∀ j, k ≤ j → j < k + fuel → lcmRec j ≤ 3 ^ j
  | 0, k, cur, pow3, resCur, resPow, hcur, hpow, _, hstep => by
    simp only [stepLcm, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨rfl, rfl⟩
    refine ⟨by simpa using hcur, by simpa using hpow, fun j hkj hjlt => by omega⟩
  | fuel + 1, k, cur, pow3, resCur, resPow, hcur, hpow, hk1, hstep => by
    simp only [stepLcm] at hstep
    split at hstep
    · rename_i hle
      have hcur' : Nat.lcm cur k = lcmRec k := by
        cases k with
        | zero => omega
        | succ k' =>
          simp only [Nat.add_sub_cancel] at hcur
          rw [hcur, lcmRec]
      have hpow' : pow3 * 3 = 3 ^ k := by
        cases k with
        | zero => omega
        | succ k' =>
          simp only [Nat.add_sub_cancel] at hpow
          rw [hpow, pow_succ]
      obtain ⟨hrc, hrp, hall⟩ := stepLcm_sound fuel (k + 1) (Nat.lcm cur k) (pow3 * 3)
        resCur resPow (by simpa using hcur') (by simpa using hpow') (by omega) hstep
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm] using hrc,
        by simpa [Nat.add_assoc, Nat.add_comm] using hrp, fun j hkj hjlt => ?_⟩
      by_cases hjk : j = k
      · subst hjk
        rw [← hcur', ← hpow']
        exact hle
      · exact hall j (by omega) (by omega)
    · cases hstep

private def stepLcmBlocks (cur pow3 k : ℕ) : ℕ → Bool
  | 0 => true
  | blocks + 1 =>
    match stepLcm cur pow3 k 100 with
    | none => false
    | some (cur', pow3') => stepLcmBlocks cur' pow3' (k + 100) blocks

private theorem stepLcmBlocks_sound :
    ∀ (blocks k cur pow3 : ℕ),
      cur = lcmRec (k - 1) →
      pow3 = 3 ^ (k - 1) →
      1 ≤ k →
      stepLcmBlocks cur pow3 k blocks = true →
      ∀ j, k ≤ j → j < k + 100 * blocks → lcmRec j ≤ 3 ^ j
  | 0, _, _, _, _, _, _, _, j, hkj, hjlt => by omega
  | blocks + 1, k, cur, pow3, hcur, hpow, hk1, hblk, j, hkj, hjlt => by
    simp only [stepLcmBlocks] at hblk
    cases hst : stepLcm cur pow3 k 100 with
    | none => simp [hst] at hblk
    | some p =>
      rcases p with ⟨cur', pow3'⟩
      simp only [hst] at hblk
      obtain ⟨hrc, hrp, hall⟩ := stepLcm_sound 100 k cur pow3 cur' pow3' hcur hpow hk1 hst
      by_cases hj : j < k + 100
      · exact hall j hkj hj
      · exact stepLcmBlocks_sound blocks (k + 100) cur' pow3' hrc hrp (by omega) hblk
          j (by omega) (by omega)

private theorem checkLcm_1000 : stepLcmBlocks 1 1 1 10 = true := by decide

private theorem lcmUpto_le_three_pow_of_le_1000 {k : ℕ} (hk : k ≤ 1000) :
    Nat.lcmUpto k ≤ 3 ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [Nat.lcmUpto]
  · rw [← lcmRec_eq_lcmUpto]
    exact stepLcmBlocks_sound 10 1 1 1 rfl rfl le_rfl checkLcm_1000 k hkpos (by omega)

/-- **Equation (6)** (`eq:1.11`, `main.tex:1159`): For every natural number $k$,
$\log(k^!) \le 1.11 \, k$. -/
theorem log_lcmUpto_le (k : ℕ) :
    Real.log (Nat.lcmUpto k : ℝ) ≤ (111 / 100 : ℝ) * (k : ℝ) := by
  by_cases hk : k ≤ 1000
  · have hle : (Nat.lcmUpto k : ℝ) ≤ (3 : ℝ) ^ k := by
      exact_mod_cast lcmUpto_le_three_pow_of_le_1000 hk
    have hlog := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos k) hle
    rw [Real.log_pow] at hlog
    have h3 : Real.log 3 ≤ 111 / 100 := by linarith [Real.log_three_lt_d9]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  · exact hanson_log_lcmUpto_le (by omega)

/-- Equivalent statement of Equation (6) in terms of the second Chebyshev function
$\psi(k) = \log(k^!)$. -/
theorem psi_le_111_mul (k : ℕ) : Chebyshev.psi k ≤ (111 / 100 : ℝ) * (k : ℝ) := by
  rw [Chebyshev.psi_eq_log_lcmUpto]
  exact log_lcmUpto_le k

/-- Witness that the intermediate Chebyshev prime-counting inequality
$\pi(k) \le 1.11 \, k / \log k$ cited in the proof of Theorem 7 (`main.tex:1174`) fails at
$k = 113$, where $\pi(113) = 30 > 1.11 \cdot 113 / \log 113 \approx 26.53$. -/
theorem primeCounting_113_gt_chebyshev_111 :
    (111 / 100 : ℝ) * 113 / Real.log 113 < (Nat.primeCounting 113 : ℝ) := by
  have hpi113 : 30 ≤ Nat.primeCounting 113 := by
    let ps : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
      53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113}
    have hcard : ps.card = 30 := by decide
    have hsub : ps ⊆ Nat.primesLE 113 := by
      intro p hp
      rw [Nat.mem_primesLE]
      simp only [ps, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by omega, by decide⟩
    rw [← Nat.primesLE_card_eq_primeCounting, ← hcard]
    exact Finset.card_le_card hsub
  have hpi113_r : (30 : ℝ) ≤ (Nat.primeCounting 113 : ℝ) := by exact_mod_cast hpi113
  have hlog_gt : (43 / 10 : ℝ) < Real.log 113 := by
    have h81 : (3 : ℝ) ^ 4 < 113 := by norm_num
    have h := Real.log_lt_log (by norm_num) h81
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_three_gt_d9]
  have hlog_pos : 0 < Real.log 113 := by linarith
  have h30 : (111 / 100 : ℝ) * 113 / Real.log 113 < 30 := by
    rw [div_lt_iff₀ hlog_pos]
    norm_num
    linarith
  linarith

/-! ### Part 4: Theorem 7 — State-complexity lower bound in dynamic networks -/

/-- **Theorem 7** (`thm:lb`, `main.tex:1143-1147`, `Nat.floor` form): For any period $P > 1$,
any bounded-memory algorithm solving mod-$P$ synchronization in the class of dynamic networks
with finite dynamic diameter and at most $n$ nodes (even under diffusive starts) requires at
least $1 + \lfloor \frac{1}{1.11} \log(n / 2) \rfloor$ states. -/
theorem dynamic_diffusive_sync_card_lower_bound {Q M : Type*} [Finite Q] {alg : Algorithm Q M}
    {P n : ℕ} (hP : 1 < P) (hsolve : SolvesDynamicDiffusiveSyncLe alg P n) :
    1 + ⌊(1 / (111 / 100 : ℝ)) * Real.log ((n : ℝ) / 2)⌋₊ ≤ Nat.card Q := by
  have hcard_pos : 0 < Nat.card Q := Nat.card_pos_iff.mpr ⟨alg.nonempty_state, inferInstance⟩
  by_cases hn2 : n < 2
  · have hlog_le : Real.log ((n : ℝ) / 2) ≤ 0 := by
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · simp
      · exact Real.log_nonpos (by norm_num) (by norm_num)
    have hfloor : ⌊(1 / (111 / 100 : ℝ)) * Real.log ((n : ℝ) / 2)⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (by nlinarith)
    omega
  · have hgt : n < 2 * Nat.lcmUpto (Nat.card Q) := lcmUpto_card_gt_half hP hsolve
    have hn_half_pos : (0 : ℝ) < (n : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      linarith
    have hgt_real : (n : ℝ) / 2 < (Nat.lcmUpto (Nat.card Q) : ℝ) := by
      have : (n : ℝ) < 2 * (Nat.lcmUpto (Nat.card Q) : ℝ) := by exact_mod_cast hgt
      linarith
    have hlog_lt : Real.log ((n : ℝ) / 2) < Real.log (Nat.lcmUpto (Nat.card Q) : ℝ) :=
      Real.log_lt_log hn_half_pos hgt_real
    have hcheb := log_lcmUpto_le (Nat.card Q)
    have hlt_card : (1 / (111 / 100 : ℝ)) * Real.log ((n : ℝ) / 2) < (Nat.card Q : ℝ) := by
      linarith
    have hnonneg : 0 ≤ (1 / (111 / 100 : ℝ)) * Real.log ((n : ℝ) / 2) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) / 2 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
        linarith
      exact mul_nonneg (by norm_num) (Real.log_nonneg h1)
    have hfloor_lt : ⌊(1 / (111 / 100 : ℝ)) * Real.log ((n : ℝ) / 2)⌋₊ < Nat.card Q :=
      (Nat.floor_lt hnonneg).mpr hlt_card
    omega

/-- **Theorem 7** (`thm:lb`, `Int.floor` form): matches the literal floor expression
$1 + \lfloor \frac{1}{1.11} \log(n / 2) \rfloor \in \mathbb{Z}$ for all $n \ge 1$. -/
theorem dynamic_diffusive_sync_card_lower_bound_int {Q M : Type*} [Finite Q] {alg : Algorithm Q M}
    {P n : ℕ} (hP : 1 < P) (hn : 0 < n) (hsolve : SolvesDynamicDiffusiveSyncLe alg P n) :
    1 + ⌊(1 / (111 / 100 : ℝ)) * Real.log ((n : ℝ) / 2)⌋ ≤ (Nat.card Q : ℤ) := by
  have hgt : n < 2 * Nat.lcmUpto (Nat.card Q) := lcmUpto_card_gt_half hP hsolve
  have hn_half_pos : (0 : ℝ) < (n : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hgt_real : (n : ℝ) / 2 < (Nat.lcmUpto (Nat.card Q) : ℝ) := by
    have : (n : ℝ) < 2 * (Nat.lcmUpto (Nat.card Q) : ℝ) := by exact_mod_cast hgt
    linarith
  have hlog_lt : Real.log ((n : ℝ) / 2) < Real.log (Nat.lcmUpto (Nat.card Q) : ℝ) :=
    Real.log_lt_log hn_half_pos hgt_real
  have hcheb := log_lcmUpto_le (Nat.card Q)
  have hlt_card : (1 / (111 / 100 : ℝ)) * Real.log ((n : ℝ) / 2) < ((Nat.card Q : ℤ) : ℝ) := by
    push_cast
    linarith
  have hfloor_lt : ⌊(1 / (111 / 100 : ℝ)) * Real.log ((n : ℝ) / 2)⌋ < (Nat.card Q : ℤ) :=
    Int.floor_lt.mpr hlt_card
  omega

/-- **Theorem 7** (`thm:lb`, general `ENat.card` form without `[Finite Q]`): works for both
finite and infinite state spaces $\mathcal{Q}$. -/
theorem dynamic_diffusive_sync_enatCard_lower_bound {Q M : Type*} {alg : Algorithm Q M}
    {P n : ℕ} (hP : 1 < P) (hsolve : SolvesDynamicDiffusiveSyncLe alg P n) :
    ((1 + ⌊(1 / (111 / 100 : ℝ)) * Real.log ((n : ℝ) / 2)⌋₊ : ℕ) : ℕ∞) ≤ ENat.card Q := by
  by_cases hfin : Finite Q
  · have hnat := dynamic_diffusive_sync_card_lower_bound hP hsolve
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast hnat
  · rw [@ENat.card_eq_top_of_infinite Q (not_finite_iff_infinite.mp hfin)]
    exact le_top

/-- **Theorem 7** (`thm:lb`) for arbitrary asynchronous starts (`SolvesDynamicSyncLe`). -/
theorem dynamic_sync_card_lower_bound {Q M : Type*} [Finite Q] {alg : Algorithm Q M}
    {P n : ℕ} (hP : 1 < P) (hsolve : SolvesDynamicSyncLe alg P n) :
    1 + ⌊(1 / (111 / 100 : ℝ)) * Real.log ((n : ℝ) / 2)⌋₊ ≤ Nat.card Q :=
  dynamic_diffusive_sync_card_lower_bound hP
    (solvesDynamicDiffusiveSyncLe_of_solvesDynamicSyncLe hsolve)

/-- **Theorem 7** (`thm:lb`, `ENat.card` form) for arbitrary asynchronous starts. -/
theorem dynamic_sync_enatCard_lower_bound {Q M : Type*} {alg : Algorithm Q M}
    {P n : ℕ} (hP : 1 < P) (hsolve : SolvesDynamicSyncLe alg P n) :
    ((1 + ⌊(1 / (111 / 100 : ℝ)) * Real.log ((n : ℝ) / 2)⌋₊ : ℕ) : ℕ∞) ≤ ENat.card Q :=
  dynamic_diffusive_sync_enatCard_lower_bound hP
    (solvesDynamicDiffusiveSyncLe_of_solvesDynamicSyncLe hsolve)

/-! ### Part 5: Non-degenerate finite-state witness for `SolvesDynamicSyncLe` -/

/-- A 4-state self-stabilizing mod-2 synchronization algorithm on dynamic networks of size
at most $2$: each node broadcasts its state $q \in \mathbb{Z}/4\mathbb{Z}$, outputs clock
$q \bmod 2$, jumps to $q + 2$ if it receives $q + 1$, and otherwise advances to $q + 1$. -/
def fourStateDynSyncAlg : Algorithm (Fin 4) (Fin 4) where
  initStates := Set.univ
  initStates_nonempty := ⟨0, Set.mem_univ _⟩
  send q := q
  trans q S := if (q + 1) ∈ S.val then q + 2 else q + 1
  clock q := (q.val % 2 : ℤ)

theorem fourStateDynSyncAlg_isSelfStabilizing : fourStateDynSyncAlg.IsSelfStabilizing := by rfl

private def addNat4 (q : Fin 4) (m : ℕ) : Fin 4 :=
  ⟨(q.val + m) % 4, Nat.mod_lt _ (by omega)⟩

private theorem addNat4_zero (q : Fin 4) : addNat4 q 0 = q := by
  fin_cases q <;> decide

private theorem addNat4_succ (q : Fin 4) (m : ℕ) : addNat4 q (m + 1) = addNat4 q m + 1 := by
  apply Fin.ext
  change (q.val + (m + 1)) % 4 = ((q.val + m) % 4 + 1) % 4
  omega

private theorem addNat4_clock_modEq (q : Fin 4) (m : ℕ) :
    fourStateDynSyncAlg.clock (addNat4 q m) ≡
      fourStateDynSyncAlg.clock q + (m : ℤ) [ZMOD ((2 : ℕ) : ℤ)] := by
  change (((q.val + m) % 4 % 2 : ℕ) : ℤ) ≡ ((q.val % 2 : ℕ) : ℤ) + (m : ℤ) [ZMOD 2]
  rw [Int.modEq_iff_dvd]
  have h : (q.val + m) % 4 % 2 = (q.val + m) % 2 := by omega
  rw [h]
  refine ⟨(((q.val + m) / 2 - q.val / 2 : ℕ) : ℤ), ?_⟩
  omega

private theorem fin4_clock_add_two (q : Fin 4) :
    fourStateDynSyncAlg.clock (q + 2) = fourStateDynSyncAlg.clock q := by
  fin_cases q <;> decide

private theorem addNat4_add_one (q : Fin 4) (m : ℕ) : addNat4 (q + 1) m = addNat4 q m + 1 := by
  induction m with
  | zero => rw [addNat4_zero, addNat4_zero]
  | succ m ih => rw [addNat4_succ, addNat4_succ, ih]

private theorem addNat4_add_two (q : Fin 4) (m : ℕ) : addNat4 (q + 2) m = addNat4 q m + 2 := by
  induction m with
  | zero => rw [addNat4_zero, addNat4_zero]
  | succ m ih =>
    rw [addNat4_succ, addNat4_succ, ih]
    generalize addNat4 q m = x
    fin_cases x <;> decide

private theorem fourState_step_of_exists {n : ℕ} {G : DynamicGraph n} {sched : StartSchedule n}
    {init : Fin n → Fin 4} {t : ℕ} {i : Fin n} (hact : sched.activationTime i ≤ t + 1)
    (hex : ∃ u : Fin n, (effectiveGraph G sched (t + 1)).Adj u i ∧
      exec fourStateDynSyncAlg G sched init t u = exec fourStateDynSyncAlg G sched init t i + 1) :
    exec fourStateDynSyncAlg G sched init (t + 1) i =
      exec fourStateDynSyncAlg G sched init t i + 2 := by
  rw [exec_succ_active _ _ _ _ t i hact]
  have hmem : (exec fourStateDynSyncAlg G sched init t i + 1) ∈
      (receivedMsgs fourStateDynSyncAlg G sched (t + 1)
        (exec fourStateDynSyncAlg G sched init t) i hact).val := by
    rw [receivedMsgs_val, Multiset.mem_map]
    obtain ⟨u, hadj, hu⟩ := hex
    exact ⟨u, (mem_inNeighbors G sched (t + 1) i u).mpr hadj, hu⟩
  change (if (exec fourStateDynSyncAlg G sched init t i + 1) ∈
      (receivedMsgs fourStateDynSyncAlg G sched (t + 1)
        (exec fourStateDynSyncAlg G sched init t) i hact).val
    then exec fourStateDynSyncAlg G sched init t i + 2
    else exec fourStateDynSyncAlg G sched init t i + 1) = _
  simp only [hmem, ↓reduceIte]

private theorem fourState_step_of_not_exists {n : ℕ} {G : DynamicGraph n} {sched : StartSchedule n}
    {init : Fin n → Fin 4} {t : ℕ} {i : Fin n} (hact : sched.activationTime i ≤ t + 1)
    (hno : ¬ ∃ u : Fin n, (effectiveGraph G sched (t + 1)).Adj u i ∧
      exec fourStateDynSyncAlg G sched init t u = exec fourStateDynSyncAlg G sched init t i + 1) :
    exec fourStateDynSyncAlg G sched init (t + 1) i =
      exec fourStateDynSyncAlg G sched init t i + 1 := by
  rw [exec_succ_active _ _ _ _ t i hact]
  have hnmem : (exec fourStateDynSyncAlg G sched init t i + 1) ∉
      (receivedMsgs fourStateDynSyncAlg G sched (t + 1)
        (exec fourStateDynSyncAlg G sched init t) i hact).val := by
    rw [receivedMsgs_val, Multiset.mem_map]
    rintro ⟨u, hu, heq⟩
    exact hno ⟨u, (mem_inNeighbors G sched (t + 1) i u).mp hu, heq⟩
  change (if (exec fourStateDynSyncAlg G sched init t i + 1) ∈
      (receivedMsgs fourStateDynSyncAlg G sched (t + 1)
        (exec fourStateDynSyncAlg G sched init t) i hact).val
    then exec fourStateDynSyncAlg G sched init t i + 2
    else exec fourStateDynSyncAlg G sched init t i + 1) = _
  simp only [hnmem, ↓reduceIte]

private theorem exists_direct_edge_fin2 {G : DynamicGraph 2} {t D : ℕ} {u v : Fin 2}
    (huv : u ≠ v) (hreach : (intervalProd G.graph (t + 1) D).Adj u v) :
    ∃ r < D, (G.graph (t + 1 + r)).Adj u v := by
  induction D with
  | zero =>
    rw [intervalProd_zero, idDigraph_adj] at hreach
    exact absurd hreach huv
  | succ D ih =>
    rw [intervalProd_succ, digraphComp_adj] at hreach
    obtain ⟨w, h1, h2⟩ := hreach
    by_cases hwu : w = u
    · subst hwu
      exact ⟨D, Nat.lt_succ_self D, h2⟩
    · have hwv : w = v := by fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
      subst hwv
      obtain ⟨r, hr, hadj⟩ := ih h1
      exact ⟨r, Nat.lt_succ_of_lt hr, hadj⟩

private theorem fourState_sync_of_eq_or_opp {G : DynamicGraph 2} {sched : StartSchedule 2}
    {init : Fin 2 → Fin 4} {T : ℕ}
    (hact : ∀ i : Fin 2, sched.activationTime i ≤ T + 1)
    (heq : exec fourStateDynSyncAlg G sched init T 0 = exec fourStateDynSyncAlg G sched init T 1 ∨
      exec fourStateDynSyncAlg G sched init T 1 =
        exec fourStateDynSyncAlg G sched init T 0 + 2) :
    SynchronizedFrom fourStateDynSyncAlg 2
      (exec fourStateDynSyncAlg G sched init) T := by
  have hinv : ∀ m : ℕ,
      exec fourStateDynSyncAlg G sched init (T + m) 0 =
        addNat4 (exec fourStateDynSyncAlg G sched init T 0) m ∧
      exec fourStateDynSyncAlg G sched init (T + m) 1 =
        addNat4 (exec fourStateDynSyncAlg G sched init T 1) m := by
    intro m
    induction m with
    | zero => simp [addNat4_zero]
    | succ m ih =>
      have hne01 : exec fourStateDynSyncAlg G sched init (T + m) 1 ≠
          exec fourStateDynSyncAlg G sched init (T + m) 0 + 1 := by
        rw [ih.1, ih.2]
        rcases heq with h | h
        · rw [h]; generalize addNat4 (exec fourStateDynSyncAlg G sched init T 1) m = x
          fin_cases x <;> decide
        · rw [h, addNat4_add_two]
          generalize addNat4 (exec fourStateDynSyncAlg G sched init T 0) m = x
          fin_cases x <;> decide
      have hne10 : exec fourStateDynSyncAlg G sched init (T + m) 0 ≠
          exec fourStateDynSyncAlg G sched init (T + m) 1 + 1 := by
        rw [ih.1, ih.2]
        rcases heq with h | h
        · rw [h]; generalize addNat4 (exec fourStateDynSyncAlg G sched init T 1) m = x
          fin_cases x <;> decide
        · rw [h, addNat4_add_two]
          generalize addNat4 (exec fourStateDynSyncAlg G sched init T 0) m = x
          fin_cases x <;> decide
      have hself : ∀ x : Fin 4, x ≠ x + 1 := fun x => by fin_cases x <;> decide
      have hs0 : exec fourStateDynSyncAlg G sched init (T + m + 1) 0 =
          exec fourStateDynSyncAlg G sched init (T + m) 0 + 1 := by
        refine fourState_step_of_not_exists (by have := hact 0; omega) ?_
        rintro ⟨u, _, hu⟩
        fin_cases u
        · exact hself _ hu
        · exact hne01 hu
      have hs1 : exec fourStateDynSyncAlg G sched init (T + m + 1) 1 =
          exec fourStateDynSyncAlg G sched init (T + m) 1 + 1 := by
        refine fourState_step_of_not_exists (by have := hact 1; omega) ?_
        rintro ⟨u, _, hu⟩
        fin_cases u
        · exact hne10 hu
        · exact hself _ hu
      constructor
      · rw [← Nat.add_assoc, hs0, ih.1, addNat4_succ]
      · rw [← Nat.add_assoc, hs1, ih.2, addNat4_succ]
  refine ⟨fourStateDynSyncAlg.clock (exec fourStateDynSyncAlg G sched init T 0) - (T : ℤ),
    fun t ht i => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hcast : ((T + m : ℕ) : ℤ) +
      (fourStateDynSyncAlg.clock (exec fourStateDynSyncAlg G sched init T 0) - (T : ℤ)) =
      fourStateDynSyncAlg.clock (exec fourStateDynSyncAlg G sched init T 0) + (m : ℤ) := by
    push_cast; ring
  rw [hcast]
  have hi2 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi2 with rfl | rfl
  · rw [(hinv m).1]
    exact addNat4_clock_modEq _ _
  · rw [(hinv m).2]
    rcases heq with h | h
    · rw [← h]
      exact addNat4_clock_modEq _ _
    · rw [h, addNat4_add_two, fin4_clock_add_two]
      exact addNat4_clock_modEq _ _

/-- Non-degenerate finite-state witness: `fourStateDynSyncAlg` solves mod-2 synchronization on
all dynamic networks with finite dynamic diameter and at most $2$ nodes, even under arbitrary
asynchronous starts. -/
theorem fourStateDynSyncAlg_solvesDynamicSyncLe_two :
    SolvesDynamicSyncLe fourStateDynSyncAlg 2 2 := by
  intro k hkpos hkle G sched ⟨D, _, hD⟩ init _
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · -- k = 1: single node advances by +1 every round once active
    let T := sched.activationTime 0
    have hinv : ∀ m : ℕ,
        exec fourStateDynSyncAlg G sched init (T + m) 0 =
          addNat4 (exec fourStateDynSyncAlg G sched init T 0) m := by
      intro m
      induction m with
      | zero => simp [addNat4_zero]
      | succ m ih =>
        rw [← Nat.add_assoc, fourState_step_of_not_exists (by dsimp [T]; omega), ih, addNat4_succ]
        rintro ⟨u, _, hu⟩
        have hu0 : u = 0 := Subsingleton.elim u 0
        subst hu0
        generalize exec fourStateDynSyncAlg G sched init (T + m) 0 = x at hu
        fin_cases x <;> simp_all
    refine ⟨T, fourStateDynSyncAlg.clock (exec fourStateDynSyncAlg G sched init T 0) - (T : ℤ),
      fun t ht i => ?_⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hcast : ((T + m : ℕ) : ℤ) +
        (fourStateDynSyncAlg.clock (exec fourStateDynSyncAlg G sched init T 0) - (T : ℤ)) =
        fourStateDynSyncAlg.clock (exec fourStateDynSyncAlg G sched init T 0) + (m : ℤ) := by
      push_cast; ring
    rw [hcast, hinv m]
    exact addNat4_clock_modEq _ _
  · -- k = 2: wait until both nodes are active at T, then analyze (s_0(T), s_1(T)) ∈ Fin 4 × Fin 4
    classical
    let T := max (sched.activationTime 0) (sched.activationTime 1)
    have hact_all : ∀ i : Fin 2, sched.activationTime i ≤ T + 1 := by
      intro i; fin_cases i <;> simp [T] <;> omega
    let a := exec fourStateDynSyncAlg G sched init T 0
    let b := exec fourStateDynSyncAlg G sched init T 1
    have hcases_all : ∀ x y : Fin 4, x = y ∨ y = x + 2 ∨ y = x + 1 ∨ x = y + 1 := fun x y => by
      fin_cases x <;> fin_cases y <;> decide
    have hcases : a = b ∨ b = a + 2 ∨ b = a + 1 ∨ a = b + 1 := hcases_all a b
    have hself : ∀ x : Fin 4, x ≠ x + 1 := fun x => by fin_cases x <;> decide
    have hne2 : ∀ x : Fin 4, x ≠ x + 1 + 1 := fun x => by fin_cases x <;> decide
    rcases hcases with hab | hab | hab | hab
    · exact ⟨T, fourState_sync_of_eq_or_opp hact_all (Or.inl hab)⟩
    · exact ⟨T, fourState_sync_of_eq_or_opp hact_all (Or.inr hab)⟩
    · -- Case b = a + 1: wait for the first direct edge 1 → 0 after round T
      have hex10 : ∃ r, (G.graph (T + 1 + r)).Adj 1 0 := by
        obtain ⟨r, _, hadj⟩ := exists_direct_edge_fin2 (by decide : (1 : Fin 2) ≠ 0) (hD T 1 0)
        exact ⟨r, hadj⟩
      let r₀ := Nat.find hex10
      have hr₀_adj : (G.graph (T + 1 + r₀)).Adj 1 0 := Nat.find_spec hex10
      have hbefore : ∀ j ≤ r₀,
          exec fourStateDynSyncAlg G sched init (T + j) 0 = addNat4 a j ∧
          exec fourStateDynSyncAlg G sched init (T + j) 1 = addNat4 a j + 1 := by
        intro j hj
        induction j with
        | zero => simp [a, b, hab, addNat4_zero]
        | succ j ih =>
          have ih' := ih (by omega)
          have hno_edge : ¬ (G.graph (T + 1 + j)).Adj 1 0 := Nat.find_min hex10 (by omega)
          have hs0 : exec fourStateDynSyncAlg G sched init (T + j + 1) 0 =
              exec fourStateDynSyncAlg G sched init (T + j) 0 + 1 := by
            refine fourState_step_of_not_exists (by have := hact_all 0; omega) ?_
            rintro ⟨u, hadj, hu⟩
            fin_cases u
            · exact hself _ hu
            · rw [effectiveGraph_adj] at hadj
              have hadjG := hadj.2.2
              rw [show T + j + 1 = T + 1 + j by omega] at hadjG
              exact hno_edge hadjG
          have hs1 : exec fourStateDynSyncAlg G sched init (T + j + 1) 1 =
              exec fourStateDynSyncAlg G sched init (T + j) 1 + 1 := by
            refine fourState_step_of_not_exists (by have := hact_all 1; omega) ?_
            rintro ⟨u, _, hu⟩
            have hu2 : u = 0 ∨ u = 1 := by fin_cases u <;> simp
            rcases hu2 with rfl | rfl
            · rw [ih'.1, ih'.2] at hu
              exact hne2 _ hu
            · exact hself _ hu
          constructor
          · rw [← Nat.add_assoc, hs0, ih'.1, addNat4_succ]
          · rw [← Nat.add_assoc, hs1, ih'.2, addNat4_succ]
      have hpre := hbefore r₀ le_rfl
      have hsync_eq : exec fourStateDynSyncAlg G sched init (T + r₀ + 1) 0 =
          exec fourStateDynSyncAlg G sched init (T + r₀ + 1) 1 := by
        have hs0 : exec fourStateDynSyncAlg G sched init (T + r₀ + 1) 0 =
            exec fourStateDynSyncAlg G sched init (T + r₀) 0 + 2 := by
          refine fourState_step_of_exists (by have := hact_all 0; omega) ⟨1, ?_, ?_⟩
          · rw [effectiveGraph_adj]
            refine ⟨by have := hact_all 1; omega, by have := hact_all 0; omega, ?_⟩
            rwa [show T + r₀ + 1 = T + 1 + r₀ by omega]
          · rw [hpre.1, hpre.2]
        have hs1 : exec fourStateDynSyncAlg G sched init (T + r₀ + 1) 1 =
            exec fourStateDynSyncAlg G sched init (T + r₀) 1 + 1 := by
          refine fourState_step_of_not_exists (by have := hact_all 1; omega) ?_
          rintro ⟨u, _, hu⟩
          have hu2 : u = 0 ∨ u = 1 := by fin_cases u <;> simp
          rcases hu2 with rfl | rfl
          · rw [hpre.1, hpre.2] at hu
            exact hne2 _ hu
          · exact hself _ hu
        rw [hs0, hs1, hpre.1, hpre.2]
        generalize addNat4 a r₀ = x
        fin_cases x <;> decide
      exact ⟨T + r₀ + 1, fourState_sync_of_eq_or_opp
        (fun i => by have := hact_all i; omega) (Or.inl hsync_eq)⟩
    · -- Case a = b + 1: wait for the first direct edge 0 → 1 after round T
      have hex01 : ∃ r, (G.graph (T + 1 + r)).Adj 0 1 := by
        obtain ⟨r, _, hadj⟩ := exists_direct_edge_fin2 (by decide : (0 : Fin 2) ≠ 1) (hD T 0 1)
        exact ⟨r, hadj⟩
      let r₀ := Nat.find hex01
      have hr₀_adj : (G.graph (T + 1 + r₀)).Adj 0 1 := Nat.find_spec hex01
      have hbefore : ∀ j ≤ r₀,
          exec fourStateDynSyncAlg G sched init (T + j) 0 = addNat4 b j + 1 ∧
          exec fourStateDynSyncAlg G sched init (T + j) 1 = addNat4 b j := by
        intro j hj
        induction j with
        | zero => simp [a, b, hab, addNat4_zero]
        | succ j ih =>
          have ih' := ih (by omega)
          have hno_edge : ¬ (G.graph (T + 1 + j)).Adj 0 1 := Nat.find_min hex01 (by omega)
          have hs0 : exec fourStateDynSyncAlg G sched init (T + j + 1) 0 =
              exec fourStateDynSyncAlg G sched init (T + j) 0 + 1 := by
            refine fourState_step_of_not_exists (by have := hact_all 0; omega) ?_
            rintro ⟨u, _, hu⟩
            have hu2 : u = 0 ∨ u = 1 := by fin_cases u <;> simp
            rcases hu2 with rfl | rfl
            · exact hself _ hu
            · rw [ih'.1, ih'.2] at hu
              exact hne2 _ hu
          have hs1 : exec fourStateDynSyncAlg G sched init (T + j + 1) 1 =
              exec fourStateDynSyncAlg G sched init (T + j) 1 + 1 := by
            refine fourState_step_of_not_exists (by have := hact_all 1; omega) ?_
            rintro ⟨u, hadj, hu⟩
            have hu2 : u = 0 ∨ u = 1 := by fin_cases u <;> simp
            rcases hu2 with rfl | rfl
            · rw [effectiveGraph_adj] at hadj
              have hadjG := hadj.2.2
              rw [show T + j + 1 = T + 1 + j by omega] at hadjG
              exact hno_edge hadjG
            · exact hself _ hu
          constructor
          · rw [← Nat.add_assoc, hs0, ih'.1, addNat4_succ]
          · rw [← Nat.add_assoc, hs1, ih'.2, addNat4_succ]
      have hpre := hbefore r₀ le_rfl
      have hsync_eq : exec fourStateDynSyncAlg G sched init (T + r₀ + 1) 0 =
          exec fourStateDynSyncAlg G sched init (T + r₀ + 1) 1 := by
        have hs0 : exec fourStateDynSyncAlg G sched init (T + r₀ + 1) 0 =
            exec fourStateDynSyncAlg G sched init (T + r₀) 0 + 1 := by
          refine fourState_step_of_not_exists (by have := hact_all 0; omega) ?_
          rintro ⟨u, _, hu⟩
          have hu2 : u = 0 ∨ u = 1 := by fin_cases u <;> simp
          rcases hu2 with rfl | rfl
          · exact hself _ hu
          · rw [hpre.1, hpre.2] at hu
            exact hne2 _ hu
        have hs1 : exec fourStateDynSyncAlg G sched init (T + r₀ + 1) 1 =
            exec fourStateDynSyncAlg G sched init (T + r₀) 1 + 2 := by
          refine fourState_step_of_exists (by have := hact_all 1; omega) ⟨0, ?_, ?_⟩
          · rw [effectiveGraph_adj]
            refine ⟨by have := hact_all 0; omega, by have := hact_all 1; omega, ?_⟩
            rwa [show T + r₀ + 1 = T + 1 + r₀ by omega]
          · rw [hpre.1, hpre.2]
        rw [hs0, hs1, hpre.1, hpre.2]
        generalize addNat4 b r₀ = x
        fin_cases x <;> decide
      exact ⟨T + r₀ + 1, fourState_sync_of_eq_or_opp
        (fun i => by have := hact_all i; omega) (Or.inl hsync_eq)⟩

/-- Non-degenerate finite-state witness for `SolvesDynamicDiffusiveSyncLe` at $P = 2, n = 2$. -/
theorem fourStateDynSyncAlg_solvesDynamicDiffusiveSyncLe_two :
    SolvesDynamicDiffusiveSyncLe fourStateDynSyncAlg 2 2 :=
  solvesDynamicDiffusiveSyncLe_of_solvesDynamicSyncLe fourStateDynSyncAlg_solvesDynamicSyncLe_two

end Papers.arxiv_2411_10289
