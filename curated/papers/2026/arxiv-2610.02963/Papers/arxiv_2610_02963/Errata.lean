module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Zhang,
   "An Adaptive Symplectic Proximal Point Algorithm: Faster Convergence and Improved Numerical
   Performance", arXiv:2610.02963, https://arxiv.org/abs/2610.02963.
   Original paper copyright (c) 2026 Yi Zhang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_2610_02963.StrongMonotone

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Source Discrepancy Counterexamples for `arXiv:2610.02963`

Compiling Lean counterexamples verifying the source discrepancies documented in
`README.md#formalization-notes`:

1. **Proposition A.1 (Cauchy Condensation Test, Appendix A, lines 633–635)**: stated without the
   nonincreasing (`Antitone`) hypothesis. Without monotonicity, both implications fail for general
   nonnegative real sequences.
2. **Proof of Theorem 3.6 (Section 3.2, lines 478–486)**: in analyzing the sign of $h_2(\sigma)$,
   the proof tests $r^2 - r - 2(r + 1)c \ge 0$ (omitting $-2$) instead of
   $r^2 - r - 2 - 2(r + 1)c \ge 0$, falsely claiming $h_2(\sigma) \ge 0$ for all $\sigma > 0$ and
   omitting the upper bound $-\frac{2(1 - \alpha)(r - 1 - c)}{r^2 - r - 2 - 2(r + 1)c}$.
   Theorem 3.6 itself remains valid and is proved without gaps in
   `Papers.arxiv_2610_02963.StrongMonotone`.

## Main declarations

All declarations below live in namespace `Papers.arxiv_2610_02963`:

- `not_summable_of_summable_condensed_counterexample`: nonnegative sequence whose condensed series
  $\sum_{k=0}^\infty 2^k a_{2^k}$ converges while $\sum_{k=0}^\infty a_k$ diverges.
- `summable_of_not_summable_condensed_counterexample`: nonnegative sequence for which
  $\sum_{k=0}^\infty a_k$ converges while $\sum_{k=0}^\infty 2^k a_{2^k}$ diverges.
- `theorem36_branch_condition_counterexample`: explicit parameter tuple
  $(r, c, \alpha, \mu, \sigma)$ on a maximally monotone $\mu$-strongly monotone operator in
  $\mathbb{R}^2$ satisfying all standing assumptions and the paper's second-branch test
  $r^2 - r - 2(r + 1)c \ge 0$ together with the stated upper bound on $\sigma$, while
  $h_2(\sigma) < 0$.

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2610.02963`):
- Proposition A.1 (Appendix A, lines 633–635):
  `not_summable_of_summable_condensed_counterexample`,
  `summable_of_not_summable_condensed_counterexample`.
- Theorem 3.6 proof branch (Section 3.2, lines 473–486):
  `theorem36_branch_condition_counterexample`.

## Formalization Notes

This module contains the compiling counterexamples accompanying `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MonotoneOperator
open scoped Topology

namespace Papers.arxiv_2610_02963

/-! ### Proposition A.1: Missing Monotonicity in Cauchy Condensation Test -/

section CauchyCondensationErratum

/-- Counterexample showing that without a nonincreasing hypothesis, convergence of
$\sum_{k=0}^\infty 2^k a_{2^k}$ does not imply convergence of $\sum_{k=0}^\infty a_k$ for a
nonnegative sequence $\{a_k\}$. -/
theorem not_summable_of_summable_condensed_counterexample :
    ∃ a : ℕ → ℝ,
      (∀ k : ℕ, 0 ≤ a k) ∧
      Summable (fun k : ℕ ↦ (2 : ℝ) ^ k * a (2 ^ k)) ∧
      ¬ Summable a := by
  classical
  let a : ℕ → ℝ := fun k ↦ if ∃ n : ℕ, k = 2 ^ n then 0 else 1
  refine ⟨a, fun k ↦ ?_, ?_, ?_⟩
  · dsimp only [a]
    split_ifs <;> norm_num
  · have hzero : (fun k : ℕ ↦ (2 : ℝ) ^ k * a (2 ^ k)) = 0 := funext fun k ↦ by
      dsimp only [a]
      simp
    rw [hzero]
    exact summable_zero
  · intro hsum
    have htend : Tendsto a atTop (𝓝 0) := hsum.tendsto_atTop_zero
    obtain ⟨K, hK⟩ :=
      eventually_atTop.mp (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    have hge : K ≤ 2 * K + 3 := by omega
    have hlt := hK (2 * K + 3) hge
    have hnotpow : ¬ ∃ n : ℕ, 2 * K + 3 = 2 ^ n := by
      rintro ⟨n, hn⟩
      cases n with
      | zero => omega
      | succ m =>
        rw [pow_succ'] at hn
        omega
    have ha1 : a (2 * K + 3) = 1 := by simp [a, hnotpow]
    linarith

/-- Counterexample showing that without a nonincreasing hypothesis, convergence of
$\sum_{k=0}^\infty a_k$ does not imply convergence of $\sum_{k=0}^\infty 2^k a_{2^k}$ for a
nonnegative sequence $\{a_k\}$. -/
theorem summable_of_not_summable_condensed_counterexample :
    ∃ a : ℕ → ℝ,
      (∀ k : ℕ, 0 ≤ a k) ∧
      Summable a ∧
      ¬ Summable (fun k : ℕ ↦ (2 : ℝ) ^ k * a (2 ^ k)) := by
  classical
  let a : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else if ∃ n : ℕ, k = 2 ^ n then 1 / (k : ℝ) else 0
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by
    dsimp only [a]
    split_ifs <;> positivity
  have ha_pow : ∀ n : ℕ, a (2 ^ n) = (1 / 2 : ℝ) ^ n := fun n ↦ by
    dsimp only [a]
    have hne : 2 ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    have hex : ∃ m : ℕ, 2 ^ n = 2 ^ m := ⟨n, rfl⟩
    simp only [hne, ↓reduceIte, hex]
    push_cast
    rw [one_div, one_div, inv_pow]
  refine ⟨a, ha_nn, ?_, ?_⟩
  · refine summable_of_sum_range_le ha_nn (c := ∑' n : ℕ, (1 / 2 : ℝ) ^ n) fun N ↦ ?_
    let s : Finset ℕ := (Finset.range N).image (2 ^ ·)
    have hfilt : ∑ k ∈ Finset.range N, a k = ∑ k ∈ (Finset.range N).filter (· ∈ s), a k := by
      refine (Finset.sum_filter_of_ne fun k hk hne ↦ ?_).symm
      dsimp only [a] at hne
      by_cases h0 : k = 0
      · simp [h0] at hne
      · by_cases hex : ∃ n : ℕ, k = 2 ^ n
        · obtain ⟨n, rfl⟩ := hex
          have hn_lt : n < N := (Nat.lt_two_pow_self).trans (Finset.mem_range.mp hk)
          exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn_lt)
        · simp [h0, hex] at hne
    have hsum_le : ∑ k ∈ (Finset.range N).filter (· ∈ s), a k ≤ ∑ k ∈ s, a k :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
        fun _ _ _ ↦ ha_nn _
    have hinj : Function.Injective (fun n : ℕ ↦ (2 : ℕ) ^ n) :=
      (pow_right_strictMono₀ one_lt_two).injective
    have hs_eq : ∑ k ∈ s, a k = ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := by
      dsimp only [s]
      rw [Finset.sum_image fun x _ y _ h ↦ hinj h]
      exact Finset.sum_congr rfl fun n _ ↦ ha_pow n
    exact (hfilt ▸ hsum_le).trans (hs_eq.le.trans
      (summable_geometric_two.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity))
  · intro hsum
    have hconst : (fun n : ℕ ↦ (2 : ℝ) ^ n * a (2 ^ n)) = fun _ ↦ (1 : ℝ) := funext fun n ↦ by
      rw [ha_pow n, one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero n (by norm_num))]
    rw [hconst] at hsum
    have htend : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hsum.tendsto_atTop_zero
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    norm_num at h10

end CauchyCondensationErratum

/-! ### Proof of Theorem 3.6: Omitted `- 2` in the Branch Condition for $h_2(\sigma)$ -/

section Theorem36Erratum

/-- Concrete counterexample refuting the strong-monotonicity proof-step claim that
$r^2 - r - 2(r + 1)c \ge 0$ (omitting $-2$) guarantees $h_2(\sigma) \ge 0$ for all $\sigma > 0$
(and in particular for $\sigma \le \min\{\frac{2\mu + \mu^2}{r},
\frac{2(1 - \alpha)(r - 1 - c)}{1 + (r + 1)c}\}$): taking $A(x) = 10 x$ on $\mathbb{R}^2$,
$\mu = 10$, $r = 3 / 2$, $c = 1 / 10$, $\alpha = 0$, and $\sigma = 16 / 25$ satisfies every
standing parameter condition and the stated second-branch test, yet
$h_2(\sigma) = -\frac{16}{225} < 0$. -/
theorem theorem36_branch_condition_counterexample :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (r c α μ σ : ℝ),
      IsMaximalMonotone A ∧
      IsSetStronglyMonotone μ A ∧
      0 < μ ∧ 1 < r ∧ 0 < c ∧ c < r - 1 ∧ 0 ≤ α ∧ α < 1 ∧
      0 ≤ r ^ 2 - r - 2 * (r + 1) * c ∧
      0 < σ ∧
      σ ≤ (2 * μ + μ ^ 2) / r ∧
      σ ≤ 2 * (1 - α) * (r - 1 - c) / (1 + (r + 1) * c) ∧
      (2 * (1 - α) * (r - 1 - c) + (r ^ 2 - r - 2 - 2 * (r + 1) * c) * σ) /
        (2 * r ^ 2) < 0 := by
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (10 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := ofFun B
  have hmax : IsMaximalMonotone A :=
    isMaximalMonotone_ofFun_continuousLinearMap fun x ↦ by
      simp only [B, smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      positivity
  have hstrong : IsSetStronglyMonotone (10 : ℝ) A := by
    rw [isSetStronglyMonotone_ofFun_iff, isStronglyMonotoneOperator_iff]
    intro x y
    rw [← map_sub]
    simp only [B, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact le_rfl
  refine ⟨A, 3 / 2, 1 / 10, 0, 10, 16 / 25, hmax, hstrong, by norm_num, by norm_num,
    by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

end Theorem36Erratum

end Papers.arxiv_2610_02963
