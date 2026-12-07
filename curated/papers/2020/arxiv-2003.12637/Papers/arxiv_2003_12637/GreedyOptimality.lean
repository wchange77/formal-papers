module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfaun Noorani, Yagiz Savas, Alec Koppel,
   John Baras, Ufuk Topcu, Brian M. Sadler, "Collaborative Beamforming Under Localization
   Errors: A Discrete Optimization Approach", arXiv:2003.12637 (v2),
   https://arxiv.org/abs/2003.12637. Original paper copyright (c) 2020-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12637.GreedyTotalError
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Greedy Variance Optimality, Threshold Sharpness, and Counterexamples

This module formalizes the variance-optimality threshold analysis, counterexamples, and sharp
threshold repair for Algorithm 1 from Section V and the Appendix of `arXiv:2003.12637v2` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2003_12637.vDiff`, `Papers.arxiv_2003_12637.deriv_vDiff_nonneg`:
  single-coordinate perturbation of `varianceGainClosedForm` and nonnegativity of its derivative
  at the maximum error when $\gamma_j \le \gamma_{i_0} \le 0.83$.
- `Papers.arxiv_2003_12637.theorem1_bullet2_literal_counterexample`:
  literal $N = 88$ counterexample showing that $\gamma_i \le 0.83$ is insufficient for
  Theorem 1, Condition (C2).
- `Papers.arxiv_2003_12637.varianceGainClosedForm_insert_le_insert`,
  `Papers.arxiv_2003_12637.isOptimalGainSelection_of_le_log_nine_div_four`,
  `Papers.arxiv_2003_12637.greedySelect_isOptimalGainSelection_of_le_log_nine_div_four`,
  `Papers.arxiv_2003_12637.isOptimalGainSelection_of_theorem1`,
  `Papers.arxiv_2003_12637.greedySelect_isOptimalStochasticSelection_of_le_log_nine_div_four`,
  `Papers.arxiv_2003_12637.exists_not_isOptimalGainSelection_of_log_nine_div_four_lt`:
  single-swap variance monotonicity up to $\log(9/4)$, the sharp repair of Theorem 1, Condition (C2)
  for $0 \le \gamma_i \le \log(9/4)$, the combined Theorem 1 disjunctive optimality theorem,
  closed-form and 3D Gaussian stochastic Problem 1 greedy optimality, and sharpness above
  $\log(9/4)$.

## Source correspondence

- `main_results_conf.tex` (Section V-A, Theorem 1, Condition (C2)) and `appendices.tex`
  (Proof of Theorem 1): the appendix maximum-error derivative inequality, the $N = 88$
  counterexample at $0.83$, the sharp $\log(9/4)$ repair, and threshold sharpness.

## Formalization Notes

Theorem 1, Condition (C2) in `main_results_conf.tex:49-54` (`arXiv:2003.12637v2`) states the
threshold bound $\gamma_{i_N} \le 0.83$, which fails at $N = 88$
(`theorem1_bullet2_literal_counterexample`) while holding sharply for $0 \le \gamma_i \le
\log(9/4)$ (`isOptimalGainSelection_of_le_log_nine_div_four`,
`exists_not_isOptimalGainSelection_of_log_nine_div_four_lt`). See `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2003_12637

open Real
open scoped BigOperators

/-! ### 1. Appendix Derivative Lemma ($\gamma_i \le 0.83$) and $N = 88$ Counterexample -/

private lemma varianceGainClosedForm_insert_of_notMem {ι : Type*} [DecidableEq ι]
    (γ : ι → ℝ) {S : Finset ι} {x : ι} (hx : x ∉ S) :
    varianceGainClosedForm γ (insert x S) =
      varianceGainClosedForm γ S +
        2 * ∑ i ∈ S, (1 - Real.exp (-γ x) * Real.exp (-γ i)) ^ 2 +
        2 * (1 - Real.exp (-γ x)) ^ 2 *
          (∑ j ∈ S, ∑ k ∈ S.erase j, √(Real.exp (-γ j) * Real.exp (-γ k))) +
        4 * Real.exp (-γ x / 2) *
          ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i)) ^ 2 * Real.exp (-γ j / 2) := by
  rw [varianceGainClosedForm_def, varianceGainClosedForm_def]
  have hpair :
      (∑ i ∈ insert x S, ∑ j ∈ (insert x S).erase i,
          (1 - Real.exp (-γ i) * Real.exp (-γ j)) ^ 2) =
        (∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i) * Real.exp (-γ j)) ^ 2) +
          2 * ∑ i ∈ S, (1 - Real.exp (-γ x) * Real.exp (-γ i)) ^ 2 := by
    rw [Finset.sum_insert hx, Finset.erase_insert hx]
    have hinner (i : ι) (hi : i ∈ S) :
        (∑ j ∈ (insert x S).erase i, (1 - Real.exp (-γ i) * Real.exp (-γ j)) ^ 2) =
          (1 - Real.exp (-γ x) * Real.exp (-γ i)) ^ 2 +
            ∑ j ∈ S.erase i, (1 - Real.exp (-γ i) * Real.exp (-γ j)) ^ 2 := by
      have hx_ne : x ≠ i := fun h ↦ hx (h ▸ hi)
      rw [Finset.erase_insert_of_ne hx_ne,
        Finset.sum_insert (fun h ↦ hx (Finset.mem_of_mem_erase h))]
      ring_nf
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    ring
  have htriple :
      (∑ i ∈ insert x S, ∑ j ∈ (insert x S).erase i,
          ∑ k ∈ ((insert x S).erase i).erase j,
            (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) =
        (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
            (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) +
          (1 - Real.exp (-γ x)) ^ 2 *
            (∑ j ∈ S, ∑ k ∈ S.erase j, √(Real.exp (-γ j) * Real.exp (-γ k))) +
          2 * Real.exp (-γ x / 2) *
            ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i)) ^ 2 * Real.exp (-γ j / 2) := by
    rw [Finset.sum_insert hx, Finset.erase_insert hx]
    have hfirst :
        (∑ j ∈ S, ∑ k ∈ S.erase j,
            (1 - Real.exp (-γ x)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) =
          (1 - Real.exp (-γ x)) ^ 2 *
            ∑ j ∈ S, ∑ k ∈ S.erase j, √(Real.exp (-γ j) * Real.exp (-γ k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
    have hrest :
        (∑ i ∈ S, ∑ j ∈ (insert x S).erase i,
            ∑ k ∈ ((insert x S).erase i).erase j,
              (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) =
          (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
              (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) +
            2 * Real.exp (-γ x / 2) *
              ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i)) ^ 2 * Real.exp (-γ j / 2) := by
      have hinner (i : ι) (hi : i ∈ S) :
          (∑ j ∈ (insert x S).erase i, ∑ k ∈ ((insert x S).erase i).erase j,
              (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) =
            (∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
                (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) +
              2 * Real.exp (-γ x / 2) *
                ∑ j ∈ S.erase i, (1 - Real.exp (-γ i)) ^ 2 * Real.exp (-γ j / 2) := by
        have hx_ne : x ≠ i := fun h ↦ hx (h ▸ hi)
        rw [Finset.erase_insert_of_ne hx_ne,
          Finset.sum_insert (fun h ↦ hx (Finset.mem_of_mem_erase h)),
          Finset.erase_insert (fun h ↦ hx (Finset.mem_of_mem_erase h))]
        have h1 :
            (∑ k ∈ S.erase i,
                (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ x) * Real.exp (-γ k))) =
              Real.exp (-γ x / 2) *
                ∑ k ∈ S.erase i, (1 - Real.exp (-γ i)) ^ 2 * Real.exp (-γ k / 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [sqrt_exp_neg_mul]; ring
        have h2 :
            (∑ j ∈ S.erase i, ∑ k ∈ (insert x (S.erase i)).erase j,
                (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) =
              (∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
                  (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) +
                Real.exp (-γ x / 2) *
                  ∑ j ∈ S.erase i, (1 - Real.exp (-γ i)) ^ 2 * Real.exp (-γ j / 2) := by
          have hk (j : ι) (hj : j ∈ S.erase i) :
              (∑ k ∈ (insert x (S.erase i)).erase j,
                  (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) =
                Real.exp (-γ x / 2) * ((1 - Real.exp (-γ i)) ^ 2 * Real.exp (-γ j / 2)) +
                  ∑ k ∈ (S.erase i).erase j,
                    (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k)) := by
            have hx_nej : x ≠ j := fun h ↦ hx (Finset.mem_of_mem_erase (h ▸ hj))
            rw [Finset.erase_insert_of_ne hx_nej, Finset.sum_insert
              (fun h ↦ hx (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))),
              sqrt_exp_neg_mul]
            ring_nf
          rw [Finset.sum_congr rfl hk, Finset.sum_add_distrib, Finset.mul_sum]
          ring_nf
        rw [h1, h2]
        ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hfirst, hrest]
    ring
  rw [hpair, htriple]
  ring

/-- Single-coordinate perturbation $x \mapsto \mathrm{Var}(\overline{G}(S))$ obtained by
updating $\gamma_{i_0}$ to $x$. -/
noncomputable def vDiff {ι : Type*} [DecidableEq ι] (S : Finset ι) (γ : ι → ℝ)
    (i₀ : ι) (x : ℝ) : ℝ :=
  varianceGainClosedForm (Function.update γ i₀ x) S

/-- Definitional formula for `vDiff`. -/
theorem vDiff_def {ι : Type*} [DecidableEq ι] (S : Finset ι) (γ : ι → ℝ)
    (i₀ : ι) (x : ℝ) :
    vDiff S γ i₀ x = varianceGainClosedForm (Function.update γ i₀ x) S := by
  rfl

/-- Pointwise evaluation of `vDiff`. -/
@[simp]
theorem vDiff_apply {ι : Type*} [DecidableEq ι] (S : Finset ι) (γ : ι → ℝ)
    (i₀ : ι) (x : ℝ) :
    vDiff S γ i₀ x = varianceGainClosedForm (Function.update γ i₀ x) S := by
  rfl

private lemma vDiff_eq_decomp {ι : Type*} [DecidableEq ι] {S : Finset ι} (γ : ι → ℝ)
    {i₀ : ι} (hi₀ : i₀ ∈ S) (x : ℝ) :
    vDiff S γ i₀ x =
      varianceGainClosedForm γ (S.erase i₀) +
        2 * (∑ j ∈ S.erase i₀, (1 - Real.exp (-x) * Real.exp (-γ j)) ^ 2) +
        2 * (1 - Real.exp (-x)) ^ 2 *
          (∑ j ∈ S.erase i₀, ∑ k ∈ (S.erase i₀).erase j, √(Real.exp (-γ j) * Real.exp (-γ k))) +
        4 * Real.exp (-x / 2) *
          (∑ i ∈ S.erase i₀, ∑ j ∈ (S.erase i₀).erase i,
            (1 - Real.exp (-γ i)) ^ 2 * Real.exp (-γ j / 2)) := by
  set S' := S.erase i₀
  have hS : S = insert i₀ S' := (Finset.insert_erase hi₀).symm
  rw [vDiff_def, hS, varianceGainClosedForm_insert_of_notMem _ (Finset.notMem_erase i₀ S)]
  have hu0 : Function.update γ i₀ x i₀ = x := Function.update_self i₀ x γ
  have hu_ne : ∀ {j : ι}, j ∈ S' → Function.update γ i₀ x j = γ j := fun hj ↦
    Function.update_of_ne (Finset.ne_of_mem_erase hj) x γ
  have hvar : varianceGainClosedForm (Function.update γ i₀ x) S' = varianceGainClosedForm γ S' := by
    rw [varianceGainClosedForm_def, varianceGainClosedForm_def]
    refine congrArg₂ (· + 2 * ·)
      (Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_)
      (Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
        Finset.sum_congr rfl fun k hk ↦ ?_)
    · rw [hu_ne hi, hu_ne (Finset.mem_of_mem_erase hj)]
    · rw [hu_ne hi, hu_ne (Finset.mem_of_mem_erase hj),
        hu_ne (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))]
  have hs1 :
      (∑ i ∈ S', (1 - Real.exp (-Function.update γ i₀ x i₀) *
          Real.exp (-Function.update γ i₀ x i)) ^ 2) =
        ∑ j ∈ S', (1 - Real.exp (-x) * Real.exp (-γ j)) ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hu0, hu_ne hj]
  have hs2 :
      (∑ j ∈ S', ∑ k ∈ S'.erase j,
          √(Real.exp (-Function.update γ i₀ x j) * Real.exp (-Function.update γ i₀ x k))) =
        ∑ j ∈ S', ∑ k ∈ S'.erase j, √(Real.exp (-γ j) * Real.exp (-γ k)) :=
    Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ by
      rw [hu_ne hj, hu_ne (Finset.mem_of_mem_erase hk)]
  have hs3 :
      (∑ i ∈ S', ∑ j ∈ S'.erase i,
          (1 - Real.exp (-Function.update γ i₀ x i)) ^ 2 *
            Real.exp (-Function.update γ i₀ x j / 2)) =
        ∑ i ∈ S', ∑ j ∈ S'.erase i, (1 - Real.exp (-γ i)) ^ 2 * Real.exp (-γ j / 2) :=
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
      rw [hu_ne hi, hu_ne (Finset.mem_of_mem_erase hj)]
  rw [hvar, hs1, hs2, hs3, hu0]

private lemma hasDerivAt_vDiff {ι : Type*} [DecidableEq ι] {S : Finset ι} (γ : ι → ℝ)
    {i₀ : ι} (hi₀ : i₀ ∈ S) :
    HasDerivAt (vDiff S γ i₀)
      (4 * (∑ j ∈ S.erase i₀,
          Real.exp (-γ i₀) * Real.exp (-γ j) * (1 - Real.exp (-γ i₀) * Real.exp (-γ j))) +
        4 * Real.exp (-γ i₀) * (1 - Real.exp (-γ i₀)) *
          (∑ j ∈ S.erase i₀, ∑ k ∈ (S.erase i₀).erase j,
            √(Real.exp (-γ j) * Real.exp (-γ k))) -
        2 * ∑ j ∈ S.erase i₀, ∑ k ∈ (S.erase i₀).erase j,
          (1 - Real.exp (-γ j)) ^ 2 * √(Real.exp (-γ i₀) * Real.exp (-γ k)))
      (γ i₀) := by
  set S' := S.erase i₀
  let C : ℝ := varianceGainClosedForm γ S'
  let A : ℝ := ∑ j ∈ S', ∑ k ∈ S'.erase j, √(Real.exp (-γ j) * Real.exp (-γ k))
  let B : ℝ := ∑ j ∈ S', ∑ k ∈ S'.erase j, (1 - Real.exp (-γ j)) ^ 2 * Real.exp (-γ k / 2)
  have hfun :
      vDiff S γ i₀ = fun x : ℝ ↦
        C + 2 * (∑ j ∈ S', (1 - Real.exp (-x) * Real.exp (-γ j)) ^ 2) +
          2 * (1 - Real.exp (-x)) ^ 2 * A + 4 * Real.exp (-x / 2) * B := by
    ext x
    exact vDiff_eq_decomp γ hi₀ x
  rw [hfun]
  have h_exp : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    intro x
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have h_exp_half : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ Real.exp (-y / 2)) (-(1 / 2 : ℝ) * Real.exp (-x / 2)) x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ ↦ -y / 2) (-(1 / 2 : ℝ)) x := by
      simpa [neg_div, one_div] using (hasDerivAt_neg x).div_const 2
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-x / 2)).comp x hlin
  have h_sum1 :
      HasDerivAt (fun x ↦ ∑ j ∈ S', (1 - Real.exp (-x) * Real.exp (-γ j)) ^ 2)
        (∑ j ∈ S',
          2 * (1 - Real.exp (-γ i₀) * Real.exp (-γ j)) *
            (-(-Real.exp (-γ i₀) * Real.exp (-γ j))))
        (γ i₀) := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hinner :
        HasDerivAt (fun x ↦ 1 - Real.exp (-x) * Real.exp (-γ j))
          (-(-Real.exp (-γ i₀) * Real.exp (-γ j))) (γ i₀) := by
      convert (hasDerivAt_const (γ i₀) (1 : ℝ)).fun_sub
        ((h_exp (γ i₀)).mul_const (Real.exp (-γ j))) using 1
      ring
    convert hinner.fun_pow 2 using 1
    simp
  have h_term2 :
      HasDerivAt (fun x ↦ 2 * (1 - Real.exp (-x)) ^ 2 * A)
        (2 * (2 * (1 - Real.exp (-γ i₀)) * (-(-Real.exp (-γ i₀)))) * A) (γ i₀) := by
    have hinner : HasDerivAt (fun x ↦ 1 - Real.exp (-x)) (-(-Real.exp (-γ i₀))) (γ i₀) := by
      convert (hasDerivAt_const (γ i₀) (1 : ℝ)).fun_sub (h_exp (γ i₀)) using 1
      ring
    convert ((hinner.fun_pow 2).const_mul 2).mul_const A using 1
    ring
  have h_term3 :
      HasDerivAt (fun x ↦ 4 * Real.exp (-x / 2) * B)
        (4 * (-(1 / 2 : ℝ) * Real.exp (-γ i₀ / 2)) * B) (γ i₀) :=
    ((h_exp_half (γ i₀)).const_mul 4).mul_const B
  have htot :=
    (((hasDerivAt_const (γ i₀) C).fun_add (h_sum1.const_mul 2)).fun_add h_term2).fun_add h_term3
  convert htot using 1
  have hB :
      2 * Real.exp (-γ i₀ / 2) * B =
        2 * ∑ j ∈ S', ∑ k ∈ S'.erase j,
          (1 - Real.exp (-γ j)) ^ 2 * √(Real.exp (-γ i₀) * Real.exp (-γ k)) := by
    dsimp [B]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [sqrt_exp_neg_mul]; ring
  have h1 :
      2 * ∑ j ∈ S',
          2 * (1 - Real.exp (-γ i₀) * Real.exp (-γ j)) *
            (-(-Real.exp (-γ i₀) * Real.exp (-γ j))) =
        4 * ∑ j ∈ S',
          Real.exp (-γ i₀) * Real.exp (-γ j) * (1 - Real.exp (-γ i₀) * Real.exp (-γ j)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  dsimp [A]
  linarith [h1, hB]

private lemma exp_83_200_le : Real.exp ((83 : ℝ) / 200) ≤ (50 : ℝ) / 33 := by
  have h := Real.exp_bound (x := (83 : ℝ) / 200) (n := 4) (by norm_num) (by decide)
  rw [abs_le] at h
  have hsum :
      (∑ m ∈ Finset.range 4, ((83 : ℝ) / 200) ^ m / (m.factorial : ℝ)) +
        |((83 : ℝ) / 200)| ^ 4 * (((4 : ℕ) + 1 : ℝ) / ((4 : ℕ).factorial * 4)) ≤
      (50 : ℝ) / 33 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [h.2]

private lemma lt_exp_83_200 : (20000 : ℝ) / 13207 < Real.exp ((83 : ℝ) / 200) := by
  have h := Real.sum_le_exp_of_nonneg (x := (83 : ℝ) / 200) (by norm_num) 6
  have hsum :
      (20000 : ℝ) / 13207 <
        ∑ m ∈ Finset.range 6, ((83 : ℝ) / 200) ^ m / (m.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma exp_neg_83_200_ge : (33 : ℝ) / 50 ≤ Real.exp (-(83 : ℝ) / 200) := by
  have hexp := exp_83_200_le
  rw [show -(83 : ℝ) / 200 = -((83 : ℝ) / 200) from by ring, Real.exp_neg]
  have hinv := inv_anti₀ (Real.exp_pos ((83 : ℝ) / 200)) hexp
  linarith

private lemma exp_neg_83_200_lt : Real.exp (-(83 : ℝ) / 200) < (13207 : ℝ) / 20000 := by
  have hexp := lt_exp_83_200
  rw [show -(83 : ℝ) / 200 = -((83 : ℝ) / 200) from by ring, Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)

/-- Appendix derivative bound: when $i_0 \in S$ maximizes $\gamma_j$ on $S$ and
$0 \le \gamma_j \le \gamma_{i_0} \le 0.83$ for all $j \in S$, the partial derivative
$\partial \mathrm{Var}(\overline{G}(S)) / \partial \gamma_{i_0}$ is nonnegative. -/
theorem deriv_vDiff_nonneg {ι : Type*} [DecidableEq ι] {S : Finset ι} {γ : ι → ℝ}
    {i₀ : ι} (hi₀ : i₀ ∈ S) (hγ : ∀ j ∈ S, 0 ≤ γ j ∧ γ j ≤ γ i₀)
    (hmax : γ i₀ ≤ (83 : ℝ) / 100) :
    0 ≤ deriv (vDiff S γ i₀) (γ i₀) := by
  rw [(hasDerivAt_vDiff γ hi₀).deriv]
  set S' := S.erase i₀
  set m : ℕ := S'.card
  set v₁ : ℝ := Real.exp (-γ i₀)
  set t₁ : ℝ := Real.exp (-γ i₀ / 2)
  have ht₁_sq : t₁ ^ 2 = v₁ := by dsimp [t₁, v₁]; rw [sq, ← Real.exp_add]; ring_nf
  have hsqrt_v₁ : √v₁ = t₁ := by rw [← ht₁_sq, Real.sqrt_sq (Real.exp_nonneg _)]
  have ht₁_lo : (33 : ℝ) / 50 ≤ t₁ :=
    exp_neg_83_200_ge.trans (Real.exp_le_exp.mpr (by linarith))
  have hv₁_pos : 0 < v₁ := Real.exp_pos _
  have hv₁_le : v₁ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [(hγ i₀ hi₀).1])
  have hv_range : ∀ j ∈ S', v₁ ≤ Real.exp (-γ j) ∧ Real.exp (-γ j) ≤ 1 := fun j hj ↦ by
    have hjS := Finset.mem_of_mem_erase hj
    exact ⟨Real.exp_le_exp.mpr (neg_le_neg (hγ j hjS).2),
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hγ j hjS).1)⟩
  have h1 :
      (m : ℝ) * (v₁ ^ 2 * (1 - v₁)) ≤
        ∑ j ∈ S', v₁ * Real.exp (-γ j) * (1 - v₁ * Real.exp (-γ j)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rcases hv_range j hj with ⟨hvlo, hvhi⟩
    have hfac : 1 - v₁ ≤ 1 - v₁ * Real.exp (-γ j) := by nlinarith
    exact mul_le_mul ((sq v₁).trans_le (mul_le_mul_of_nonneg_left hvlo hv₁_pos.le))
      hfac (sub_nonneg.mpr hv₁_le) (mul_nonneg hv₁_pos.le (Real.exp_nonneg _))
  have h2 :
      (m : ℝ) * ((m : ℝ) - 1) * v₁ ≤
        ∑ j ∈ S', ∑ k ∈ S'.erase j, √(Real.exp (-γ j) * Real.exp (-γ k)) := by
    have hterm :
        (∑ j ∈ S', ∑ k ∈ S'.erase j, v₁) ≤
          ∑ j ∈ S', ∑ k ∈ S'.erase j, √(Real.exp (-γ j) * Real.exp (-γ k)) := by
      refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ ?_
      rw [← Real.sqrt_sq hv₁_pos.le, sq]
      exact Real.sqrt_le_sqrt (mul_le_mul (hv_range j hj).1
        (hv_range k (Finset.mem_of_mem_erase hk)).1 hv₁_pos.le (Real.exp_nonneg _))
    refine le_trans ?_ hterm
    cases hm : m with
    | zero => simp [Finset.card_eq_zero.mp hm]
    | succ n =>
      have hS'card : S'.card = n + 1 := hm
      have hinner (j : ι) (hj : j ∈ S') : (∑ _k ∈ S'.erase j, v₁) = (n : ℝ) * v₁ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hj, hS'card, Nat.add_sub_cancel,
          nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, hS'card, nsmul_eq_mul]
      push_cast; ring_nf; rfl
  have h3 :
      (∑ j ∈ S', ∑ k ∈ S'.erase j,
          (1 - Real.exp (-γ j)) ^ 2 * √(v₁ * Real.exp (-γ k))) ≤
        (m : ℝ) * ((m : ℝ) - 1) * ((1 - v₁) ^ 2 * √v₁) := by
    have hterm :
        (∑ j ∈ S', ∑ k ∈ S'.erase j,
            (1 - Real.exp (-γ j)) ^ 2 * √(v₁ * Real.exp (-γ k))) ≤
          ∑ j ∈ S', ∑ k ∈ S'.erase j, (1 - v₁) ^ 2 * √v₁ := by
      refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ ?_
      rcases hv_range j hj with ⟨hvj_lo, hvj_hi⟩
      have hvk_hi := (hv_range k (Finset.mem_of_mem_erase hk)).2
      have hsq : (1 - Real.exp (-γ j)) ^ 2 ≤ (1 - v₁) ^ 2 := by nlinarith
      have hrt : √(v₁ * Real.exp (-γ k)) ≤ √v₁ :=
        Real.sqrt_le_sqrt (by simpa using mul_le_mul_of_nonneg_left hvk_hi hv₁_pos.le)
      exact mul_le_mul hsq hrt (Real.sqrt_nonneg _) (sq_nonneg _)
    refine hterm.trans ?_
    cases hm : m with
    | zero => simp [Finset.card_eq_zero.mp hm]
    | succ n =>
      have hS'card : S'.card = n + 1 := hm
      have hinner (j : ι) (hj : j ∈ S') :
          (∑ _k ∈ S'.erase j, (1 - v₁) ^ 2 * √v₁) = (n : ℝ) * ((1 - v₁) ^ 2 * √v₁) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hj, hS'card, Nat.add_sub_cancel,
          nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, hS'card, nsmul_eq_mul]
      push_cast; ring_nf; rfl
  have hcomb :
      4 * (m : ℝ) * (v₁ ^ 2 * (1 - v₁)) +
          4 * v₁ * (1 - v₁) * ((m : ℝ) * ((m : ℝ) - 1) * v₁) -
          2 * ((m : ℝ) * ((m : ℝ) - 1) * ((1 - v₁) ^ 2 * √v₁)) ≤
        4 * (∑ j ∈ S', v₁ * Real.exp (-γ j) * (1 - v₁ * Real.exp (-γ j))) +
          4 * v₁ * (1 - v₁) *
            (∑ j ∈ S', ∑ k ∈ S'.erase j, √(Real.exp (-γ j) * Real.exp (-γ k))) -
          2 * ∑ j ∈ S', ∑ k ∈ S'.erase j,
            (1 - Real.exp (-γ j)) ^ 2 * √(v₁ * Real.exp (-γ k)) := by
    have h4v : 0 ≤ 4 * v₁ * (1 - v₁) :=
      mul_nonneg (mul_nonneg (by norm_num) hv₁_pos.le) (sub_nonneg.mpr hv₁_le)
    linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4),
      mul_le_mul_of_nonneg_left h2 h4v,
      mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 2)]
  refine le_trans ?_ hcomb
  cases hm : m with
  | zero => simp
  | succ n =>
    have hfact :
        4 * ((n + 1 : ℕ) : ℝ) * (v₁ ^ 2 * (1 - v₁)) +
          4 * v₁ * (1 - v₁) * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * v₁) -
          2 * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * ((1 - v₁) ^ 2 * √v₁)) =
        2 * ((n + 1 : ℕ) : ℝ) * t₁ * (1 - t₁ ^ 2) *
          (((n + 1 : ℕ) : ℝ) * (2 * t₁ ^ 3 + t₁ ^ 2 - 1) + (1 - t₁ ^ 2)) := by
      rw [hsqrt_v₁, ← ht₁_sq]; ring
    rw [hfact]
    have hpoly : 0 ≤ 2 * t₁ ^ 3 + t₁ ^ 2 - 1 := by
      have ht_ge : (33 : ℝ) / 50 ≤ t₁ := ht₁_lo
      nlinarith [sq_nonneg (t₁ - 33 / 50)]
    have h1m : 0 ≤ 1 - t₁ ^ 2 := by nlinarith
    have hpre : 0 ≤ 2 * ((n + 1 : ℕ) : ℝ) * t₁ * (1 - t₁ ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg _)) (Real.exp_pos _).le) h1m
    have hbr : 0 ≤ ((n + 1 : ℕ) : ℝ) * (2 * t₁ ^ 3 + t₁ ^ 2 - 1) + (1 - t₁ ^ 2) :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) hpoly) h1m
    exact mul_nonneg hpre hbr

private lemma expectedGainClosedForm_const {ι : Type*} [DecidableEq ι]
    (γ : ι → ℝ) {S : Finset ι} {t : ℝ}
    (ht : ∀ i ∈ S, Real.exp (-γ i / 2) = t) :
    expectedGainClosedForm γ S =
      (S.card : ℝ) + (S.card : ℝ) * ((S.card : ℝ) - 1) * t ^ 2 := by
  rw [expectedGainClosedForm_def]
  have hcongr :
      (∑ i ∈ S, ∑ j ∈ S.erase i, √(Real.exp (-γ i) * Real.exp (-γ j))) =
        ∑ i ∈ S, ∑ _j ∈ S.erase i, t ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [sqrt_exp_neg_mul, ht i hi, ht j (Finset.mem_of_mem_erase hj), sq]
  rw [hcongr]
  cases hc : S.card with
  | zero => simp [Finset.card_eq_zero.mp hc]
  | succ n =>
    have hinner (i : ι) (hi : i ∈ S) : (∑ _j ∈ S.erase i, t ^ 2) = (n : ℝ) * t ^ 2 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem hi, hc, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hc, nsmul_eq_mul]
    push_cast; ring

private lemma expectedGainClosedForm_insert_zero_const {ι : Type*} [DecidableEq ι]
    (γ : ι → ℝ) {S : Finset ι} {a : ι} (ha : a ∉ S) (ha0 : γ a = 0) {t : ℝ}
    (ht : ∀ i ∈ S, Real.exp (-γ i / 2) = t) :
    expectedGainClosedForm γ (insert a S) =
      (S.card : ℝ) + 1 + 2 * (S.card : ℝ) * t +
        (S.card : ℝ) * ((S.card : ℝ) - 1) * t ^ 2 := by
  rw [expectedGainClosedForm_def, Finset.card_insert_of_notMem ha, Finset.sum_insert ha,
    Finset.erase_insert ha]
  have ha_exp : Real.exp (-γ a / 2) = 1 := by simp [ha0]
  have h1 : (∑ j ∈ S, √(Real.exp (-γ a) * Real.exp (-γ j))) = (S.card : ℝ) * t := by
    have hcongr : (∑ j ∈ S, √(Real.exp (-γ a) * Real.exp (-γ j))) = ∑ _j ∈ S, t :=
      Finset.sum_congr rfl fun j hj ↦ by rw [sqrt_exp_neg_mul, ha_exp, one_mul, ht j hj]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have h2 :
      (∑ i ∈ S, ∑ j ∈ (insert a S).erase i, √(Real.exp (-γ i) * Real.exp (-γ j))) =
        (S.card : ℝ) * t +
          ∑ i ∈ S, ∑ j ∈ S.erase i, √(Real.exp (-γ i) * Real.exp (-γ j)) := by
    have hinner (i : ι) (hi : i ∈ S) :
        (∑ j ∈ (insert a S).erase i, √(Real.exp (-γ i) * Real.exp (-γ j))) =
          t + ∑ j ∈ S.erase i, √(Real.exp (-γ i) * Real.exp (-γ j)) := by
      rw [Finset.erase_insert_of_ne (fun (h : a = i) ↦ ha (h ▸ hi)),
        Finset.sum_insert (fun h ↦ ha (Finset.mem_of_mem_erase h)),
        sqrt_exp_neg_mul, ha_exp, ht i hi, mul_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hbase := expectedGainClosedForm_const γ ht
  rw [expectedGainClosedForm_def] at hbase
  rw [h1, h2]
  push_cast; linarith

private lemma varianceGainClosedForm_const {ι : Type*} [DecidableEq ι]
    (γ : ι → ℝ) {S : Finset ι} {t : ℝ}
    (ht : ∀ i ∈ S, Real.exp (-γ i / 2) = t) :
    varianceGainClosedForm γ S =
      (S.card : ℝ) * ((S.card : ℝ) - 1) * (1 - t ^ 4) ^ 2 +
        2 * (S.card : ℝ) * ((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) *
          (1 - t ^ 2) ^ 2 * t ^ 2 := by
  have hexp (i : ι) (hi : i ∈ S) : Real.exp (-γ i) = t ^ 2 := by
    rw [← ht i hi, sq, ← Real.exp_add]; ring_nf
  rw [varianceGainClosedForm_def]
  have hpair :
      (∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i) * Real.exp (-γ j)) ^ 2) =
        (S.card : ℝ) * ((S.card : ℝ) - 1) * (1 - t ^ 4) ^ 2 := by
    have hcongr :
        (∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i) * Real.exp (-γ j)) ^ 2) =
          ∑ i ∈ S, ∑ _j ∈ S.erase i, (1 - t ^ 4) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
        rw [hexp i hi, hexp j (Finset.mem_of_mem_erase hj)]; ring_nf
    rw [hcongr]
    cases hc : S.card with
    | zero => simp [Finset.card_eq_zero.mp hc]
    | succ n =>
      have hinner (i : ι) (hi : i ∈ S) :
          (∑ _j ∈ S.erase i, (1 - t ^ 4) ^ 2) = (n : ℝ) * (1 - t ^ 4) ^ 2 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hi, hc, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, hc, nsmul_eq_mul]
      push_cast; ring
  have htriple :
      (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
          (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) =
        (S.card : ℝ) * ((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) *
          (1 - t ^ 2) ^ 2 * t ^ 2 := by
    have hcongr :
        (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
            (1 - Real.exp (-γ i)) ^ 2 * √(Real.exp (-γ j) * Real.exp (-γ k))) =
          ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ _k ∈ (S.erase i).erase j,
            (1 - t ^ 2) ^ 2 * t ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
        Finset.sum_congr rfl fun k hk ↦ by
          rw [hexp i hi, sqrt_exp_neg_mul, ht j (Finset.mem_of_mem_erase hj),
            ht k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))]
          ring
    rw [hcongr]
    cases hc : S.card with
    | zero => simp [Finset.card_eq_zero.mp hc]
    | succ n =>
      cases hn : n with
      | zero =>
        rcases Finset.card_eq_one.mp (by rw [hc, hn] : S.card = 1) with ⟨a, rfl⟩
        simp
      | succ m =>
        have hinner2 (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S.erase i) :
            (∑ _k ∈ (S.erase i).erase j, (1 - t ^ 2) ^ 2 * t ^ 2) =
              (m : ℝ) * ((1 - t ^ 2) ^ 2 * t ^ 2) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi,
            hc, hn, Nat.add_sub_cancel, Nat.add_sub_cancel, nsmul_eq_mul]
        have hinner1 (i : ι) (hi : i ∈ S) :
            (∑ j ∈ S.erase i, ∑ _k ∈ (S.erase i).erase j, (1 - t ^ 2) ^ 2 * t ^ 2) =
              ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * ((1 - t ^ 2) ^ 2 * t ^ 2)) := by
          rw [Finset.sum_congr rfl (hinner2 i hi), Finset.sum_const, Finset.card_erase_of_mem hi,
            hc, hn, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hinner1, Finset.sum_const, hc, hn, nsmul_eq_mul]
        push_cast; ring
  rw [hpair, htriple]; ring

private lemma varianceGainClosedForm_insert_zero_const {ι : Type*} [DecidableEq ι]
    (γ : ι → ℝ) {S : Finset ι} {a : ι} (ha : a ∉ S) (ha0 : γ a = 0) {t : ℝ}
    (ht : ∀ i ∈ S, Real.exp (-γ i / 2) = t) :
    varianceGainClosedForm γ (insert a S) =
      2 * (S.card : ℝ) * (1 - t ^ 2) ^ 2 +
        (S.card : ℝ) * ((S.card : ℝ) - 1) * (1 - t ^ 4) ^ 2 +
        4 * (S.card : ℝ) * ((S.card : ℝ) - 1) * (1 - t ^ 2) ^ 2 * t +
        2 * (S.card : ℝ) * ((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) *
          (1 - t ^ 2) ^ 2 * t ^ 2 := by
  have hexp (i : ι) (hi : i ∈ S) : Real.exp (-γ i) = t ^ 2 := by
    rw [← ht i hi, sq, ← Real.exp_add]; ring_nf
  rw [varianceGainClosedForm_insert_of_notMem γ ha, varianceGainClosedForm_const γ ht]
  have ha1 : Real.exp (-γ a) = 1 := by simp [ha0]
  have ha2 : Real.exp (-γ a / 2) = 1 := by simp [ha0]
  have hp :
      (∑ i ∈ S, (1 - Real.exp (-γ a) * Real.exp (-γ i)) ^ 2) =
        (S.card : ℝ) * (1 - t ^ 2) ^ 2 := by
    have hcongr :
        (∑ i ∈ S, (1 - Real.exp (-γ a) * Real.exp (-γ i)) ^ 2) = ∑ _i ∈ S, (1 - t ^ 2) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ha1, one_mul, hexp i hi]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hb :
      (∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i)) ^ 2 * Real.exp (-γ j / 2)) =
        (S.card : ℝ) * ((S.card : ℝ) - 1) * (1 - t ^ 2) ^ 2 * t := by
    have hcongr :
        (∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i)) ^ 2 * Real.exp (-γ j / 2)) =
          ∑ i ∈ S, ∑ _j ∈ S.erase i, (1 - t ^ 2) ^ 2 * t :=
      Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
        rw [hexp i hi, ht j (Finset.mem_of_mem_erase hj)]
    rw [hcongr]
    cases hc : S.card with
    | zero => simp [Finset.card_eq_zero.mp hc]
    | succ n =>
      have hinner (i : ι) (hi : i ∈ S) :
          (∑ _j ∈ S.erase i, (1 - t ^ 2) ^ 2 * t) = (n : ℝ) * ((1 - t ^ 2) ^ 2 * t) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hi, hc, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, hc, nsmul_eq_mul]
      push_cast; ring
  rw [hp, ha1, sub_self, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, ha2, mul_one, hb]
  ring

private lemma param_counterexample_props {m : ℕ} (hm : 2 ≤ m) {g₀ : ℝ}
    (hg₀_pos : 0 < g₀)
    (ht_lo : 1 / 2 ≤ Real.exp (-g₀ / 2))
    (ht_strict : Real.exp (-g₀ / 2) * (2 + Real.exp (-g₀ / 2) ^ 2) +
      ((m : ℝ) - 1) * (3 * Real.exp (-g₀ / 2) - 2) < 0) :
    let γ : Fin (m + 2) → ℝ := fun i ↦ if i = 0 then 0 else g₀
    let Γ : ℝ := expectedGainClosedForm γ (Finset.univ.erase 0)
    let S' : Finset (Fin (m + 2)) := Finset.univ.erase ⟨m + 1, by omega⟩
    let S₂ : Finset (Fin (m + 2)) := Finset.univ.erase 0
    (∀ i, 0 ≤ γ i ∧ γ i ≤ g₀) ∧
    Monotone (γ ∘ Equiv.refl (Fin (m + 2))) ∧
    S' = greedySelect (Equiv.refl (Fin (m + 2))) γ Γ ∧
    IsOptimalTotalErrorSelection γ Γ S' ∧
    Γ ≤ expectedGainClosedForm γ S₂ ∧
    varianceGainClosedForm γ S₂ < varianceGainClosedForm γ S' ∧
    ¬ IsOptimalGainSelection γ Γ S' := by
  intro γ Γ S' S₂
  set t : ℝ := Real.exp (-g₀ / 2)
  have hγ_range : ∀ i, 0 ≤ γ i ∧ γ i ≤ g₀ := fun i ↦ by
    dsimp [γ]
    by_cases hi : i = 0 <;> simp [hi, hg₀_pos.le]
  have hmono : Monotone (γ ∘ Equiv.refl (Fin (m + 2))) := by
    intro i j hij
    dsimp [γ]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, ↓reduceIte]
    · exact le_rfl
    · exact hg₀_pos.le
    · exact absurd (le_antisymm (hij.trans_eq hj) (Fin.zero_le i)) hi
    · exact le_rfl
  have hS₂_card : S₂.card = m + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  have hS₂_const : ∀ i ∈ S₂, Real.exp (-γ i / 2) = t := fun i hi ↦ by
    simp [γ, Finset.ne_of_mem_erase hi, t]
  have hΓ_val : Γ = (m + 1 : ℝ) + ((m + 1 : ℝ) * m) * t ^ 2 := by
    dsimp [Γ]
    rw [expectedGainClosedForm_const γ hS₂_const, hS₂_card]
    push_cast; ring
  have hS'_eq_pref : S' = chainPrefix (Equiv.refl (Fin (m + 2))) ⟨m + 1, by omega⟩ := by
    ext x
    rw [mem_chainPrefix_iff, Finset.mem_erase]
    simp only [Equiv.refl_symm, Equiv.refl_apply, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
    have hx := x.isLt
    omega
  have hΓ_lt_S' : Γ < expectedGainClosedForm γ S' := by
    let τ₁ : Fin (m + 1) ≃ S' :=
      { toFun := fun r ↦ ⟨⟨r.val, by omega⟩,
          Finset.mem_erase.mpr ⟨Fin.ext_iff.ne.mpr (by simp; omega), Finset.mem_univ _⟩⟩
        invFun := fun x ↦ ⟨x.1.val, by
          have hx := Fin.ext_iff.ne.mp (Finset.ne_of_mem_erase x.2)
          have hxlt := x.1.isLt
          dsimp at hx
          omega⟩
        left_inv := fun r ↦ Fin.ext rfl
        right_inv := fun x ↦ Subtype.ext (Fin.ext rfl) }
    let τ₂ : Fin (m + 1) ≃ S₂ :=
      { toFun := fun r ↦ ⟨⟨r.val + 1, by omega⟩,
          Finset.mem_erase.mpr ⟨Fin.ext_iff.ne.mpr (by simp), Finset.mem_univ _⟩⟩
        invFun := fun x ↦ ⟨x.1.val - 1, by
          have hx := Fin.ext_iff.ne.mp (Finset.ne_of_mem_erase x.2)
          have hxlt := x.1.isLt
          dsimp at hx
          omega⟩
        left_inv := fun r ↦ Fin.ext (by simp)
        right_inv := fun x ↦ Subtype.ext (Fin.ext (by
          have hx := Fin.ext_iff.ne.mp (Finset.ne_of_mem_erase x.2)
          dsimp at hx
          simp; omega)) }
    refine expectedGainClosedForm_strictAntitone_errors (by omega) τ₁ τ₂ (fun r ↦ ?_) ⟨0, ?_⟩
    · dsimp [τ₁, τ₂, γ]
      by_cases h1 : (⟨r.val, by omega⟩ : Fin (m + 2)) = 0
      · simp [h1, hg₀_pos.le]
      · simp [h1]
    · dsimp [τ₁, τ₂, γ]
      simp [hg₀_pos]
  have hpref_m_lt :
      expectedGainClosedForm γ (chainPrefix (Equiv.refl (Fin (m + 2))) ⟨m, by omega⟩) < Γ := by
    let Pm := chainPrefix (Equiv.refl (Fin (m + 2))) ⟨m, by omega⟩
    have h0Pm : (0 : Fin (m + 2)) ∈ Pm := by rw [mem_chainPrefix_iff]; simp; omega
    let Pm' := Pm.erase 0
    have hPm_eq : Pm = insert 0 Pm' := (Finset.insert_erase h0Pm).symm
    have hPm'_card : Pm'.card = m - 1 := by
      have hPm_card : Pm.card = m := card_chainPrefix _ _
      rw [Finset.card_erase_of_mem h0Pm, hPm_card]
    have hPm'_const : ∀ i ∈ Pm', Real.exp (-γ i / 2) = t := fun i hi ↦ by
      simp [γ, Finset.ne_of_mem_erase hi, t]
    have hval := expectedGainClosedForm_insert_zero_const γ (Finset.notMem_erase 0 Pm)
      (by simp [γ]) hPm'_const
    rw [← hPm_eq, hPm'_card] at hval
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hval, hΓ_val, hcast]
    have hdiff :
        ((m + 1 : ℝ) + (m + 1 : ℝ) * (m : ℝ) * t ^ 2) -
          ((m : ℝ) - 1 + 1 + 2 * ((m : ℝ) - 1) * t +
            ((m : ℝ) - 1) * (((m : ℝ) - 1) - 1) * t ^ 2) =
        1 + 2 * t * ((2 * (m : ℝ) - 1) * t - ((m : ℝ) - 1)) := by ring
    have hpos : 0 < 1 + 2 * t * ((2 * (m : ℝ) - 1) * t - ((m : ℝ) - 1)) := by
      have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have hterm : 0 ≤ (2 * (m : ℝ) - 1) * t - ((m : ℝ) - 1) := by nlinarith
      have ht_pos : 0 < t := Real.exp_pos _
      nlinarith
    linarith
  have hgreedy : S' = greedySelect (Equiv.refl (Fin (m + 2))) γ Γ := by
    rw [hS'_eq_pref]
    symm
    refine greedySelect_eq_chainPrefix_of_minimal (Equiv.refl (Fin (m + 2))) γ
      (hS'_eq_pref ▸ hΓ_lt_S'.le) ?_
    intro j hj
    have hle_m : j ≤ ⟨m, by omega⟩ := Fin.le_def.mpr (by dsimp at hj ⊢; omega)
    exact (expectedGainClosedForm_mono γ (chainPrefix_mono _ hle_m)).trans_lt hpref_m_lt
  have hopt_tot : IsOptimalTotalErrorSelection γ Γ S' := by
    rw [hgreedy]
    refine greedySelect_isOptimalTotalErrorSelection (Equiv.refl (Fin (m + 2)))
      (fun i ↦ (hγ_range i).1) hmono ?_
    exact hΓ_lt_S'.le.trans (expectedGainClosedForm_mono γ (Finset.subset_univ _))
  have hvar_lt : varianceGainClosedForm γ S₂ < varianceGainClosedForm γ S' := by
    let S'₀ : Finset (Fin (m + 2)) := S'.erase 0
    have h0S' : (0 : Fin (m + 2)) ∈ S' :=
      Finset.mem_erase.mpr ⟨Fin.ext_iff.ne.mpr (by simp), Finset.mem_univ _⟩
    have hS'_eq : S' = insert 0 S'₀ := (Finset.insert_erase h0S').symm
    have hS'₀_card : S'₀.card = m := by
      have hS'_card : S'.card = m + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
      rw [Finset.card_erase_of_mem h0S', hS'_card]; omega
    have hS'₀_const : ∀ i ∈ S'₀, Real.exp (-γ i / 2) = t := fun i hi ↦ by
      simp [γ, Finset.ne_of_mem_erase hi, t]
    have hvar_S2 := varianceGainClosedForm_const γ hS₂_const
    rw [hS₂_card] at hvar_S2
    have hvar_S' := varianceGainClosedForm_insert_zero_const γ (Finset.notMem_erase 0 S')
      (by simp [γ]) hS'₀_const
    rw [← hS'_eq, hS'₀_card] at hvar_S'
    have hdiff :
        varianceGainClosedForm γ S₂ - varianceGainClosedForm γ S' =
          2 * (m : ℝ) * (1 - t ^ 2) ^ 2 * t *
            (t * (2 + t ^ 2) + ((m : ℝ) - 1) * (3 * t - 2)) := by
      rw [hvar_S2, hvar_S']; push_cast; ring
    have ht_lt1 : t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have ht_pos : 0 < t := Real.exp_pos _
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h1mt : 0 < (1 - t ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith)
    have hfac_pos : 0 < 2 * (m : ℝ) * (1 - t ^ 2) ^ 2 * t := by positivity
    have hneg : varianceGainClosedForm γ S₂ - varianceGainClosedForm γ S' < 0 := by
      rw [hdiff]; exact mul_neg_of_pos_of_neg hfac_pos ht_strict
    linarith
  have hnot_opt : ¬ IsOptimalGainSelection γ Γ S' := by
    intro hopt_g
    rw [isOptimalGainSelection_iff] at hopt_g
    exact hvar_lt.not_ge (hopt_g.2 S₂ le_rfl)
  exact ⟨hγ_range, hmono, hgreedy, hopt_tot, le_rfl, hvar_lt, hnot_opt⟩

/-- Literal counterexample to Theorem 1 (bullet 2) under the paper's bound $\gamma_i \le 0.83$:
for $N = 88$, $\gamma(0) = 0$ and $\gamma(i) = 0.83$ ($i \ne 0$), with $\Gamma =
\mathbb{E}[\overline{G}(\{1, \dots, 87\})]$, the greedy prefix $S' = \{0, \dots, 86\}$ minimizes
$V(S)$ subject to $\mathbb{E}[\overline{G}(S)] \ge \Gamma$ yet strictly fails to minimize
$\mathrm{Var}(\overline{G}(S))$. -/
theorem theorem1_bullet2_literal_counterexample :
    let γ : Fin 88 → ℝ := fun i ↦ if i = 0 then 0 else (83 : ℝ) / 100
    let Γ : ℝ := expectedGainClosedForm γ (Finset.univ.erase 0)
    let S' : Finset (Fin 88) := Finset.univ.erase ⟨87, by decide⟩
    let S₂ : Finset (Fin 88) := Finset.univ.erase 0
    (∀ i, 0 ≤ γ i ∧ γ i ≤ (83 : ℝ) / 100) ∧
    Monotone (γ ∘ Equiv.refl (Fin 88)) ∧
    S' = greedySelect (Equiv.refl (Fin 88)) γ Γ ∧
    IsOptimalTotalErrorSelection γ Γ S' ∧
    Γ ≤ expectedGainClosedForm γ S₂ ∧
    varianceGainClosedForm γ S₂ < varianceGainClosedForm γ S' ∧
    ¬ IsOptimalGainSelection γ Γ S' := by
  have ht_lo : (1 : ℝ) / 2 ≤ Real.exp (-((83 : ℝ) / 100) / 2) := by
    rw [show -((83 : ℝ) / 100) / 2 = -(83 : ℝ) / 200 by ring]
    linarith [exp_neg_83_200_ge]
  have ht_strict :
      Real.exp (-((83 : ℝ) / 100) / 2) * (2 + Real.exp (-((83 : ℝ) / 100) / 2) ^ 2) +
        (((86 : ℕ) : ℝ) - 1) * (3 * Real.exp (-((83 : ℝ) / 100) / 2) - 2) < 0 := by
    have ht_hi : Real.exp (-((83 : ℝ) / 100) / 2) < (13207 : ℝ) / 20000 := by
      rw [show -((83 : ℝ) / 100) / 2 = -(83 : ℝ) / 200 by ring]
      exact exp_neg_83_200_lt
    set t := Real.exp (-((83 : ℝ) / 100) / 2)
    have ht_pos : 0 < t := Real.exp_pos _
    have hdiff :
        ((13207 : ℝ) / 20000 * (2 + ((13207 : ℝ) / 20000) ^ 2) +
            85 * (3 * ((13207 : ℝ) / 20000) - 2)) -
          (t * (2 + t ^ 2) + (((86 : ℕ) : ℝ) - 1) * (3 * t - 2)) =
          ((13207 : ℝ) / 20000 - t) *
            (257 + ((13207 : ℝ) / 20000) ^ 2 + (13207 : ℝ) / 20000 * t + t ^ 2) := by
      push_cast; ring
    have hpos : 0 < ((13207 : ℝ) / 20000 - t) *
        (257 + ((13207 : ℝ) / 20000) ^ 2 + (13207 : ℝ) / 20000 * t + t ^ 2) := by
      have h1 : 0 < (13207 : ℝ) / 20000 - t := sub_pos.mpr ht_hi
      have h2 : 0 < 257 + ((13207 : ℝ) / 20000) ^ 2 + (13207 : ℝ) / 20000 * t + t ^ 2 := by
        nlinarith [sq_nonneg t]
      exact mul_pos h1 h2
    have hnum :
        (13207 : ℝ) / 20000 * (2 + ((13207 : ℝ) / 20000) ^ 2) +
          85 * (3 * ((13207 : ℝ) / 20000) - 2) < 0 := by norm_num
    have hlt_lhs :
        t * (2 + t ^ 2) + (((86 : ℕ) : ℝ) - 1) * (3 * t - 2) <
          (13207 : ℝ) / 20000 * (2 + ((13207 : ℝ) / 20000) ^ 2) +
            85 * (3 * ((13207 : ℝ) / 20000) - 2) :=
      sub_pos.mp (hdiff.symm ▸ hpos)
    exact hlt_lhs.trans hnum
  exact param_counterexample_props (m := 86) (by decide) (by norm_num) ht_lo ht_strict

/-! ### 2. Sharp Repair of Theorem 1 (Bullet 2) up to $\gamma_i \le \log(9/4)$ and Sharpness -/

private lemma exp_neg_half_log_nine_div_four :
    Real.exp (-Real.log (9 / 4) / 2) = 2 / 3 := by
  have hsq : Real.exp (-Real.log (9 / 4) / 2) ^ 2 = ((2 : ℝ) / 3) ^ 2 := by
    rw [sq, ← Real.exp_add,
      show -Real.log (9 / 4) / 2 + -Real.log (9 / 4) / 2 = -Real.log (9 / 4) by ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hpos : 0 < Real.exp (-Real.log (9 / 4) / 2) := Real.exp_pos _
  nlinarith

/-- Single-swap inequality for `varianceGainClosedForm`: replacing $a$ by $b$ with
$0 \le \gamma(x) \le \gamma(b) \le \log(9/4)$ for all $x \in S \cup \{a\}$ increases
`varianceGainClosedForm`. -/
theorem varianceGainClosedForm_insert_le_insert {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {γ : ι → ℝ} {a b : ι} (ha : a ∉ S) (hb : b ∉ S)
    (hS : ∀ x ∈ S, 0 ≤ γ x ∧ γ x ≤ γ b) (hab : 0 ≤ γ a ∧ γ a ≤ γ b)
    (hlog : γ b ≤ Real.log (9 / 4)) :
    varianceGainClosedForm γ (insert a S) ≤ varianceGainClosedForm γ (insert b S) := by
  rw [varianceGainClosedForm_insert_of_notMem γ ha,
    varianceGainClosedForm_insert_of_notMem γ hb]
  set t : ι → ℝ := fun z ↦ Real.exp (-γ z / 2)
  set u : ℝ := t a
  set w : ℝ := t b
  have ht_exp (z : ι) : Real.exp (-γ z) = t z ^ 2 := by
    dsimp [t]; rw [sq, ← Real.exp_add]; ring_nf
  have hw_lo : (2 : ℝ) / 3 ≤ w := by
    rw [← exp_neg_half_log_nine_div_four]
    exact Real.exp_le_exp.mpr (by linarith)
  have hwu : w ≤ u := Real.exp_le_exp.mpr (by linarith [hab.2])
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hab.1])
  have hw1 : w ≤ 1 := hwu.trans hu1
  have ht_range : ∀ x ∈ S, w ≤ t x ∧ t x ≤ 1 := fun x hx ↦
    ⟨Real.exp_le_exp.mpr (by linarith [(hS x hx).2]),
      Real.exp_le_one_iff.mpr (by linarith [(hS x hx).1])⟩
  have hpair_diff :
      ∑ i ∈ S, (1 - Real.exp (-γ a) * Real.exp (-γ i)) ^ 2 ≤
        ∑ i ∈ S, (1 - Real.exp (-γ b) * Real.exp (-γ i)) ^ 2 := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [ht_exp a, ht_exp b, ht_exp i]
    rcases ht_range i hi with ⟨hwi, hi1⟩
    have hti_nn : 0 ≤ t i := (Real.exp_pos _).le
    have hw_nn : 0 ≤ w := by linarith
    have hu_sq : w ^ 2 ≤ u ^ 2 := by nlinarith
    have hti_sq : t i ^ 2 ≤ 1 := by nlinarith
    have hw_sq1 : w ^ 2 ≤ 1 := by nlinarith
    have hu_sq1 : u ^ 2 ≤ 1 := by nlinarith
    have hfac1 : 0 ≤ (u ^ 2 - w ^ 2) * t i ^ 2 := mul_nonneg (sub_nonneg.mpr hu_sq) (sq_nonneg _)
    have hfac2 : 0 ≤ 2 - (w ^ 2 + u ^ 2) * t i ^ 2 := by
      have : (w ^ 2 + u ^ 2) * t i ^ 2 ≤ 2 * 1 :=
        mul_le_mul ((add_le_add hw_sq1 hu_sq1).trans_eq (by norm_num)) hti_sq
          (sq_nonneg _) (by norm_num)
      linarith
    have hpoly :
        (1 - w ^ 2 * t i ^ 2) ^ 2 - (1 - u ^ 2 * t i ^ 2) ^ 2 =
          ((u ^ 2 - w ^ 2) * t i ^ 2) * (2 - (w ^ 2 + u ^ 2) * t i ^ 2) := by ring
    linarith [mul_nonneg hfac1 hfac2]
  have htriple_diff :
      2 * (1 - Real.exp (-γ a)) ^ 2 *
          (∑ j ∈ S, ∑ k ∈ S.erase j, √(Real.exp (-γ j) * Real.exp (-γ k))) +
        4 * Real.exp (-γ a / 2) *
          ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i)) ^ 2 * Real.exp (-γ j / 2) ≤
      2 * (1 - Real.exp (-γ b)) ^ 2 *
          (∑ j ∈ S, ∑ k ∈ S.erase j, √(Real.exp (-γ j) * Real.exp (-γ k))) +
        4 * Real.exp (-γ b / 2) *
          ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i)) ^ 2 * Real.exp (-γ j / 2) := by
    have hsymm :
        2 * ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - t i ^ 2) ^ 2 * t j =
          ∑ i ∈ S, ∑ j ∈ S.erase i, ((1 - t i ^ 2) ^ 2 * t j + (1 - t j ^ 2) ^ 2 * t i) := by
      have hswap := sum_sum_erase_symm S (fun i j ↦ (1 - t i ^ 2) ^ 2 * t j)
      rw [two_mul]
      conv_lhs => rhs; rw [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
    have hLHS :
        2 * (1 - w ^ 2) ^ 2 * (∑ i ∈ S, ∑ j ∈ S.erase i, t i * t j) +
          4 * w * (∑ i ∈ S, ∑ j ∈ S.erase i, (1 - t i ^ 2) ^ 2 * t j) -
        (2 * (1 - u ^ 2) ^ 2 * (∑ i ∈ S, ∑ j ∈ S.erase i, t i * t j) +
          4 * u * (∑ i ∈ S, ∑ j ∈ S.erase i, (1 - t i ^ 2) ^ 2 * t j)) =
        2 * (u - w) * ∑ i ∈ S, ∑ j ∈ S.erase i,
          ((u + w) * (2 - w ^ 2 - u ^ 2) * (t i * t j) -
            (1 - t i ^ 2) ^ 2 * t j - (1 - t j ^ 2) ^ 2 * t i) := by
      have hS1 :
          2 * ((1 - w ^ 2) ^ 2 - (1 - u ^ 2) ^ 2) * (∑ i ∈ S, ∑ j ∈ S.erase i, t i * t j) =
            2 * (u - w) * ∑ i ∈ S, ∑ j ∈ S.erase i,
              (u + w) * (2 - w ^ 2 - u ^ 2) * (t i * t j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hS2 :
          4 * (w - u) * ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - t i ^ 2) ^ 2 * t j =
            2 * (u - w) * ∑ i ∈ S, ∑ j ∈ S.erase i,
              (-(1 - t i ^ 2) ^ 2 * t j - (1 - t j ^ 2) ^ 2 * t i) := by
        rw [show 4 * (w - u) * ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - t i ^ 2) ^ 2 * t j =
          -(u - w) * (2 * ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - t i ^ 2) ^ 2 * t j) * 2 by ring,
          hsymm]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hsub1 :
          2 * (1 - w ^ 2) ^ 2 * (∑ i ∈ S, ∑ j ∈ S.erase i, t i * t j) +
            4 * w * (∑ i ∈ S, ∑ j ∈ S.erase i, (1 - t i ^ 2) ^ 2 * t j) -
          (2 * (1 - u ^ 2) ^ 2 * (∑ i ∈ S, ∑ j ∈ S.erase i, t i * t j) +
            4 * u * (∑ i ∈ S, ∑ j ∈ S.erase i, (1 - t i ^ 2) ^ 2 * t j)) =
          2 * ((1 - w ^ 2) ^ 2 - (1 - u ^ 2) ^ 2) * (∑ i ∈ S, ∑ j ∈ S.erase i, t i * t j) +
            4 * (w - u) * ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - t i ^ 2) ^ 2 * t j := by ring
      rw [hsub1, hS1, hS2, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hpt :
        ∀ i ∈ S, ∀ j ∈ S.erase i,
          0 ≤ (u + w) * (2 - w ^ 2 - u ^ 2) * (t i * t j) -
            (1 - t i ^ 2) ^ 2 * t j - (1 - t j ^ 2) ^ 2 * t i := by
      intro i hi j hj
      rcases ht_range i hi with ⟨hwi, hi1⟩
      rcases ht_range j (Finset.mem_of_mem_erase hj) with ⟨hwj, hj1⟩
      have hti_pos : 0 < t i := Real.exp_pos _
      have htj_pos : 0 < t j := Real.exp_pos _
      have hw_pos : 0 < w := by linarith
      have huw : (1 + w) * (1 - w ^ 2) ≤ (u + w) * (2 - w ^ 2 - u ^ 2) := by
        have hfact :
            (u + w) * (2 - w ^ 2 - u ^ 2) - (1 + w) * (1 - w ^ 2) =
              (1 - u) * (u ^ 2 + u * (1 + w) + w ^ 2 + w - 1) := by ring
        have hquad : 0 ≤ u ^ 2 + u * (1 + w) + w ^ 2 + w - 1 := by nlinarith
        linarith [mul_nonneg (sub_nonneg.mpr hu1) hquad]
      have hwi_bnd : w * (1 - t i ^ 2) ^ 2 ≤ t i * (1 - w ^ 2) ^ 2 := by
        have hsq : (1 - t i ^ 2) ^ 2 ≤ (1 - w ^ 2) ^ 2 := by
          have : 0 ≤ 1 - t i ^ 2 := by nlinarith
          have : 1 - t i ^ 2 ≤ 1 - w ^ 2 := by nlinarith
          nlinarith
        exact mul_le_mul hwi hsq (sq_nonneg _) hti_pos.le
      have hwj_bnd : w * (1 - t j ^ 2) ^ 2 ≤ t j * (1 - w ^ 2) ^ 2 := by
        have hsq : (1 - t j ^ 2) ^ 2 ≤ (1 - w ^ 2) ^ 2 := by
          have : 0 ≤ 1 - t j ^ 2 := by nlinarith
          have : 1 - t j ^ 2 ≤ 1 - w ^ 2 := by nlinarith
          nlinarith
        exact mul_le_mul hwj hsq (sq_nonneg _) htj_pos.le
      have hw_mul :
          0 ≤ w * ((u + w) * (2 - w ^ 2 - u ^ 2) * (t i * t j) -
            (1 - t i ^ 2) ^ 2 * t j - (1 - t j ^ 2) ^ 2 * t i) := by
        have htij : 0 ≤ t i * t j := mul_nonneg hti_pos.le htj_pos.le
        have h1 :
            w * (1 + w) * (1 - w ^ 2) * (t i * t j) ≤
              w * ((u + w) * (2 - w ^ 2 - u ^ 2) * (t i * t j)) := by
          linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huw htij) hw_pos.le]
        have h2 : w * (1 - t i ^ 2) ^ 2 * t j ≤ (1 - w ^ 2) ^ 2 * (t i * t j) := by
          linarith [mul_le_mul_of_nonneg_right hwi_bnd htj_pos.le]
        have h3 : w * (1 - t j ^ 2) ^ 2 * t i ≤ (1 - w ^ 2) ^ 2 * (t i * t j) := by
          linarith [mul_le_mul_of_nonneg_right hwj_bnd hti_pos.le]
        have hrem : 0 ≤ (t i * t j) * ((1 + w) ^ 2 * (1 - w) * (3 * w - 2)) :=
          mul_nonneg htij
            (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hw1)) (by linarith))
        have hid :
            w * (1 + w) * (1 - w ^ 2) * (t i * t j) -
              (1 - w ^ 2) ^ 2 * (t i * t j) - (1 - w ^ 2) ^ 2 * (t i * t j) =
              (t i * t j) * ((1 + w) ^ 2 * (1 - w) * (3 * w - 2)) := by ring
        linarith
      exact nonneg_of_mul_nonneg_right hw_mul hw_pos
    have hsum_nn :
        0 ≤ 2 * (u - w) * ∑ i ∈ S, ∑ j ∈ S.erase i,
          ((u + w) * (2 - w ^ 2 - u ^ 2) * (t i * t j) -
            (1 - t i ^ 2) ^ 2 * t j - (1 - t j ^ 2) ^ 2 * t i) :=
      mul_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr hwu))
        (Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ hpt i hi j hj)
    have hsqrt_sum :
        (∑ j ∈ S, ∑ k ∈ S.erase j, √(Real.exp (-γ j) * Real.exp (-γ k))) =
          ∑ i ∈ S, ∑ j ∈ S.erase i, t i * t j :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ sqrt_exp_neg_mul
    have hRHS_rew :
        2 * (1 - Real.exp (-γ a)) ^ 2 *
            (∑ j ∈ S, ∑ k ∈ S.erase j, √(Real.exp (-γ j) * Real.exp (-γ k))) +
          4 * Real.exp (-γ a / 2) *
            ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i)) ^ 2 * Real.exp (-γ j / 2) =
        2 * (1 - u ^ 2) ^ 2 * (∑ i ∈ S, ∑ j ∈ S.erase i, t i * t j) +
          4 * u * ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - t i ^ 2) ^ 2 * t j := by
      rw [hsqrt_sum]
      simp only [t, u, ht_exp]
    have hLHS_rew :
        2 * (1 - Real.exp (-γ b)) ^ 2 *
            (∑ j ∈ S, ∑ k ∈ S.erase j, √(Real.exp (-γ j) * Real.exp (-γ k))) +
          4 * Real.exp (-γ b / 2) *
            ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - Real.exp (-γ i)) ^ 2 * Real.exp (-γ j / 2) =
        2 * (1 - w ^ 2) ^ 2 * (∑ i ∈ S, ∑ j ∈ S.erase i, t i * t j) +
          4 * w * ∑ i ∈ S, ∑ j ∈ S.erase i, (1 - t i ^ 2) ^ 2 * t j := by
      rw [hsqrt_sum]
      simp only [t, w, ht_exp]
    rw [hRHS_rew, hLHS_rew]
    linarith
  linarith

private lemma varianceGainClosedForm_le_of_forall_le_sdiff {ι : Type*} [DecidableEq ι]
    {γ : ι → ℝ} (hγ : ∀ i, 0 ≤ γ i ∧ γ i ≤ Real.log (9 / 4)) :
    ∀ n : ℕ, ∀ U V : Finset ι, (V \ U).card = n → U.card = V.card →
      (∀ x ∈ U, ∀ y ∈ V \ U, γ x ≤ γ y) →
      varianceGainClosedForm γ U ≤ varianceGainClosedForm γ V := by
  intro n
  induction n with
  | zero =>
    intro U V hn hcard _
    have hsub : V ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hn)
    rw [Finset.eq_of_subset_of_card_le hsub hcard.le]
  | succ m ih =>
    intro U V hn hcard hdom
    have hne : (V \ U).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb_mem, hb_min⟩ := Finset.exists_min_image (V \ U) γ hne
    have hcard_diff : (U \ V).card = (V \ U).card := by
      have h1 : (U ∩ V).card + (U \ V).card = U.card := Finset.card_inter_add_card_sdiff U V
      have h2 : (V ∩ U).card + (V \ U).card = V.card := Finset.card_inter_add_card_sdiff V U
      rw [Finset.inter_comm V U] at h2
      omega
    obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp (by rw [hcard_diff, hn]; omega)
    let R : Finset ι := U.erase a
    let U' : Finset ι := insert b R
    have haR : a ∉ R := Finset.notMem_erase a U
    have hbR : b ∉ R := fun h ↦ (Finset.mem_sdiff.mp hb_mem).2 (Finset.mem_of_mem_erase h)
    have hU_eq : U = insert a R := (Finset.insert_erase (Finset.mem_sdiff.mp ha_mem).1).symm
    have hstep : varianceGainClosedForm γ U ≤ varianceGainClosedForm γ U' := by
      rw [hU_eq]
      exact varianceGainClosedForm_insert_le_insert haR hbR
        (fun x hx ↦ ⟨(hγ x).1, hdom x (Finset.mem_of_mem_erase hx) b hb_mem⟩)
        ⟨(hγ a).1, hdom a (Finset.mem_sdiff.mp ha_mem).1 b hb_mem⟩
        (hγ b).2
    have hdiff_eq : V \ U' = (V \ U).erase b := by
      ext z
      simp only [U', R, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hzV, hnot⟩
        push Not at hnot
        refine ⟨hnot.1, hzV, fun hzU ↦ ?_⟩
        by_cases hza : z = a
        · exact (Finset.mem_sdiff.mp ha_mem).2 (hza ▸ hzV)
        · exact hnot.2 hza hzU
      · rintro ⟨hzb, hzV, hzU⟩
        exact ⟨hzV, fun h ↦ h.elim hzb fun h' ↦ hzU h'.2⟩
    have hU'_card : U'.card = V.card := by
      rw [Finset.card_insert_of_notMem hbR,
        Finset.card_erase_of_mem (Finset.mem_sdiff.mp ha_mem).1, hcard]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨b, (Finset.mem_sdiff.mp hb_mem).1⟩)
    have hdiff_card : (V \ U').card = m := by
      rw [hdiff_eq, Finset.card_erase_of_mem hb_mem, hn, Nat.add_sub_cancel]
    have hdom' : ∀ x ∈ U', ∀ y ∈ V \ U', γ x ≤ γ y := by
      intro x hx y hy
      rw [hdiff_eq] at hy
      have hyVU := Finset.mem_of_mem_erase hy
      rcases Finset.mem_insert.mp hx with rfl | hxR
      · exact hb_min y hyVU
      · exact hdom x (Finset.mem_of_mem_erase hxR) y hyVU
    exact hstep.trans (ih U' V hdiff_card hU'_card hdom')

/-- Sharp repair of Theorem 1 (bullet 2): when $0 \le \gamma_i \le \log(9/4)$ for all
$i$, every minimum total-error solution is a global solution to Problem 1. -/
theorem isOptimalGainSelection_of_le_log_nine_div_four {ι : Type*} [Finite ι]
    [DecidableEq ι] {γ : ι → ℝ} (hγ : ∀ i, 0 ≤ γ i ∧ γ i ≤ Real.log (9 / 4))
    {Γ : ℝ} {S' : Finset ι} (hopt : IsOptimalTotalErrorSelection γ Γ S') :
    IsOptimalGainSelection γ Γ S' := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [isOptimalTotalErrorSelection_iff] at hopt
  rw [isOptimalGainSelection_iff]
  refine ⟨hopt.1, fun S₂ hS₂ ↦ ?_⟩
  obtain ⟨σ, hmono⟩ := exists_equiv_monotone γ
  by_cases hlt : S₂.card < S'.card
  · rcases expectedGainClosedForm_le_chainPrefix σ hmono S₂ with ⟨hk₂, hgain₂⟩
    let T₁ := chainPrefix σ ⟨S₂.card, hk₂⟩
    have htot_le : totalEffectiveError γ S' ≤ totalEffectiveError γ T₁ :=
      hopt.2 T₁ (hS₂.trans hgain₂)
    let f := orderedSubsetEmb σ S'
    let τ₂ := orderedSubsetEquiv σ S'
    have hS'_sum : totalEffectiveError γ S' = ∑ r : Fin S'.card, γ (τ₂ r).1 := by
      rw [totalEffectiveError_def, ← Finset.sum_coe_sort S', ← Equiv.sum_comp τ₂]
    have hT₁_sum :
        totalEffectiveError γ T₁ = ∑ r : Fin S₂.card, γ (σ ⟨r.val, by omega⟩) := by
      rw [totalEffectiveError_def, ← Finset.sum_coe_sort T₁,
        ← Equiv.sum_comp (chainPrefixEquiv σ ⟨S₂.card, hk₂⟩)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [chainPrefixEquiv_val]
    let ι_sub : Fin S₂.card ↪ Fin S'.card :=
      ⟨fun r ↦ ⟨r.val, by omega⟩, fun r₁ r₂ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)⟩
    have hsub_sum :
        (∑ r : Fin S₂.card, γ (σ ⟨r.val, by omega⟩)) ≤
          ∑ r : Fin S₂.card, γ (τ₂ (ι_sub r)).1 := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hle : r.val ≤ (f (ι_sub r)).val := fin_val_le_of_strictMono f.strictMono (ι_sub r)
      simpa [τ₂, orderedSubsetEquiv_val, f, Function.comp_apply] using hmono (Fin.le_def.mpr hle)
    have hpart_sum :
        (∑ r : Fin S₂.card, γ (τ₂ (ι_sub r)).1) +
          ∑ r ∈ Finset.univ.filter (fun r : Fin S'.card ↦ S₂.card ≤ r.val), γ (τ₂ r).1 =
          ∑ r : Fin S'.card, γ (τ₂ r).1 := by
      have hmap :
          (Finset.univ : Finset (Fin S₂.card)).map ι_sub =
            Finset.univ.filter (fun r : Fin S'.card ↦ r.val < S₂.card) := by
        ext r
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, ι_sub]
        exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ q.isLt, fun hr ↦ ⟨⟨r.val, hr⟩, Fin.ext rfl⟩⟩
      rw [← Finset.sum_map _ ι_sub (fun r : Fin S'.card ↦ γ (τ₂ r).1), hmap]
      have hcompl :
          Finset.univ.filter (fun r : Fin S'.card ↦ S₂.card ≤ r.val) =
            (Finset.univ.filter (fun r : Fin S'.card ↦ r.val < S₂.card))ᶜ := by
        ext r; simp [not_lt]
      rw [hcompl]
      exact Finset.sum_add_sum_compl _ _
    let rlast : Fin S'.card := ⟨S'.card - 1, by omega⟩
    have hrlast_mem : rlast ∈ Finset.univ.filter (fun r : Fin S'.card ↦ S₂.card ≤ r.val) := by
      simp [rlast]; omega
    have htail_le :
        γ (τ₂ rlast).1 ≤
          ∑ r ∈ Finset.univ.filter (fun r : Fin S'.card ↦ S₂.card ≤ r.val), γ (τ₂ r).1 :=
      Finset.single_le_sum (f := fun r : Fin S'.card ↦ γ (τ₂ r).1)
        (fun r _ ↦ (hγ (τ₂ r).1).1) hrlast_mem
    have hlast0 : γ (τ₂ rlast).1 = 0 := by
      rw [hS'_sum, hT₁_sum] at htot_le
      linarith [(hγ (τ₂ rlast).1).1]
    have hall0 : ∀ w ∈ S', γ w = 0 := fun w hw ↦ by
      let r := τ₂.symm ⟨w, hw⟩
      have hwEq : w = (τ₂ r).1 := by simp [r]
      have hle_last : r ≤ rlast := Fin.le_def.mpr (by dsimp [rlast]; have := r.isLt; omega)
      have hmono_r : γ (τ₂ r).1 ≤ γ (τ₂ rlast).1 := by
        simpa [τ₂, orderedSubsetEquiv_val, f, Function.comp_apply] using
          hmono (f.monotone hle_last)
      rw [hwEq]
      exact le_antisymm (hmono_r.trans_eq hlast0) (hγ _).1
    rw [varianceGainClosedForm_eq_zero_of_forall_eq_zero γ hall0]
    exact varianceGainClosedForm_nonneg γ S₂
  · have hle : S'.card ≤ S₂.card := Nat.le_of_not_lt hlt
    obtain ⟨T₂, hT₂_sub, hT₂_card⟩ := Finset.exists_subset_card_eq hle
    have hkS' : S'.card < Fintype.card ι + 1 := Nat.lt_succ_of_le (Finset.card_le_univ S')
    let T₁ := chainPrefix σ ⟨S'.card, hkS'⟩
    have hT₁_card : T₁.card = S'.card := card_chainPrefix σ _
    let τ₁ := chainPrefixEquiv σ ⟨S'.card, hkS'⟩
    let τ₂ := orderedSubsetEquiv σ S'
    have hord : ∀ r : Fin S'.card, γ (τ₁ r).1 ≤ γ (τ₂ r).1 := fun r ↦ by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        hmono (chainPrefixEquiv_le_orderedSubsetEquiv σ S' hkS' r)
    have hgain : expectedGainClosedForm γ S' ≤ expectedGainClosedForm γ T₁ :=
      expectedGainClosedForm_antitone_errors τ₁ τ₂ hord
    have htot_eq :
        ∑ r : Fin S'.card, γ (τ₁ r).1 = ∑ r : Fin S'.card, γ (τ₂ r).1 := by
      have hle1 : totalEffectiveError γ S' ≤ totalEffectiveError γ T₁ :=
        hopt.2 T₁ (hopt.1.trans hgain)
      have hsum_le :
          ∑ r : Fin S'.card, γ (τ₁ r).1 ≤ ∑ r : Fin S'.card, γ (τ₂ r).1 :=
        Finset.sum_le_sum fun r _ ↦ hord r
      have h1 : totalEffectiveError γ T₁ = ∑ r : Fin S'.card, γ (τ₁ r).1 := by
        rw [totalEffectiveError_def, ← Finset.sum_coe_sort T₁, ← Equiv.sum_comp τ₁]
      have h2 : totalEffectiveError γ S' = ∑ r : Fin S'.card, γ (τ₂ r).1 := by
        rw [totalEffectiveError_def, ← Finset.sum_coe_sort S', ← Equiv.sum_comp τ₂]
      rw [h1, h2] at hle1
      exact le_antisymm hsum_le hle1
    have hpt_eq : ∀ r : Fin S'.card, γ (τ₂ r).1 = γ (τ₁ r).1 := by
      have hdiff0 : ∑ r : Fin S'.card, (γ (τ₂ r).1 - γ (τ₁ r).1) = 0 := by
        rw [Finset.sum_sub_distrib, htot_eq, sub_self]
      intro r
      have := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ sub_nonneg.mpr (hord q)).mp hdiff0
        r (Finset.mem_univ r)
      linarith
    have hvar_eq : varianceGainClosedForm γ S' = varianceGainClosedForm γ T₁ :=
      varianceGainClosedForm_congr_equiv τ₂ τ₁ hpt_eq
    have hdom : ∀ x ∈ T₁, ∀ y ∈ T₂ \ T₁, γ x ≤ γ y := fun x hx y hy ↦ by
      have hx_lt : (σ.symm x).val < S'.card := mem_chainPrefix_iff.mp hx
      have hy_ge : S'.card ≤ (σ.symm y).val := by
        by_contra hlt'
        have hy_lt : (σ.symm y).val < S'.card := Nat.lt_of_not_ge hlt'
        exact (Finset.mem_sdiff.mp hy).2 (mem_chainPrefix_iff.mpr hy_lt)
      have hle_xy : σ.symm x ≤ σ.symm y := Fin.le_def.mpr (hx_lt.le.trans hy_ge)
      simpa [Function.comp_apply] using hmono hle_xy
    have hswap : varianceGainClosedForm γ T₁ ≤ varianceGainClosedForm γ T₂ :=
      varianceGainClosedForm_le_of_forall_le_sdiff hγ (T₂ \ T₁).card T₁ T₂ rfl
        (hT₁_card.trans hT₂_card.symm) hdom
    exact hvar_eq.symm ▸ hswap.trans (varianceGainClosedForm_mono γ hT₂_sub)

/-- Corollary: when $0 \le \gamma_i \le \log(9/4)$ for all $i$, Algorithm 1 (`greedySelect`)
returns a global solution to Problem 1. -/
theorem greedySelect_isOptimalGainSelection_of_le_log_nine_div_four {N : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Fin N ≃ ι) {γ : ι → ℝ}
    (hγ : ∀ i, 0 ≤ γ i ∧ γ i ≤ Real.log (9 / 4)) (hmono : Monotone (γ ∘ σ))
    {Γ : ℝ} (hfeas : Γ ≤ expectedGainClosedForm γ Finset.univ) :
    IsOptimalGainSelection γ Γ (greedySelect σ γ Γ) :=
  isOptimalGainSelection_of_le_log_nine_div_four hγ
    (greedySelect_isOptimalTotalErrorSelection σ (fun i ↦ (hγ i).1) hmono hfeas)

/-- Combined Theorem 1 (repaired): if $0 \le \gamma_i$ for all $i$ and
$\sigma : \mathrm{Fin}\,N \simeq \iota$ orders $\gamma$ nondecreasingly, then any minimum
total-error solution $S'$ is a global solution to Problem 1 whenever either:
1. $2 \le N$ and the two smallest-error agents satisfy
   $\mathbb{E}[\overline{G}(\{\sigma(0), \sigma(1)\})] \ge \Gamma$, or
2. $\gamma_i \le \log(9/4)$ for all $i$. -/
theorem isOptimalGainSelection_of_theorem1 {N : ℕ} {ι : Type*} [DecidableEq ι]
    (σ : Fin N ≃ ι) {γ : ι → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hmono : Monotone (γ ∘ σ))
    {Γ : ℝ}
    (hcond : (∃ hN : 2 ≤ N,
        Γ ≤ expectedGainClosedForm γ ({σ ⟨0, by omega⟩, σ ⟨1, by omega⟩})) ∨
      (∀ i, γ i ≤ Real.log (9 / 4)))
    {S' : Finset ι} (hopt : IsOptimalTotalErrorSelection γ Γ S') :
    IsOptimalGainSelection γ Γ S' := by
  have : Finite ι := Finite.of_equiv (Fin N) σ
  rcases hcond with ⟨hN, hΓ⟩ | hlog
  · exact isOptimalGainSelection_of_two_feasible hN σ hγ hmono hΓ hopt
  · exact isOptimalGainSelection_of_le_log_nine_div_four (fun i ↦ ⟨hγ i, hlog i⟩) hopt

open MeasureTheory ProbabilityTheory in
/-- End-to-end 3D Gaussian stochastic Problem 1 optimality for Algorithm 1 (`greedySelect`) under
the sharp Theorem 1 bullet 2 condition $\gamma_i \le \log(9/4)$. -/
theorem greedySelect_isOptimalStochasticSelection_of_le_log_nine_div_four {Ω : Type*}
    [MeasurableSpace Ω] {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {r : ι → Ω → EuclideanSpace ℝ (Fin 3)}
    {μ : ι → EuclideanSpace ℝ (Fin 3)} {covMat : ι → Matrix (Fin 3) (Fin 3) ℝ}
    {r_c : EuclideanSpace ℝ (Fin 3)} {lam_c : ℝ} (η : ι → ℝ) (σ : Fin N ≃ ι)
    (hr : ∀ i, HasLaw (r i) (multivariateGaussian (μ i) (covMat i)) P)
    (hind : iIndepFun r P) (hcov : ∀ i, (covMat i).PosSemidef)
    (hrc : r_c ≠ 0) (hlam : lam_c ≠ 0)
    (hlog : ∀ i, effectiveError r_c lam_c (covMat i) ≤ Real.log (9 / 4))
    (hmono : Monotone ((fun i ↦ effectiveError r_c lam_c (covMat i)) ∘ σ)) {Γ : ℝ}
    (hfeas : Γ ≤ ∫ ω, nominalBeamformingGain Finset.univ
      (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
      (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η ω ∂P) :
    IsOptimalStochasticSelection P (fun i ↦ unwrappedPhaseMean r_c lam_c (μ i))
      (fun i ω ↦ phaseOffset r_c lam_c (r i ω)) η Γ
      (greedySelect σ (fun i ↦ effectiveError r_c lam_c (covMat i)) Γ) := by
  rw [isOptimalStochasticSelection_iff_isOptimalGainSelection hr hind hcov hrc hlam]
  rw [integral_nominalBeamformingGain_eq η Finset.univ hr hind hcov hrc hlam] at hfeas
  exact greedySelect_isOptimalGainSelection_of_le_log_nine_div_four σ
    (fun i ↦ ⟨effectiveError_nonneg r_c lam_c (hcov i), hlog i⟩) hmono hfeas

/-- Sharpness of $\log(9/4)$: for every $g > \log(9/4)$, there exists an instance with
$0 \le \gamma_i \le g$ where a minimum total-error solution fails to solve Problem 1. -/
theorem exists_not_isOptimalGainSelection_of_log_nine_div_four_lt {g : ℝ}
    (hg : Real.log (9 / 4) < g) :
    ∃ (N : ℕ) (γ : Fin N → ℝ) (Γ : ℝ) (S' : Finset (Fin N)),
      (∀ i, 0 ≤ γ i ∧ γ i ≤ g) ∧
      IsOptimalTotalErrorSelection γ Γ S' ∧
      ¬ IsOptimalGainSelection γ Γ S' := by
  have hlog_lt_083 : Real.log (9 / 4) < (83 : ℝ) / 100 := by
    have hexp_gt : (9 : ℝ) / 4 < Real.exp ((83 : ℝ) / 100) := by
      have hlt : (3 : ℝ) / 2 < Real.exp ((83 : ℝ) / 200) := by linarith [lt_exp_83_200]
      have hsq : Real.exp ((83 : ℝ) / 100) = Real.exp ((83 : ℝ) / 200) ^ 2 := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [hsq]; nlinarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_gt
  let g₀ : ℝ := min g ((83 : ℝ) / 100)
  have hg₀_gt_log : Real.log (9 / 4) < g₀ := lt_min hg hlog_lt_083
  have hg₀_le_083 : g₀ ≤ (83 : ℝ) / 100 := min_le_right _ _
  have hg₀_le_g : g₀ ≤ g := min_le_left _ _
  have hg₀_pos : 0 < g₀ := (Real.log_pos (by norm_num)).trans hg₀_gt_log
  let t : ℝ := Real.exp (-g₀ / 2)
  have ht_lt : t < (2 : ℝ) / 3 := by
    rw [← exp_neg_half_log_nine_div_four]
    exact Real.exp_lt_exp.mpr (by linarith)
  have ht_lo : (1 : ℝ) / 2 ≤ t := by
    have h2 : Real.exp (-(83 : ℝ) / 200) ≤ t := Real.exp_le_exp.mpr (by linarith)
    linarith [exp_neg_83_200_ge]
  have hden_pos : 0 < 2 - 3 * t := by linarith
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (t * (2 + t ^ 2) / (2 - 3 * t) + 1)
  let m : ℕ := max m₀ 2
  have hm2 : 2 ≤ m := le_max_right _ _
  have hm_gt : t * (2 + t ^ 2) / (2 - 3 * t) + 1 < (m : ℝ) :=
    lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_left m₀ 2)
  have ht_strict : t * (2 + t ^ 2) + ((m : ℝ) - 1) * (3 * t - 2) < 0 := by
    have hmul : t * (2 + t ^ 2) < ((m : ℝ) - 1) * (2 - 3 * t) :=
      (div_lt_iff₀ hden_pos).mp (by linarith)
    linarith
  obtain ⟨hγ_range, _, _, hopt_tot, _, _, hnot_opt⟩ :=
    param_counterexample_props hm2 hg₀_pos ht_lo ht_strict
  refine ⟨m + 2, fun i ↦ if i = 0 then 0 else g₀, _, Finset.univ.erase ⟨m + 1, by omega⟩,
    fun i ↦ ⟨(hγ_range i).1, (hγ_range i).2.trans hg₀_le_g⟩, hopt_tot, hnot_opt⟩

end Papers.arxiv_2003_12637
