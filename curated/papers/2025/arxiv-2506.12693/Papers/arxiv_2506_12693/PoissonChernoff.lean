module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Zafari, Xi Chen, Shirin Jalali,
   "Zero-shot Denoising via Neural Compression: Theoretical and algorithmic framework",
   arXiv:2506.12693 (v1), https://arxiv.org/abs/2506.12693v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2506_12693.Defs

import TauCeti.Probability.Distributions.Poisson.Transforms

/-!
# Weighted Poisson Moment-Generating Functions and Bernstein–Chernoff Concentration

This module formalizes Lemma 2 in Appendix A.1 and the two-sided weighted Poisson concentration
inequalities of Appendix A.5 of Ali Zafari, Xi Chen, and Shirin Jalali,
*Zero-shot Denoising via Neural Compression: Theoretical and algorithmic framework*
(`arXiv:2506.12693v1`), proved under standard Lean axioms:

1. **Weighted Poisson variance and maximum absolute weight** (`poissonWeightedVar`,
   `maxAbsWeight`).
2. **Padé rational upper bound on the exponential cumulant remainder** (`exp_sub_one_sub_le_div`,
   `exp_sub_one_sub_le_div_of_nonneg`) and **moment-generating function of a weighted sum of
   independent Poisson random variables** (`mgf_weighted_sum_poisson`,
   `integral_exp_mul_weighted_sum_poisson`).
3. **One-sided and two-sided Bernstein–Chernoff tail bounds** (`lemma2_poisson_chernoff_upper`,
   `lemma2_poisson_chernoff_upper_Icc`, `lemma2_poisson_chernoff_lower`,
   `lemma2_poisson_chernoff_lower_Icc`, `lemma2_poisson_chernoff_upper_gt_lt`,
   `lemma2_poisson_chernoff_lower_lt_lt`, `lemma2_poisson_chernoff_abs`,
   `lemma2_poisson_chernoff_abs_gt_lt`).

## Main declarations

* `Papers.arxiv_2506_12693.poissonWeightedVar`, `Papers.arxiv_2506_12693.maxAbsWeight`:
  weighted Poisson variance $\sigma_n^2 = \sum_{i=1}^n w_i^2 \alpha_i$ and maximum absolute weight
  $w_M = \max_{1 \le i \le n} |w_i|$.
* `Papers.arxiv_2506_12693.exp_sub_one_sub_le_div`,
  `Papers.arxiv_2506_12693.exp_sub_one_sub_le_div_of_nonneg`: rational quadratic upper bound on
  $\exp(u) - 1 - u$ for $|u| < 3$.
* `Papers.arxiv_2506_12693.mgf_weighted_sum_poisson`,
  `Papers.arxiv_2506_12693.integral_exp_mul_weighted_sum_poisson`: moment-generating function of
  a weighted sum of independent Poisson random variables.
* `Papers.arxiv_2506_12693.lemma2_poisson_chernoff_upper`,
  `Papers.arxiv_2506_12693.lemma2_poisson_chernoff_upper_Icc`,
  `Papers.arxiv_2506_12693.lemma2_poisson_chernoff_lower`,
  `Papers.arxiv_2506_12693.lemma2_poisson_chernoff_lower_Icc`,
  `Papers.arxiv_2506_12693.lemma2_poisson_chernoff_upper_gt_lt`,
  `Papers.arxiv_2506_12693.lemma2_poisson_chernoff_lower_lt_lt`,
  `Papers.arxiv_2506_12693.lemma2_poisson_chernoff_abs`,
  `Papers.arxiv_2506_12693.lemma2_poisson_chernoff_abs_gt_lt`: one-sided and two-sided weighted
  Poisson Chernoff tail bounds (both weak and strict).

## Source correspondence

* Appendix A.1, Lemma 2 (`lemma:chernoff`, `eq:chernoff`, `main.tex` lines 850–863 and 887–943):
  `poissonWeightedVar`, `maxAbsWeight`, `exp_sub_one_sub_le_div`, `mgf_weighted_sum_poisson`,
  `poisson_chernoff_mgf_bound`, `lemma2_poisson_chernoff_upper`,
  `lemma2_poisson_chernoff_upper_Icc`, `lemma2_poisson_chernoff_lower`,
  `lemma2_poisson_chernoff_lower_Icc`.
* Appendix A.4 (`main.tex` lines 1283–1315) and Appendix A.5 (`main.tex` lines 1356–1379):
  `lemma2_poisson_chernoff_upper_gt_lt`, `lemma2_poisson_chernoff_lower_lt_lt`,
  `lemma2_poisson_chernoff_abs`, `lemma2_poisson_chernoff_abs_gt_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_12693

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat InnerProductSpace

noncomputable section

variable {n : ℕ}

/-! ### 1. Weighted Poisson variance and maximum absolute weight -/

/-- Weighted Poisson variance $\sigma_n^2 = \sum_{i=1}^n w_i^2 \alpha_i$ of a linear combination
$\sum_{i=1}^n w_i Y_i$ of independent $\mathrm{Poiss}(\alpha_i)$ random variables. -/
def poissonWeightedVar (w α : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (w i) ^ 2 * α i

/-- Definitional expansion of `poissonWeightedVar`. -/
theorem poissonWeightedVar_def (w α : Fin n → ℝ) :
    poissonWeightedVar w α = ∑ i : Fin n, (w i) ^ 2 * α i :=
  rfl

/-- Non-negativity of `poissonWeightedVar` when all rates $\alpha_i \ge 0$ are non-negative. -/
theorem poissonWeightedVar_nonneg (w : Fin n → ℝ) {α : Fin n → ℝ}
    (hα : ∀ i : Fin n, 0 ≤ α i) :
    0 ≤ poissonWeightedVar w α :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg (w i)) (hα i)

/-- Negating the weight vector leaves `poissonWeightedVar` unchanged. -/
@[simp, grind =]
theorem poissonWeightedVar_neg (w α : Fin n → ℝ) :
    poissonWeightedVar (-w) α = poissonWeightedVar w α := by
  simp [poissonWeightedVar]

/-- Maximum absolute weight $w_M = \max_{i \in \{1, \ldots, n\}} |w_i|$ (with $w_M = 0$ when
$n = 0$). -/
def maxAbsWeight (w : Fin n → ℝ) : ℝ :=
  NNReal.toReal (Finset.univ.sup fun i : Fin n ↦ ⟨|w i|, abs_nonneg (w i)⟩)

/-- Definitional expansion of `maxAbsWeight`. -/
theorem maxAbsWeight_def (w : Fin n → ℝ) :
    maxAbsWeight w =
      NNReal.toReal (Finset.univ.sup fun i : Fin n ↦ ⟨|w i|, abs_nonneg (w i)⟩) :=
  rfl

/-- `maxAbsWeight w` is always non-negative. -/
theorem maxAbsWeight_nonneg (w : Fin n → ℝ) : 0 ≤ maxAbsWeight w := by
  unfold maxAbsWeight
  exact NNReal.coe_nonneg _

/-- Each coordinate's absolute value is bounded by `maxAbsWeight w`. -/
theorem abs_le_maxAbsWeight (w : Fin n → ℝ) (i : Fin n) :
    |w i| ≤ maxAbsWeight w := by
  unfold maxAbsWeight
  have h : (⟨|w i|, abs_nonneg (w i)⟩ : ℝ≥0) ≤
      Finset.univ.sup fun j : Fin n ↦ ⟨|w j|, abs_nonneg (w j)⟩ :=
    Finset.le_sup (f := fun j : Fin n ↦ (⟨|w j|, abs_nonneg (w j)⟩ : ℝ≥0)) (Finset.mem_univ i)
  exact h

/-- Each coordinate is bounded above by `maxAbsWeight w`. -/
theorem le_maxAbsWeight (w : Fin n → ℝ) (i : Fin n) :
    w i ≤ maxAbsWeight w :=
  (le_abs_self (w i)).trans (abs_le_maxAbsWeight w i)

/-- If every coordinate satisfies $|w_i| \le M$ for $M \ge 0$, then `maxAbsWeight w ≤ M`. -/
theorem maxAbsWeight_le {w : Fin n → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ i : Fin n, |w i| ≤ M) :
    maxAbsWeight w ≤ M := by
  unfold maxAbsWeight
  have h : (Finset.univ.sup fun i : Fin n ↦ (⟨|w i|, abs_nonneg (w i)⟩ : ℝ≥0)) ≤ ⟨M, hM⟩ :=
    Finset.sup_le fun i _ ↦ Subtype.mk_le_mk.mpr (hw i)
  exact h

/-- Negating the weight vector leaves `maxAbsWeight` unchanged. -/
@[simp, grind =]
theorem maxAbsWeight_neg (w : Fin n → ℝ) :
    maxAbsWeight (-w) = maxAbsWeight w := by
  simp [maxAbsWeight]

/-! ### 2. Exponential upper bound for the Poisson cumulant-generating function -/

private def expQuadRem (u : ℝ) : ℝ :=
  1 - Real.exp (-u) * (1 + u + u ^ 2 / 2)

private theorem hasDerivAt_expQuadRem (u : ℝ) :
    HasDerivAt expQuadRem (u ^ 2 / 2 * Real.exp (-u)) u := by
  unfold expQuadRem
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_id' u).neg.exp
  have hd_poly : HasDerivAt (fun t : ℝ ↦ 1 + t + t ^ 2 / 2) (1 + u) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := by
      simpa using (hasDerivAt_id' u).const_add 1
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
      convert ((hasDerivAt_id' u).pow 2).div_const 2 using 1
      ring
    exact h1.add h2
  convert (hd_exp.mul hd_poly).const_sub 1 using 1
  ring

private theorem monotone_expQuadRem : Monotone expQuadRem := by
  refine monotone_of_hasDerivAt_nonneg hasDerivAt_expQuadRem ?_
  intro u
  positivity

/-- For $u \le 0$, $\exp(u) - 1 - u \le u^2 / 2$. -/
theorem exp_sub_one_sub_le_sq_div_two_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    Real.exp u - 1 - u ≤ u ^ 2 / 2 := by
  have hle : expQuadRem u ≤ expQuadRem 0 := monotone_expQuadRem hu
  have h0 : expQuadRem 0 = 0 := by simp [expQuadRem]
  rw [h0] at hle
  unfold expQuadRem at hle
  have h1 : 1 ≤ Real.exp (-u) * (1 + u + u ^ 2 / 2) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
  have hexp : Real.exp u * (Real.exp (-u) * (1 + u + u ^ 2 / 2)) = 1 + u + u ^ 2 / 2 := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  linarith

private def expPadeRem (u : ℝ) : ℝ :=
  Real.exp (-u) * (1 + 2 * u / 3 + u ^ 2 / 6) - (1 - u / 3)

private theorem hasDerivAt_expPadeRem (u : ℝ) :
    HasDerivAt expPadeRem ((1 / 3) * expQuadRem u) u := by
  unfold expPadeRem expQuadRem
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_id' u).neg.exp
  have hd_poly : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t / 3 + t ^ 2 / 6) (2 / 3 + u / 3) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t / 3) (2 / 3) u := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t / 3) (2 / 3) u := by
        convert ((hasDerivAt_id' u).const_mul 2).div_const 3 using 1
        ring
      simpa using hlin.const_add 1
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 6) (u / 3) u := by
      convert ((hasDerivAt_id' u).pow 2).div_const 6 using 1
      ring
    exact h1.add h2
  have hd_lin : HasDerivAt (fun t : ℝ ↦ 1 - t / 3) (-1 / 3) u := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / 3) (1 / 3) u := by
      simpa using (hasDerivAt_id' u).div_const 3
    convert hdiv.const_sub 1 using 1
    ring
  convert (hd_exp.mul hd_poly).sub hd_lin using 1
  ring

/-- For $0 \le u < 3$, $\exp(u) - 1 - u \le \frac{u^2}{2(1 - u / 3)}$. -/
theorem exp_sub_one_sub_le_div_of_nonneg {u : ℝ} (hu₀ : 0 ≤ u) (hu₃ : u < 3) :
    Real.exp u - 1 - u ≤ u ^ 2 / (2 * (1 - u / 3)) := by
  have hmono : MonotoneOn expPadeRem (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ (1 / 3) * expQuadRem t)
      (convex_Ici 0) (by unfold expPadeRem; fun_prop)
      (fun t _ ↦ (hasDerivAt_expPadeRem t).hasDerivWithinAt) ?_
    intro t ht
    have ht₀ : 0 ≤ t := interior_subset ht
    have hq : 0 ≤ expQuadRem t := by
      have h0 : expQuadRem 0 = 0 := by simp [expQuadRem]
      rw [← h0]
      exact monotone_expQuadRem ht₀
    positivity
  have hle : expPadeRem 0 ≤ expPadeRem u :=
    hmono (Set.mem_Ici.mpr le_rfl) hu₀ hu₀
  have h0 : expPadeRem 0 = 0 := by simp [expPadeRem]
  rw [h0] at hle
  unfold expPadeRem at hle
  have h1 : 1 - u / 3 ≤ Real.exp (-u) * (1 + 2 * u / 3 + u ^ 2 / 6) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
  have hexp :
      Real.exp u * (Real.exp (-u) * (1 + 2 * u / 3 + u ^ 2 / 6)) =
        (1 + u) * (1 - u / 3) + u ^ 2 / 2 := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    ring
  rw [hexp] at h2
  have hdenom : 0 < 2 * (1 - u / 3) := by linarith
  rw [le_div_iff₀ hdenom]
  linarith

/-- Rational quadratic upper bound on the exponential remainder: for any $u \in \mathbb{R}$ with
$|u| < 3$,
$\exp(u) - 1 - u \le \frac{u^2}{2(1 - |u| / 3)}$. -/
theorem exp_sub_one_sub_le_div {u : ℝ} (hu : |u| < 3) :
    Real.exp u - 1 - u ≤ u ^ 2 / (2 * (1 - |u| / 3)) := by
  have hdenom : 0 < 2 * (1 - |u| / 3) := by linarith
  rcases le_total u 0 with hu₀ | hu₀
  · refine (exp_sub_one_sub_le_sq_div_two_of_nonpos hu₀).trans ?_
    refine div_le_div_of_nonneg_left (sq_nonneg u) hdenom ?_
    linarith [abs_nonneg u]
  · rw [abs_of_nonneg hu₀] at hu ⊢
    exact exp_sub_one_sub_le_div_of_nonneg hu₀ hu

/-- Monotone envelope of the exponential remainder bound: for any $u \le M$ with $0 \le M < 3$,
$\exp(u) - 1 - u \le \frac{u^2}{2(1 - M / 3)}$. -/
theorem exp_sub_one_sub_le_div_of_le {u M : ℝ} (hM₀ : 0 ≤ M) (hM₃ : M < 3) (huM : u ≤ M) :
    Real.exp u - 1 - u ≤ u ^ 2 / (2 * (1 - M / 3)) := by
  have hdenom : 0 < 2 * (1 - M / 3) := by linarith
  rcases le_total u 0 with hu₀ | hu₀
  · refine (exp_sub_one_sub_le_sq_div_two_of_nonpos hu₀).trans ?_
    refine div_le_div_of_nonneg_left (sq_nonneg u) hdenom ?_
    linarith
  · refine (exp_sub_one_sub_le_div_of_nonneg hu₀ (huM.trans_lt hM₃)).trans ?_
    refine div_le_div_of_nonneg_left (sq_nonneg u) hdenom ?_
    linarith

/-! ### 3. MGF of a weighted sum of independent Poisson random variables -/

/-- Any exponential of a real linear combination of independent Poisson random variables is
integrable. -/
theorem integrable_exp_mul_weighted_sum_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin n → Ω → ℕ} {α : Fin n → ℝ≥0}
    (h_indep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure (α i)) P)
    (v : Fin n → ℝ) (s : ℝ) :
    Integrable (fun ω ↦ Real.exp (s * ∑ i : Fin n, v i * (Y i ω : ℝ))) P := by
  have hpi : HasLaw (fun ω i ↦ Y i ω) (Measure.pi fun i ↦ poissonMeasure (α i)) P :=
    h_indep.hasLaw_pi hY
  exact hpi.integrable_comp
    (TauCeti.Probability.integrable_exp_mul_sum_mul_natCast_pi_poissonMeasure α v s)

/-- The moment-generating function of a weighted sum $\sum_{i=1}^n v_i Y_i$ of independent
$\mathrm{Poiss}(\alpha_i)$ random variables is
$\exp\!\left(\sum_{i=1}^n \alpha_i (\exp(s v_i) - 1)\right)$. -/
theorem mgf_weighted_sum_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin n → Ω → ℕ} {α : Fin n → ℝ≥0}
    (h_indep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure (α i)) P)
    (v : Fin n → ℝ) (s : ℝ) :
    mgf (fun ω ↦ ∑ i : Fin n, v i * (Y i ω : ℝ)) P s =
      Real.exp (∑ i : Fin n, (α i : ℝ) * (Real.exp (s * v i) - 1)) := by
  have hpi : HasLaw (fun ω i ↦ Y i ω) (Measure.pi fun i ↦ poissonMeasure (α i)) P :=
    h_indep.hasLaw_pi hY
  have hcomp :
      mgf (fun ω ↦ ∑ i : Fin n, v i * (Y i ω : ℝ)) P s =
        mgf (fun k : Fin n → ℕ ↦ ∑ i : Fin n, v i * (k i : ℝ))
          (Measure.pi fun i ↦ poissonMeasure (α i)) s :=
    hpi.integral_comp (f := fun k : Fin n → ℕ ↦ Real.exp (s * ∑ i : Fin n, v i * (k i : ℝ)))
      (Measurable.of_discrete.aestronglyMeasurable)
  rw [hcomp, TauCeti.Probability.mgf_sum_mul_natCast_pi_poissonMeasure]

/-- Explicit expectation form of the moment-generating function of a weighted sum of independent
Poisson random variables. -/
theorem integral_exp_mul_weighted_sum_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin n → Ω → ℕ} {α : Fin n → ℝ≥0}
    (h_indep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure (α i)) P)
    (v : Fin n → ℝ) (s : ℝ) :
    ∫ ω, Real.exp (s * ∑ i : Fin n, v i * (Y i ω : ℝ)) ∂P =
      Real.exp (∑ i : Fin n, (α i : ℝ) * (Real.exp (s * v i) - 1)) :=
  mgf_weighted_sum_poisson h_indep hY v s

/-! ### 4. One-sided and two-sided weighted Poisson Chernoff bounds -/

private theorem chernoff_tilt_exponent_eq (α : Fin n → ℝ≥0) (w : Fin n → ℝ) (t s : ℝ) :
    -s * (∑ i : Fin n, w i * (α i : ℝ) + t) +
        ∑ i : Fin n, (α i : ℝ) * (Real.exp (s * w i) - 1) =
      ∑ i : Fin n, (α i : ℝ) * (Real.exp (s * w i) - 1 - s * w i) - s * t := by
  have hsum :
      -s * (∑ i : Fin n, w i * (α i : ℝ) + t) +
          ∑ i : Fin n, (α i : ℝ) * (Real.exp (s * w i) - 1) =
        (∑ i : Fin n, (α i : ℝ) * (Real.exp (s * w i) - 1) -
          s * ∑ i : Fin n, w i * (α i : ℝ)) - s * t := by
    ring
  rw [hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- General exponential-tilting bound for a weighted sum of independent Poisson random variables:
for any $s \ge 0$ and $t \in \mathbb{R}$,
$\mathbb{P}\!\left(\sum_{i=1}^n w_i Y_i \ge \sum_{i=1}^n w_i \alpha_i + t\right) \le
\exp\!\left(\sum_{i=1}^n \alpha_i (e^{s w_i} - 1 - s w_i) - s t\right)$. -/
theorem poisson_chernoff_mgf_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin n → Ω → ℕ} {α : Fin n → ℝ≥0}
    (h_indep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure (α i)) P)
    (w : Fin n → ℝ) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | ∑ i : Fin n, w i * (α i : ℝ) + t ≤ ∑ i : Fin n, w i * (Y i ω : ℝ)} ≤
      Real.exp (∑ i : Fin n, (α i : ℝ) * (Real.exp (s * w i) - 1 - s * w i) - s * t) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hint := integrable_exp_mul_weighted_sum_poisson h_indep hY w s
  have hchernoff := measure_ge_le_exp_mul_mgf (∑ i : Fin n, w i * (α i : ℝ) + t) hs hint
  rw [mgf_weighted_sum_poisson h_indep hY w s, ← Real.exp_add,
    chernoff_tilt_exponent_eq α w t s] at hchernoff
  exact hchernoff

/-- Strict exponential-tilting bound for $s > 0$:
$\mathbb{P}\!\left(\sum_{i=1}^n w_i Y_i > \sum_{i=1}^n w_i \alpha_i + t\right) <
\exp\!\left(\sum_{i=1}^n \alpha_i (e^{s w_i} - 1 - s w_i) - s t\right)$. -/
theorem poisson_chernoff_strict_mgf_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin n → Ω → ℕ} {α : Fin n → ℝ≥0}
    (h_indep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure (α i)) P)
    (w : Fin n → ℝ) (t : ℝ) {s : ℝ} (hs : 0 < s) :
    P.real {ω | ∑ i : Fin n, w i * (α i : ℝ) + t < ∑ i : Fin n, w i * (Y i ω : ℝ)} <
      Real.exp (∑ i : Fin n, (α i : ℝ) * (Real.exp (s * w i) - 1 - s * w i) - s * t) := by
  let μ : Measure (Fin n → ℕ) := Measure.pi fun i ↦ poissonMeasure (α i)
  have hpi : HasLaw (fun ω i ↦ Y i ω) μ P := h_indep.hasLaw_pi hY
  let ε : ℝ := ∑ i : Fin n, w i * (α i : ℝ) + t
  let X : (Fin n → ℕ) → ℝ := fun k ↦ ∑ i : Fin n, w i * (k i : ℝ)
  let A : Set (Fin n → ℕ) := {k | ε < X k}
  have hA_meas : MeasurableSet A := .of_discrete
  have hP_eq : P.real {ω | ε < ∑ i : Fin n, w i * (Y i ω : ℝ)} = μ.real A :=
    hpi.measureReal_eq (p := fun k : Fin n → ℕ ↦ ε < X k) hA_meas
  rw [hP_eq]
  let f : (Fin n → ℕ) → ℝ := fun k ↦ Real.exp (s * X k)
  let g : (Fin n → ℕ) → ℝ := A.indicator (fun _ ↦ Real.exp (s * ε))
  have hf_int : Integrable f μ :=
    TauCeti.Probability.integrable_exp_mul_sum_mul_natCast_pi_poissonMeasure α w s
  have hg_int : Integrable g μ := (integrable_const (Real.exp (s * ε))).indicator hA_meas
  have hsub_pos : ∀ k : Fin n → ℕ, 0 < f k - g k := by
    intro k
    by_cases hk : k ∈ A
    · simp only [g, Set.indicator_of_mem hk, f, sub_pos, Real.exp_lt_exp]
      exact mul_lt_mul_of_pos_left hk hs
    · simp only [g, Set.indicator_of_notMem hk, sub_zero, f]
      exact Real.exp_pos _
  have hsupp : Function.support (fun k ↦ f k - g k) = Set.univ := by
    ext k
    simp [(hsub_pos k).ne']
  have hint_pos : 0 < ∫ k, (f k - g k) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun k ↦ (hsub_pos k).le) (hf_int.sub hg_int), hsupp]
    simp
  rw [integral_sub hf_int hg_int, integral_indicator_const _ hA_meas, smul_eq_mul] at hint_pos
  have hf_eq : ∫ k, f k ∂μ = Real.exp (∑ i : Fin n, (α i : ℝ) * (Real.exp (s * w i) - 1)) :=
    TauCeti.Probability.mgf_sum_mul_natCast_pi_poissonMeasure α w s
  rw [hf_eq] at hint_pos
  have hlt : μ.real A * Real.exp (s * ε) <
      Real.exp (∑ i : Fin n, (α i : ℝ) * (Real.exp (s * w i) - 1)) := by
    linarith
  have hlt' : μ.real A <
      Real.exp (-s * ε) * Real.exp (∑ i : Fin n, (α i : ℝ) * (Real.exp (s * w i) - 1)) := by
    rw [neg_mul, Real.exp_neg, inv_mul_eq_div, lt_div_iff₀ (Real.exp_pos _)]
    exact hlt
  rw [← Real.exp_add, chernoff_tilt_exponent_eq α w t s] at hlt'
  exact hlt'

private theorem sum_mul_exp_sub_one_sub_eq_zero_of_poissonWeightedVar_eq_zero
    {α : Fin n → ℝ≥0} {w : Fin n → ℝ}
    (hσ : poissonWeightedVar w (fun i ↦ (α i : ℝ)) = 0) (s : ℝ) :
    ∑ i : Fin n, (α i : ℝ) * (Real.exp (s * w i) - 1 - s * w i) = 0 := by
  have hterm_zero : ∀ i ∈ Finset.univ, (w i) ^ 2 * (α i : ℝ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (sq_nonneg (w i)) (NNReal.coe_nonneg (α i))).mp hσ
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rcases mul_eq_zero.mp (hterm_zero i hi) with hw | hα
  · have hwi : w i = 0 := sq_eq_zero_iff.mp hw
    simp [hwi]
  · simp [hα]

private theorem chernoff_exponent_le_neg_sq_div {α : Fin n → ℝ≥0} {w : Fin n → ℝ} {t : ℝ}
    (ht : 0 ≤ t)
    (hσ_pos : 0 < poissonWeightedVar w (fun i ↦ (α i : ℝ))) :
    let σ_sq := poissonWeightedVar w (fun i ↦ (α i : ℝ))
    let w_M := maxAbsWeight w
    let D := σ_sq + w_M * t / 3
    let s := t / D
    ∑ i : Fin n, (α i : ℝ) * (Real.exp (s * w i) - 1 - s * w i) - s * t ≤
      -t ^ 2 / (2 * D) := by
  intro σ_sq w_M D s
  have hwM_nonneg : 0 ≤ w_M := maxAbsWeight_nonneg w
  have hD_pos : 0 < D := by positivity
  have hs : 0 ≤ s := by positivity
  have hswM_lt : s * w_M < 3 := by
    dsimp [s]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD_pos]
    dsimp [D]
    linarith
  have h1_sub : 1 - s * w_M / 3 = σ_sq / D := by
    dsimp only [s]
    field_simp [hD_pos.ne']
    dsimp [D]
    ring
  have hsum_le :
      ∑ i : Fin n, (α i : ℝ) * (Real.exp (s * w i) - 1 - s * w i) ≤
        s ^ 2 * σ_sq / (2 * (1 - s * w_M / 3)) := by
    calc
      ∑ i : Fin n, (α i : ℝ) * (Real.exp (s * w i) - 1 - s * w i)
        ≤ ∑ i : Fin n, (α i : ℝ) * ((s * w i) ^ 2 / (2 * (1 - s * w_M / 3))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg (α i))
          refine exp_sub_one_sub_le_div_of_le (by positivity) hswM_lt ?_
          exact mul_le_mul_of_nonneg_left (le_maxAbsWeight w i) hs
      _ = s ^ 2 * σ_sq / (2 * (1 - s * w_M / 3)) := by
          dsimp [σ_sq, poissonWeightedVar]
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hσ_ne : σ_sq ≠ 0 := hσ_pos.ne'
  have halg : s ^ 2 * σ_sq / (2 * (1 - s * w_M / 3)) - s * t = -t ^ 2 / (2 * D) := by
    rw [h1_sub]
    dsimp only [s]
    field_simp [hD_pos.ne', hσ_ne]
    ring
  linarith

/-- Upper Bernstein–Chernoff tail bound for a weighted sum of independent Poisson random variables:
for independent $Y_i \sim \mathrm{Poiss}(\alpha_i)$, real weights $w_1, \ldots, w_n$, and any
$t \ge 0$,
$\mathbb{P}\!\left(\sum_{i=1}^n w_i Y_i \ge \sum_{i=1}^n w_i \alpha_i + t\right) \le
\exp\!\left(-\frac{t^2}{2(\sigma_n^2 + w_M t / 3)}\right)$. -/
theorem lemma2_poisson_chernoff_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin n → Ω → ℕ} {α : Fin n → ℝ≥0}
    (h_indep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure (α i)) P)
    (w : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∑ i : Fin n, w i * (α i : ℝ) + t ≤ ∑ i : Fin n, w i * (Y i ω : ℝ)} ≤
      Real.exp (-t ^ 2 / (2 * (poissonWeightedVar w (fun i ↦ (α i : ℝ)) +
        maxAbsWeight w * t / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let σ_sq : ℝ := poissonWeightedVar w (fun i ↦ (α i : ℝ))
  let w_M : ℝ := maxAbsWeight w
  let D : ℝ := σ_sq + w_M * t / 3
  have hσ_nonneg : 0 ≤ σ_sq :=
    poissonWeightedVar_nonneg w fun i ↦ NNReal.coe_nonneg (α i)
  have hwM_nonneg : 0 ≤ w_M := maxAbsWeight_nonneg w
  have hD_nonneg : 0 ≤ D := by positivity
  rcases hD_nonneg.eq_or_lt with hD0 | hD_pos
  · change P.real _ ≤ Real.exp (-t ^ 2 / (2 * D))
    rw [← hD0, mul_zero, div_zero, Real.exp_zero]
    exact measureReal_le_one
  · rcases hσ_nonneg.eq_or_lt with hσ0 | hσ_pos
    · let s : ℝ := t / (2 * D)
      have hs : 0 ≤ s := by positivity
      refine (poisson_chernoff_mgf_bound h_indep hY w t hs).trans (le_of_eq ?_)
      rw [sum_mul_exp_sub_one_sub_eq_zero_of_poissonWeightedVar_eq_zero hσ0.symm s, zero_sub]
      congr 1
      dsimp [s, D, σ_sq, w_M]
      ring
    · let s : ℝ := t / D
      have hs : 0 ≤ s := by positivity
      refine (poisson_chernoff_mgf_bound h_indep hY w t hs).trans ?_
      rw [Real.exp_le_exp]
      exact chernoff_exponent_le_neg_sq_div ht hσ_pos

/-- Upper weighted Poisson Chernoff tail bound restricted to
$t \in \left[0, \frac{3 \sigma_n^2}{2 w_M}\right]$. -/
theorem lemma2_poisson_chernoff_upper_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin n → Ω → ℕ} {α : Fin n → ℝ≥0}
    (h_indep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure (α i)) P)
    (w : Fin n → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc 0
      (3 * poissonWeightedVar w (fun i ↦ (α i : ℝ)) / (2 * maxAbsWeight w))) :
    P.real {ω | ∑ i : Fin n, w i * (α i : ℝ) + t ≤ ∑ i : Fin n, w i * (Y i ω : ℝ)} ≤
      Real.exp (-t ^ 2 / (2 * (poissonWeightedVar w (fun i ↦ (α i : ℝ)) +
        maxAbsWeight w * t / 3))) :=
  lemma2_poisson_chernoff_upper h_indep hY w ht.1

/-- Lower Bernstein–Chernoff tail bound for a weighted sum of independent Poisson random variables:
for independent $Y_i \sim \mathrm{Poiss}(\alpha_i)$, real weights $w_1, \ldots, w_n$, and any
$t \ge 0$,
$\mathbb{P}\!\left(\sum_{i=1}^n w_i Y_i \le \sum_{i=1}^n w_i \alpha_i - t\right) \le
\exp\!\left(-\frac{t^2}{2(\sigma_n^2 + w_M t / 3)}\right)$. -/
theorem lemma2_poisson_chernoff_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin n → Ω → ℕ} {α : Fin n → ℝ≥0}
    (h_indep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure (α i)) P)
    (w : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∑ i : Fin n, w i * (Y i ω : ℝ) ≤ ∑ i : Fin n, w i * (α i : ℝ) - t} ≤
      Real.exp (-t ^ 2 / (2 * (poissonWeightedVar w (fun i ↦ (α i : ℝ)) +
        maxAbsWeight w * t / 3))) := by
  have hneg := lemma2_poisson_chernoff_upper h_indep hY (-w) ht
  rw [poissonWeightedVar_neg, maxAbsWeight_neg] at hneg
  refine Eq.trans_le ?_ hneg
  congr 1 with ω
  simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  constructor <;> intro h <;> linarith

/-- Lower weighted Poisson Chernoff tail bound restricted to
$t \in \left[0, \frac{3 \sigma_n^2}{2 w_M}\right]$. -/
theorem lemma2_poisson_chernoff_lower_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin n → Ω → ℕ} {α : Fin n → ℝ≥0}
    (h_indep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure (α i)) P)
    (w : Fin n → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc 0
      (3 * poissonWeightedVar w (fun i ↦ (α i : ℝ)) / (2 * maxAbsWeight w))) :
    P.real {ω | ∑ i : Fin n, w i * (Y i ω : ℝ) ≤ ∑ i : Fin n, w i * (α i : ℝ) - t} ≤
      Real.exp (-t ^ 2 / (2 * (poissonWeightedVar w (fun i ↦ (α i : ℝ)) +
        maxAbsWeight w * t / 3))) :=
  lemma2_poisson_chernoff_lower h_indep hY w ht.1

/-- Strict-threshold upper tail bound ($\le$ on probability) for $t \ge 0$:
$\mathbb{P}\!\left(\sum_{i=1}^n w_i Y_i > \sum_{i=1}^n w_i \alpha_i + t\right) \le
\exp\!\left(-\frac{t^2}{2(\sigma_n^2 + w_M t / 3)}\right)$. -/
theorem lemma2_poisson_chernoff_upper_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin n → Ω → ℕ} {α : Fin n → ℝ≥0}
    (h_indep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure (α i)) P)
    (w : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∑ i : Fin n, w i * (α i : ℝ) + t < ∑ i : Fin n, w i * (Y i ω : ℝ)} ≤
      Real.exp (-t ^ 2 / (2 * (poissonWeightedVar w (fun i ↦ (α i : ℝ)) +
        maxAbsWeight w * t / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (lemma2_poisson_chernoff_upper h_indep hY w ht)
  rw [Set.mem_ofPred_eq] at hω ⊢
  exact le_of_lt hω

/-- Strict-threshold lower tail bound ($\le$ on probability) for $t \ge 0$:
$\mathbb{P}\!\left(\sum_{i=1}^n w_i Y_i < \sum_{i=1}^n w_i \alpha_i - t\right) \le
\exp\!\left(-\frac{t^2}{2(\sigma_n^2 + w_M t / 3)}\right)$. -/
theorem lemma2_poisson_chernoff_lower_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin n → Ω → ℕ} {α : Fin n → ℝ≥0}
    (h_indep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure (α i)) P)
    (w : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∑ i : Fin n, w i * (Y i ω : ℝ) < ∑ i : Fin n, w i * (α i : ℝ) - t} ≤
      Real.exp (-t ^ 2 / (2 * (poissonWeightedVar w (fun i ↦ (α i : ℝ)) +
        maxAbsWeight w * t / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (lemma2_poisson_chernoff_lower h_indep hY w ht)
  rw [Set.mem_ofPred_eq] at hω ⊢
  exact le_of_lt hω

/-- Strict one-sided upper tail inequality ($<$ on probability) for $t > 0$:
$\mathbb{P}\!\left(\sum_{i=1}^n w_i Y_i > \sum_{i=1}^n w_i \alpha_i + t\right) <
\exp\!\left(-\frac{t^2}{2(\sigma_n^2 + w_M t / 3)}\right)$. -/
theorem lemma2_poisson_chernoff_upper_gt_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin n → Ω → ℕ} {α : Fin n → ℝ≥0}
    (h_indep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure (α i)) P)
    (w : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    P.real {ω | ∑ i : Fin n, w i * (α i : ℝ) + t < ∑ i : Fin n, w i * (Y i ω : ℝ)} <
      Real.exp (-t ^ 2 / (2 * (poissonWeightedVar w (fun i ↦ (α i : ℝ)) +
        maxAbsWeight w * t / 3))) := by
  let σ_sq : ℝ := poissonWeightedVar w (fun i ↦ (α i : ℝ))
  let w_M : ℝ := maxAbsWeight w
  let D : ℝ := σ_sq + w_M * t / 3
  have hσ_nonneg : 0 ≤ σ_sq :=
    poissonWeightedVar_nonneg w fun i ↦ NNReal.coe_nonneg (α i)
  have hwM_nonneg : 0 ≤ w_M := maxAbsWeight_nonneg w
  have hD_nonneg : 0 ≤ D := by positivity
  rcases hD_nonneg.eq_or_lt with hD0 | hD_pos
  · have hwM0 : w_M = 0 := by
      dsimp [D] at hD0
      nlinarith
    have hw0 : ∀ i : Fin n, w i = 0 := fun i ↦
      abs_eq_zero.mp (le_antisymm ((abs_le_maxAbsWeight w i).trans hwM0.le) (abs_nonneg _))
    have h_empty :
        {ω : Ω | ∑ i : Fin n, w i * (α i : ℝ) + t < ∑ i : Fin n, w i * (Y i ω : ℝ)} = ∅ := by
      ext ω
      simp [hw0, ht.not_gt]
    rw [h_empty, measureReal_empty]
    exact Real.exp_pos _
  · rcases hσ_nonneg.eq_or_lt with hσ0 | hσ_pos
    · let s : ℝ := t / (2 * D)
      have hs : 0 < s := by positivity
      refine (poisson_chernoff_strict_mgf_bound h_indep hY w t hs).trans_le (le_of_eq ?_)
      rw [sum_mul_exp_sub_one_sub_eq_zero_of_poissonWeightedVar_eq_zero hσ0.symm s, zero_sub]
      congr 1
      dsimp [s, D, σ_sq, w_M]
      ring
    · let s : ℝ := t / D
      have hs : 0 < s := by positivity
      refine (poisson_chernoff_strict_mgf_bound h_indep hY w t hs).trans_le ?_
      rw [Real.exp_le_exp]
      exact chernoff_exponent_le_neg_sq_div ht.le hσ_pos

/-- Strict one-sided lower tail inequality ($<$ on probability) for $t > 0$:
$\mathbb{P}\!\left(\sum_{i=1}^n w_i Y_i < \sum_{i=1}^n w_i \alpha_i - t\right) <
\exp\!\left(-\frac{t^2}{2(\sigma_n^2 + w_M t / 3)}\right)$. -/
theorem lemma2_poisson_chernoff_lower_lt_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin n → Ω → ℕ} {α : Fin n → ℝ≥0}
    (h_indep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure (α i)) P)
    (w : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    P.real {ω | ∑ i : Fin n, w i * (Y i ω : ℝ) < ∑ i : Fin n, w i * (α i : ℝ) - t} <
      Real.exp (-t ^ 2 / (2 * (poissonWeightedVar w (fun i ↦ (α i : ℝ)) +
        maxAbsWeight w * t / 3))) := by
  have hneg := lemma2_poisson_chernoff_upper_gt_lt h_indep hY (-w) ht
  rw [poissonWeightedVar_neg, maxAbsWeight_neg] at hneg
  refine Eq.trans_lt ?_ hneg
  congr 1 with ω
  simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  constructor <;> intro h <;> linarith

/-- Two-sided weighted Poisson Chernoff bound: for independent $Y_i \sim \mathrm{Poiss}(\alpha_i)$
and $t \ge 0$,
$\mathbb{P}\!\left(\left|\sum_{i=1}^n w_i (Y_i - \alpha_i)\right| \ge t\right) \le
2 \exp\!\left(-\frac{t^2}{2(\sigma_n^2 + w_M t / 3)}\right)$. -/
theorem lemma2_poisson_chernoff_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin n → Ω → ℕ} {α : Fin n → ℝ≥0}
    (h_indep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure (α i)) P)
    (w : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ i : Fin n, w i * ((Y i ω : ℝ) - (α i : ℝ))|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (poissonWeightedVar w (fun i ↦ (α i : ℝ)) +
        maxAbsWeight w * t / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let A_pos : Set Ω := {ω | ∑ i : Fin n, w i * (α i : ℝ) + t ≤ ∑ i : Fin n, w i * (Y i ω : ℝ)}
  let A_neg : Set Ω := {ω | ∑ i : Fin n, w i * (Y i ω : ℝ) ≤ ∑ i : Fin n, w i * (α i : ℝ) - t}
  have hsub : {ω | t ≤ |∑ i : Fin n, w i * ((Y i ω : ℝ) - (α i : ℝ))|} ⊆ A_pos ∪ A_neg := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, mul_sub, Finset.sum_sub_distrib, le_abs] at hω
    simp only [A_pos, A_neg, Set.mem_union, Set.mem_ofPred_eq]
    rcases hω with h1 | h2
    · left; linarith
    · right; linarith
  have hunion : P.real {ω | t ≤ |∑ i : Fin n, w i * ((Y i ω : ℝ) - (α i : ℝ))|} ≤
      P.real A_pos + P.real A_neg :=
    (measureReal_mono hsub).trans (measureReal_union_le A_pos A_neg)
  have h1 := lemma2_poisson_chernoff_upper h_indep hY w ht
  have h2 := lemma2_poisson_chernoff_lower h_indep hY w ht
  linarith

/-- Strict two-sided weighted Poisson Chernoff bound for $t \ge 0$:
$\mathbb{P}\!\left(\left|\sum_{i=1}^n w_i (Y_i - \alpha_i)\right| > t\right) <
2 \exp\!\left(-\frac{t^2}{2(\sigma_n^2 + w_M t / 3)}\right)$. -/
theorem lemma2_poisson_chernoff_abs_gt_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Fin n → Ω → ℕ} {α : Fin n → ℝ≥0}
    (h_indep : iIndepFun Y P)
    (hY : ∀ i : Fin n, HasLaw (Y i) (poissonMeasure (α i)) P)
    (w : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |∑ i : Fin n, w i * ((Y i ω : ℝ) - (α i : ℝ))|} <
      2 * Real.exp (-t ^ 2 / (2 * (poissonWeightedVar w (fun i ↦ (α i : ℝ)) +
        maxAbsWeight w * t / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  rcases ht.eq_or_lt with rfl | ht_pos
  · calc
      P.real {ω | 0 < |∑ i : Fin n, w i * ((Y i ω : ℝ) - (α i : ℝ))|}
        ≤ 1 := measureReal_le_one
      _ < 2 * Real.exp (-0 ^ 2 / (2 * (poissonWeightedVar w (fun i ↦ (α i : ℝ)) +
          maxAbsWeight w * 0 / 3))) := by
        simp
  · let A_pos : Set Ω := {ω | ∑ i : Fin n, w i * (α i : ℝ) + t < ∑ i : Fin n, w i * (Y i ω : ℝ)}
    let A_neg : Set Ω := {ω | ∑ i : Fin n, w i * (Y i ω : ℝ) < ∑ i : Fin n, w i * (α i : ℝ) - t}
    have hsub : {ω | t < |∑ i : Fin n, w i * ((Y i ω : ℝ) - (α i : ℝ))|} ⊆ A_pos ∪ A_neg := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, mul_sub, Finset.sum_sub_distrib, lt_abs] at hω
      simp only [A_pos, A_neg, Set.mem_union, Set.mem_ofPred_eq]
      rcases hω with h1 | h2
      · left; linarith
      · right; linarith
    have hunion : P.real {ω | t < |∑ i : Fin n, w i * ((Y i ω : ℝ) - (α i : ℝ))|} ≤
        P.real A_pos + P.real A_neg :=
      (measureReal_mono hsub).trans (measureReal_union_le A_pos A_neg)
    have h1 := lemma2_poisson_chernoff_upper_gt_lt h_indep hY w ht_pos
    have h2 := lemma2_poisson_chernoff_lower_lt_lt h_indep hY w ht_pos
    linarith

end

end Papers.arxiv_2506_12693

end
