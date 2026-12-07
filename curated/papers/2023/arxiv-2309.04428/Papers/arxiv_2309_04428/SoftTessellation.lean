module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajmadan Lakshmanan, Alois Pichler, "Soft
   Quantization using Entropic Regularization", arXiv:2309.04428,
   https://arxiv.org/abs/2309.04428. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Soft Tessellation, Location Optimization, and Cumulant Expansions

This module formalizes the discrete soft tessellation, location optimization gradients, stochastic
gradient simplex invariance, weighted $\ell^p$ derivative example, and cumulant and Hessian
expansions from Sections 4.1–4.2 and Appendix A of Rajmadan Lakshmanan and Alois Pichler,
*Soft Quantization using Entropic Regularization* (`arXiv:2309.04428v1`).

## Main declarations

- `Papers.arxiv_2309_04428.weightedSmoothMin`, `Papers.arxiv_2309_04428.weightedSoftmin`,
  `Papers.arxiv_2309_04428.tendsto_mul_weightedSoftmin_nhdsGT_zero_tie`,
  `Papers.arxiv_2309_04428.tendsto_mul_weightedSoftmin_nhdsGT_zero_of_unique_min`,
  `Papers.arxiv_2309_04428.tendsto_mul_weightedSoftmin_nhdsGT_zero_of_not_min`,
  `Papers.arxiv_2309_04428.soft_to_voronoi_tie_counterexample`: discrete weighted smooth minimum,
  softmin weights, soft-to-Voronoi zero-regularization limits, and tie-case counterexample.
- `Papers.arxiv_2309_04428.locationPointwiseCost`, `Papers.arxiv_2309_04428.locationObj`,
  `Papers.arxiv_2309_04428.hasFDerivAt_locationPointwiseCost_two`,
  `Papers.arxiv_2309_04428.hasFDerivAt_locationPointwiseCost_rpow`,
  `Papers.arxiv_2309_04428.hasFDerivAt_locationObj_two`: location objective and its pointwise and
  expected Fréchet derivatives.
- `Papers.arxiv_2309_04428.algWeightStep`, `Papers.arxiv_2309_04428.algWeightSeq`,
  `Papers.arxiv_2309_04428.algWeightSimplex_step`,
  `Papers.arxiv_2309_04428.algWeightSeq_simplex`,
  `Papers.arxiv_2309_04428.robbinsMonroStep`,
  `Papers.arxiv_2309_04428.robbinsMonroStep_not_summable_and_summable_sq`: stochastic gradient
  simplex invariance and Robbins–Monro step-size properties.
- `Papers.arxiv_2309_04428.weightedLpNorm`,
  `Papers.arxiv_2309_04428.hasDerivAt_weightedLpNorm_rpow_update`,
  `Papers.arxiv_2309_04428.example41_exponent_counterexample`: weighted $\ell^p$ power derivative
  (with exact exponent `r - p`) and disproof of the `(r - p) / p` norm exponent.
- `Papers.arxiv_2309_04428.empiricalFinMeasure`,
  `Papers.arxiv_2309_04428.weightedSmoothMin_uniform_cumulant_expansion`,
  `Papers.arxiv_2309_04428.unweightedSoftmin`, `Papers.arxiv_2309_04428.unweightedSigma`,
  `Papers.arxiv_2309_04428.hasDerivAt_unweightedSoftmin_update`,
  `Papers.arxiv_2309_04428.hasDerivAt_unweightedSigma_update`,
  `Papers.arxiv_2309_04428.concaveOn_univ_unweightedSoftmin`,
  `Papers.arxiv_2309_04428.unweightedSoftmin_hessian_negSemidefinite`,
  `Papers.arxiv_2309_04428.appendix_softmin_hessian_counterexample`: empirical cumulant expansion,
  unweighted softmin gradient, concavity, Hessian negative semidefiniteness (with exact
  $\lambda^{-1}$ scaling), and $\lambda$ vs $\lambda^{-1}$ scaling counterexample.

## Source correspondence

- Section 4.1: `weightedSmoothMin`, `weightedSoftmin`,
  `weightedSoftmin_eq_exp_sub`, `sum_mul_weightedSoftmin_eq_one`, `weightedSmoothMin_add_const`,
  `weightedSmoothMin_le_sum_mul`, `weightedSmoothMin_uniform_eq_finset_softmin`,
  `mul_weightedSoftmin_uniform_eq_finset_softmax`, soft-to-Voronoi limits
  `tendsto_mul_weightedSoftmin_nhdsGT_zero_of_unique_min`,
  `tendsto_mul_weightedSoftmin_nhdsGT_zero_of_not_min`,
  `tendsto_mul_weightedSoftmin_nhdsGT_zero_tie`, and `soft_to_voronoi_tie_counterexample`.
- Section 4.2 (Eqs. (4.2)–(4.4)): `locationPointwiseCost`, `locationObj`,
  `locationPointwiseGradTwo`, `locationPointwiseGradRpow`, `hasFDerivAt_locationPointwiseCost_two`,
  `hasFDerivAt_locationPointwiseCost_rpow`, and `hasFDerivAt_locationObj_two`.
- Section 4.2, Algorithm 1: `algWeightStep`, `algWeightSimplex_step`,
  `algWeightSeq`, `algWeightSeq_simplex`, `algWeightSeq_location_simplex`, `robbinsMonroStep`,
  and `robbinsMonroStep_not_summable_and_summable_sq`.
- Section 4.2, Example 4.1: `weightedLpNorm`, `hasDerivAt_weightedLpNorm_rpow_update`,
  `hasDerivAt_weightedLpNorm_sub_rpow_update`, and `example41_exponent_counterexample`.
- Appendix A: `empiricalFinMeasure`,
  `cumulant_one_empiricalFinMeasure`, `cumulant_two_empiricalFinMeasure`,
  `cumulant_three_empiricalFinMeasure`, `weightedSmoothMin_uniform_cumulant_expansion`,
  `unweightedSoftmin`, `unweightedSigma`, `hasDerivAt_unweightedSoftmin_update`,
  `hasDerivAt_unweightedSigma_update`, `concaveOn_univ_unweightedSoftmin`,
  `unweightedSoftmin_hessian_negSemidefinite`, and `appendix_softmin_hessian_counterexample`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2309_04428

/-! ### Section 4.1: Discrete weighted smooth minimum, softmin, and soft-to-Voronoi limits -/

section WeightedSoftmin

/-- The discrete weighted smooth minimum $-\lambda \log \sum_{j=1}^m p_j e^{-x_j / \lambda}$. -/
noncomputable def weightedSmoothMin {m : ℕ} (p : Fin m → ℝ) (lam : ℝ) (x : Fin m → ℝ) : ℝ :=
  -lam * Real.log (∑ j, p j * Real.exp (-x j / lam))

/-- The discrete weighted softmin weight $e^{-x_j / \lambda} / \sum_{k=1}^m p_k e^{-x_k / \lambda}$.
The product `p j * weightedSoftmin p lam x j` gives the allocation probabilities summing to `1`. -/
noncomputable def weightedSoftmin {m : ℕ} (p : Fin m → ℝ) (lam : ℝ) (x : Fin m → ℝ)
    (j : Fin m) : ℝ :=
  Real.exp (-x j / lam) / ∑ k, p k * Real.exp (-x k / lam)

/-- Definitional expansion of `weightedSmoothMin`. -/
lemma weightedSmoothMin_def {m : ℕ} (p : Fin m → ℝ) (lam : ℝ) (x : Fin m → ℝ) :
    weightedSmoothMin p lam x = -lam * Real.log (∑ j, p j * Real.exp (-x j / lam)) :=
  rfl

/-- Function-level definitional expansion of `weightedSoftmin`. -/
lemma weightedSoftmin_def {m : ℕ} (p : Fin m → ℝ) (lam : ℝ) (x : Fin m → ℝ) :
    weightedSoftmin p lam x = fun j ↦ Real.exp (-x j / lam) / ∑ k, p k * Real.exp (-x k / lam) :=
  rfl

/-- Pointwise evaluation formula for `weightedSoftmin`. -/
lemma weightedSoftmin_apply {m : ℕ} (p : Fin m → ℝ) (lam : ℝ) (x : Fin m → ℝ) (j : Fin m) :
    weightedSoftmin p lam x j = Real.exp (-x j / lam) / ∑ k, p k * Real.exp (-x k / lam) :=
  rfl

/-- If `p` is nonnegative with at least one strictly positive coordinate, then the weighted
exponential sum $\sum_{k=1}^m p_k e^{-x_k / \lambda}$ is strictly positive. -/
theorem sum_mul_exp_pos {m : ℕ} {p : Fin m → ℝ} (hp_nonneg : ∀ k, 0 ≤ p k)
    (hp_pos : ∃ k, 0 < p k) (lam : ℝ) (x : Fin m → ℝ) :
    0 < ∑ k, p k * Real.exp (-x k / lam) := by
  obtain ⟨k₀, hk₀⟩ := hp_pos
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hp_nonneg k) (Real.exp_nonneg _))
    ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀ (Real.exp_pos _)⟩

/-- `weightedSoftmin` is nonnegative whenever all weights `p k` are nonnegative. -/
theorem weightedSoftmin_nonneg {m : ℕ} {p : Fin m → ℝ} (hp : ∀ k, 0 ≤ p k) (lam : ℝ)
    (x : Fin m → ℝ) (j : Fin m) :
    0 ≤ weightedSoftmin p lam x j :=
  div_nonneg (Real.exp_nonneg _)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k) (Real.exp_nonneg _))

/-- `weightedSoftmin` is strictly positive whenever the denominator $\sum_k p_k e^{-x_k / \lambda}$
is strictly positive. -/
theorem weightedSoftmin_pos {m : ℕ} {p : Fin m → ℝ} {lam : ℝ} {x : Fin m → ℝ}
    (hS : 0 < ∑ k, p k * Real.exp (-x k / lam)) (j : Fin m) :
    0 < weightedSoftmin p lam x j :=
  div_pos (Real.exp_pos _) hS

/-- Gibbs-density identity relating `weightedSoftmin` and `weightedSmoothMin` when `lam ≠ 0` and
the normalizing sum is strictly positive. -/
theorem weightedSoftmin_eq_exp_sub {m : ℕ} {p : Fin m → ℝ} {lam : ℝ} {x : Fin m → ℝ}
    (hlam : lam ≠ 0) (hS : 0 < ∑ k, p k * Real.exp (-x k / lam)) (j : Fin m) :
    weightedSoftmin p lam x j = Real.exp (-(x j - weightedSmoothMin p lam x) / lam) := by
  rw [weightedSoftmin_apply, weightedSmoothMin_def]
  have harg :
      -(x j - -lam * Real.log (∑ k, p k * Real.exp (-x k / lam))) / lam =
        -x j / lam - Real.log (∑ k, p k * Real.exp (-x k / lam)) := by
    field_simp; ring
  rw [harg, Real.exp_sub, Real.exp_log hS]

/-- The allocation probabilities `p j * weightedSoftmin p lam x j` sum to `1` whenever the
normalizing sum is strictly positive. -/
theorem sum_mul_weightedSoftmin_eq_one {m : ℕ} {p : Fin m → ℝ} {lam : ℝ} {x : Fin m → ℝ}
    (hS : 0 < ∑ j, p j * Real.exp (-x j / lam)) :
    ∑ j, p j * weightedSoftmin p lam x j = 1 := by
  simp_rw [weightedSoftmin_apply, mul_div_assoc', ← Finset.sum_div]
  exact div_self hS.ne'

/-- Constant-shift equivariance of `weightedSmoothMin`: shifting `x` by `c` adds `c` when `lam ≠ 0`
and the normalizing sum is strictly positive. -/
theorem weightedSmoothMin_add_const {m : ℕ} {p : Fin m → ℝ} {lam : ℝ} {x : Fin m → ℝ}
    (hlam : lam ≠ 0) (hS : 0 < ∑ j, p j * Real.exp (-x j / lam)) (c : ℝ) :
    weightedSmoothMin p lam (fun j ↦ x j + c) = weightedSmoothMin p lam x + c := by
  rw [weightedSmoothMin_def, weightedSmoothMin_def]
  have hsum :
      ∑ j, p j * Real.exp (-(x j + c) / lam) =
        Real.exp (-c / lam) * ∑ j, p j * Real.exp (-x j / lam) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show -(x j + c) / lam = -c / lam + -x j / lam by ring, Real.exp_add]
    ring
  rw [hsum, Real.log_mul (Real.exp_ne_zero _) hS.ne', Real.log_exp]
  field_simp; ring

/-- Jensen upper bound: for simplex weights `p` and `0 < lam`, `weightedSmoothMin p lam x` is at
most the weighted expectation `∑ j, p j * x j`. -/
theorem weightedSmoothMin_le_sum_mul {m : ℕ} {p : Fin m → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1) (x : Fin m → ℝ) :
    weightedSmoothMin p lam x ≤ ∑ j, p j * x j := by
  have hjensen := convexOn_exp.map_sum_le (s := Set.univ) (t := Finset.univ)
    (fun j _ ↦ hp_nonneg j) (by simpa using hp_sum) (fun j _ ↦ Set.mem_univ (-x j / lam))
  simp only [smul_eq_mul] at hjensen
  have hsum_arg : ∑ j, p j * (-x j / lam) = -(∑ j, p j * x j) / lam := by
    simp only [neg_div, mul_neg, mul_div_assoc', Finset.sum_neg_distrib, Finset.sum_div]
  rw [hsum_arg] at hjensen
  have hlog := Real.log_le_log (Real.exp_pos _) hjensen
  rw [Real.log_exp] at hlog
  rw [weightedSmoothMin_def]
  have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr hlam.le)
  have hcancel : -lam * (-(∑ j, p j * x j) / lam) = ∑ j, p j * x j := by field_simp
  rwa [hcancel] at hmul

/-- Uniform-weight bridge between `weightedSmoothMin` and `Finset.softmin`: for uniform weights
`fun _ ↦ (m : ℝ)⁻¹`, `weightedSmoothMin` equals `Finset.univ.softmin lam⁻¹ x + lam * Real.log m`. -/
theorem weightedSmoothMin_uniform_eq_finset_softmin (m : ℕ) (lam : ℝ) (x : Fin m → ℝ) :
    weightedSmoothMin (fun _ : Fin m ↦ (m : ℝ)⁻¹) lam x =
      Finset.univ.softmin lam⁻¹ x + lam * Real.log m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [weightedSmoothMin_def, Finset.softmin_def]
  rcases eq_or_ne lam 0 with rfl | hlam0
  · simp [weightedSmoothMin_def, Finset.softmin_def]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm0)
  have hsum_pos : 0 < ∑ j : Fin m, Real.exp (-(lam⁻¹ * x j)) :=
    Finset.sum_exp_pos Finset.univ_nonempty _
  have hrew :
      (∑ j : Fin m, (m : ℝ)⁻¹ * Real.exp (-x j / lam)) =
        (m : ℝ)⁻¹ * ∑ j : Fin m, Real.exp (-(lam⁻¹ * x j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_eq_mul_inv, mul_comm (lam⁻¹), ← neg_mul]
  rw [weightedSmoothMin_def, Finset.softmin_def, Finset.logSumExp_def, hrew,
    Real.log_mul (inv_ne_zero hm_pos.ne') hsum_pos.ne', Real.log_inv]
  field_simp; ring

/-- Uniform-weight bridge between `p j * weightedSoftmin` and `Finset.softmax`. -/
theorem mul_weightedSoftmin_uniform_eq_finset_softmax (m : ℕ) (lam : ℝ) (x : Fin m → ℝ)
    (j : Fin m) :
    (m : ℝ)⁻¹ * weightedSoftmin (fun _ : Fin m ↦ (m : ℝ)⁻¹) lam x j =
      Finset.univ.softmax (fun k ↦ -(lam⁻¹ * x k)) j := by
  have hm_ne : ((m : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr j.pos.ne')
  rw [weightedSoftmin_apply, Finset.softmax_apply]
  have hden :
      (∑ k : Fin m, (m : ℝ)⁻¹ * Real.exp (-x k / lam)) =
        (m : ℝ)⁻¹ * ∑ k : Fin m, Real.exp (-(lam⁻¹ * x k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_eq_mul_inv, mul_comm (lam⁻¹), ← neg_mul]
  have hnum : Real.exp (-x j / lam) = Real.exp (-(lam⁻¹ * x j)) := by
    rw [div_eq_mul_inv, mul_comm (lam⁻¹), ← neg_mul]
  rw [hden, hnum, mul_div_assoc', mul_div_mul_left _ _ hm_ne]

/-- Soft-to-Voronoi limit on the minimizing set with ties: as `λ → 0⁺`, for any minimizer
`j ∈ Smin` where `Smin` carries strictly positive total weight, `p j * weightedSoftmin p lam x j`
converges to the normalized weight `p j / ∑ k ∈ Smin, p k`. -/
theorem tendsto_mul_weightedSoftmin_nhdsGT_zero_tie {m : ℕ} [NeZero m] {p : Fin m → ℝ}
    {x : Fin m → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hS : 0 < ∑ k ∈ Finset.univ.filter (fun k ↦ x k = Finset.univ.inf' Finset.univ_nonempty x),
      p k)
    {j : Fin m}
    (hj : j ∈ Finset.univ.filter (fun k ↦ x k = Finset.univ.inf' Finset.univ_nonempty x)) :
    Tendsto (fun lam ↦ p j * weightedSoftmin p lam x j) (𝓝[>] 0)
      (𝓝 (p j / ∑ k ∈ Finset.univ.filter
        (fun k ↦ x k = Finset.univ.inf' Finset.univ_nonempty x), p k)) := by
  let xMin : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  let Smin : Finset (Fin m) := Finset.univ.filter (fun k ↦ x k = xMin)
  have hj_eq : x j = xMin := (Finset.mem_filter.mp hj).2
  have hp_exists : ∃ k, 0 < p k := by
    by_contra hnone
    push Not at hnone
    have h0 : ∑ k ∈ Smin, p k = 0 := Finset.sum_eq_zero fun k _ ↦ le_antisymm (hnone k) (hp k)
    linarith [hS]
  have hrew : ∀ lam ∈ Set.Ioi (0 : ℝ),
      p j / (∑ k ∈ Smin, p k + ∑ k ∈ Finset.univ \ Smin, p k * Real.exp (-(x k - xMin) / lam)) =
        p j * weightedSoftmin p lam x j := by
    intro lam _
    have hexp_pos : 0 < Real.exp (xMin / lam) := Real.exp_pos _
    have hS_lam_pos : 0 < ∑ k, p k * Real.exp (-x k / lam) := sum_mul_exp_pos hp hp_exists lam x
    have htail_nonneg : 0 ≤ ∑ k ∈ Finset.univ \ Smin, p k * Real.exp (-(x k - xMin) / lam) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k) (Real.exp_nonneg _)
    have hden_pos :
        0 < ∑ k ∈ Smin, p k + ∑ k ∈ Finset.univ \ Smin, p k * Real.exp (-(x k - xMin) / lam) :=
      add_pos_of_pos_of_nonneg hS htail_nonneg
    have hnum : p j * Real.exp (-x j / lam) * Real.exp (xMin / lam) = p j := by
      rw [mul_assoc, ← Real.exp_add, hj_eq]
      rw [show -xMin / lam + xMin / lam = 0 by ring, Real.exp_zero, mul_one]
    have hden :
        (∑ k, p k * Real.exp (-x k / lam)) * Real.exp (xMin / lam) =
          ∑ k ∈ Smin, p k + ∑ k ∈ Finset.univ \ Smin, p k * Real.exp (-(x k - xMin) / lam) := by
      rw [Finset.sum_mul, ← Finset.sum_sdiff (Finset.subset_univ Smin)]
      have hterm : ∀ k : Fin m, p k * Real.exp (-x k / lam) * Real.exp (xMin / lam) =
          p k * Real.exp (-(x k - xMin) / lam) := fun k ↦ by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      simp_rw [hterm]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [(Finset.mem_filter.mp hk).2, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
    rw [weightedSoftmin_apply, mul_div_assoc', div_eq_div_iff hden_pos.ne' hS_lam_pos.ne',
      ← hden]
    calc p j * ∑ k, p k * Real.exp (-x k / lam)
        = p j * Real.exp (-x j / lam) * Real.exp (xMin / lam) *
            ∑ k, p k * Real.exp (-x k / lam) := by rw [hnum]
      _ = _ := by ring
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall hrew) ?_
  have htail :
      Tendsto (fun lam ↦ ∑ k ∈ Finset.univ \ Smin, p k * Real.exp (-(x k - xMin) / lam))
        (𝓝[>] 0) (𝓝 0) := by
    have hsum_zero : Tendsto
        (fun lam ↦ ∑ k ∈ Finset.univ \ Smin, p k * Real.exp (-(x k - xMin) / lam))
        (𝓝[>] 0) (𝓝 (∑ _ ∈ Finset.univ \ Smin, (0 : ℝ))) := by
      refine tendsto_finsetSum _ fun k hk ↦ ?_
      have hk_ne : x k ≠ xMin := fun h ↦
        (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
      have hdiff_pos : 0 < x k - xMin :=
        sub_pos.mpr (lt_of_le_of_ne (Finset.inf'_le x (Finset.mem_univ k)) hk_ne.symm)
      have hdiv : Tendsto (fun lam : ℝ ↦ -(x k - xMin) * lam⁻¹) (𝓝[>] 0) atBot := by
        have hmul : Tendsto (fun lam : ℝ ↦ (x k - xMin) * lam⁻¹) (𝓝[>] 0) atTop :=
          Tendsto.const_mul_atTop hdiff_pos tendsto_inv_nhdsGT_zero
        simpa only [Function.comp_def, neg_mul] using Filter.tendsto_neg_atTop_atBot.comp hmul
      have hexp : Tendsto (fun lam : ℝ ↦ Real.exp (-(x k - xMin) / lam)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [Function.comp_def, div_eq_mul_inv] using Real.tendsto_exp_atBot.comp hdiv
      simpa only [mul_zero] using tendsto_const_nhds.mul hexp
    simpa only [Finset.sum_const_zero] using hsum_zero
  have hden_lim :
      Tendsto
        (fun lam ↦ ∑ k ∈ Smin, p k + ∑ k ∈ Finset.univ \ Smin, p k * Real.exp (-(x k - xMin) / lam))
        (𝓝[>] 0) (𝓝 (∑ k ∈ Smin, p k)) := by
    simpa only [add_zero] using tendsto_const_nhds.add htail
  exact tendsto_const_nhds.div hden_lim hS.ne'

/-- Unique-minimizer Voronoi limit: when `j` is the strict global minimizer of `x` and `0 < p j`,
`p j * weightedSoftmin p lam x j` converges to `1` as `λ → 0⁺`. -/
theorem tendsto_mul_weightedSoftmin_nhdsGT_zero_of_unique_min {m : ℕ} {p : Fin m → ℝ}
    {x : Fin m → ℝ} {j : Fin m} (hp : ∀ k, 0 ≤ p k) (hpj : 0 < p j)
    (hmin : ∀ k ≠ j, x j < x k) :
    Tendsto (fun lam ↦ p j * weightedSoftmin p lam x j) (𝓝[>] 0) (𝓝 1) := by
  have hm : NeZero m := ⟨j.pos.ne'⟩
  have hinf : Finset.univ.inf' Finset.univ_nonempty x = x j :=
    le_antisymm (Finset.inf'_le x (Finset.mem_univ j))
      (Finset.le_inf' Finset.univ_nonempty x fun k _ ↦
        (eq_or_ne k j).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hmin k h).le)
  have hSmin :
      Finset.univ.filter (fun k ↦ x k = Finset.univ.inf' Finset.univ_nonempty x) = {j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hinf]
    exact ⟨fun h ↦ by_contra fun hkj ↦ (hmin k hkj).ne' h, fun h ↦ h ▸ rfl⟩
  have hS : 0 < ∑ k ∈ Finset.univ.filter
      (fun k ↦ x k = Finset.univ.inf' Finset.univ_nonempty x), p k := by
    simpa [hSmin] using hpj
  have hj_mem : j ∈ Finset.univ.filter
      (fun k ↦ x k = Finset.univ.inf' Finset.univ_nonempty x) := by
    simp [hSmin]
  simpa [hSmin, div_self hpj.ne'] using tendsto_mul_weightedSoftmin_nhdsGT_zero_tie hp hS hj_mem

/-- Non-minimizer Voronoi limit: if some coordinate `k` has `0 < p k` and strictly smaller value
`x k < x j`, then `p j * weightedSoftmin p lam x j` converges to `0` as `λ → 0⁺`. -/
theorem tendsto_mul_weightedSoftmin_nhdsGT_zero_of_not_min {m : ℕ} {p : Fin m → ℝ}
    {x : Fin m → ℝ} {j : Fin m} (hp : ∀ k, 0 ≤ p k) (hlt : ∃ k, 0 < p k ∧ x k < x j) :
    Tendsto (fun lam ↦ p j * weightedSoftmin p lam x j) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨k₀, hk₀_pos, hk₀_lt⟩ := hlt
  have hdiff_pos : 0 < x j - x k₀ := sub_pos.mpr hk₀_lt
  have hupper :
      Tendsto (fun lam : ℝ ↦ (p j / p k₀) * Real.exp (-(x j - x k₀) / lam)) (𝓝[>] 0) (𝓝 0) := by
    have hdiv : Tendsto (fun lam : ℝ ↦ -(x j - x k₀) * lam⁻¹) (𝓝[>] 0) atBot := by
      have hmul : Tendsto (fun lam : ℝ ↦ (x j - x k₀) * lam⁻¹) (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atTop hdiff_pos tendsto_inv_nhdsGT_zero
      simpa only [Function.comp_def, neg_mul] using Filter.tendsto_neg_atTop_atBot.comp hmul
    have hexp : Tendsto (fun lam : ℝ ↦ Real.exp (-(x j - x k₀) / lam)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, div_eq_mul_inv] using Real.tendsto_exp_atBot.comp hdiv
    simpa only [mul_zero] using tendsto_const_nhds.mul hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun lam ↦ mul_nonneg (hp j) (weightedSoftmin_nonneg hp lam x j)) ?_
  refine eventually_nhdsWithin_of_forall fun lam _ ↦ ?_
  have hden_le : p k₀ * Real.exp (-x k₀ / lam) ≤ ∑ k, p k * Real.exp (-x k / lam) :=
    Finset.single_le_sum (fun k _ ↦ mul_nonneg (hp k) (Real.exp_nonneg (-x k / lam)))
      (Finset.mem_univ k₀)
  have hdiv_le :
      p j * weightedSoftmin p lam x j ≤
        (p j * Real.exp (-x j / lam)) / (p k₀ * Real.exp (-x k₀ / lam)) := by
    rw [weightedSoftmin_apply, mul_div_assoc']
    exact div_le_div_of_nonneg_left (mul_nonneg (hp j) (Real.exp_nonneg _))
      (mul_pos hk₀_pos (Real.exp_pos _)) hden_le
  refine hdiv_le.trans_eq ?_
  rw [mul_div_mul_comm, ← Real.exp_sub]
  congr 2; ring

/-- Tie-case counterexample to the zero-regularization Voronoi indicator formula: when `m = 2`,
`p = (2⁻¹, 2⁻¹)`, and `x = (0, 0)`, `p 0 * weightedSoftmin p lam x 0 = 2⁻¹ ≠ 1` for every `lam > 0`,
and its `λ → 0⁺` limit is `2⁻¹`, not `1`. -/
theorem soft_to_voronoi_tie_counterexample :
    let p : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
    let x : Fin 2 → ℝ := 0
    (∀ lam > 0, p 0 * weightedSoftmin p lam x 0 = (2 : ℝ)⁻¹ ∧
      p 0 * weightedSoftmin p lam x 0 ≠ 1) ∧
    Tendsto (fun lam ↦ p 0 * weightedSoftmin p lam x 0) (𝓝[>] 0) (𝓝 (2 : ℝ)⁻¹) ∧
    ¬ Tendsto (fun lam ↦ p 0 * weightedSoftmin p lam x 0) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  intro p x
  have hval : ∀ lam : ℝ, p 0 * weightedSoftmin p lam x 0 = (2 : ℝ)⁻¹ := fun lam ↦ by
    rw [weightedSoftmin_apply]
    simp [p, x]
  have ht : Tendsto (fun lam ↦ p 0 * weightedSoftmin p lam x 0) (𝓝[>] 0) (𝓝 (2 : ℝ)⁻¹) :=
    tendsto_const_nhds.congr (fun lam ↦ (hval lam).symm)
  refine ⟨fun lam _ ↦ ⟨hval lam, by rw [hval lam]; norm_num⟩, ht, ?_⟩
  intro h1
  have heq : (2 : ℝ)⁻¹ = 1 := tendsto_nhds_unique ht h1
  norm_num at heq

end WeightedSoftmin

/-! ### Section 4.2: Location objective and Fréchet derivatives -/

section LocationObjective

/-- Pointwise soft-quantization cost at data point `ξ : E` and quantizer tuple `y : Fin m → E`:
$\mathrm{min}_{p; \lambda}(\|\xi - y_1\|^r, \dots, \|\xi - y_m\|^r)$. -/
noncomputable def locationPointwiseCost {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] (p : Fin m → ℝ) (lam r : ℝ) (ξ : E) (y : Fin m → E) : ℝ :=
  weightedSmoothMin p lam (fun j ↦ ‖ξ - y j‖ ^ r)

/-- Expected soft-quantization location objective
$f(y_1, \dots, y_m) = \int \mathrm{min}_{p; \lambda}(\|\xi - y_1\|^r, \dots, \|\xi - y_m\|^r)\,
dP(\xi)$. -/
noncomputable def locationObj {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) (p : Fin m → ℝ) (lam r : ℝ) (y : Fin m → E) : ℝ :=
  ∫ ξ, locationPointwiseCost p lam r ξ y ∂P

/-- Definitional expansion of `locationPointwiseCost`. -/
lemma locationPointwiseCost_def {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] (p : Fin m → ℝ) (lam r : ℝ) (ξ : E) (y : Fin m → E) :
    locationPointwiseCost p lam r ξ y = weightedSmoothMin p lam (fun j ↦ ‖ξ - y j‖ ^ r) :=
  rfl

/-- Definitional expansion of `locationObj`. -/
lemma locationObj_def {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) (p : Fin m → ℝ) (lam r : ℝ) (y : Fin m → E) :
    locationObj P p lam r y = ∫ ξ, locationPointwiseCost p lam r ξ y ∂P :=
  rfl

/-- Continuous linear map representing the Fréchet derivative of `locationPointwiseCost` for
`r = 2`. -/
noncomputable def locationPointwiseGradTwo {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin m → ℝ) (lam : ℝ) (ξ : E) (y : Fin m → E) : (Fin m → E) →L[ℝ] ℝ :=
  ∑ j : Fin m,
    (2 * (p j * weightedSoftmin p lam (fun k ↦ ‖ξ - y k‖ ^ 2) j)) •
      (innerSL ℝ (y j - ξ)).comp (ContinuousLinearMap.proj j)

/-- Pointwise application formula for `locationPointwiseGradTwo`. -/
@[simp, grind =]
theorem locationPointwiseGradTwo_apply {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin m → ℝ) (lam : ℝ) (ξ : E) (y v : Fin m → E) :
    locationPointwiseGradTwo p lam ξ y v =
      ∑ j, p j * weightedSoftmin p lam (fun k ↦ ‖ξ - y k‖ ^ 2) j * (2 * ⟪y j - ξ, v j⟫_ℝ) := by
  simp only [locationPointwiseGradTwo, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    innerSL_apply_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Continuous linear map representing the Fréchet derivative of `locationPointwiseCost` for general
exponent `r`. -/
noncomputable def locationPointwiseGradRpow {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin m → ℝ) (lam r : ℝ) (ξ : E) (y : Fin m → E) : (Fin m → E) →L[ℝ] ℝ :=
  ∑ j : Fin m,
    (r * ‖y j - ξ‖ ^ (r - 2) * (p j * weightedSoftmin p lam (fun k ↦ ‖ξ - y k‖ ^ r) j)) •
      (innerSL ℝ (y j - ξ)).comp (ContinuousLinearMap.proj j)

/-- Pointwise application formula for `locationPointwiseGradRpow`. -/
@[simp, grind =]
theorem locationPointwiseGradRpow_apply {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin m → ℝ) (lam r : ℝ) (ξ : E) (y v : Fin m → E) :
    locationPointwiseGradRpow p lam r ξ y v =
      ∑ j, p j * weightedSoftmin p lam (fun k ↦ ‖ξ - y k‖ ^ r) j *
        (r * ‖y j - ξ‖ ^ (r - 2) * ⟪y j - ξ, v j⟫_ℝ) := by
  simp only [locationPointwiseGradRpow, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    innerSL_apply_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasFDerivAt_weightedSmoothMin {m : ℕ} {p : Fin m → ℝ} {lam : ℝ} {x : Fin m → ℝ}
    (hlam : lam ≠ 0) (hS : 0 < ∑ k, p k * Real.exp (-x k / lam)) :
    HasFDerivAt (weightedSmoothMin p lam)
      (∑ j : Fin m, (p j * weightedSoftmin p lam x j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) x := by
  have hterm : ∀ j : Fin m,
      HasFDerivAt (fun z : Fin m → ℝ ↦ p j * Real.exp (-z j / lam))
        ((p j * Real.exp (-x j / lam) * (-lam⁻¹)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) x := by
    intro j
    have hproj : HasFDerivAt (fun z : Fin m → ℝ ↦ z j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) x :=
      hasFDerivAt_apply j x
    have hlin : HasFDerivAt (fun z : Fin m → ℝ ↦ -z j / lam)
        ((-lam⁻¹) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) x := by
      convert hproj.neg.const_smul lam⁻¹ using 1
      · ext z; simp [div_eq_inv_mul]
      · ext v; simp [neg_smul]
    simpa only [mul_assoc, smul_smul] using hlin.exp.const_mul (p j)
  have hsum : HasFDerivAt (fun z : Fin m → ℝ ↦ ∑ j, p j * Real.exp (-z j / lam))
      (∑ j : Fin m, (p j * Real.exp (-x j / lam) * (-lam⁻¹)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) x :=
    HasFDerivAt.fun_sum fun j _ ↦ hterm j
  refine ((hsum.log hS.ne').const_mul (-lam)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [weightedSoftmin_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp

private lemma hasFDerivAt_norm_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 1 < r) (u : E) :
    HasFDerivAt (fun z : E ↦ ‖z‖ ^ r) ((r * ‖u‖ ^ (r - 2)) • innerSL ℝ u) u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp only [norm_zero, map_zero, smul_zero]
    rw [hasFDerivAt_iff_tendsto]
    have hr0 : r ≠ 0 := by linarith
    have hr1 : 0 < r - 1 := by linarith
    have hrew : ∀ x : E,
        ‖x - 0‖⁻¹ * ‖‖x‖ ^ r - ‖(0 : E)‖ ^ r - (0 : E →L[ℝ] ℝ) (x - 0)‖ = ‖x‖ ^ (r - 1) := by
      intro x
      rcases eq_or_ne x 0 with rfl | hx
      · simp [hr1.ne']
      · rw [sub_zero, zero_apply, sub_zero, norm_zero, Real.zero_rpow hr0, sub_zero,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) r),
          inv_mul_eq_div, ← Real.rpow_sub_one (norm_pos_iff.mpr hx).ne']
    simp_rw [hrew]
    have hcont : ContinuousAt (fun x : E ↦ ‖x‖ ^ (r - 1)) 0 :=
      continuous_norm.continuousAt.rpow_const (Or.inr hr1.le)
    simpa [norm_zero, Real.zero_rpow hr1.ne'] using hcont.tendsto
  · have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)
    have hrpow := (Real.hasDerivAt_rpow_const (p := r / 2) (Or.inl hsq_pos.ne')).comp_hasFDerivAt u
      (hasStrictFDerivAt_norm_sq u).hasFDerivAt
    have heq : (fun z : E ↦ ‖z‖ ^ r) = fun z : E ↦ (‖z‖ ^ 2) ^ (r / 2) := by
      ext z; rw [← Real.rpow_two ‖z‖, ← Real.rpow_mul (norm_nonneg z)]; ring_nf
    rw [heq]
    refine hrpow.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, add_apply, two_smul,
      innerSL_apply_apply, smul_eq_mul]
    have hpow : (‖u‖ ^ 2) ^ (r / 2 - 1) = ‖u‖ ^ (r - 2) := by
      rw [← Real.rpow_two ‖u‖, ← Real.rpow_mul (norm_nonneg u)]
      congr 1; ring
    rw [hpow]; ring

/-- Pointwise Fréchet derivative of `locationPointwiseCost` at exponent `r = 2`. -/
theorem hasFDerivAt_locationPointwiseCost_two {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : Fin m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hp_nonneg : ∀ j, 0 ≤ p j) (hp_pos : ∃ j, 0 < p j)
    (ξ : E) (y : Fin m → E) :
    HasFDerivAt (locationPointwiseCost p lam 2 ξ) (locationPointwiseGradTwo p lam ξ y) y := by
  let g : (Fin m → E) → (Fin m → ℝ) := fun z j ↦ ‖ξ - z j‖ ^ (2 : ℝ)
  have hg_j : ∀ j : Fin m,
      HasFDerivAt (fun z : Fin m → E ↦ g z j)
        ((2 : ℝ) • (innerSL ℝ (y j - ξ)).comp (ContinuousLinearMap.proj j)) y := by
    intro j
    have hsub : HasFDerivAt (fun z : Fin m → E ↦ ξ - z j)
        (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ E) j)) y :=
      (hasFDerivAt_apply j y).const_sub ξ
    have hpow : (fun z : Fin m → E ↦ g z j) = fun z ↦ ‖ξ - z j‖ ^ (2 : ℕ) := by
      ext z; exact Real.rpow_two _
    rw [hpow]
    refine hsub.norm_sq.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    rw [inner_neg_right, ← inner_neg_left, neg_sub]
  have hg : HasFDerivAt g
      (ContinuousLinearMap.pi fun j ↦
        (2 : ℝ) • (innerSL ℝ (y j - ξ)).comp (ContinuousLinearMap.proj j)) y :=
    hasFDerivAt_pi.mpr hg_j
  have hS : 0 < ∑ k, p k * Real.exp (-g y k / lam) :=
    sum_mul_exp_pos hp_nonneg hp_pos lam (g y)
  refine ((hasFDerivAt_weightedSmoothMin hlam.ne' hS).comp y hg).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [locationPointwiseGradTwo_apply, ContinuousLinearMap.comp_apply, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.pi_apply, innerSL_apply_apply, smul_eq_mul, Real.rpow_two, g]

/-- Pointwise Fréchet derivative of `locationPointwiseCost` at general exponent `r > 1`. -/
theorem hasFDerivAt_locationPointwiseCost_rpow {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : Fin m → ℝ} {lam r : ℝ}
    (hlam : 0 < lam) (hr : 1 < r) (hp_nonneg : ∀ j, 0 ≤ p j) (hp_pos : ∃ j, 0 < p j)
    (ξ : E) (y : Fin m → E) :
    HasFDerivAt (locationPointwiseCost p lam r ξ) (locationPointwiseGradRpow p lam r ξ y) y := by
  let g : (Fin m → E) → (Fin m → ℝ) := fun z j ↦ ‖ξ - z j‖ ^ r
  have hg_j : ∀ j : Fin m,
      HasFDerivAt (fun z : Fin m → E ↦ g z j)
        ((r * ‖y j - ξ‖ ^ (r - 2)) •
          (innerSL ℝ (y j - ξ)).comp (ContinuousLinearMap.proj j)) y := by
    intro j
    have hsub : HasFDerivAt (fun z : Fin m → E ↦ ξ - z j)
        (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ E) j)) y :=
      (hasFDerivAt_apply j y).const_sub ξ
    refine ((hasFDerivAt_norm_rpow hr (ξ - y j)).comp y hsub).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      neg_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul]
    rw [norm_sub_rev ξ (y j), inner_neg_right, ← inner_neg_left, neg_sub]
  have hg : HasFDerivAt g
      (ContinuousLinearMap.pi fun j ↦
        (r * ‖y j - ξ‖ ^ (r - 2)) •
          (innerSL ℝ (y j - ξ)).comp (ContinuousLinearMap.proj j)) y :=
    hasFDerivAt_pi.mpr hg_j
  have hS : 0 < ∑ k, p k * Real.exp (-g y k / lam) :=
    sum_mul_exp_pos hp_nonneg hp_pos lam (g y)
  refine ((hasFDerivAt_weightedSmoothMin hlam.ne' hS).comp y hg).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [locationPointwiseGradRpow_apply, ContinuousLinearMap.comp_apply, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.pi_apply, innerSL_apply_apply, smul_eq_mul, g]

private lemma continuous_locationPointwiseCost_two {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] {p : Fin m → ℝ} {lam : ℝ}
    (hp_nonneg : ∀ j, 0 ≤ p j) (hp_pos : ∃ j, 0 < p j) (y : Fin m → E) :
    Continuous (fun ξ : E ↦ locationPointwiseCost p lam 2 ξ y) := by
  simp only [locationPointwiseCost, weightedSmoothMin_def]
  refine continuous_const.mul (Continuous.log ?_ fun ξ ↦
    (sum_mul_exp_pos hp_nonneg hp_pos lam _).ne')
  refine continuous_finsetSum _ fun k _ ↦ continuous_const.mul ?_
  exact Real.continuous_exp.comp
    ((((continuous_id.sub (continuous_const (y := y k))).norm.rpow_const
      (fun _ ↦ Or.inr (by norm_num))).neg).div_const lam)

private lemma continuous_locationPointwiseGradTwo {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : Fin m → ℝ} {lam : ℝ} (hp_nonneg : ∀ j, 0 ≤ p j) (hp_pos : ∃ j, 0 < p j)
    (y : Fin m → E) :
    Continuous (fun ξ : E ↦ locationPointwiseGradTwo p lam ξ y) := by
  simp only [locationPointwiseGradTwo]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  have hsc : Continuous (fun ξ : E ↦
      2 * (p j * weightedSoftmin p lam (fun k ↦ ‖ξ - y k‖ ^ 2) j)) := by
    refine continuous_const.mul (continuous_const.mul ?_)
    simp only [weightedSoftmin_def]
    refine Continuous.div (by fun_prop) ?_ (fun ξ ↦ (sum_mul_exp_pos hp_nonneg hp_pos lam _).ne')
    exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (by fun_prop)
  have hlin : Continuous (fun ξ : E ↦
      (innerSL ℝ (y j - ξ)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ E) j)) := by
    have h1 : Continuous (fun ξ : E ↦ innerSL ℝ (y j - ξ)) :=
      (innerSL ℝ).continuous.comp (continuous_const.sub continuous_id)
    have h2 : Continuous (fun L : E →L[ℝ] ℝ ↦
        L.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ E) j)) :=
      ((ContinuousLinearMap.compL ℝ (Fin m → E) E ℝ).flip
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ E) j)).continuous
    exact h2.comp h1
  exact hsc.smul hlin

/-- Integrability of `locationPointwiseCost p lam 2 · y` under finite second moment of `P`. -/
theorem integrable_locationPointwiseCost_two {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure E} [IsFiniteMeasure P] {p : Fin m → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hp_nonneg : ∀ j, 0 ≤ p j) (hp_pos : ∃ j, 0 < p j)
    (hP : Integrable (fun ξ ↦ ‖ξ‖ ^ 2) P) (y : Fin m → E) :
    Integrable (fun ξ ↦ locationPointwiseCost p lam 2 ξ y) P := by
  obtain ⟨j₀, hj₀⟩ := hp_pos
  have hp_pos' : ∃ j, 0 < p j := ⟨j₀, hj₀⟩
  have hS_pos : ∀ ξ, 0 < ∑ k, p k * Real.exp (-‖ξ - y k‖ ^ (2 : ℝ) / lam) :=
    fun ξ ↦ sum_mul_exp_pos hp_nonneg hp_pos' lam _
  let C₀ : ℝ := max (|lam * Real.log (∑ k, p k)|) (|lam * Real.log (p j₀)|) + 2 * ‖y j₀‖ ^ 2
  have hbound : ∀ ξ : E, ‖locationPointwiseCost p lam 2 ξ y‖ ≤ C₀ + 2 * ‖ξ‖ ^ 2 := by
    intro ξ
    have hlow : -lam * Real.log (∑ k, p k) ≤ locationPointwiseCost p lam 2 ξ y := by
      have hsum_le : ∑ k, p k * Real.exp (-‖ξ - y k‖ ^ (2 : ℝ) / lam) ≤ ∑ k, p k := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (hp_nonneg k) ?_
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (Real.rpow_nonneg (norm_nonneg _) _)) hlam.le)
      have hlog := Real.log_le_log (hS_pos ξ) hsum_le
      simpa only [locationPointwiseCost, weightedSmoothMin_def] using
        mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr hlam.le)
    have hup :
        locationPointwiseCost p lam 2 ξ y ≤ ‖ξ - y j₀‖ ^ (2 : ℝ) - lam * Real.log (p j₀) := by
      have hle_sum :
          p j₀ * Real.exp (-‖ξ - y j₀‖ ^ (2 : ℝ) / lam) ≤
            ∑ k, p k * Real.exp (-‖ξ - y k‖ ^ (2 : ℝ) / lam) :=
        Finset.single_le_sum (fun k _ ↦ mul_nonneg (hp_nonneg k)
          (Real.exp_nonneg (-‖ξ - y k‖ ^ (2 : ℝ) / lam))) (Finset.mem_univ j₀)
      have hlog := Real.log_le_log (mul_pos hj₀ (Real.exp_pos _)) hle_sum
      rw [Real.log_mul hj₀.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr hlam.le)
      have hcancel :
          -lam * (Real.log (p j₀) + -‖ξ - y j₀‖ ^ (2 : ℝ) / lam) =
            ‖ξ - y j₀‖ ^ (2 : ℝ) - lam * Real.log (p j₀) := by field_simp; ring
      simpa only [locationPointwiseCost, weightedSmoothMin_def, hcancel] using hmul
    have hsq_le : ‖ξ - y j₀‖ ^ (2 : ℝ) ≤ 2 * ‖ξ‖ ^ 2 + 2 * ‖y j₀‖ ^ 2 := by
      rw [Real.rpow_two]
      have htri : ‖ξ - y j₀‖ ≤ ‖ξ‖ + ‖y j₀‖ := norm_sub_le ξ (y j₀)
      have hsq1 : ‖ξ - y j₀‖ ^ 2 ≤ (‖ξ‖ + ‖y j₀‖) ^ 2 :=
        by nlinarith [norm_nonneg (ξ - y j₀), norm_nonneg ξ, norm_nonneg (y j₀)]
      nlinarith [sq_nonneg (‖ξ‖ - ‖y j₀‖)]
    rw [Real.norm_eq_abs, abs_le]
    dsimp only [C₀]
    constructor
    · have ha : -|lam * Real.log (∑ k, p k)| ≤ -lam * Real.log (∑ k, p k) := by
        rw [neg_mul]
        exact neg_le_neg (le_abs_self _)
      linarith [le_max_left (|lam * Real.log (∑ k, p k)|) (|lam * Real.log (p j₀)|),
        sq_nonneg ‖y j₀‖, sq_nonneg ‖ξ‖]
    · have h2 : -lam * Real.log (p j₀) ≤ |lam * Real.log (p j₀)| := by
        rw [neg_mul]
        exact neg_le_abs _
      linarith [le_max_right (|lam * Real.log (∑ k, p k)|) (|lam * Real.log (p j₀)|)]
  exact ((integrable_const C₀).fun_add (hP.const_mul 2)).mono'
    (continuous_locationPointwiseCost_two hp_nonneg hp_pos' y).measurable.aestronglyMeasurable
    (ae_of_all P hbound)

private lemma opNorm_locationPointwiseGradTwo_le {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : Fin m → ℝ} {lam : ℝ}
    (hp_nonneg : ∀ j, 0 ≤ p j) (hp_pos : ∃ j, 0 < p j) (ξ : E) (y y' : Fin m → E)
    (hy' : y' ∈ Metric.ball y 1) :
    ‖locationPointwiseGradTwo p lam ξ y'‖ ≤ 2 * (∑ k, ‖y k‖ + ‖ξ‖ + 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [locationPointwiseGradTwo_apply, Real.norm_eq_abs]
  have hS : 0 < ∑ k, p k * Real.exp (-‖ξ - y' k‖ ^ 2 / lam) :=
    sum_mul_exp_pos hp_nonneg hp_pos lam _
  have hw_nonneg : ∀ j, 0 ≤ p j * weightedSoftmin p lam (fun k ↦ ‖ξ - y' k‖ ^ 2) j :=
    fun j ↦ mul_nonneg (hp_nonneg j) (weightedSoftmin_nonneg hp_nonneg lam _ j)
  have hw_sum : ∑ j, p j * weightedSoftmin p lam (fun k ↦ ‖ξ - y' k‖ ^ 2) j = 1 :=
    sum_mul_weightedSoftmin_eq_one hS
  calc
    |∑ j, p j * weightedSoftmin p lam (fun k ↦ ‖ξ - y' k‖ ^ 2) j * (2 * ⟪y' j - ξ, v j⟫_ℝ)|
      ≤ ∑ j, |p j * weightedSoftmin p lam (fun k ↦ ‖ξ - y' k‖ ^ 2) j * (2 * ⟪y' j - ξ, v j⟫_ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (p j * weightedSoftmin p lam (fun k ↦ ‖ξ - y' k‖ ^ 2) j) *
          (2 * (∑ k, ‖y k‖ + ‖ξ‖ + 1) * ‖v‖) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hw_nonneg j)]
        refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg j)
        rw [abs_mul, abs_of_pos two_pos, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ two_pos.le
        have hlt : ‖y' - y‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy'
        have hdist : ‖y' j - y j‖ ≤ 1 := (norm_le_pi_norm (y' - y) j).trans hlt.le
        have hyk : ‖y j‖ ≤ ∑ k, ‖y k‖ :=
          Finset.single_le_sum (fun k _ ↦ norm_nonneg (y k)) (Finset.mem_univ j)
        have hyj : ‖y' j - ξ‖ ≤ ∑ k, ‖y k‖ + ‖ξ‖ + 1 :=
          calc ‖y' j - ξ‖ = ‖(y' j - y j) + (y j - ξ)‖ := by congr 1; abel
            _ ≤ ‖y' j - y j‖ + ‖y j - ξ‖ := norm_add_le _ _
            _ ≤ 1 + (‖y j‖ + ‖ξ‖) := add_le_add hdist (norm_sub_le _ _)
            _ ≤ ∑ k, ‖y k‖ + ‖ξ‖ + 1 := by linarith
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hyj (norm_le_pi_norm v j) (norm_nonneg _) (by positivity))
    _ = 2 * (∑ k, ‖y k‖ + ‖ξ‖ + 1) * ‖v‖ := by rw [← Finset.sum_mul, hw_sum, one_mul]

private lemma integrable_bound_of_sq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {P : Measure E} [IsFiniteMeasure P]
    (hP : Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2) P) (c : ℝ) :
    Integrable (fun ξ : E ↦ 2 * (c + ‖ξ‖ + 1)) P := by
  have hnorm_int : Integrable (fun ξ : E ↦ ‖ξ‖) P := by
    refine ((integrable_const (1 : ℝ)).fun_add hP).mono' continuous_norm.aestronglyMeasurable ?_
    refine ae_of_all P fun ξ ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg ξ)]
    nlinarith [sq_nonneg (‖ξ‖ - 1)]
  exact (((integrable_const c).fun_add hnorm_int).fun_add (integrable_const (1 : ℝ))).const_mul 2

/-- Differentiability under the integral sign for `locationObj` at exponent `r = 2`. -/
theorem hasFDerivAt_locationObj_two {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure E} [IsProbabilityMeasure P]
    {p : Fin m → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hp_nonneg : ∀ j, 0 ≤ p j) (hp_pos : ∃ j, 0 < p j)
    (hP : Integrable (fun ξ ↦ ‖ξ‖ ^ 2) P) (y : Fin m → E) :
    HasFDerivAt (locationObj P p lam 2) (∫ ξ, locationPointwiseGradTwo p lam ξ y ∂P) y :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds y zero_lt_one)
    (Eventually.of_forall fun y' ↦
      (continuous_locationPointwiseCost_two hp_nonneg hp_pos y').measurable.aestronglyMeasurable)
    (integrable_locationPointwiseCost_two hlam hp_nonneg hp_pos hP y)
    ((continuous_locationPointwiseGradTwo (lam := lam)
      hp_nonneg hp_pos y).stronglyMeasurable.aestronglyMeasurable)
    (ae_of_all P fun ξ y' hy' ↦ opNorm_locationPointwiseGradTwo_le hp_nonneg hp_pos ξ y y' hy')
    (integrable_bound_of_sq hP (∑ k, ‖y k‖))
    (ae_of_all P fun ξ y' _ ↦ hasFDerivAt_locationPointwiseCost_two hlam hp_nonneg hp_pos ξ y')

/-- Directional application formula for the integral Fréchet derivative in
`hasFDerivAt_locationObj_two`. -/
theorem locationObj_fderiv_apply {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure E} [IsProbabilityMeasure P]
    {p : Fin m → ℝ} {lam : ℝ} (hp_nonneg : ∀ j, 0 ≤ p j) (hp_pos : ∃ j, 0 < p j)
    (hP : Integrable (fun ξ ↦ ‖ξ‖ ^ 2) P) (y v : Fin m → E) :
    (∫ ξ, locationPointwiseGradTwo p lam ξ y ∂P) v =
      ∫ ξ, locationPointwiseGradTwo p lam ξ y v ∂P := by
  have hmeas : AEStronglyMeasurable (fun ξ ↦ locationPointwiseGradTwo p lam ξ y) P :=
    (continuous_locationPointwiseGradTwo (lam := lam)
      hp_nonneg hp_pos y).stronglyMeasurable.aestronglyMeasurable
  have hInt : Integrable (fun ξ ↦ locationPointwiseGradTwo p lam ξ y) P :=
    (integrable_bound_of_sq hP (∑ k, ‖y k‖)).mono' hmeas (ae_of_all P fun ξ ↦
      opNorm_locationPointwiseGradTwo_le hp_nonneg hp_pos ξ y y (Metric.mem_ball_self zero_lt_one))
  exact ContinuousLinearMap.integral_apply hInt v

end LocationObjective

/-! ### Algorithm 1: Simplex invariance and Robbins–Monro step sizes -/

section AlgorithmOne

/-- Single weight update step of the stochastic gradient quantizer algorithm:
$p_{k+1} = \frac{k}{k+1} p_k + \frac{1}{k+1} (p_k \bullet w)$. -/
noncomputable def algWeightStep {m : ℕ} (p w : Fin m → ℝ) (k : ℕ) (j : Fin m) : ℝ :=
  (k : ℝ) / ((k : ℝ) + 1) * p j + 1 / ((k : ℝ) + 1) * (p j * w j)

/-- Definitional expansion of `algWeightStep`. -/
lemma algWeightStep_def {m : ℕ} (p w : Fin m → ℝ) (k : ℕ) (j : Fin m) :
    algWeightStep p w k j = (k : ℝ) / ((k : ℝ) + 1) * p j + 1 / ((k : ℝ) + 1) * (p j * w j) :=
  rfl

/-- One-step open probability simplex invariance for `algWeightStep`. -/
theorem algWeightSimplex_step {m : ℕ} {p w : Fin m → ℝ} (k : ℕ)
    (hp_pos : ∀ j, 0 < p j) (hp_sum : ∑ j, p j = 1)
    (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, p j * w j = 1) :
    (∀ j, 0 < algWeightStep p w k j) ∧ ∑ j, algWeightStep p w k j = 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [algWeightStep_def]
    have h1 : 0 ≤ (k : ℝ) / ((k : ℝ) + 1) * p j :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg k) hk_pos.le) (hp_pos j).le
    have h2 : 0 < 1 / ((k : ℝ) + 1) * (p j * w j) :=
      mul_pos (div_pos zero_lt_one hk_pos) (mul_pos (hp_pos j) (hw_pos j))
    linarith
  · simp_rw [algWeightStep_def, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, hw_sum, mul_one]
    rw [← add_div, div_self hk_pos.ne']

/-- Iterated weight sequence generated by `algWeightStep` with `weightedSoftmin` multipliers. -/
noncomputable def algWeightSeq {m : ℕ} (p₀ : Fin m → ℝ) (lam : ℕ → ℝ) (x : ℕ → Fin m → ℝ) :
    ℕ → Fin m → ℝ
  | 0 => p₀
  | k + 1 => algWeightStep (algWeightSeq p₀ lam x k)
      (weightedSoftmin (algWeightSeq p₀ lam x k) (lam k) (x k)) k

/-- All iterates `algWeightSeq p₀ lam x k` remain in the strict open probability simplex. -/
theorem algWeightSeq_simplex {m : ℕ} {p₀ : Fin m → ℝ} (lam : ℕ → ℝ) (x : ℕ → Fin m → ℝ)
    (hp_pos : ∀ j, 0 < p₀ j) (hp_sum : ∑ j, p₀ j = 1) (k : ℕ) :
    (∀ j, 0 < algWeightSeq p₀ lam x k j) ∧ ∑ j, algWeightSeq p₀ lam x k j = 1 := by
  induction k with
  | zero => exact ⟨hp_pos, hp_sum⟩
  | succ k ih =>
    have hS : 0 < ∑ j, algWeightSeq p₀ lam x k j * Real.exp (-x k j / lam k) := by
      refine sum_mul_exp_pos (fun j ↦ (ih.1 j).le) ?_ (lam k) (x k)
      by_contra hnone
      push Not at hnone
      have h0 : ∑ j : Fin m, algWeightSeq p₀ lam x k j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ le_antisymm (hnone j) (ih.1 j).le
      linarith [ih.2]
    exact algWeightSimplex_step k ih.1 ih.2
      (fun j ↦ weightedSoftmin_pos hS j) (sum_mul_weightedSoftmin_eq_one hS)

/-- Specialization of `algWeightSeq_simplex` to location iterates `y : ℕ → Fin m → E` and samples
`ξ : ℕ → E` with cost `‖ξ k - y k j‖ ^ r`. -/
theorem algWeightSeq_location_simplex {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] {p₀ : Fin m → ℝ} (lam : ℕ → ℝ) (r : ℝ)
    (ξ : ℕ → E) (y : ℕ → Fin m → E) (hp_pos : ∀ j, 0 < p₀ j)
    (hp_sum : ∑ j, p₀ j = 1) (k : ℕ) :
    (∀ j, 0 < algWeightSeq p₀ lam (fun n j ↦ ‖ξ n - y n j‖ ^ r) k j) ∧
      ∑ j, algWeightSeq p₀ lam (fun n j ↦ ‖ξ n - y n j‖ ^ r) k j = 1 :=
  algWeightSeq_simplex lam (fun n j ↦ ‖ξ n - y n j‖ ^ r) hp_pos hp_sum k

/-- Concrete Robbins–Monro learning-rate sequence $\alpha_k = \sigma / (30 + k)^{2/3}$. -/
noncomputable def robbinsMonroStep (σ : ℝ) (k : ℕ) : ℝ :=
  σ / (30 + (k : ℝ)) ^ ((2 : ℝ) / 3)

/-- For `σ > 0`, the learning-rate sequence `robbinsMonroStep σ` satisfies the Robbins–Monro
conditions: `¬ Summable (robbinsMonroStep σ)` and `Summable (fun k ↦ robbinsMonroStep σ k ^ 2)`. -/
theorem robbinsMonroStep_not_summable_and_summable_sq {σ : ℝ} (hσ : 0 < σ) :
    ¬ Summable (robbinsMonroStep σ) ∧ Summable (fun k ↦ robbinsMonroStep σ k ^ 2) := by
  have habs : ∀ k : ℕ, |(k : ℝ) + 30| = 30 + (k : ℝ) := fun k ↦ by
    rw [abs_of_nonneg (by positivity), add_comm]
  have h1 : robbinsMonroStep σ = fun k : ℕ ↦ σ * (1 / |(k : ℝ) + 30| ^ ((2 : ℝ) / 3)) := by
    ext k; rw [robbinsMonroStep, habs k, mul_one_div]
  have h2 : (fun k : ℕ ↦ robbinsMonroStep σ k ^ 2) =
      fun k : ℕ ↦ σ ^ 2 * (1 / |(k : ℝ) + 30| ^ ((4 : ℝ) / 3)) := by
    ext k
    rw [robbinsMonroStep, div_pow, ← Real.rpow_natCast ((30 + (k : ℝ)) ^ ((2 : ℝ) / 3)) 2,
      ← Real.rpow_mul (by positivity), habs k, mul_one_div]
    norm_num
  constructor
  · rw [h1, summable_mul_left_iff hσ.ne', Real.summable_one_div_nat_add_rpow]; norm_num
  · rw [h2, summable_mul_left_iff (pow_ne_zero 2 hσ.ne'), Real.summable_one_div_nat_add_rpow]
    norm_num

end AlgorithmOne

/-! ### Example 4.1: Weighted `ℓᵖ` norm derivative and exponent counterexample -/

section WeightedLpExample

/-- Weighted $\ell^p$ norm $\|z\|_p = (\sum_{\ell=1}^d w_\ell |z_\ell|^p)^{1/p}$. -/
noncomputable def weightedLpNorm {d : ℕ} (w : Fin d → ℝ) (p : ℝ) (z : Fin d → ℝ) : ℝ :=
  (∑ l, w l * |z l| ^ p) ^ p⁻¹

/-- Definitional expansion of `weightedLpNorm`. -/
lemma weightedLpNorm_def {d : ℕ} (w : Fin d → ℝ) (p : ℝ) (z : Fin d → ℝ) :
    weightedLpNorm w p z = (∑ l, w l * |z l| ^ p) ^ p⁻¹ :=
  rfl

private lemma hasDerivAt_abs_rpow {p x : ℝ} (h : 1 < p ∨ x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ p) (p * |x| ^ (p - 1) * Real.sign x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun y : ℝ ↦ |y| ^ p) =ᶠ[𝓝 x] fun y ↦ (-y) ^ p := by
      filter_upwards [Iio_mem_nhds hx] with y hy; rw [abs_of_neg hy]
    have hd : HasDerivAt (fun y : ℝ ↦ (-y) ^ p) (p * (-x) ^ (p - 1) * (-1)) x := by
      have hcomp := (Real.hasDerivAt_rpow_const (p := p)
        (Or.inl (neg_pos.mpr hx).ne')).comp x (hasDerivAt_id x).neg
      simpa only [Function.comp_def, mul_assoc] using hcomp
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hx, Real.sign_of_neg hx]
  · have hp : 1 < p := h.resolve_right (not_not.mpr rfl)
    have hp0 : p ≠ 0 := by linarith
    have hp1 : 0 < p - 1 := by linarith
    simp only [abs_zero, Real.sign_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto]
    have hrew : ∀ y : ℝ, ‖y - 0‖⁻¹ * ‖|y| ^ p - |0| ^ p - (y - 0) • 0‖ = |y| ^ (p - 1) := by
      intro y
      rcases eq_or_ne y 0 with rfl | hy
      · simp [hp1.ne']
      · rw [sub_zero, smul_zero, sub_zero, abs_zero, Real.zero_rpow hp0, sub_zero,
          Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg y) p),
          inv_mul_eq_div, ← Real.rpow_sub_one (abs_pos.mpr hy).ne']
    simp_rw [hrew]
    have hcont : ContinuousAt (fun y : ℝ ↦ |y| ^ (p - 1)) 0 :=
      continuous_abs.continuousAt.rpow_const (Or.inr hp1.le)
    simpa [hp1.ne'] using hcont.tendsto
  · have hev : (fun y : ℝ ↦ |y| ^ p) =ᶠ[𝓝 x] fun y ↦ y ^ p := by
      filter_upwards [Ioi_mem_nhds hx] with y hy; rw [abs_of_pos hy]
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hx, Real.sign_of_pos hx, mul_one]

/-- Coordinate derivative of `weightedLpNorm w p z ^ r`: the exponent on `weightedLpNorm w p z`
is `r - p` (not `(r - p) / p`). -/
theorem hasDerivAt_weightedLpNorm_rpow_update {d : ℕ} {w : Fin d → ℝ} {p r : ℝ}
    {z : Fin d → ℝ} {j : Fin d} (hp : 0 < p) (hw : ∀ l, 0 < w l)
    (hzj : 1 < p ∨ z j ≠ 0) (hS : ∑ l, w l * |z l| ^ p ≠ 0) :
    HasDerivAt (fun t ↦ weightedLpNorm w p (Function.update z j (z j + t)) ^ r)
      (r * w j * weightedLpNorm w p z ^ (r - p) * |z j| ^ (p - 1) * Real.sign (z j)) 0 := by
  let S : ℝ → ℝ := fun t ↦ ∑ l, w l * |(Function.update z j (z j + t)) l| ^ p
  have hS_eq : S = fun t ↦ w j * |z j + t| ^ p + ∑ l ∈ Finset.univ.erase j, w l * |z l| ^ p := by
    ext t
    dsimp only [S]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun l hl ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hl).1])
  have hS_nonneg : ∀ t, 0 ≤ S t :=
    fun t ↦ Finset.sum_nonneg fun l _ ↦ mul_nonneg (hw l).le (Real.rpow_nonneg (abs_nonneg _) _)
  have hS0 : S 0 = ∑ l, w l * |z l| ^ p := by simp [S]
  have hS_pos : 0 < S 0 := lt_of_le_of_ne (hS_nonneg 0) (by simpa [hS0] using hS.symm)
  have hpow_eq :
      (fun t ↦ weightedLpNorm w p (Function.update z j (z j + t)) ^ r) = fun t ↦ S t ^ (r / p) := by
    ext t; rw [weightedLpNorm_def, ← Real.rpow_mul (hS_nonneg t), inv_mul_eq_div]
  have hterm : HasDerivAt (fun t ↦ |z j + t| ^ p) (p * |z j| ^ (p - 1) * Real.sign (z j)) 0 := by
    have hshift : HasDerivAt (fun t : ℝ ↦ z j + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (z j)
    have hbase : HasDerivAt (fun y : ℝ ↦ |y| ^ p)
        (p * |z j| ^ (p - 1) * Real.sign (z j)) (z j + 0) := by
      simpa only [add_zero] using hasDerivAt_abs_rpow hzj
    simpa only [Function.comp_def, mul_one] using hbase.comp (0 : ℝ) hshift
  have hSd : HasDerivAt S (w j * (p * |z j| ^ (p - 1) * Real.sign (z j))) 0 := by
    rw [hS_eq]
    simpa only [add_zero] using (hterm.const_mul (w j)).fun_add (hasDerivAt_const (0 : ℝ) _)
  have hrpow := (Real.hasDerivAt_rpow_const (p := r / p) (Or.inl hS_pos.ne')).comp (0 : ℝ) hSd
  rw [hpow_eq]
  refine hrpow.congr_deriv ?_
  have hnorm_pow : weightedLpNorm w p z ^ (r - p) = S 0 ^ (r / p - 1) := by
    rw [weightedLpNorm_def, ← hS0, ← Real.rpow_mul (hS_nonneg 0)]
    congr 1; field_simp
  rw [hnorm_pow]
  field_simp

/-- Coordinate derivative of `y ↦ ‖y - ξ‖_p^r` with respect to `y j`. -/
theorem hasDerivAt_weightedLpNorm_sub_rpow_update {d : ℕ} {w : Fin d → ℝ} {p r : ℝ}
    {y ξ : Fin d → ℝ} {j : Fin d} (hp : 0 < p) (hw : ∀ l, 0 < w l)
    (hyξj : 1 < p ∨ y j - ξ j ≠ 0) (hS : ∑ l, w l * |y l - ξ l| ^ p ≠ 0) :
    HasDerivAt (fun t ↦ weightedLpNorm w p (fun l ↦ Function.update y j (y j + t) l - ξ l) ^ r)
      (r * w j * weightedLpNorm w p (fun l ↦ y l - ξ l) ^ (r - p) * |y j - ξ j| ^ (p - 1) *
        Real.sign (y j - ξ j)) 0 := by
  have hupd :
      (fun t ↦ fun l ↦ Function.update y j (y j + t) l - ξ l) =
        fun t ↦ Function.update (fun l ↦ y l - ξ l) j ((y j - ξ j) + t) := by
    ext t l
    rcases eq_or_ne l j with rfl | hlj
    · simp only [Function.update_self]; ring
    · simp [Function.update_of_ne hlj]
  change HasDerivAt
    (fun t ↦ weightedLpNorm w p ((fun t l ↦ Function.update y j (y j + t) l - ξ l) t) ^ r) _ 0
  rw [hupd]
  exact hasDerivAt_weightedLpNorm_rpow_update hp hw hyξj hS

/-- Counterexample refuting the `(r - p) / p` norm exponent in the weighted $\ell^p$ derivative:
for `d = 1`, `w = 1`, `p = 2`, `r = 4`, `z = 2`, the true partial derivative is `32`, while the
`(r - p) / p` formula evaluates to `16 ≠ 32`. -/
theorem example41_exponent_counterexample :
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let p : ℝ := 2
    let r : ℝ := 4
    let z : Fin 1 → ℝ := fun _ ↦ 2
    HasDerivAt (fun t ↦ weightedLpNorm w p (Function.update z 0 (z 0 + t)) ^ r) 32 0 ∧
    r * w 0 * weightedLpNorm w p z ^ (r - p) * |z 0| ^ (p - 1) * Real.sign (z 0) = 32 ∧
    r * w 0 * weightedLpNorm w p z ^ ((r - p) / p) * |z 0| ^ (p - 1) * Real.sign (z 0) = 16 ∧
    (16 : ℝ) ≠ 32 ∧
    ¬ HasDerivAt (fun t ↦ weightedLpNorm w p (Function.update z 0 (z 0 + t)) ^ r)
      (r * w 0 * weightedLpNorm w p z ^ ((r - p) / p) * |z 0| ^ (p - 1) * Real.sign (z 0)) 0 := by
  intro w p r z
  have hS : ∑ l : Fin 1, w l * |z l| ^ p ≠ 0 := by simp [w, z, p]
  have hnorm : weightedLpNorm w p z = 2 := by
    rw [weightedLpNorm_def]
    simp only [Fin.sum_univ_one, w, z, p, one_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  have hd := hasDerivAt_weightedLpNorm_rpow_update (j := 0) (r := r) (by norm_num : (0 : ℝ) < p)
    (fun _ ↦ by norm_num) (Or.inl (by norm_num : (1 : ℝ) < p)) hS
  have htrue :
      r * w 0 * weightedLpNorm w p z ^ (r - p) * |z 0| ^ (p - 1) * Real.sign (z 0) = 32 := by
    rw [hnorm]
    simp only [w, z, p, r, Real.sign_of_pos (two_pos : (0 : ℝ) < 2),
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    norm_num
  have hwrong :
      r * w 0 * weightedLpNorm w p z ^ ((r - p) / p) * |z 0| ^ (p - 1) * Real.sign (z 0) = 16 := by
    rw [hnorm]
    simp only [w, z, p, r, Real.sign_of_pos (two_pos : (0 : ℝ) < 2),
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    norm_num
  rw [htrue] at hd
  refine ⟨hd, htrue, hwrong, by norm_num, fun hd' ↦ ?_⟩
  rw [hwrong] at hd'
  exact (by norm_num : (16 : ℝ) ≠ 32) (hd'.unique hd)

end WeightedLpExample

/-! ### Appendix: Cumulant expansion, softmin gradient, concavity, and Hessian -/

section Appendix

/-- Empirical probability measure $\frac{1}{n} \sum_{i=1}^n \delta_{x_i}$ on `ℝ`. -/
noncomputable def empiricalFinMeasure {n : ℕ} (x : Fin n → ℝ) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (x i)

/-- `empiricalFinMeasure x` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_empiricalFinMeasure {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    IsProbabilityMeasure (empiricalFinMeasure x) := by
  refine ⟨?_⟩
  rw [empiricalFinMeasure, smul_apply]
  have hsum : (∑ i : Fin n, Measure.dirac (x i)) Set.univ = (n : ℝ≥0∞) := by
    simp only [FunLike.coe_sum, Finset.sum_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)

/-- Every real-valued function is integrable with respect to `empiricalFinMeasure x`. -/
theorem integrable_empiricalFinMeasure {n : ℕ} [NeZero n] (x : Fin n → ℝ) (f : ℝ → ℝ) :
    Integrable f (empiricalFinMeasure x) := by
  rw [empiricalFinMeasure]
  refine (integrable_finsetSum_measure.mpr fun i _ ↦ ?_).smul_measure
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n)))
  exact integrable_dirac (by simp)

/-- Integration against `empiricalFinMeasure x` equals the uniform average over `Fin n`. -/
theorem integral_empiricalFinMeasure {n : ℕ} (x : Fin n → ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(empiricalFinMeasure x) = (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) := by
  rw [empiricalFinMeasure, integral_smul_measure,
    integral_finsetSum_measure fun i _ ↦ integrable_dirac (by simp)]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

/-- Every real `t` has an exponential moment under `empiricalFinMeasure x`, so `0` lies in the
interior of `integrableExpSet id (empiricalFinMeasure x)`. -/
theorem zero_mem_interior_integrableExpSet_empiricalFinMeasure {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) :
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet id (empiricalFinMeasure x)) := by
  have huniv : ProbabilityTheory.integrableExpSet id (empiricalFinMeasure x) = Set.univ := by
    ext t
    simp only [ProbabilityTheory.integrableExpSet, id_eq, Set.mem_univ, iff_true, Set.mem_ofPred_eq]
    exact integrable_empiricalFinMeasure x (fun y ↦ Real.exp (t * y))
  rw [huniv, interior_univ]
  exact Set.mem_univ 0

/-- Moment-generating function of `id` under `empiricalFinMeasure x`. -/
theorem mgf_id_empiricalFinMeasure {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    ProbabilityTheory.mgf id (empiricalFinMeasure x) t =
      (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (t * x i) := by
  rw [ProbabilityTheory.mgf]
  exact integral_empiricalFinMeasure x _

/-- Cumulant-generating function of `id` under `empiricalFinMeasure x`. -/
theorem cgf_id_empiricalFinMeasure {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    ProbabilityTheory.cgf id (empiricalFinMeasure x) t =
      Real.log ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (t * x i)) := by
  rw [ProbabilityTheory.cgf, mgf_id_empiricalFinMeasure]

/-- First cumulant of `empiricalFinMeasure x`: the sample mean $\frac{1}{n} \sum_{i=1}^n x_i$. -/
theorem cumulant_one_empiricalFinMeasure {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    have : IsProbabilityMeasure (empiricalFinMeasure x) :=
      isProbabilityMeasure_empiricalFinMeasure x
    ProbabilityTheory.cumulant id 1 (empiricalFinMeasure x) = (n : ℝ)⁻¹ * ∑ i : Fin n, x i := by
  have : IsProbabilityMeasure (empiricalFinMeasure x) :=
    isProbabilityMeasure_empiricalFinMeasure x
  rw [ProbabilityTheory.cumulant_one_eq_integral
    (zero_mem_interior_integrableExpSet_empiricalFinMeasure x)]
  exact integral_empiricalFinMeasure x _

/-- Second cumulant of `empiricalFinMeasure x`: the sample variance
$\frac{1}{n} \sum_{i=1}^n (x_i - \overline{x}_n)^2$. -/
theorem cumulant_two_empiricalFinMeasure {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    have : IsProbabilityMeasure (empiricalFinMeasure x) :=
      isProbabilityMeasure_empiricalFinMeasure x
    ProbabilityTheory.cumulant id 2 (empiricalFinMeasure x) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - (n : ℝ)⁻¹ * ∑ j : Fin n, x j) ^ 2 := by
  have : IsProbabilityMeasure (empiricalFinMeasure x) :=
    isProbabilityMeasure_empiricalFinMeasure x
  rw [ProbabilityTheory.cumulant_two_eq_centralMoment
    (zero_mem_interior_integrableExpSet_empiricalFinMeasure x), ProbabilityTheory.centralMoment]
  simp only [id_eq, Pi.pow_apply, Pi.sub_apply]
  rw [integral_empiricalFinMeasure x (fun y : ℝ ↦ y)]
  exact integral_empiricalFinMeasure x (fun y : ℝ ↦ (y - (n : ℝ)⁻¹ * ∑ j : Fin n, x j) ^ 2)

/-- Third cumulant of `empiricalFinMeasure x`: the third sample central moment
$\frac{1}{n} \sum_{i=1}^n (x_i - \overline{x}_n)^3$. -/
theorem cumulant_three_empiricalFinMeasure {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    have : IsProbabilityMeasure (empiricalFinMeasure x) :=
      isProbabilityMeasure_empiricalFinMeasure x
    ProbabilityTheory.cumulant id 3 (empiricalFinMeasure x) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - (n : ℝ)⁻¹ * ∑ j : Fin n, x j) ^ 3 := by
  have : IsProbabilityMeasure (empiricalFinMeasure x) :=
    isProbabilityMeasure_empiricalFinMeasure x
  rw [ProbabilityTheory.cumulant_three_eq_centralMoment
    (zero_mem_interior_integrableExpSet_empiricalFinMeasure x), ProbabilityTheory.centralMoment]
  simp only [id_eq, Pi.pow_apply, Pi.sub_apply]
  rw [integral_empiricalFinMeasure x (fun y : ℝ ↦ y)]
  exact integral_empiricalFinMeasure x (fun y : ℝ ↦ (y - (n : ℝ)⁻¹ * ∑ j : Fin n, x j) ^ 3)

/-- Asymptotic cumulant expansion of the uniform-weight smooth minimum as $\lambda \to +\infty$:
$\mathrm{min}_\lambda(x) = \kappa_1 - \frac{\kappa_2}{2\lambda} + \frac{\kappa_3}{6\lambda^2} +
\mathcal{O}(\lambda^{-3})$. -/
theorem weightedSmoothMin_uniform_cumulant_expansion {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    let μ := empiricalFinMeasure x
    let κ₁ := ProbabilityTheory.cumulant id 1 μ
    let κ₂ := ProbabilityTheory.cumulant id 2 μ
    let κ₃ := ProbabilityTheory.cumulant id 3 μ
    (fun lam : ℝ ↦
      weightedSmoothMin (fun _ : Fin n ↦ (n : ℝ)⁻¹) lam x -
        (κ₁ - κ₂ / (2 * lam) + κ₃ / (6 * lam ^ 2))) =O[atTop]
      (fun lam : ℝ ↦ lam ^ (-3 : ℝ)) := by
  intro μ κ₁ κ₂ κ₃
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_empiricalFinMeasure x
  have h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet id μ) :=
    zero_mem_interior_integrableExpSet_empiricalFinMeasure x
  let K : ℝ → ℝ := ProbabilityTheory.cgf id μ
  have hK_smooth : ContDiffAt ℝ (4 : ℕ) K 0 := ProbabilityTheory.contDiffAt_cgf_of_mem_interior h0
  obtain ⟨u, hu_nhds, hu_cd⟩ := hK_smooth.contDiffOn (m := 4) le_rfl (by decide)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  let B : Set ℝ := Metric.ball (0 : ℝ) δ
  have hB_open : IsOpen B := Metric.isOpen_ball
  have h0B : (0 : ℝ) ∈ B := Metric.mem_ball_self hδ_pos
  have htay :
      (fun t : ℝ ↦ K t - taylorWithinEval K 4 B 0 t) =o[𝓝[B] 0] (fun t : ℝ ↦ (t - 0) ^ 4) :=
    taylor_isLittleO (convex_ball 0 δ) h0B (hu_cd.mono hδ_sub)
  rw [nhdsWithin_eq_nhds.mpr (hB_open.mem_nhds h0B)] at htay
  have hid_within : ∀ k : ℕ, k ≤ 4 → iteratedDerivWithin k K B 0 = iteratedDeriv k K 0 :=
    fun k hk ↦ iteratedDerivWithin_eq_iteratedDeriv (hB_open.uniqueDiffOn)
      (hK_smooth.of_le (mod_cast hk)) h0B
  have hK0 : K 0 = 0 := ProbabilityTheory.cgf_zero
  have htay_eval : ∀ t : ℝ,
      taylorWithinEval K 4 B 0 t =
        κ₁ * t + κ₂ / 2 * t ^ 2 + κ₃ / 6 * t ^ 3 +
          ((24 : ℝ)⁻¹ * iteratedDeriv 4 K 0) * t ^ 4 := by
    intro t
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sub_zero, smul_eq_mul,
      hid_within 0 (by decide), hid_within 1 (by decide), hid_within 2 (by decide),
      hid_within 3 (by decide), hid_within 4 (by decide), iteratedDeriv_zero, hK0]
    norm_num [Nat.factorial]
    have hK1 : deriv K 0 = κ₁ := by rw [← iteratedDeriv_one]; rfl
    have hK2 : iteratedDeriv 2 K 0 = κ₂ := rfl
    have hK3 : iteratedDeriv 3 K 0 = κ₃ := rfl
    rw [hK1, hK2, hK3]
    ring
  have hrem4 :
      (fun t : ℝ ↦ K t - (κ₁ * t + κ₂ / 2 * t ^ 2 + κ₃ / 6 * t ^ 3)) =O[𝓝 0]
        (fun t : ℝ ↦ t ^ 4) := by
    have h1 :
        (fun t : ℝ ↦ K t - taylorWithinEval K 4 B 0 t) =O[𝓝 0] (fun t : ℝ ↦ t ^ 4) := by
      simpa only [sub_zero] using htay.isBigO
    have h2 :
        (fun t : ℝ ↦ ((24 : ℝ)⁻¹ * iteratedDeriv 4 K 0) * t ^ 4) =O[𝓝 0] (fun t : ℝ ↦ t ^ 4) :=
      (Asymptotics.isBigO_refl _ _).const_mul_left _
    refine (h1.add h2).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [htay_eval t]
    ring
  have hinv_t : Tendsto (fun lam : ℝ ↦ -lam⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have hlam_id : (fun lam : ℝ ↦ -lam) =O[atTop] (fun lam : ℝ ↦ lam) := by
    simpa only [neg_one_mul] using
      (Asymptotics.isBigO_refl (fun lam : ℝ ↦ lam) atTop).const_mul_left (-1)
  have hmul := hlam_id.mul (hrem4.comp_tendsto hinv_t)
  have hcongr_lhs :
      (fun lam : ℝ ↦
        weightedSmoothMin (fun _ : Fin n ↦ (n : ℝ)⁻¹) lam x -
          (κ₁ - κ₂ / (2 * lam) + κ₃ / (6 * lam ^ 2))) =ᶠ[atTop]
        (fun lam : ℝ ↦ (-lam) *
          (K (-lam⁻¹) - (κ₁ * (-lam⁻¹) + κ₂ / 2 * (-lam⁻¹) ^ 2 + κ₃ / 6 * (-lam⁻¹) ^ 3))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hsmin : weightedSmoothMin (fun _ : Fin n ↦ (n : ℝ)⁻¹) lam x = -lam * K (-lam⁻¹) := by
      rw [weightedSmoothMin_def]
      dsimp only [K]
      rw [cgf_id_empiricalFinMeasure]
      congr 2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2; ring
    rw [hsmin]; field_simp; ring
  have hcongr_rhs :
      (fun lam : ℝ ↦ lam * (-lam⁻¹) ^ 4) =ᶠ[atTop] (fun lam : ℝ ↦ lam ^ (-3 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [show (-3 : ℝ) = (-3 : ℤ) from by norm_num, Real.rpow_intCast, zpow_neg,
      show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
    field_simp
  exact hmul.congr' hcongr_lhs.symm hcongr_rhs

/-- Explicit sample-moment form of the uniform-weight smooth minimum cumulant expansion. -/
theorem weightedSmoothMin_uniform_sample_expansion {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    let xbar : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, x i
    let s2 : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - xbar) ^ 2
    let k3 : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - xbar) ^ 3
    (fun lam : ℝ ↦
      weightedSmoothMin (fun _ : Fin n ↦ (n : ℝ)⁻¹) lam x -
        (xbar - s2 / (2 * lam) + k3 / (6 * lam ^ 2))) =O[atTop]
      (fun lam : ℝ ↦ lam ^ (-3 : ℝ)) := by
  have h := weightedSmoothMin_uniform_cumulant_expansion x
  simpa only [cumulant_one_empiricalFinMeasure x, cumulant_two_empiricalFinMeasure x,
    cumulant_three_empiricalFinMeasure x] using h

/-- Unweighted discrete smooth minimum $-\lambda \log \sum_{j=1}^m e^{-x_j / \lambda}$. -/
noncomputable def unweightedSoftmin (m : ℕ) (lam : ℝ) (x : Fin m → ℝ) : ℝ :=
  -lam * Real.log (∑ j, Real.exp (-x j / lam))

/-- Unweighted discrete softmin weight $e^{-x_j / \lambda} / \sum_{k=1}^m e^{-x_k / \lambda}$. -/
noncomputable def unweightedSigma (m : ℕ) (lam : ℝ) (x : Fin m → ℝ) (j : Fin m) : ℝ :=
  Real.exp (-x j / lam) / ∑ k, Real.exp (-x k / lam)

/-- Definitional expansion of `unweightedSoftmin`. -/
lemma unweightedSoftmin_def (m : ℕ) (lam : ℝ) (x : Fin m → ℝ) :
    unweightedSoftmin m lam x = -lam * Real.log (∑ j, Real.exp (-x j / lam)) :=
  rfl

/-- Function-level definitional expansion of `unweightedSigma`. -/
lemma unweightedSigma_def (m : ℕ) (lam : ℝ) (x : Fin m → ℝ) :
    unweightedSigma m lam x = fun j ↦ Real.exp (-x j / lam) / ∑ k, Real.exp (-x k / lam) :=
  rfl

/-- Pointwise evaluation formula for `unweightedSigma`. -/
lemma unweightedSigma_apply (m : ℕ) (lam : ℝ) (x : Fin m → ℝ) (j : Fin m) :
    unweightedSigma m lam x j = Real.exp (-x j / lam) / ∑ k, Real.exp (-x k / lam) :=
  rfl

/-- `unweightedSigma` weights are nonnegative. -/
theorem unweightedSigma_nonneg (m : ℕ) (lam : ℝ) (x : Fin m → ℝ) (j : Fin m) :
    0 ≤ unweightedSigma m lam x j :=
  div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)

/-- `unweightedSigma` weights are strictly positive when `m ≥ 1`. -/
theorem unweightedSigma_pos {m : ℕ} [NeZero m] (lam : ℝ) (x : Fin m → ℝ) (j : Fin m) :
    0 < unweightedSigma m lam x j :=
  div_pos (Real.exp_pos _) (Finset.sum_exp_pos Finset.univ_nonempty _)

/-- `unweightedSigma` weights sum to `1` when `m ≥ 1`. -/
theorem sum_unweightedSigma_eq_one {m : ℕ} [NeZero m] (lam : ℝ) (x : Fin m → ℝ) :
    ∑ j, unweightedSigma m lam x j = 1 := by
  simp_rw [unweightedSigma_apply, ← Finset.sum_div]
  exact div_self (Finset.sum_exp_pos Finset.univ_nonempty _).ne'

private lemma hasDerivAt_exp_neg_update {m : ℕ} {lam : ℝ} (x : Fin m → ℝ) (j k : Fin m) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(Function.update x j (x j + t) k) / lam))
      (if k = j then (-lam⁻¹) * Real.exp (-x j / lam) else 0) 0 := by
  rcases eq_or_ne k j with rfl | hkj
  · rw [ite_eq_left rfl]
    have hupd : (fun t : ℝ ↦ Real.exp (-(Function.update x k (x k + t) k) / lam)) =
        fun t ↦ Real.exp (-(x k + t) / lam) := by ext t; simp
    rw [hupd]
    have hlin : HasDerivAt (fun t : ℝ ↦ -(x k + t) / lam) (-lam⁻¹) 0 := by
      simpa [neg_div, div_eq_mul_inv] using
        ((hasDerivAt_id (0 : ℝ)).const_add (x k)).neg.div_const lam
    simpa only [add_zero, mul_comm _ (-lam⁻¹)] using hlin.exp
  · rw [ite_eq_right hkj]
    have hupd : (fun t : ℝ ↦ Real.exp (-(Function.update x j (x j + t) k) / lam)) =
        fun _ ↦ Real.exp (-x k / lam) := by ext t; simp [Function.update_of_ne hkj]
    rw [hupd]
    exact hasDerivAt_const 0 _

/-- First partial derivative of `unweightedSoftmin` in coordinate `i` equals `unweightedSigma`. -/
theorem hasDerivAt_unweightedSoftmin_update {m : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (x : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun t ↦ unweightedSoftmin m lam (Function.update x i (x i + t)))
      (unweightedSigma m lam x i) 0 := by
  have hm : NeZero m := ⟨i.pos.ne'⟩
  have hS_pos : 0 < ∑ k : Fin m, Real.exp (-x k / lam) :=
    Finset.sum_exp_pos Finset.univ_nonempty _
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ k : Fin m, Real.exp (-(Function.update x i (x i + t) k) / lam))
      ((-lam⁻¹) * Real.exp (-x i / lam)) 0 := by
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      hasDerivAt_exp_neg_update (lam := lam) x i k
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hd
  have hlog := (hsum.log (by simpa using hS_pos.ne')).const_mul (-lam)
  simp only [unweightedSoftmin_def] at *
  refine hlog.congr_deriv ?_
  rw [unweightedSigma_apply]
  simp only [add_zero, Function.update_eq_self]
  field_simp

/-- Partial derivative of `unweightedSigma m lam · i` in coordinate `j` equals
$\lambda^{-1}(\sigma_i \sigma_j - \delta_{ij} \sigma_i)$. -/
theorem hasDerivAt_unweightedSigma_update {m : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (x : Fin m → ℝ) (i j : Fin m) :
    HasDerivAt (fun t ↦ unweightedSigma m lam (Function.update x j (x j + t)) i)
      (lam⁻¹ * (unweightedSigma m lam x i * unweightedSigma m lam x j -
        if i = j then unweightedSigma m lam x i else 0)) 0 := by
  have hm : NeZero m := ⟨i.pos.ne'⟩
  have hS_pos : 0 < ∑ k : Fin m, Real.exp (-x k / lam) :=
    Finset.sum_exp_pos Finset.univ_nonempty _
  have hnum : HasDerivAt (fun t : ℝ ↦ Real.exp (-(Function.update x j (x j + t) i) / lam))
      (if i = j then (-lam⁻¹) * Real.exp (-x j / lam) else 0) 0 :=
    hasDerivAt_exp_neg_update (lam := lam) x j i
  have hden : HasDerivAt
      (fun t : ℝ ↦ ∑ k : Fin m, Real.exp (-(Function.update x j (x j + t) k) / lam))
      ((-lam⁻¹) * Real.exp (-x j / lam)) 0 := by
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      hasDerivAt_exp_neg_update (lam := lam) x j k
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hd
  have hquot := hnum.div hden (by simpa using hS_pos.ne')
  simp only [unweightedSigma_def]
  refine hquot.congr_deriv ?_
  simp only [add_zero, Function.update_eq_self]
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte]; field_simp; ring
  · simp only [hij, ↓reduceIte]; field_simp; ring

/-- Global concavity of `unweightedSoftmin m lam` on `Set.univ` for `m ≥ 1` and `0 < lam`. -/
theorem concaveOn_univ_unweightedSoftmin {m : ℕ} [NeZero m] {lam : ℝ} (hlam : 0 < lam) :
    ConcaveOn ℝ Set.univ (unweightedSoftmin m lam) := by
  have hconv : ConvexOn ℝ Set.univ (Finset.univ (α := Fin m)).logSumExp :=
    Finset.convexOn_univ_logSumExp Finset.univ_nonempty
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : (a • fun j : Fin m ↦ -x j / lam) + (b • fun j : Fin m ↦ -y j / lam) =
      fun j ↦ -(a • x + b • y) j / lam := by
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hineq := hconv.2 (Set.mem_univ (fun j ↦ -x j / lam))
    (Set.mem_univ (fun j ↦ -y j / lam)) ha hb hab
  rw [hlin] at hineq
  simp only [smul_eq_mul, Finset.logSumExp_def] at hineq
  simp only [unweightedSoftmin_def, smul_eq_mul]
  nlinarith

/-- Negative semidefiniteness of the softmin Hessian matrix
$\lambda^{-1}(\sigma \sigma^\top - \mathrm{diag}(\sigma))$ for `0 < lam`. -/
theorem unweightedSoftmin_hessian_negSemidefinite {m : ℕ} [NeZero m] {lam : ℝ} (hlam : 0 < lam)
    (x v : Fin m → ℝ) :
    ∑ i, ∑ j, v i * (lam⁻¹ * (unweightedSigma m lam x i * unweightedSigma m lam x j -
      if i = j then unweightedSigma m lam x i else 0) * v j) ≤ 0 := by
  let σ := unweightedSigma m lam x
  let μ : ℝ := ∑ i, σ i * v i
  have hsum1 : ∑ i, σ i = 1 := sum_unweightedSigma_eq_one lam x
  have hquad :
      ∑ i, ∑ j, v i * (lam⁻¹ * (σ i * σ j - if i = j then σ i else 0) * v j) =
        lam⁻¹ * (μ ^ 2 - ∑ i, σ i * v i ^ 2) := by
    have hsplit : ∀ i : Fin m,
        ∑ j : Fin m, v i * (lam⁻¹ * (σ i * σ j - if i = j then σ i else 0) * v j) =
          lam⁻¹ * (σ i * v i * μ - σ i * v i ^ 2) := by
      intro i
      have hterm : ∀ j : Fin m,
          v i * (lam⁻¹ * (σ i * σ j - if i = j then σ i else 0) * v j) =
            lam⁻¹ * (σ i * v i * (σ j * v j)) -
              (if j = i then lam⁻¹ * (σ i * v i ^ 2) else 0) := fun j ↦ by
        rcases eq_or_ne j i with rfl | hji
        · simp only [↓reduceIte]; ring
        · simp only [hji, hji.symm, ↓reduceIte]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ← Finset.mul_sum]
      simp only [↓reduceIte]
      dsimp only [μ]; ring
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
    dsimp only [μ]; ring
  have hvar : ∑ i, σ i * v i ^ 2 - μ ^ 2 = ∑ i, σ i * (v i - μ) ^ 2 :=
    (calc ∑ i, σ i * (v i - μ) ^ 2
        = ∑ i, (σ i * v i ^ 2 - 2 * μ * (σ i * v i) + μ ^ 2 * σ i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i, σ i * v i ^ 2 - 2 * μ * (∑ i, σ i * v i) + μ ^ 2 * (∑ i, σ i) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = ∑ i, σ i * v i ^ 2 - μ ^ 2 := by rw [hsum1, mul_one]; dsimp only [μ]; ring).symm
  have hvar_nonneg : 0 ≤ ∑ i, σ i * (v i - μ) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (unweightedSigma_nonneg m lam x i) (sq_nonneg _)
  change ∑ i, ∑ j, v i * (lam⁻¹ * (σ i * σ j - if i = j then σ i else 0) * v j) ≤ 0
  rw [hquad]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hlam.le) (by linarith [hvar, hvar_nonneg])

/-- Counterexample refuting the `λ`-scaled (rather than `λ⁻¹`-scaled) softmin Hessian factor: at
`m = 2`, `lam = 2`, `x = (0, 0)`, the actual diagonal second partial derivative is `-1 / 8`, whereas
the `λ`-scaled formula gives `-1 / 2 ≠ -1 / 8`. -/
theorem appendix_softmin_hessian_counterexample :
    let lam : ℝ := 2
    let x : Fin 2 → ℝ := 0
    HasDerivAt (fun t ↦ unweightedSigma 2 lam (Function.update x 0 (x 0 + t)) 0) (-1 / 8) 0 ∧
    lam⁻¹ * (unweightedSigma 2 lam x 0 * unweightedSigma 2 lam x 0 - unweightedSigma 2 lam x 0) =
      -1 / 8 ∧
    lam * (unweightedSigma 2 lam x 0 * unweightedSigma 2 lam x 0 - unweightedSigma 2 lam x 0) =
      -1 / 2 ∧
    (-1 / 8 : ℝ) ≠ -1 / 2 ∧
    ¬ HasDerivAt (fun t ↦ unweightedSigma 2 lam (Function.update x 0 (x 0 + t)) 0)
      (lam * (unweightedSigma 2 lam x 0 * unweightedSigma 2 lam x 0 - unweightedSigma 2 lam x 0))
        0 := by
  intro lam x
  have hsig : unweightedSigma 2 lam x 0 = (2 : ℝ)⁻¹ := by
    rw [unweightedSigma_apply]; simp [x]
  have hd := hasDerivAt_unweightedSigma_update (lam := lam) (by norm_num) x 0 0
  have htrue :
      lam⁻¹ * (unweightedSigma 2 lam x 0 * unweightedSigma 2 lam x 0 - unweightedSigma 2 lam x 0) =
        -1 / 8 := by rw [hsig]; norm_num [lam]
  have hwrong :
      lam * (unweightedSigma 2 lam x 0 * unweightedSigma 2 lam x 0 - unweightedSigma 2 lam x 0) =
        -1 / 2 := by rw [hsig]; norm_num [lam]
  simp only [↓reduceIte] at hd
  rw [htrue] at hd
  refine ⟨hd, htrue, hwrong, by norm_num, fun hd' ↦ ?_⟩
  rw [hwrong] at hd'
  exact (by norm_num : (-1 / 2 : ℝ) ≠ -1 / 8) (hd'.unique hd)

end Appendix

end Papers.arxiv_2309_04428
